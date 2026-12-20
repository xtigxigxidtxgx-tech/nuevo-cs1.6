/*
 * CS1.6-style movement prototype for PS2  (ps2sdk + gsKit, sin libs extra)
 * - Fisica estilo GoldSrc (Half-Life / CS 1.6): friccion, accelerate, airaccelerate,
 *   clip de velocidad con overbounce 1.0 (surf), gravedad 800, salto 268.3
 * - 3 rampas de surf + plataforma final
 * - Mira verde + cuchillo karambit en pantalla (low poly, dibujado por codigo)
 *
 * Controles: stick izq = mover, stick der = mirar, X = saltar,
 *            CUADRADO = tajo de cuchillo, START = reaparecer
 *            (D-pad tambien mueve si no hay analogico)
 */
#include <tamtypes.h>
#include <kernel.h>
#include <sifrpc.h>
#include <loadfile.h>
#include <libpad.h>
#include <gsKit.h>
#include <dmaKit.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define DEG2RAD 0.01745329252f
#define PI_F    3.14159265f

/* ---------- constantes GoldSrc (valores por defecto de CS 1.6) ---------- */
#define GRAVITY    800.0f   /* sv_gravity */
#define MAXSPEED   250.0f   /* velocidad max con cuchillo */
#define ACCEL      5.0f     /* sv_accelerate */
#define AIRACCEL   100.0f   /* sv_airaccelerate: 10 = CS normal, 100 = servers de surf */
#define FRICTION   4.0f     /* sv_friction */
#define STOPSPEED  75.0f    /* sv_stopspeed */
#define JUMPVEL    268.3281f /* sqrt(2*800*45) */
#define MAXVEL     2000.0f  /* sv_maxvelocity */
#define RADIUS     16.0f    /* hull del jugador (esfera) */
#define EYE_H      12.0f    /* ojos sobre el centro de la esfera */
#define RAMP_DROP  0.25f    /* cuanto bajan las rampas por unidad en Y */

/* ---------- matematica ---------- */
typedef struct { float x, y, z; } V3;
static inline V3 v3(float x, float y, float z) { V3 r; r.x = x; r.y = y; r.z = z; return r; }
static inline V3 vadd(V3 a, V3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline V3 vsub(V3 a, V3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline V3 vmul(V3 a, float s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline float vdot(V3 a, V3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline V3 vcross(V3 a, V3 b) { return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x); }
static inline float vlen(V3 a) { return sqrtf(vdot(a, a)); }
static inline V3 vnorm(V3 a) { float l = vlen(a); if (l < 1e-6f) return v3(0, 0, 0); return vmul(a, 1.0f / l); }
static inline float clampf(float v, float lo, float hi) { return v < lo ? lo : (v > hi ? hi : v); }

/* ---------- mundo: brushes convexos (planos) + triangulos para dibujar ---------- */
#define MAX_BRUSHES 16
#define MAX_PLANES  8
#define MAX_TRIS    6000
#define MAX_DRAW    4000
#define SUBDIV      400.0f

typedef struct { V3 n; float d; } Plane;
typedef struct { Plane p[MAX_PLANES]; int np; } Brush;
typedef struct { V3 v[3]; V3 n; u8 r, g, b; } Tri;
typedef struct { int n; int i[4]; } Face;

static Brush brushes[MAX_BRUSHES];
static int nbrushes = 0;
static Tri tris[MAX_TRIS];
static int ntris = 0;

static void add_tri(V3 a, V3 b, V3 c, V3 n, u8 cr, u8 cg, u8 cb)
{
    float ab = vlen(vsub(b, a)), bc = vlen(vsub(c, b)), ca = vlen(vsub(a, c));
    float m = ab > bc ? ab : bc;
    if (ca > m) m = ca;
    if (m <= SUBDIV || ntris >= MAX_TRIS - 2) {
        if (ntris < MAX_TRIS) {
            Tri *t = &tris[ntris++];
            t->v[0] = a; t->v[1] = b; t->v[2] = c;
            t->n = n; t->r = cr; t->g = cg; t->b = cb;
        }
        return;
    }
    if (ab >= bc && ab >= ca) {
        V3 mid = vmul(vadd(a, b), 0.5f);
        add_tri(a, mid, c, n, cr, cg, cb);
        add_tri(mid, b, c, n, cr, cg, cb);
    } else if (bc >= ca) {
        V3 mid = vmul(vadd(b, c), 0.5f);
        add_tri(a, b, mid, n, cr, cg, cb);
        add_tri(a, mid, c, n, cr, cg, cb);
    } else {
        V3 mid = vmul(vadd(c, a), 0.5f);
        add_tri(a, b, mid, n, cr, cg, cb);
        add_tri(mid, b, c, n, cr, cg, cb);
    }
}

/* Crea un solido convexo a partir de vertices y caras. 'drop' inclina todo hacia abajo en Y. */
static void add_solid(const V3 *src, int nv, const Face *faces, int nf, float drop,
                      u8 cr, u8 cg, u8 cb)
{
    V3 v[8];
    V3 c = v3(0, 0, 0);
    int i, f, k;
    Brush *br;
    if (nbrushes >= MAX_BRUSHES || nv > 8) return;
    for (i = 0; i < nv; i++) {
        v[i] = src[i];
        v[i].z -= v[i].y * drop;
        c = vadd(c, v[i]);
    }
    c = vmul(c, 1.0f / (float)nv);
    br = &brushes[nbrushes++];
    br->np = 0;
    for (f = 0; f < nf; f++) {
        V3 a = v[faces[f].i[0]];
        V3 b = v[faces[f].i[1]];
        V3 c2 = v[faces[f].i[2]];
        V3 n = vnorm(vcross(vsub(b, a), vsub(c2, a)));
        if (vdot(n, vsub(c, a)) > 0.0f) n = vmul(n, -1.0f); /* normal hacia afuera */
        if (br->np < MAX_PLANES) {
            br->p[br->np].n = n;
            br->p[br->np].d = vdot(n, a);
            br->np++;
        }
        for (k = 1; k < faces[f].n - 1; k++)
            add_tri(a, v[faces[f].i[k]], v[faces[f].i[k + 1]], n, cr, cg, cb);
    }
}

static const Face box_faces[6] = {
    {4, {0, 3, 2, 1}}, {4, {4, 5, 6, 7}}, {4, {0, 1, 5, 4}},
    {4, {2, 3, 7, 6}}, {4, {0, 4, 7, 3}}, {4, {1, 2, 6, 5}}
};
static const Face ramp_faces[5] = {
    {3, {0, 1, 2}}, {3, {3, 4, 5}}, {4, {0, 1, 4, 3}}, {4, {1, 2, 5, 4}}, {4, {0, 2, 5, 3}}
};

static void add_box(float x0, float x1, float y0, float y1, float z0, float z1,
                    u8 cr, u8 cg, u8 cb)
{
    V3 v[8];
    v[0] = v3(x0, y0, z0); v[1] = v3(x1, y0, z0); v[2] = v3(x1, y1, z0); v[3] = v3(x0, y1, z0);
    v[4] = v3(x0, y0, z1); v[5] = v3(x1, y0, z1); v[6] = v3(x1, y1, z1); v[7] = v3(x0, y1, z1);
    add_solid(v, 8, box_faces, 6, 0.0f, cr, cg, cb);
}

/* Rampa de surf: s=-1 pared a la izquierda (sube hacia -X), s=+1 pared a la derecha.
 * W=256, H=384 -> ~56 grados, normal.z ~0.55 (< 0.7 = no cuenta como suelo = se surfea) */
static void add_ramp(float x0, float s, float y0, float y1, u8 cr, u8 cg, u8 cb)
{
    const float W = 256.0f, H = 384.0f;
    V3 v[6];
    v[0] = v3(x0, y0, 0);          v[1] = v3(x0 + s * W, y0, 0); v[2] = v3(x0 + s * W, y0, H);
    v[3] = v3(x0, y1, 0);          v[4] = v3(x0 + s * W, y1, 0); v[5] = v3(x0 + s * W, y1, H);
    add_solid(v, 6, ramp_faces, 5, RAMP_DROP, cr, cg, cb);
}

static void build_world(void)
{
    add_ramp(-100.0f, -1.0f,    0.0f, 2200.0f,  60, 170, 220); /* rampa 1 (izq)  */
    add_ramp( 100.0f, +1.0f, 1800.0f, 4000.0f, 230, 120,  60); /* rampa 2 (der)  */
    add_ramp(-100.0f, -1.0f, 3600.0f, 5800.0f, 140, 220, 120); /* rampa 3 (izq)  */
    add_box(-300.0f, 300.0f, 5800.0f, 6800.0f, -1560.0f, -1480.0f, 150, 150, 160); /* meta */
}

/* ---------- trace de esfera contra brushes (estilo Quake) ---------- */
typedef struct { float frac; V3 n; int startsolid, allsolid; } Trace;

static Trace trace_move(V3 s, V3 e)
{
    Trace t;
    int bi, pi;
    const float EPS = 0.03125f;
    t.frac = 1.0f; t.n = v3(0, 0, 0); t.startsolid = 0; t.allsolid = 0;
    for (bi = 0; bi < nbrushes; bi++) {
        const Brush *b = &brushes[bi];
        float enter = -1.0f, leave = 1.0f;
        int startout = 0, getout = 0, miss = 0;
        V3 cn = v3(0, 0, 0);
        for (pi = 0; pi < b->np; pi++) {
            float dist = b->p[pi].d + RADIUS;
            float d1 = vdot(b->p[pi].n, s) - dist;
            float d2 = vdot(b->p[pi].n, e) - dist;
            if (d2 > 0.0f) getout = 1;
            if (d1 > 0.0f) startout = 1;
            if (d1 > 0.0f && d2 >= 0.0f) { miss = 1; break; }
            if (d1 <= 0.0f && d2 <= 0.0f) continue;
            if (d1 > d2) {
                float f = (d1 - EPS) / (d1 - d2);
                if (f > enter) { enter = f; cn = b->p[pi].n; }
            } else {
                float f = (d1 + EPS) / (d1 - d2);
                if (f < leave) leave = f;
            }
        }
        if (miss) continue;
        if (!startout) {
            t.startsolid = 1;
            if (!getout) t.allsolid = 1;
            continue;
        }
        if (enter < leave && enter > -1.0f && enter < t.frac) {
            t.frac = enter < 0.0f ? 0.0f : enter;
            t.n = cn;
        }
    }
    return t;
}

/* ---------- jugador + movimiento GoldSrc ---------- */
typedef struct {
    V3 pos, vel;
    int onground, jumpheld;
    float yaw, pitch;
} Player;

static Player pl;

static void respawn(Player *p)
{
    p->pos = v3(-200.0f, 200.0f, 230.0f);
    p->vel = v3(0.0f, 350.0f, 0.0f);
    p->onground = 0;
    p->jumpheld = 0;
    p->yaw = 90.0f * DEG2RAD;  /* mirando hacia +Y */
    p->pitch = 0.0f;
}

static V3 clip_velocity(V3 in, V3 n)
{
    /* overbounce 1.0: la velocidad se desliza por el plano, no rebota (esto es el surf) */
    float back = vdot(in, n);
    V3 out = vsub(in, vmul(n, back));
    float adj = vdot(out, n);
    if (adj < 0.0f) out = vsub(out, vmul(n, adj));
    return out;
}

static void check_ground(Player *p)
{
    V3 pt;
    Trace tr;
    if (p->vel.z > 180.0f) { p->onground = 0; return; }
    pt = v3(p->pos.x, p->pos.y, p->pos.z - 2.0f);
    tr = trace_move(p->pos, pt);
    if (tr.startsolid) { p->pos.z += 0.5f; p->onground = 0; return; }
    if (tr.frac >= 1.0f || tr.n.z < 0.7f) { p->onground = 0; return; }
    p->onground = 1;
    p->pos.z -= 2.0f * tr.frac;
}

static void fly_move(Player *p, float dt)
{
    V3 orig = p->vel, primal = p->vel;
    V3 planes[5];
    int np = 0, bump, i, j;
    float tl = dt;
    for (bump = 0; bump < 4; bump++) {
        V3 end;
        Trace tr;
        if (vdot(p->vel, p->vel) == 0.0f) break;
        end = vadd(p->pos, vmul(p->vel, tl));
        tr = trace_move(p->pos, end);
        if (tr.allsolid) { p->pos.z += 1.0f; break; }
        if (tr.frac > 0.0f) {
            p->pos = vadd(p->pos, vmul(vsub(end, p->pos), tr.frac));
            orig = p->vel;
            np = 0;
        }
        if (tr.frac >= 1.0f) break;
        tl -= tl * tr.frac;
        if (np >= 5) { p->vel = v3(0, 0, 0); break; }
        planes[np++] = tr.n;
        for (i = 0; i < np; i++) {
            V3 nv = clip_velocity(orig, planes[i]);
            for (j = 0; j < np; j++)
                if (j != i && vdot(nv, planes[j]) < 0.0f) break;
            if (j == np) { p->vel = nv; break; }
        }
        if (i == np) {
            if (np != 2) { p->vel = v3(0, 0, 0); break; }
            {
                V3 dir = vcross(planes[0], planes[1]);
                p->vel = vmul(dir, vdot(dir, p->vel));
            }
        }
        if (vdot(p->vel, primal) <= 0.0f) { p->vel = v3(0, 0, 0); break; }
    }
}

static void do_friction(Player *p, float dt)
{
    float sp = sqrtf(p->vel.x * p->vel.x + p->vel.y * p->vel.y);
    float control, ns;
    if (sp < 0.1f) return;
    control = sp < STOPSPEED ? STOPSPEED : sp;
    ns = sp - control * FRICTION * dt;
    if (ns < 0.0f) ns = 0.0f;
    ns /= sp;
    p->vel.x *= ns;
    p->vel.y *= ns;
}

static void accelerate(Player *p, V3 wd, float ws, float accel, float dt)
{
    float add = ws - vdot(p->vel, wd);
    float as;
    if (add <= 0.0f) return;
    as = accel * dt * ws;
    if (as > add) as = add;
    p->vel = vadd(p->vel, vmul(wd, as));
}

static void air_accelerate(Player *p, V3 wd, float ws, float accel, float dt)
{
    float wspd = ws > 30.0f ? 30.0f : ws;   /* el famoso tope de 30 de GoldSrc */
    float add = wspd - vdot(p->vel, wd);
    float as;
    if (add <= 0.0f) return;
    as = accel * ws * dt;
    if (as > add) as = add;
    p->vel = vadd(p->vel, vmul(wd, as));
}

static void player_move(Player *p, float fmove, float smove, int jump, float dt)
{
    float c = cosf(p->yaw), s = sinf(p->yaw);
    V3 wv, wd;
    float ws;
    check_ground(p);
    if (jump && !p->jumpheld && p->onground) { /* hay que soltar y volver a apretar (sin autobhop) */
        p->vel.z = JUMPVEL;
        p->onground = 0;
    }
    p->jumpheld = jump;
    wv = v3(c * fmove + s * smove, s * fmove - c * smove, 0.0f);
    ws = vlen(wv);
    wd = vnorm(wv);
    if (ws > MAXSPEED) ws = MAXSPEED;
    if (p->onground) {
        p->vel.z = 0.0f;
        do_friction(p, dt);
        accelerate(p, wd, ws, ACCEL, dt);
        fly_move(p, dt);
    } else {
        p->vel.z -= GRAVITY * 0.5f * dt;
        air_accelerate(p, wd, ws, AIRACCEL, dt);
        fly_move(p, dt);
        p->vel.z -= GRAVITY * 0.5f * dt;
    }
    p->vel.x = clampf(p->vel.x, -MAXVEL, MAXVEL);
    p->vel.y = clampf(p->vel.y, -MAXVEL, MAXVEL);
    p->vel.z = clampf(p->vel.z, -MAXVEL, MAXVEL);
}

/* ---------- render (proyeccion propia, painter's algorithm) ---------- */
typedef struct { float x[3], y[3]; float depth; u64 col; } DTri;
static DTri dlist[MAX_DRAW];
static int ndraw = 0;

static V3 cam_e, cam_f, cam_r, cam_u;
static float focal, scr_cx, scr_cy, scr_w, scr_h;
static V3 lightdir;

static int cmp_depth(const void *a, const void *b)
{
    float da = ((const DTri *)a)->depth, db = ((const DTri *)b)->depth;
    if (da > db) return -1;
    if (da < db) return 1;
    return 0;
}

static V3 to_view(V3 p)
{
    V3 d = vsub(p, cam_e);
    return v3(vdot(d, cam_r), vdot(d, cam_u), vdot(d, cam_f));
}

static void emit_clipped(V3 a, V3 b, V3 c, u64 col)
{
    const float NEARZ = 6.0f;
    V3 in[3], out[4];
    int no = 0, i;
    float sx[4], sy[4];
    in[0] = a; in[1] = b; in[2] = c;
    for (i = 0; i < 3; i++) {
        V3 p = in[i], q = in[(i + 1) % 3];
        int pin = p.z >= NEARZ, qin = q.z >= NEARZ;
        if (pin && no < 4) out[no++] = p;
        if (pin != qin && no < 4) {
            float t = (NEARZ - p.z) / (q.z - p.z);
            out[no++] = v3(p.x + (q.x - p.x) * t, p.y + (q.y - p.y) * t, NEARZ);
        }
    }
    if (no < 3) return;
    for (i = 0; i < no; i++) {
        sx[i] = clampf(scr_cx + out[i].x / out[i].z * focal, -1000.0f, scr_w + 1000.0f);
        sy[i] = clampf(scr_cy - out[i].y / out[i].z * focal, -1000.0f, scr_h + 1000.0f);
    }
    for (i = 1; i < no - 1; i++) {
        DTri *d;
        if (ndraw >= MAX_DRAW) return;
        d = &dlist[ndraw++];
        d->x[0] = sx[0]; d->y[0] = sy[0];
        d->x[1] = sx[i]; d->y[1] = sy[i];
        d->x[2] = sx[i + 1]; d->y[2] = sy[i + 1];
        d->depth = (out[0].z + out[i].z + out[i + 1].z) / 3.0f;
        d->col = col;
    }
}

static void render_world(GSGLOBAL *gs)
{
    int i;
    ndraw = 0;
    for (i = 0; i < ntris; i++) {
        const Tri *t = &tris[i];
        V3 a, b, c;
        float sh, fog, z;
        int r, g, bl;
        if (vdot(t->n, vsub(cam_e, t->v[0])) <= 0.0f) continue; /* cara trasera */
        a = to_view(t->v[0]); b = to_view(t->v[1]); c = to_view(t->v[2]);
        if (a.z < 6.0f && b.z < 6.0f && c.z < 6.0f) continue;
        z = (a.z + b.z + c.z) / 3.0f;
        sh = 0.35f + 0.65f * fmaxf(0.0f, vdot(t->n, lightdir));
        fog = clampf(1.0f - z / 9000.0f, 0.2f, 1.0f);
        sh *= fog;
        r = (int)clampf(t->r * sh, 0, 255);
        g = (int)clampf(t->g * sh, 0, 255);
        bl = (int)clampf(t->b * sh, 0, 255);
        emit_clipped(a, b, c, GS_SETREG_RGBAQ(r, g, bl, 0x80, 0));
    }
    qsort(dlist, ndraw, sizeof(DTri), cmp_depth);
    for (i = 0; i < ndraw; i++) {
        const DTri *d = &dlist[i];
        gsKit_prim_triangle_gouraud(gs, d->x[0], d->y[0], d->x[1], d->y[1], d->x[2], d->y[2],
                                    2, d->col, d->col, d->col);
        if ((i & 127) == 127) gsKit_queue_exec(gs); /* vacia la cola para que nunca se llene */
    }
}

/* Cuchillo karambit: hoja curva en arco + anillo, en espacio de vista */
static void ktri(GSGLOBAL *gs, float x1, float y1, float x2, float y2, float x3, float y3,
                 u64 c1, u64 c2, u64 c3)
{
    const float KZ = 12.0f;
    gsKit_prim_triangle_gouraud(gs,
        scr_cx + x1 / KZ * focal, scr_cy - y1 / KZ * focal,
        scr_cx + x2 / KZ * focal, scr_cy - y2 / KZ * focal,
        scr_cx + x3 / KZ * focal, scr_cy - y3 / KZ * focal, 3, c1, c2, c3);
}

static void draw_knife(GSGLOBAL *gs, float t, float swing, float speed)
{
    enum { N = 10 };
    const float R = 3.4f;
    float bob = sinf(t * 9.0f) * 0.12f * clampf(speed / 250.0f, 0.0f, 1.0f);
    float swa = sinf(swing * PI_F) * 0.9f;
    float rot = 0.35f + swa, cr = cosf(rot), sr = sinf(rot);
    float ox = 4.4f - swa * 1.5f, oy = -5.0f + bob + swa * 1.2f;
    float ax[N + 1], ay[N + 1], bx[N + 1], by[N + 1];
    float tx, ty, tl, hx, hy;
    u64 cout = GS_SETREG_RGBAQ(225, 238, 255, 0x80, 0);
    u64 cin  = GS_SETREG_RGBAQ(70, 90, 140, 0x80, 0);
    u64 chd  = GS_SETREG_RGBAQ(35, 35, 45, 0x80, 0);
    u64 cgr  = GS_SETREG_RGBAQ(210, 110, 30, 0x80, 0);
    int i;
    for (i = 0; i <= N; i++) {
        float u = (float)i / (float)N;
        float a = (25.0f + 115.0f * u) * DEG2RAD;
        float w = 2.2f * (1.0f - u) + 0.1f;
        float px = R * cosf(a), py = R * sinf(a);
        float qx = (R - w) * cosf(a), qy = (R - w) * sinf(a);
        ax[i] = px * cr - py * sr + ox; ay[i] = px * sr + py * cr + oy;
        bx[i] = qx * cr - qy * sr + ox; by[i] = qx * sr + qy * cr + oy;
    }
    /* mango (anillo) al inicio del arco */
    tx = ax[1] - ax[0]; ty = ay[1] - ay[0];
    tl = sqrtf(tx * tx + ty * ty);
    if (tl < 1e-4f) tl = 1.0f;
    hx = (ax[0] + bx[0]) * 0.5f - tx / tl * 1.3f;
    hy = (ay[0] + by[0]) * 0.5f - ty / tl * 1.3f;
    for (i = 0; i < 10; i++) {
        float a0 = (float)i / 10.0f * 2.0f * PI_F, a1 = (float)(i + 1) / 10.0f * 2.0f * PI_F;
        ktri(gs, hx, hy, hx + 1.4f * cosf(a0), hy + 1.4f * sinf(a0),
             hx + 1.4f * cosf(a1), hy + 1.4f * sinf(a1), cgr, chd, chd);
    }
    /* hoja */
    for (i = 0; i < N; i++) {
        ktri(gs, ax[i], ay[i], bx[i], by[i], ax[i + 1], ay[i + 1], cout, cin, cout);
        ktri(gs, bx[i], by[i], bx[i + 1], by[i + 1], ax[i + 1], ay[i + 1], cin, cin, cout);
    }
}

static void draw_hud(GSGLOBAL *gs, float hspeed)
{
    u64 green = GS_SETREG_RGBAQ(50, 250, 50, 0x80, 0);
    u64 bar = GS_SETREG_RGBAQ(40, 220, 40, 0x80, 0);
    u64 back = GS_SETREG_RGBAQ(20, 20, 20, 0x80, 0);
    float x = scr_cx, y = scr_cy;
    /* mira verde de CS 1.6 */
    gsKit_prim_sprite(gs, x - 14, y - 1, x - 5, y + 1, 4, green);
    gsKit_prim_sprite(gs, x + 5, y - 1, x + 14, y + 1, 4, green);
    gsKit_prim_sprite(gs, x - 1, y - 14, x + 1, y - 5, 4, green);
    gsKit_prim_sprite(gs, x - 1, y + 5, x + 1, y + 14, 4, green);
    /* barra de velocidad horizontal (0..2000 u/s) */
    gsKit_prim_sprite(gs, 20, scr_h - 30, 220, scr_h - 20, 4, back);
    gsKit_prim_sprite(gs, 20, scr_h - 30, 20 + 200.0f * clampf(hspeed / 2000.0f, 0.0f, 1.0f),
                      scr_h - 20, 5, bar);
}

/* ---------- pad ---------- */
static char padbuf[256] __attribute__((aligned(64)));

static void wait_pad(void)
{
    int st;
    do { st = padGetState(0, 0); } while (st != PAD_STATE_STABLE && st != PAD_STATE_FINDCTP1);
}

static void init_pad(void)
{
    SifInitRpc(0);
    SifLoadModule("rom0:SIO2MAN", 0, NULL);
    SifLoadModule("rom0:PADMAN", 0, NULL);
    padInit(0);
    if (padPortOpen(0, 0, padbuf) == 0) { printf("padPortOpen fallo\n"); return; }
    wait_pad();
    padSetMainMode(0, 0, PAD_MMODE_DUALSHOCK, PAD_MMODE_LOCK);
    wait_pad();
}

static float stick(int v)
{
    float f = ((float)v - 128.0f) / 128.0f;
    return fabsf(f) < 0.2f ? 0.0f : f;
}

/* ---------- main ---------- */
int main(void)
{
    GSGLOBAL *gs;
    float dt, t = 0.0f, swing = 1.0f;
    u32 oldbtn = 0;

    init_pad();

    gs = gsKit_init_global();
    gs->ZBuffering = GS_SETTING_OFF;
    gs->DoubleBuffering = GS_SETTING_ON;
    gs->PrimAlphaEnable = GS_SETTING_OFF;
    dmaKit_init(D_CTRL_RELE_OFF, D_CTRL_MFD_OFF, D_CTRL_STS_UNSPEC, D_CTRL_STD_OFF, D_CTRL_RCYC_8,
                1 << DMA_CHANNEL_GIF);
    dmaKit_chan_init(DMA_CHANNEL_GIF);
    gsKit_init_screen(gs);
    gsKit_mode_switch(gs, GS_ONESHOT);

    scr_w = (float)gs->Width;
    scr_h = (float)gs->Height;
    scr_cx = scr_w * 0.5f;
    scr_cy = scr_h * 0.5f;
    focal = scr_cx;                     /* FOV horizontal 90 */
    dt = (gs->Mode == GS_MODE_PAL) ? (1.0f / 50.0f) : (1.0f / 60.0f);
    lightdir = vnorm(v3(0.4f, 0.3f, 0.85f));

    build_world();
    respawn(&pl);

    for (;;) {
        struct padButtonStatus pb;
        u32 btn = 0;
        int lx = 128, ly = 128, rx = 128, ry = 128;
        int st = padGetState(0, 0);
        float fm, sm, hspeed;
        V3 f;

        if (st == PAD_STATE_STABLE || st == PAD_STATE_FINDCTP1) {
            if (padRead(0, 0, &pb) != 0) {
                btn = 0xffff ^ pb.btns;
                lx = pb.ljoy_h; ly = pb.ljoy_v; rx = pb.rjoy_h; ry = pb.rjoy_v;
            }
        }

        /* mirar */
        pl.yaw -= stick(rx) * 150.0f * DEG2RAD * dt;
        pl.pitch = clampf(pl.pitch - stick(ry) * 120.0f * DEG2RAD * dt, -89.0f * DEG2RAD, 89.0f * DEG2RAD);

        /* mover */
        fm = -stick(ly) * 400.0f;
        sm = stick(lx) * 400.0f;
        if (btn & PAD_UP) fm += 400.0f;
        if (btn & PAD_DOWN) fm -= 400.0f;
        if (btn & PAD_RIGHT) sm += 400.0f;
        if (btn & PAD_LEFT) sm -= 400.0f;
        fm = clampf(fm, -400.0f, 400.0f);
        sm = clampf(sm, -400.0f, 400.0f);

        if ((btn & PAD_START) && !(oldbtn & PAD_START)) respawn(&pl);
        if ((btn & PAD_SQUARE) && !(oldbtn & PAD_SQUARE) && swing >= 1.0f) swing = 0.0f;
        oldbtn = btn;

        player_move(&pl, fm, sm, (btn & PAD_CROSS) ? 1 : 0, dt);

        /* se cayo al vacio -> reaparece */
        if (pl.pos.z < -(pl.pos.y > 0.0f ? pl.pos.y : 0.0f) * RAMP_DROP - 1100.0f || pl.pos.y > 7500.0f)
            respawn(&pl);

        t += dt;
        if (swing < 1.0f) { swing += dt / 0.3f; if (swing > 1.0f) swing = 1.0f; }
        hspeed = sqrtf(pl.vel.x * pl.vel.x + pl.vel.y * pl.vel.y);

        /* camara */
        f = v3(cosf(pl.yaw) * cosf(pl.pitch), sinf(pl.yaw) * cosf(pl.pitch), sinf(pl.pitch));
        cam_e = vadd(pl.pos, v3(0, 0, EYE_H));
        cam_f = f;
        cam_r = vnorm(vcross(f, v3(0, 0, 1)));
        cam_u = vcross(cam_r, cam_f);

        /* dibujar */
        gsKit_clear(gs, GS_SETREG_RGBAQ(110, 150, 200, 0x80, 0));
        render_world(gs);
        draw_knife(gs, t, swing, hspeed);
        draw_hud(gs, hspeed);
        gsKit_queue_exec(gs);
        gsKit_sync_flip(gs);
    }
    return 0;
}
