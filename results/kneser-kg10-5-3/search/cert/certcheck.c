/*
 * certcheck.c: an independent checker for the computer search showing that
 * the 252 five-subsets of {0..9} cannot be covered by q maximal 3-intersecting
 * families (q = 13 means KG(10,5,3) has no proper 13-coloring).
 *
 * It reads fams.bin, checks the list of families (including that it holds
 * every maximal 3-intersecting family), finds the stabilizer of F0 in
 * S10 x Z2, and then replays a search tree given on stdin, checking that every
 * node is closed by a sound rule or has all the children it needs.
 *
 *   build: gcc -O2 -march=native -o certcheck certcheck.c
 *   run:   certcheck q mode DMAX K [fams.bin] < stream
 *   exit:  0 = CHECK OK, 1 = CHECK FAIL, 2 = COVER FOUND
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <stdarg.h>

#define NV 252                 /* number of vertices */
#define MAXD 32                /* bound on the depth of a path */
#define MAXH 40000             /* bound on |H0| */
#define HBITS 22               /* hash table has 2^22 slots */
#define HM ((1u << HBITS) - 1)

typedef unsigned __int128 u128;
typedef struct { uint64_t w[4]; } bs;  /* a set of vertex numbers 0..255 */

/* ---------- small bitset helpers ---------- */
static int pc(bs a) { return __builtin_popcountll(a.w[0]) + __builtin_popcountll(a.w[1])
                           + __builtin_popcountll(a.w[2]) + __builtin_popcountll(a.w[3]); }
static bs band(bs a, bs b)    { for (int k = 0; k < 4; k++) a.w[k] &= b.w[k];  return a; }
static bs bandnot(bs a, bs b) { for (int k = 0; k < 4; k++) a.w[k] &= ~b.w[k]; return a; }
static bs bor(bs a, bs b)     { for (int k = 0; k < 4; k++) a.w[k] |= b.w[k];  return a; }
static int beq(bs a, bs b) { return !memcmp(&a, &b, sizeof a); }
static int bempty(bs a) { return !(a.w[0] | a.w[1] | a.w[2] | a.w[3]); }
static int has(bs a, int v) { return (a.w[v >> 6] >> (v & 63)) & 1; }
static void add(bs *a, int v) { a->w[v >> 6] |= 1ULL << (v & 63); }
static void del(bs *a, int v) { a->w[v >> 6] &= ~(1ULL << (v & 63)); }
static int bits(bs a, int *out) {      /* list the members of a, increasing */
    int n = 0;
    for (int k = 0; k < 4; k++)
        for (uint64_t x = a.w[k]; x; x &= x - 1) out[n++] = 64 * k + __builtin_ctzll(x);
    return n;
}

/* ---------- global data ---------- */
static int vmask[NV], vid[1024];   /* vertex number <-> 10-bit mask */
static bs ALL;                     /* all 252 vertices */
static bs N3[NV], NB[NV];          /* N3[v]: vertices meeting v in >= 3 points; NB = N3 minus v */
static bs *fam; static int *fsize; static int nfam;
static int *htab;                  /* hash table: bitset -> family index */
static uint8_t (*H0)[NV]; static int nh0;   /* stabilizer of F0, as vertex permutations */
static int Q, MODE, DMAX, K, F0;

static int path[MAXD + 1], depth;  /* current path P1..P_depth (family indices) */

static void fail(const char *fmt, ...) {
    va_list ap; va_start(ap, fmt);
    printf("CHECK FAIL: "); vprintf(fmt, ap); va_end(ap);
    printf(" at path");
    for (int i = 1; i <= depth; i++) printf(" %d", path[i]);
    printf("\n"); fflush(stdout); exit(1);
}

/* ---------- hash table on bitsets ---------- */
static uint32_t hash(bs a) {
    uint64_t h = a.w[0] * 0x9E3779B97F4A7C15ULL ^ a.w[1] * 0xC2B2AE3D27D4EB4FULL
               ^ a.w[2] * 0x165667B19E3779F9ULL ^ a.w[3] * 0xD6E8FEB86659FD93ULL;
    return (uint32_t)(h ^ (h >> 29)) & HM;
}
static int lookup(bs a) {          /* index of family a, or -1 */
    for (uint32_t i = hash(a); htab[i] >= 0; i = (i + 1) & HM)
        if (beq(fam[htab[i]], a)) return htab[i];
    return -1;
}

/* ---------- loading and ordering fams.bin ---------- */
static int cmpfam(const void *x, const void *y) {
    const bs *a = x, *b = y;
    int sa = pc(*a), sb = pc(*b);
    if (sa != sb) return sa > sb ? -1 : 1;           /* size descending */
    for (int k = 3; k >= 0; k--)                      /* then (w3,w2,w1,w0) ascending */
        if (a->w[k] != b->w[k]) return a->w[k] < b->w[k] ? -1 : 1;
    return 0;
}
static void load_fams(const char *fn) {
    FILE *f = fopen(fn, "rb"); if (!f) fail("cannot open %s", fn);
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    if (sz % 32) fail("size of %s is not a multiple of 32", fn);
    nfam = sz / 32;
    unsigned char *raw = malloc(sz); fam = malloc(nfam * sizeof(bs)); fsize = malloc(nfam * sizeof(int));
    if (fread(raw, 1, sz, f) != (size_t)sz) fail("short read on %s", fn);
    fclose(f);
    for (int i = 0; i < nfam; i++)                   /* decode little-endian words */
        for (int k = 0; k < 4; k++) {
            uint64_t w = 0;
            for (int b = 7; b >= 0; b--) w = (w << 8) | raw[32 * i + 8 * k + b];
            fam[i].w[k] = w;
        }
    free(raw);
    qsort(fam, nfam, sizeof(bs), cmpfam);
    htab = malloc((HM + 1) * sizeof(int)); memset(htab, -1, (HM + 1) * sizeof(int));
    for (int i = 0; i < nfam; i++) {
        fsize[i] = pc(fam[i]);
        if (lookup(fam[i]) >= 0) fail("duplicate record (index %d)", i);
        uint32_t h = hash(fam[i]);
        while (htab[h] >= 0) h = (h + 1) & HM;
        htab[h] = i;
    }
}

/* ---------- check 1b: Bron-Kerbosch lists every maximal clique ---------- */
static long nmaxcl;
static void bk(bs R, bs P, bs X) {
    if (bempty(P)) {
        if (bempty(X)) {
            if (lookup(R) < 0) fail("a maximal 3-intersecting family of size %d is not in fams.bin", pc(R));
            nmaxcl++;
        }
        return;
    }
    int vs[256], n = bits(bor(P, X), vs), piv = vs[0], best = -1;
    for (int i = 0; i < n; i++) { int c = pc(band(P, NB[vs[i]])); if (c > best) best = c, piv = vs[i]; }
    int cv[256], m = bits(bandnot(P, NB[piv]), cv);
    for (int i = 0; i < m; i++) {
        int v = cv[i]; bs R2 = R; add(&R2, v);
        bk(R2, band(P, NB[v]), band(X, NB[v]));
        del(&P, v); add(&X, v);
    }
}

/* ---------- the group S10 x Z2 ---------- */
static int nextperm(int *p, int n) {
    int i = n - 2; while (i >= 0 && p[i] >= p[i + 1]) i--;
    if (i < 0) return 0;
    int j = n - 1; while (p[j] <= p[i]) j--;
    int t = p[i]; p[i] = p[j]; p[j] = t;
    for (int a = i + 1, b = n - 1; a < b; a++, b--) t = p[a], p[a] = p[b], p[b] = t;
    return 1;
}
static int pmask(const int *p, int m) {
    int r = 0; for (int i = 0; i < 10; i++) if (m >> i & 1) r |= 1 << p[i];
    return r;
}
static bs image(bs F, const uint8_t *perm) {
    bs r = {{0}}; int v[NV], n = bits(F, v);
    for (int i = 0; i < n; i++) add(&r, perm[v[i]]);
    return r;
}
static int fixes(const uint8_t *perm, bs F) {
    int v[NV], n = bits(F, v);
    for (int i = 0; i < n; i++) if (!has(F, perm[v[i]])) return 0;
    return 1;
}

static void init(const char *fn) {
    int n = 0;
    for (int m = 0; m < 1024; m++) { vid[m] = -1; if (__builtin_popcount(m) == 5) vmask[n] = m, vid[m] = n++; }
    for (int v = 0; v < NV; v++) add(&ALL, v);
    for (int u = 0; u < NV; u++) {
        N3[u] = (bs){{0}};
        for (int v = 0; v < NV; v++) if (__builtin_popcount(vmask[u] & vmask[v]) >= 3) add(&N3[u], v);
        NB[u] = N3[u]; del(&NB[u], u);
    }
    load_fams(fn);

    /* check 1: every record is 3-intersecting and maximal; size profile */
    static const int prof[][2] = {{26,252},{21,240},{18,33600},{14,226800},{12,378000},{10,418320},{7,21600}};
    long cnt[257] = {0};
    for (int i = 0; i < nfam; i++) {
        if (!beq(band(fam[i], ALL), fam[i])) fail("record %d has a bit >= 252", i);
        bs inter = ALL; int v[NV], s = bits(fam[i], v);
        for (int j = 0; j < s; j++) {
            if (!beq(band(fam[i], N3[v[j]]), fam[i])) fail("record %d is not 3-intersecting", i);
            inter = band(inter, N3[v[j]]);
        }
        if (!beq(inter, fam[i])) fail("record %d is not maximal", i);
        cnt[s]++;
    }
    long tot = 0;
    for (int k = 0; k < 7; k++) { if (cnt[prof[k][0]] != prof[k][1]) fail("profile: %ld of size %d", cnt[prof[k][0]], prof[k][0]); tot += prof[k][1]; }
    if (tot != nfam) fail("profile: %d records, expected %ld", nfam, tot);
    printf("init 1: %d records, all 3-intersecting and maximal, no duplicates, size profile OK\n", nfam);

    /* check 1b: the list holds every maximal 3-intersecting family */
    bk((bs){{0}}, ALL, (bs){{0}});
    if (nmaxcl != nfam) fail("found %ld maximal 3-intersecting families, list has %d", nmaxcl, nfam);
    printf("init 1b: Bron-Kerbosch finds %ld maximal 3-intersecting families, all in the list\n", nmaxcl);

    /* check 2 */
    int big = 0;
    for (int i = 0; i < nfam; i++) if (fsize[i] != 26 && fsize[i] != 21 && fsize[i] > big) big = fsize[i];
    if (big != 18 || Q * big >= NV) fail("largest other size %d, q*%d = %d >= 252", big, big, Q * big);
    printf("init 2: largest size other than 26, 21 is %d; q*%d = %d < 252\n", big, big, Q * big);

    /* check 3 and 4: orbit of F0 and its stabilizer H0, by enumerating all of S10 x Z2 */
    F0 = -1;
    for (int i = 0; i < nfam; i++) if (fsize[i] == (MODE ? 21 : 26)) { F0 = i; break; }
    if (F0 < 0) fail("no family for F0");
    char *orb = calloc(nfam, 1);
    H0 = malloc(MAXH * sizeof *H0); nh0 = 0;
    int f0v[NV], n0 = bits(fam[F0], f0v), p[10];
    for (int i = 0; i < 10; i++) p[i] = i;
    long ng = 0;
    do {
        int im[NV];
        for (int j = 0; j < n0; j++) im[j] = pmask(p, vmask[f0v[j]]);
        for (int e = 0; e < 2; e++, ng++) {
            bs B = {{0}};
            for (int j = 0; j < n0; j++) add(&B, vid[im[j] ^ (e ? 1023 : 0)]);
            int j = lookup(B); if (j < 0) fail("image of F0 is not in the list");
            orb[j] = 1;
            if (beq(B, fam[F0])) {
                if (nh0 >= MAXH) fail("stabilizer too large");
                for (int v = 0; v < NV; v++) H0[nh0][v] = vid[pmask(p, vmask[v]) ^ (e ? 1023 : 0)];
                nh0++;
            }
        }
    } while (nextperm(p, 10));
    long no = 0;
    for (int i = 0; i < nfam; i++) if (orb[i]) { no++; if (fsize[i] != fsize[F0]) fail("orbit of F0 has a family of size %d", fsize[i]); }
    if (no != cnt[fsize[F0]]) fail("orbit of F0 has %ld families, not %ld", no, cnt[fsize[F0]]);
    printf("init 3: mode %d, F0 = index %d (size %d); its orbit under %ld group elements is all %ld families of that size\n",
           MODE, F0, fsize[F0], ng, no);
    if (nh0 != (MODE ? 30240 : 28800)) fail("|H0| = %d", nh0);
    printf("init 4: |H0| = %d\n", nh0);
    free(orb);
}

/* ---------- reading the stream ---------- */
static unsigned char *buf; static size_t blen, bpos;
static int getbyte(void) {
    if (bpos == blen) { blen = fread(buf, 1, 1 << 24, stdin); bpos = 0; if (!blen) return -1; }
    return buf[bpos++];
}
static uint64_t getn(int nb) {                 /* nb-byte little-endian integer */
    uint64_t x = 0;
    for (int i = 0; i < nb; i++) { int c = getbyte(); if (c < 0) fail("stream ends inside a record"); x |= (uint64_t)c << (8 * i); }
    return x;
}
static int32_t get32(void) { return (int32_t)(uint32_t)getn(4); }
static int64_t get64(void) { return (int64_t)getn(8); }

/* ---------- search nodes ---------- */
typedef struct {
    int *A; uint8_t *g; int na;   /* candidate list, sorted by index, with gains at this node */
    int *kids; int nk;            /* children given (N or S) */
    int *H; int nh;               /* indices into H0 fixing P2..Pc (symmetric depths only) */
    bs U; int gcap, r, hasY, closedD;
} Node;
static Node nd[MAXD + 1];
static uint64_t *loadbuf, *kidmark, *inAmark, *donemark, serial;
static long nodes;

static Node *node_at(int d) {      /* allocate the arrays of depth d on first use */
    Node *n = &nd[d];
    if (!n->A) {
        n->A = malloc(nfam * sizeof(int)); n->g = malloc(nfam); n->kids = malloc(nfam * sizeof(int));
        n->H = malloc(MAXH * sizeof(int));
    }
    n->na = n->nk = n->nh = n->hasY = n->closedD = 0;
    return n;
}
static int find(Node *n, int idx) {   /* binary search for idx in n->A */
    int lo = 0, hi = n->na - 1;
    while (lo <= hi) { int m = (lo + hi) / 2; if (n->A[m] == idx) return m; if (n->A[m] < idx) lo = m + 1; else hi = m - 1; }
    return -1;
}
static void print_path(const char *tag, int extra) {
    printf("%s", tag);
    for (int i = 1; i <= depth; i++) printf(" %d", path[i]);
    if (extra >= 0) printf(" %d", extra);
    printf("\n");
}

static void open_root(void) {
    Node *n = node_at(1);
    n->U = bandnot(ALL, fam[F0]); n->gcap = fsize[F0]; n->r = Q - 1;
    for (int f = 0; f < nfam; f++) {
        if (f == F0 || (MODE == 1 && fsize[f] == 26)) continue;
        int g = pc(band(fam[f], n->U));
        if (g >= 1 && g <= n->gcap) n->A[n->na] = f, n->g[n->na++] = g;
    }
    if (1 < DMAX) for (int h = 0; h < nh0; h++) n->H[n->nh++] = h;
    depth = 1; path[1] = F0;
}

static void open_child(int idx, int skip) {
    int c = depth; Node *pa = &nd[c];
    if (idx < 0 || idx >= nfam) fail("family index %d out of range", idx);
    if (pa->r <= 0) fail("child %d of a node with r <= 0", idx);
    int p = find(pa, idx); if (p < 0) fail("child %d is not in the list A", idx);
    if (pa->nk >= nfam) fail("too many children");
    pa->kids[pa->nk++] = idx;
    if (skip) {
        if (c != K - 1) fail("S record at depth %d, but K = %d", c, K);
        print_path("SKIP", idx);
        return;
    }
    Node *ch = node_at(c + 1);
    ch->U = bandnot(pa->U, fam[idx]); ch->gcap = pa->g[p]; ch->r = Q - (c + 1);
    int tie = (c + 1 > DMAX);
    for (int i = 0; i < pa->na; i++) {
        int f = pa->A[i], g = pc(band(fam[f], ch->U));
        if (g < 1 || g > ch->gcap || (tie && g == ch->gcap && f <= idx)) continue;
        ch->A[ch->na] = f; ch->g[ch->na++] = g;
    }
    if (c + 1 < DMAX)
        for (int h = 0; h < pa->nh; h++) if (fixes(H0[pa->H[h]], fam[idx])) ch->H[ch->nh++] = pa->H[h];
    depth = c + 1; path[depth] = idx;
}

static uint64_t load(bs x, const uint64_t *y) {   /* sum of y over the set x */
    uint64_t s = 0;
    for (int k = 0; k < 4; k++) for (uint64_t b = x.w[k]; b; b &= b - 1) s += y[64 * k + __builtin_ctzll(b)];
    return s;
}

static void do_Y(void) {
    Node *n = &nd[depth];
    if (n->hasY) fail("second Y record");
    if (n->nk) fail("Y record after a child");
    n->hasY = 1;
    int uv[NV], nu = bits(n->U, uv), k = get32();
    if (k != nu) fail("Y record has %d weights, |U| = %d", k, nu);
    uint64_t y[256] = {0}, S = 0;
    for (int i = 0; i < nu; i++) {
        int64_t t = get64();
        if (t < 0 || t > (1LL << 52)) fail("weight %lld out of range", (long long)t);
        y[uv[i]] = t; S += t;                         /* S <= 252 * 2^52 < 2^60 */
    }
    if (n->r <= 0) return;                            /* closed by rule b anyway */
    int r = n->r, nt = 0; uint64_t top[MAXD];         /* the r largest loads, descending */
    for (int i = 0; i < n->na; i++) {
        uint64_t L = loadbuf[i] = load(band(fam[n->A[i]], n->U), y);
        if (nt == r && L <= top[r - 1]) continue;
        int j = nt < r ? nt++ : r - 1;
        while (j > 0 && top[j - 1] < L) { top[j] = top[j - 1]; j--; }
        top[j] = L;
    }
    u128 sumr = 0, T = 0;
    for (int i = 0; i < nt; i++) { sumr += top[i]; if (i < r - 1) T += top[i]; }
    if ((u128)S > sumr) { n->closedD = 1; return; }  /* rule d */
    int m = 0;                                        /* drop F with load(F) + T < S */
    for (int i = 0; i < n->na; i++)
        if ((u128)loadbuf[i] + T >= (u128)S) n->A[m] = n->A[i], n->g[m++] = n->g[i];
    n->na = m;
}

static void check_children(Node *n, int c) {
    int need = (pc(n->U) + n->r - 1) / n->r;          /* ceil(|U| / r) */
    serial++;
    for (int i = 0; i < n->nk; i++) kidmark[n->kids[i]] = serial;
    if (c >= DMAX) {                                  /* non-symmetric node */
        for (int i = 0; i < n->na; i++)
            if (n->g[i] >= need && kidmark[n->A[i]] != serial)
                fail("family %d (gain %d >= %d) is not a child", n->A[i], n->g[i], need);
        return;
    }
    for (int i = 0; i < n->na; i++) inAmark[n->A[i]] = serial;
    for (int i = 0; i < n->na; i++) {                 /* symmetric node: one orbit at a time */
        int f = n->A[i], ok = 0;
        if (n->g[i] < need || donemark[f] == serial) continue;
        for (int h = 0; h < n->nh; h++) {
            int j = lookup(image(fam[f], H0[n->H[h]]));
            if (j < 0) fail("image of family %d is not in the list", f);
            if (donemark[j] == serial) continue;
            donemark[j] = serial;
            if (kidmark[j] == serial || inAmark[j] != serial) ok = 1;
        }
        if (!ok) fail("orbit of family %d (gain %d >= %d) has no child and lies in A", f, n->g[i], need);
    }
}

static void close_node(void) {
    int c = depth; Node *n = &nd[c];
    if (bempty(n->U)) { print_path("COVER FOUND path", -1); fflush(stdout); exit(2); }   /* rule a */
    int closed = n->r <= 0 || n->closedD;                                              /* rules b, d */
    if (!closed) {                                                                     /* rule c */
        bs un = {{0}};
        for (int i = 0; i < n->na; i++) un = bor(un, fam[n->A[i]]);
        closed = !beq(band(un, n->U), n->U);
    }
    if (!closed) check_children(n, c);
    if (c == K) print_path("FULL", -1);
    depth--;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: certcheck q mode DMAX K [fams.bin] < stream\n"); return 1; }
    Q = atoi(argv[1]); MODE = atoi(argv[2]); DMAX = atoi(argv[3]); K = atoi(argv[4]);
    if (Q < 1 || Q >= MAXD || (MODE != 0 && MODE != 1) || DMAX < 0 || K < 1) fail("bad arguments");
    init(argc > 5 ? argv[5] : "fams.bin");
    fflush(stdout);

    buf = malloc(1 << 24);
    loadbuf = malloc(nfam * sizeof(uint64_t));
    kidmark = calloc(nfam, 8); inAmark = calloc(nfam, 8); donemark = calloc(nfam, 8);
    char magic[4]; for (int i = 0; i < 4; i++) { int ch = getbyte(); if (ch < 0) fail("no header"); magic[i] = ch; }
    if (memcmp(magic, "KGC1", 4)) fail("bad magic");
    int hq = get32(), hm = get32(), hd = get32();
    if (hq != Q || hm != MODE || hd != DMAX) fail("header q=%d mode=%d DMAX=%d disagrees with command line", hq, hm, hd);

    int rootdone = 0;
    for (;;) {
        int t = getbyte();
        if (t < 0) { if (rootdone) break; fail("stream ends before the root is closed"); }
        if (rootdone) fail("data after the root's E record");
        if (t == 'N') {
            int idx = get32();
            if (depth == 0) { if (idx != F0) fail("first record must be N %d, got %d", F0, idx); open_root(); }
            else open_child(idx, 0);
            nodes++;
        } else if (depth == 0) fail("record '%c' outside any node", t);
        else if (t == 'S') open_child(get32(), 1);
        else if (t == 'Y') do_Y();
        else if (t == 'E') { close_node(); if (depth == 0) rootdone = 1; }
        else fail("bad tag %d", t);
    }
    printf("CHECK OK nodes=%ld q=%d mode=%d DMAX=%d K=%d\n", nodes, Q, MODE, DMAX, K);
    return 0;
}
