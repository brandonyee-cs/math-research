"""Independent re-implementation (Python/numpy) of the cover search for KG(10,5,3).
Families are recomputed from scratch with networkx-free code (maximal cliques via simple BK in Python),
orbits of Stab(F0) are computed by explicit enumeration of all 28800 group elements."""
import itertools, sys, numpy as np, time
q = int(sys.argv[1]); mode = int(sys.argv[2])
V = [frozenset(c) for c in itertools.combinations(range(10), 5)]
idx = {v: i for i, v in enumerate(V)}
N = len(V)
compat = [{j for j in range(N) if j != i and len(V[i] & V[j]) >= 3} for i in range(N)]
fams = []
def bk(R, P, X):
    if not P and not X:
        fams.append(frozenset(R)); return
    u = max(P | X, key=lambda w: len(P & compat[w]))
    for v in list(P - compat[u]):
        bk(R | {v}, P & compat[v], X & compat[v]); P = P - {v}; X = X | {v}
t = time.time(); bk(set(), set(range(N)), set())
print('maximal families', len(fams), 'sizes', sorted({len(f) for f in fams}), round(time.time()-t), 's', flush=True)
def tobits(f):
    b = np.zeros(4, dtype=np.uint64)
    for v in f: b[v // 64] |= np.uint64(1) << np.uint64(v % 64)
    return b
fams.sort(key=lambda f: (-len(f), sorted(f)))
B = np.array([tobits(f) for f in fams], dtype=np.uint64)
S = np.array([len(f) for f in fams])
famidx = {f: i for i, f in enumerate(fams)}
# forced first family
if mode == 0:
    F0 = next(i for i, f in enumerate(fams) if len(f) == 26)
    Sset = next(V[v] for v in fams[F0] if all(len(V[v] & V[u]) >= 4 for u in fams[F0]))
    A = sorted(Sset); Bc = sorted(set(range(10)) - Sset)
    group = []
    for pa in itertools.permutations(A):
        for pb in itertools.permutations(Bc):
            p = {}; p.update(zip(A, pa)); p.update(zip(Bc, pb))
            group.append((p, False))
            p2 = {}; p2.update(zip(A, pb)); p2.update(zip(Bc, pa))  # swap halves, then complement
            group.append((p2, True))
    allowed_lo = 0
else:
    F0 = next(i for i, f in enumerate(fams) if len(f) == 21)
    common = frozenset.intersection(*[V[v] for v in fams[F0]])
    T = common if len(common) == 3 else frozenset(range(10)) - frozenset.union(*[V[v] for v in fams[F0]])
    A = sorted(T); Bc = sorted(set(range(10)) - T)
    group = []
    for pa in itertools.permutations(A):
        for pb in itertools.permutations(Bc):
            p = {}; p.update(zip(A, pa)); p.update(zip(Bc, pb)); group.append((p, False))
    allowed_lo = int(np.argmax(S == 21))
print('group order', len(group), flush=True)
vperm = []
full = frozenset(range(10))
for p, c in group:
    vp = []
    for v in V:
        im = frozenset(p[x] for x in v)
        if c: im = full - im
        vp.append(idx[im])
    vperm.append(vp)
assert all(frozenset(vp[v] for v in fams[F0]) == fams[F0] for vp in vperm)
cov0 = B[F0].copy()
def popc(x):  # x: (...,4) uint64
    return np.unpackbits(x.view(np.uint8), axis=-1).sum(axis=-1)
r = q - 1; gmin = -(-(N - len(fams[F0])) // r)
cand = [i for i in range(allowed_lo, len(fams)) if i != F0 and S[i] >= gmin and len(fams[i] - fams[F0]) >= gmin]
seen = set(); reps = []
for i in cand:
    if i in seen: continue
    orb = {famidx[frozenset(vp[v] for v in fams[i])] for vp in vperm}
    seen |= orb; reps.append(min(orb))
print('level-2 representatives with gain >=', gmin, ':', len(reps), flush=True)
nodes = 0; sols = 0
vperm = np.array(vperm, dtype=np.int64)   # group elements as vertex permutations
allfam = np.arange(allowed_lo, len(fams))
allfam = allfam[allfam != F0]
def image_index(h, i):
    return famidx[frozenset(int(vperm[h][v]) for v in fams[i])]
def stab(H, i):
    return [h for h in H if frozenset(int(vperm[h][v]) for v in fams[i]) == fams[i]]
def bits_of(cov):
    out = []
    for w in range(4):
        x = int(cov[w])
        while x:
            b = x & -x; out.append(w * 64 + b.bit_length() - 1); x ^= b
    return out
def bounds_ok(cand, g, cov, r, cv):
    need = N - cv
    if need <= 0: return True
    if np.sort(g)[::-1][:r].sum() < need: return False
    # weight bound: m(v) = max gain of a candidate containing v; need sum 1/m(v) <= r
    unc = B[cand] & ~cov
    m = np.zeros(N, dtype=np.int64)
    for gv in np.unique(g):
        orr = np.bitwise_or.reduce(unc[g == gv], axis=0)
        for v in bits_of(orr):
            if m[v] < gv: m[v] = gv
    covered = set(bits_of(cov))
    U = [v for v in range(N) if v not in covered]
    if any(m[v] == 0 for v in U): return False
    return sum(Fraction(1, int(m[v])) for v in U) <= r
from fractions import Fraction
def filt(cand, cov, gcap, itie):
    g = popc(B[cand] & ~cov)
    ok = (g >= 1) & (g <= gcap) & ~((g == gcap) & (cand <= itie))
    return cand[ok], g[ok]
SPLIT = [0]
PART = int(sys.argv[4]) if len(sys.argv) > 4 else 0
NPARTS = int(sys.argv[5]) if len(sys.argv) > 5 else 1
def rec(cov, c, gprev, iprev, cand, H, symlevel):
    global nodes, sols
    nodes += 1
    cv = int(popc(cov))
    if cv == N: sols += 1; return
    r = q - c
    if r <= 0: return
    cand2, g2 = filt(cand, cov, gprev, iprev if not symlevel else -1)
    if not bounds_ok(cand2, g2, cov, r, cv): return
    gmin = -(-(N - cv) // r)
    for i, gi in zip(cand2, g2):
        if gi < gmin: continue
        i = int(i)
        if symlevel:
            if any(image_index(h, i) < i for h in H): continue
            if c == 2:
                SPLIT[0] += 1
                if (SPLIT[0] - 1) % NPARTS != PART: continue
            H2 = stab(H, i)
            rec(cov | B[i], c + 1, int(gi), i, cand2, H2, symlevel - 1)
        else:
            rec(cov | B[i], c + 1, int(gi), i, cand2, None, 0)
t = time.time()
SYM = int(sys.argv[3]) if len(sys.argv) > 3 else 2   # number of symmetric levels after F0
rec(cov0, 1, len(fams[F0]), -1, allfam, list(range(len(vperm))), SYM)
print(f'q={q} mode={mode} symlevels={SYM} nodes={nodes} solutions={sols} time={time.time()-t:.0f}s', flush=True)
