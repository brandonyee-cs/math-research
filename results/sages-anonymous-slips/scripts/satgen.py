#!/usr/bin/env python3
"""CNF generator for the 5-sages-in-a-row anonymous-slip problem (arXiv:2610.33032, Question 12).

  satgen.py --model E|L|B --symbols N --enc onehot|direct [--sb] -o out.cnf [--map out.map.json]

model E: paper's 5RnE (view = (x, L, R), '-' at an empty side; end sage knows its end)
model L: paper's 5RnL (view additionally contains the seat 1..5)
model B: variant, end sage does not know which end (view (x,*,y)); not the paper's model.

Constraint: for every view v and every two distinct rows p != q compatible with v, the multisets
of written symbols differ. Views that occur in both p and q cancel (same variable, same symbol), so
only the views A = V(p) minus V(q) and B = V(q) minus V(p) matter. These are disjoint sets of equal size.

enc onehot: Boolean x[v,s] (exactly one s per view). Per pair, auxiliaries d[s] with clause
   OR_s d[s], and d[s] -> #(A with s) != #(B with s). The latter forbids each of the binom(2k,k)
   0/1-patterns of the x[.,s] with equal counts.
enc direct: each view's symbol is in binary (ceil(log2 N) bits, values >= N forbidden). For each
   pair, every joint assignment of A and B with equal symbol multisets is blocked by one clause.
   No auxiliary variables.

--sb (symbol-permutation symmetry breaking, sound): permuting the symbols in a successful rule gives
   a successful rule, because equality of multisets is invariant under a bijection of the alphabet.
   So WLOG f(v0) = 0 for v0 the first view. With N >= 3, additionally WLOG f(v1) in {0,1} for v1 the
   second view: if f(v1) = t >= 2, apply the transposition (1 t), which fixes 0.
"""
import argparse, itertools, json, math
from collections import Counter

ap = argparse.ArgumentParser()
ap.add_argument('--model', default='E', choices='ELB')
ap.add_argument('--symbols', type=int, default=3)
ap.add_argument('--enc', default='onehot', choices=['onehot', 'direct', 'rowms'])
ap.add_argument('--pairs', action='store_true', help='rowms: also add the pair clauses of onehot')
ap.add_argument('--sb', action='store_true')
ap.add_argument('--lex', type=int, default=0,
                help='lex-leader constraints for the full group names x reflection x symbols, '
                     'on the first LEX primary variables (onehot only; 0 = off)')
ap.add_argument('-o', required=True)
ap.add_argument('--map')
a = ap.parse_args()
N = a.symbols
assert not (a.sb and a.lex), 'do not combine two symmetry-breaking schemes'


def views_of_row(p):
    out = []
    for j, x in enumerate(p):
        l = p[j - 1] if j else None
        r = p[j + 1] if j < 4 else None
        if a.model == 'E':
            out.append((x, l, r))
        elif a.model == 'L':
            out.append((j + 1, x, l, r))
        else:
            out.append((x, '*', r if l is None else l) if (l is None or r is None) else (x, l, r))
    return out


rows = list(itertools.permutations(range(5)))
rv = {p: views_of_row(p) for p in rows}
allv = sorted({v for p in rows for v in rv[p]}, key=repr)
vid = {v: i for i, v in enumerate(allv)}
compat = {}
for p in rows:
    for v in rv[p]:
        compat.setdefault(v, []).append(p)

pairs = set()
for v, ps in compat.items():
    for p, q in itertools.combinations(ps, 2):
        A = frozenset(vid[w] for w in rv[p]) - frozenset(vid[w] for w in rv[q])
        B = frozenset(vid[w] for w in rv[q]) - frozenset(vid[w] for w in rv[p])
        assert len(A) == len(B) > 0
        pairs.add(frozenset([A, B]))          # unordered pair of disjoint sets
pairs = [tuple(sorted(tuple(sorted(s)) for s in pr)) for pr in pairs]
pairs.sort()

clauses = []
nv = 0


def new():
    global nv
    nv += 1
    return nv


if a.enc in ('onehot', 'rowms'):
    X = [[new() for s in range(N)] for v in allv]
    for i in range(len(allv)):
        clauses.append(list(X[i]))
        for s, t in itertools.combinations(range(N), 2):
            clauses.append([-X[i][s], -X[i][t]])
    if a.enc == 'rowms':
        # Row-multiset encoding. R[p][m] <-> row p's 5 symbols have count vector MS[m].
        # Link: for every joint symbol assignment of p's 5 views, (all those x true) -> R[p][m(that)].
        # With exactly-one x per view and at-most-one R per row, R[p][.] is exactly the row's multiset.
        # Success: rows compatible with a common view have distinct multisets, i.e. for each such
        # pair (p, q) and each m: not (R[p][m] and R[q][m]).
        MS = [c for c in itertools.product(range(6), repeat=N) if sum(c) == 5]
        msid = {c: j for j, c in enumerate(MS)}
        R = {p: [new() for _ in MS] for p in rows}
        for p in rows:
            vs = [vid[w] for w in rv[p]]
            for ss in itertools.product(range(N), repeat=5):
                cnt = [0] * N
                for s in ss:
                    cnt[s] += 1
                clauses.append([-X[i][s] for i, s in zip(vs, ss)] + [R[p][msid[tuple(cnt)]]])
            for j, k in itertools.combinations(range(len(MS)), 2):
                clauses.append([-R[p][j], -R[p][k]])
        rpairs = set()
        for v, ps in compat.items():
            for p, q in itertools.combinations(ps, 2):
                rpairs.add((min(p, q), max(p, q)))
        for p, q in sorted(rpairs):
            for j in range(len(MS)):
                clauses.append([-R[p][j], -R[q][j]])
    for A, B in (pairs if (a.enc == 'onehot' or a.pairs) else []):
        k = len(A)
        d = [new() for s in range(N)]
        clauses.append(list(d))
        for s in range(N):
            lits = [X[i][s] for i in A] + [X[i][s] for i in B]
            for bits in itertools.product((0, 1), repeat=2 * k):
                if sum(bits[:k]) == sum(bits[k:]):
                    clauses.append([-d[s]] + [-l if b else l for l, b in zip(lits, bits)])

    def sym_lits(i, s):          # literals meaning view i has symbol s
        return [X[i][s]]
else:
    nb = max(1, math.ceil(math.log2(N)))
    Y = [[new() for b in range(nb)] for v in allv]

    def code(i, s):          # clause-literals that are all false iff view i has symbol s
        return [-Y[i][b] if (s >> b) & 1 else Y[i][b] for b in range(nb)]
    for i in range(len(allv)):
        for s in range(N, 2 ** nb):
            clauses.append(code(i, s))
    for A, B in pairs:
        k = len(A)
        for sa in itertools.product(range(N), repeat=k):
            ca = Counter(sa)
            base = [l for i, s in zip(A, sa) for l in code(i, s)]
            for sb in set(itertools.permutations(sa)):
                clauses.append(base + [l for i, s in zip(B, sb) for l in code(i, s)])

    def sym_lits(i, s):
        return [-l for l in code(i, s)]

if a.sb:
    # view 0 has symbol 0 ; view 1 has symbol 0 or 1
    for l in sym_lits(0, 0):
        clauses.append([l])
    if N >= 3:
        for s in range(2, N):
            if a.enc in ('onehot', 'rowms'):
                clauses.append([-X[1][s]])
            else:
                clauses.append(code(1, s))

if a.lex:
    # Lex-leader symmetry breaking (sound; see LEXNOTE in NOTES.md / docstring below).
    # Group element g = (tau, refl, pi): view (x,L,R) -> (tau x, tau L', tau R') with (L',R') = (R,L)
    # if refl; symbol s -> pi s.  If f is a successful rule then so is g.f defined by
    # (g.f)(g v) = pi(f(v)), because g maps the rows compatible with v bijectively onto the rows
    # compatible with g v and maps multisets injectively.  Primary variables x[v,s] are ordered
    # i = vid[v]*N + s.  For each g != id we add  x <=lex g.x  restricted to the first LEX positions;
    # the lexicographically least element of the orbit of any solution satisfies all of them.
    assert a.enc in ('onehot', 'rowms') and a.model in 'EB'
    def gview(v, tau, refl):
        x, l, r = v
        if l == '*':
            return (tau[x], '*', tau[r])
        if refl:
            l, r = r, l
        return (tau[x], None if l is None else tau[l], None if r is None else tau[r])
    prim = [X[i][s] for i in range(len(allv)) for s in range(N)]
    K = min(a.lex, len(prim))
    nlex = 0
    for tau in itertools.permutations(range(5)):
        for refl in (0, 1):
            for pi in itertools.permutations(range(N)):
                if tau == tuple(range(5)) and not refl and pi == tuple(range(N)):
                    continue
                # y = g.x : y[g v, pi s] = x[v, s]
                ymap = {}
                for i, v in enumerate(allv):
                    w = vid[gview(v, tau, refl)]
                    for s_ in range(N):
                        ymap[w * N + pi[s_]] = X[i][s_]
                e_prev = None          # None = true
                for idx in range(K):
                    xi, yi = prim[idx], ymap[idx]
                    pre = [] if e_prev is None else [-e_prev]
                    if xi == yi:
                        continue        # position equal trivially; prefix-equality carries over
                    clauses.append(pre + [-xi, yi])          # prefix equal -> x_i <= y_i
                    if idx == K - 1:
                        break
                    e = new()
                    clauses.append(pre + [xi, yi, e])
                    clauses.append(pre + [-xi, -yi, e])
                    e_prev = e
                nlex += 1
    print('lex-leader: %d group elements, prefix %d' % (nlex, K))

with open(a.o, 'w') as f:
    f.write('p cnf %d %d\n' % (nv, len(clauses)))
    for c in clauses:
        f.write(' '.join(map(str, c)) + ' 0\n')
if a.map:
    m = {'model': a.model, 'symbols': N, 'enc': a.enc, 'sb': a.sb,
         'views': [[('-' if t is None else t) for t in v] for v in allv]}
    if a.enc in ('onehot', 'rowms'):
        m['X'] = X
    else:
        m['Y'] = Y
    json.dump(m, open(a.map, 'w'))
print('model %s N=%d enc=%s sb=%s: views=%d distinct pairs=%d vars=%d clauses=%d'
      % (a.model, N, a.enc, a.sb, len(allv), len(pairs), nv, len(clauses)))
