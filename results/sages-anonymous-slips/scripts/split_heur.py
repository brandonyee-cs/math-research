#!/usr/bin/env python3
"""Split-view heuristic for 5R3E cubes (model E). Importable: next_views(cube, k) -> k unfixed views.

Score of an unfixed view w given the fixed set F: sum over the distinguishing pairs (A, B) (the views in
which two rows compatible with a common view differ) that contain w, of |F ∩ (A ∪ B)|^2. Views that
complete nearly-fixed pair constraints score highest. This only chooses split variables; soundness of
cube-and-conquer does not depend on it (cover_check.py verifies coverage from the journal).
"""
import itertools, json, os

_here = os.path.dirname(os.path.abspath(__file__))


def _build(map_path):
    m = json.load(open(map_path))
    views = [tuple(None if t == '-' else t for t in v) for v in m['views']]
    vid = {v: i for i, v in enumerate(views)}
    rows = list(itertools.permutations(range(5)))

    def vr(p):
        return [(p[j], p[j - 1] if j else None, p[j + 1] if j < 4 else None) for j in range(5)]
    rv = {p: frozenset(vid[v] for v in vr(p)) for p in rows}
    compat = {}
    for p in rows:
        for v in rv[p]:
            compat.setdefault(v, []).append(p)
    pairs = set()
    for v, ps in compat.items():
        for p, q in itertools.combinations(ps, 2):
            pairs.add(frozenset(rv[p] ^ rv[q]))
    return len(views), [tuple(sorted(s)) for s in pairs]


_cache = {}


def next_views(cube, k, map_path):
    if map_path not in _cache:
        _cache[map_path] = _build(map_path)
    nviews, pairs = _cache[map_path]
    F = {v for v, _ in cube}
    out = []
    for _ in range(k):
        score = [0] * nviews
        for pr in pairs:
            f = sum(1 for v in pr if v in F)
            if f:
                for v in pr:
                    if v not in F:
                        score[v] += f * f
        w = max((v for v in range(nviews) if v not in F), key=lambda v: (score[v], -v))
        out.append(w)
        F.add(w)
    return out
