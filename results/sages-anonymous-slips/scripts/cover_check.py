#!/usr/bin/env python3
"""cover_check.py JOURNAL.jsonl NSYMBOLS : check that the UNSAT leaves of a cube run cover everything.

Reads only the journal (does not trust the driver's bookkeeping or its "split" fields). A cube is a set
of (view, symbol) pairs. Covered(c) holds iff c is an UNSAT leaf, or there is a view w not fixed by c
such that every extension c + (w, s), s = 0..NSYMBOLS-1, is covered. (The NSYMBOLS extensions of c on
w partition c, because every view takes exactly one symbol.) Prints whether the root () is covered;
each UNSAT leaf additionally needs a checked LRAT proof of BASE + its unit clauses (check_proofs.py).
"""
import json, sys
from collections import Counter

sys.setrecursionlimit(100000)
unsat = set()
for line in open(sys.argv[1]):
    r = json.loads(line)
    if r['result'] == 'UNSAT':
        unsat.add(frozenset(map(tuple, r['cube'])))
N = int(sys.argv[2])
memo = {}


def covered(c, L):
    """c: frozenset cube; L: the UNSAT leaves that contain c."""
    if c in unsat:
        return True
    if c in memo:
        return memo[c]
    fixed = {v for v, _ in c}
    freq = Counter(v for u in L for v, _ in u if v not in fixed)
    ok = False
    for w, _ in freq.most_common():
        if all(covered(c | {(w, s)}, [u for u in L if (w, s) in u]) for s in range(N)):
            ok = True
            break
    memo[c] = ok
    return ok


ok = covered(frozenset(), list(unsat))
print('UNSAT leaves: %d ; root covered: %s' % (len(unsat), ok))
sys.exit(0 if ok else 1)
