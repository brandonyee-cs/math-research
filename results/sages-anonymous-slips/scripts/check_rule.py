#!/usr/bin/env python3
"""Independent brute-force checker for the 'Sages and Their Anonymous Slips' row problem
(Khovanova-Knop, arXiv:2610.33032, Section 2 / Proposition 11 / Question 12).

Model (paper, Sec. 2): S = 5 named sages 0..4 sit in a row; all 5! = 120 rows are possible.
A row is a tuple p = (p[0], ..., p[4]) listed left to right.  The sage in seat j has
local view
    model 'E' (no seat labels):   (x, L, R)        L = left neighbour or '-', R = right or '-'
    model 'L' (labelled seats):   (j+1, x, L, R)   seat label 1..5 is part of the view
    model 'B' (variant, NOT the paper's model; 'end-blind'): like 'E', but an end sage
          does not know which end it is at: its view is (x, '*', y) with y its only neighbour.
Every sage writes rule[view] (a symbol); the public datum is the multiset of the 5 symbols.

Success condition (paper, Sec. 2 and proof of Prop. 11, literally): for every sage x and every
local view v of x that occurs, the rows compatible with v (rows in which x has view v)
produce pairwise distinct multisets.

This file deliberately does not share code with satgen.py.

Usage:
  check_rule.py RULE.json            check a rule file (fields: model 'E'|'L'|'B', rule {key: symbol})
  check_rule.py --random2 N          test N random 2-symbol E-rules (all must fail)
  check_rule.py --selftest           run the paper-table checks
Exit status 0 iff every requested check gave the expected verdict.
"""
import itertools, json, os, random, sys
from collections import Counter, defaultdict

SAGES = range(5)
ROWS = list(itertools.permutations(SAGES))
assert len(ROWS) == 120


def view(model, p, j):
    x = p[j]
    L = str(p[j - 1]) if j > 0 else '-'
    R = str(p[j + 1]) if j < 4 else '-'
    if model == 'E':
        return '%d,%s,%s' % (x, L, R)
    if model == 'L':
        return '%d,%d,%s,%s' % (j + 1, x, L, R)
    if model == 'B':
        if j == 0:
            return '%d,*,%s' % (x, R)
        if j == 4:
            return '%d,*,%s' % (x, L)
        return '%d,%s,%s' % (x, L, R)
    raise ValueError(model)


def all_views(model):
    return sorted({view(model, p, j) for p in ROWS for j in range(5)})


def check(model, rule, verbose=False):
    """Return (ok, info). ok iff the success condition holds for every sage and view."""
    for k in all_views(model):
        if k not in rule:
            return False, 'rule undefined on view %s' % k
    groups = defaultdict(list)          # view -> list of rows compatible with it
    for p in ROWS:
        for j in range(5):
            groups[view(model, p, j)].append(p)
    sizes = Counter(len(g) for g in groups.values())
    bad = []
    for v, rows in groups.items():
        seen = {}
        for p in rows:
            ms = tuple(sorted(Counter(rule[view(model, p, j)] for j in range(5)).items()))
            if ms in seen:
                bad.append((v, seen[ms], p, ms))
            else:
                seen[ms] = p
    info = {'views': len(groups), 'compatible_set_sizes': dict(sizes),
            'symbols_used': sorted(set(rule[k] for k in groups)), 'collisions': len(bad)}
    if bad and verbose:
        info['first_collision'] = {'view': bad[0][0], 'row1': bad[0][1], 'row2': bad[0][2],
                                   'multiset': bad[0][3]}
    return not bad, info


def load(path):
    d = json.load(open(path))
    m = d.get('model')
    if m not in ('E', 'L', 'B'):          # e.g. '5R4E' / '5R3L' codes from extract_tables.py
        m = 'L' if d.get('labelled') else 'E'
    return m, d['rule']


def selftest():
    here = os.path.dirname(os.path.abspath(__file__))
    ok_all = True
    for fn, model, expect in (('appendixA_5R4E.json', 'E', True), ('appendixB_5R3L.json', 'L', True)):
        m, rule = load(os.path.join(here, 'data', fn))
        assert m == model
        ok, info = check(model, rule, True)
        print('%-22s model %s: %s  %s' % (fn, model, 'PASS' if ok else 'FAIL', info))
        ok_all &= (ok == expect)
    # Appendix A table is an E-rule; it must also work when seat labels are given (ignored).
    m, ruleA = load(os.path.join(here, 'data', 'appendixA_5R4E.json'))
    lifted = {'%d,%s' % (j, k): s for k, s in ruleA.items() for j in range(1, 6)}
    ok, info = check('L', lifted)
    print('appendixA lifted to L-model: %s' % ('PASS' if ok else 'FAIL'))
    ok_all &= ok
    # Negative controls: corrupting single entries of the 4-symbol table should (usually) break it.
    rnd = random.Random(1)
    keys = sorted(ruleA)
    broken = 0
    for t in range(20):
        r = dict(ruleA)
        k = rnd.choice(keys)
        r[k] = rnd.choice([s for s in (1, 2, 3, 4) if s != r[k]])
        broken += not check('E', r)[0]
    print('single-entry corruptions of appendix A that fail: %d / 20' % broken)
    # Appendix A with symbol 4 merged into another symbol gives 3-symbol rules: must fail?
    for a in (1, 2, 3):
        r = {k: (a if s == 4 else s) for k, s in ruleA.items()}
        print('appendix A with 4->%d merged (3 symbols): %s' % (a, 'PASS' if check('E', r)[0] else 'FAIL'))
    return ok_all


def random2(n, seed=0):
    rnd = random.Random(seed)
    views = all_views('E')
    fails = 0
    for t in range(n):
        rule = {v: rnd.randint(1, 2) for v in views}
        fails += not check('E', rule)[0]
    print('random 2-symbol E-rules failing: %d / %d' % (fails, n))
    return fails == n


if __name__ == '__main__':
    a = sys.argv[1:]
    if not a or a[0] == '--selftest':
        ok = selftest() and random2(200)
    elif a[0] == '--random2':
        ok = random2(int(a[1]))
    else:
        ok = True
        for path in a:
            model, rule = load(path)
            res, info = check(model, rule, True)
            print('%s model %s: %s  %s' % (path, model, 'PASS' if res else 'FAIL', info))
            ok &= res
    sys.exit(0 if ok else 1)
