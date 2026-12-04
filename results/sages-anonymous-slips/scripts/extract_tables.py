#!/usr/bin/env python3
"""Extract the Appendix A (5R4E) and Appendix B (5R3L) lookup tables from the
plain-text dump of the arXiv HTML (paper/arxiv-2610.33032v1.txt) into JSON.

Output: scripts/data/appendixA_5R4E.json, scripts/data/appendixB_5R3L.json
Key conventions (shared with check_rule.py):
  E-rule key  "x,L,R"   with L or R = '-' for an empty side.
  L-rule key  "i,x,L,R" with seat i in 1..5 (left to right).
"""
import json, re, sys, os
here = os.path.dirname(os.path.abspath(__file__))
txt = open(os.path.join(here, '..', 'paper', 'arxiv-2610.33032v1.txt')).read()

def rows_after(s, start):
    """Return list of table rows (lists of cells) of the first array after offset start."""
    i = s.index(r'\hline\cr', start)
    out = []
    j = i + len(r'\hline\cr')
    while True:
        k1 = s.find(r'\\', j); k2 = s.find(r'\end{array}', j)
        k = k2 if k1 < 0 else min(k1, k2)
        row = s[j:k].strip()
        out.append([c.strip() for c in row.split('&')])
        if k == k2:
            return out, k
        j = k + 2

def cell(c):
    c = c.replace(r'\cdot', '.').strip()
    return c

A_start = txt.index('Appendix A A four-symbol')
B_start = txt.index('Appendix B A three-symbol')
# --- Appendix A
ruleA = {}
pos = A_start
for x in range(5):
    pos = txt.index('x=%d' % x, pos)
    rows, pos = rows_after(txt, pos)
    assert len(rows) == 6, rows
    for r in rows:
        assert len(r) == 7, r
        L = r[0]
        for R, c in zip(['-', '0', '1', '2', '3', '4'], r[1:]):
            c = cell(c)
            if c != '.':
                ruleA['%d,%s,%s' % (x, L, R)] = int(c)
# --- Appendix B
ruleB = {}
pos = B_start
# end positions
for i, side in ((1, 'R'), (5, 'L')):
    pos = txt.index('F_{%d}(x,%s)' % (i, side), pos)
    rows, pos = rows_after(txt, pos)
    assert len(rows) == 5, (i, rows)
    for r in rows:
        x = r[0]
        for y, c in zip('01234', r[1:]):
            c = cell(c)
            if c != '.':
                key = '%d,%s,-,%s' % (i, x, y) if i == 1 else '%d,%s,%s,-' % (i, x, y)
                ruleB[key] = int(c)
for i in (2, 3, 4):
    for x in range(5):
        pos = txt.index('F_{%d}(%d;L,R)' % (i, x), pos)
        rows, pos = rows_after(txt, pos)
        assert len(rows) == 5, (i, rows)
        for r in rows:
            L = r[0]
            for R, c in zip('01234', r[1:]):
                c = cell(c)
                if c != '.':
                    ruleB['%d,%d,%s,%s' % (i, x, L, R)] = int(c)
print('Appendix A entries:', len(ruleA), ' Appendix B entries:', len(ruleB))
json.dump({'model': '5R4E', 'n_symbols': 4, 'labelled': False, 'source': 'arXiv:2610.33032v1 Appendix A', 'rule': ruleA},
          open(os.path.join(here, 'data', 'appendixA_5R4E.json'), 'w'), indent=0, sort_keys=True)
json.dump({'model': '5R3L', 'n_symbols': 3, 'labelled': True, 'source': 'arXiv:2610.33032v1 Appendix B', 'rule': ruleB},
          open(os.path.join(here, 'data', 'appendixB_5R3L.json'), 'w'), indent=0, sort_keys=True)
