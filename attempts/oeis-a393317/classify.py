# Growth profile of max halting time over n-bit inputs, for each of the 4096 rules (n = 1..NMAX).
import json
from collections import Counter

NMAX = 7


def step(rule, c):
    stateB, lower, high = c
    read = high % 2
    index = (0 if stateB else 2) + read
    digit = rule // 8**index % 8
    nstateB = 4 <= digit
    written = 2 <= digit % 4
    if digit % 2 == 1:
        h2 = 2 * (high // 2) + int(written)
        if not lower:
            return None
        return (nstateB, lower[1:], 2 * h2 + int(lower[0]))
    return (nstateB, (written,) + lower, high // 2)


def run(rule, inp, cap):
    c = (False, (), inp)
    k = 0
    while k < cap:
        k += 1
        d = step(rule, c)
        if d is None:
            return k
        c = d
    return None


def fits(n, x):
    return (n == 1 or 2 ** (n - 1) <= x) and x < 2**n


prof = {}
for rule in range(4096):
    row = []
    for n in range(1, NMAX + 1):
        cap = 4 * 2 ** (n + 2) + 100
        m = 0
        for x in range(2**n):
            if fits(n, x):
                k = run(rule, x, cap)
                if k is not None and k > m:
                    m = k
        row.append(m)
    prof[rule] = row


def kind(row):
    if max(row) == 0:
        return "never-halts"
    if len(set(row[2:])) == 1:
        return "eventually-constant"
    d = [row[i + 1] - row[i] for i in range(len(row) - 1)]
    if len(set(d[2:])) == 1:
        return "linear"
    dd = [d[i + 1] - d[i] for i in range(len(d) - 1)]
    if len(set(dd[2:])) == 1:
        return "quadratic"
    return "other"


cls = Counter(kind(r) for r in prof.values())
print(cls)
print("distinct profiles", len(set(map(tuple, prof.values()))))
for r, row in prof.items():
    if kind(row) in ("other", "quadratic"):
        print(kind(row), r, row)
json.dump(prof, open("profiles.json", "w"))
