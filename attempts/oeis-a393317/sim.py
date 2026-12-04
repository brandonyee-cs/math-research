# Faithful simulation of OMA.S_oeis_a393317 (statements/oeis-a393317.lean)
import sys
def step(rule, c):
    stateB, lower, high = c
    read = high % 2
    index = (0 if stateB else 2) + read
    digit = rule // 8**index % 8
    nstateB = 4 <= digit
    written = 2 <= digit % 4
    if digit % 2 == 1:
        h2 = 2*(high//2) + int(written)
        if not lower: return None
        bit, rest = lower[0], lower[1:]
        return (nstateB, rest, 2*h2 + int(bit))
    else:
        return (nstateB, (written,) + lower, high//2)
def run(rule, inp, cap):
    """return halting time k (Runs rule c k none) or None if > cap"""
    c = (False, (), inp)
    k = 0
    while k < cap:
        k += 1
        d = step(rule, c)
        if d is None: return k
        c = d
    return None
def fits(n, x): return (n == 1 or 2**(n-1) <= x) and x < 2**n
N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
for n in range(1, N+1):
    cap = 4 * 2**(n+2) + 100
    best = 0; arg = None
    for rule in range(4096):
        for x in range(2**n):
            if not fits(n, x): continue
            k = run(rule, x, cap)
            if k is not None and k > best: best, arg = k, (rule, x)
    claim = 2*(n+2)**2-1 if n < 5 else 2**(n+2)-3
    ones = {r: run(r, 2**n-1, cap) for r in (378, 1351, 1447)}
    print(n, 'max', best, 'at', arg, 'claim', claim, 'OK' if best == claim else 'MISMATCH', 'allones', ones, flush=True)
