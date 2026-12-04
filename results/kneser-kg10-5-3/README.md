# The chromatic number of KG(10,5,3) is 14

This repository contains a computer-assisted proof that χ(KG(10,5,3)) = 14. This answers the case n = 5 of an open
question of S. Alipour and A. Jafari, *Balanced Fair Division and Generalized Kneser Graphs*,
[arXiv:2611.04486](https://arxiv.org/abs/2611.04486) (2026): "What is χ(G_{n,3}) for n ≥ 5, between ten and
fourteen?"

## The problem and the result

KG(10,5,3) has the 252 five-subsets of {1, …, 10} as vertices, and two sets are adjacent when they share at most two
elements. A color class is a family of 5-sets in which any two share at least three elements. Alipour and Jafari
show 10 ≤ χ(KG(2n,n,3)) ≤ 14 for all n ≥ 4, with χ = 14 for n = 4; the upper bound is the Fano-plane coloring of
Balogh, Cherkashin and Kiselev.

**Theorem.** χ(KG(10,5,3)) = 14.

**Corollary.** With 10 goods, monotone valuations and any split of at most 13 agents into two groups, a balanced EF2
allocation exists (Theorem 2.1 of the source). The Fano coloring gives counterexamples with 14 agents, so 13 is the
exact threshold. The source guaranteed 9.

**Idea of the proof.** A 13-coloring would be a cover of the 252 vertices by 13 maximal 3-intersecting families.
There are 1,078,812 such families. Such a cover must contain one of size 26 or 21, which by symmetry can be fixed. An
exhaustive search then lists the remaining families in a normal form (largest gain first), branches only on one member
of each orbit of the stabiliser at the first levels, and prunes with weights from the dual of the fractional cover
problem. It finds no cover. The search writes out its tree with the weights, and a separate checker verifies every
step in exact integer arithmetic. The full argument is in [PROOF.md](PROOF.md).

## Status

- **Proof.** Computer-assisted. The mathematical part (reduction, normal form, symmetry, pruning) is in
  [PROOF.md](PROOF.md). It has **not yet been checked by a person**.
- **AI assistance.** The search, the write-up and the checker were made with the help of Claude (Anthropic). The
  certificate checker was written by a separate Claude session from a specification, without seeing the search code.
  See [CHECKS.md](CHECKS.md).
- **Computer checks.** Cases q ≤ 12 are settled by several separate programs, in C and in Python. The deciding case
  q = 13 was settled by `fast5.c` and by `fast6.c` with exact weights. The certified run (`fast7.c` piped into
  `certcheck.c`) accepted both cases: Case B in one part (15,980 nodes), Case A in 100 parts (107,850,866 nodes,
  about 189 process-hours), with every skipped depth-4 subtree checked in full by another part
  (`logs/cert_q13_m0/AGGREGATE.txt`).
- **Lean.** Not formalized.

I take responsibility for the claims made here. Corrections and references to earlier work are welcome.

## Reproducing the checks

```bash
cd search
gcc -O2 -march=native -o bk bk.c && ./bk                 # writes fams.bin, the 1,078,812 maximal families
gcc -O2 -march=native -o fast7 fast7.c
gcc -O2 -march=native -o cert/certcheck cert/certcheck.c
# q = 12, Case A, one pipe (about 7 minutes, two cores):
LPDEPTH=99 ./fast7 12 0 4 | ./cert/certcheck 12 0 4 4 | tail -1
# q = 13: Case B in one part, Case A in 100 parts (about 150 + 150 process-hours):
./cert/runcert.sh 13 1 0 1
for p in $(seq 0 99); do ./cert/runcert.sh 13 0 $p 100; done      # or run cert/pool.sh on several cores
python3 cert/aggregate.py ../logs/cert_q13_m0                       # needs every part
```

The older programs (`greedy.c`, `sym.c`, `symd.c`, `fast2.c`, `fast5.c`, `fast6.c`, `check.py`, `check2.py`) take
the arguments `q mode DMAX [part nparts splitlevel]`, with mode 0 for Case A and 1 for Case B. The Python ones need
numpy.

## Contents

- `PROOF.md`: statement, proof, certificate, prior work
- `CHECKS.md`: the checker and its tests, the separate programs, the controls
- `search/`: the family enumeration, the search programs and the controls (`ctrl.c`, `ctrl5.c`)
- `search/cert/`: the certificate checker and the scripts that run and combine the parts
- `logs/`: output of the runs

## Reference

S. Alipour and A. Jafari, *Balanced Fair Division and Generalized Kneser Graphs*, arXiv:2611.04486 (2026).
