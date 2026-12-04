# Certificate check of the q = 13 search

The search program `../fast7.c` is `fast6.c` with one addition: it writes its whole search
tree to standard output as it runs. The checker `certcheck.c` reads that stream and checks every step from
first principles. Nothing is stored on disk; the two run in a pipe:

```
LPDEPTH=99 ./fast7 13 0 4 p 100 4 | ./cert/certcheck 13 0 4 4
```

The checker was written by a separate Claude session from the specification below. That session did not see
the search code. So a mistake in the pruning code of `fast5.c`, `fast6.c` or `fast7.c` cannot make the
checker accept: the search only supplies the tree and the weights, and the checker recomputes every candidate
list, gain, load and orbit itself, in exact integer arithmetic.

## Stream format
Header `KGC1`, then int32 q, mode, DMAX. Then one-byte records:
- `N` int32 i: open a child node that adds family i (the first record opens the root, F0);
- `S` int32 i: a child of a level-3 node whose subtree is checked in another part;
- `Y` int32 k, k int64: weights y_v ≥ 0 on the k uncovered vertices, in vertex order;
- `E`: close the current node.

## What the checker proves at a node
With chosen families P1 = F0, …, Pc, uncovered set U and r = q − c, the checker builds the candidate list A from
the parent's list by the rules of the normal form (gain between 1 and the previous gain, and the index rule
for ties below the symmetry levels). A node is closed if r = 0, if a vertex of U lies in no candidate, or if
the weights satisfy Σ_U y > (sum of the r largest loads over A). The weights also remove from A each family
whose load is less than Σ_U y minus the sum of the r − 1 largest loads. A node that is not closed must list
as children every candidate with gain at least ⌈|U|/r⌉; at the symmetry levels (depth below DMAX) one member
of each orbit of the stabiliser of the chosen families is enough. If U is ever empty the checker stops and
reports a cover.

At start-up the checker also confirms the facts about the list of maximal families that the proof uses: each
listed family is 3-intersecting and maximal, the size profile, the fact that 13 · 18 < 252, and that F0's
orbit under S_10 × Z_2 is all families of its size.

`aggregate.py` reads the logs of all parts and checks that each part ended with `CHECK OK` and that each
subtree a part skipped was checked in full by another part.
