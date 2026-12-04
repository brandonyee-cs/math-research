# The chromatic number of KG(10,5,3) is 14

## 1. Problem
S. Alipour and A. Jafari, *Balanced Fair Division and Generalized Kneser Graphs*, arXiv:2611.04486v1 (2026).

KG(N,k,r) has the k-subsets of [N] as vertices, and two distinct sets are adjacent when their intersection has
fewer than r elements. Put G_{n,r} = KG(2n,n,r). Theorem 1.2 of the paper states that for every n ≥ 4,
10 ≤ χ(G_{n,3}) ≤ 14, with equality χ(G_{4,3}) = 14. The upper bound 14 is the Fano-plane coloring of Balogh,
Cherkashin and Kiselev. The paper's list of open problems begins: "What is χ(G_{n,3}) for n ≥ 5, between ten and
fourteen?"

We treat n = 5. G = G_{5,3} has the 252 five-subsets of [10] as vertices, with A ~ B iff |A ∩ B| ≤ 2. A color class
is a family of 5-sets in which any two members share at least 3 elements (a 3-intersecting family).

## 2. Result
**Theorem.** χ(KG(10,5,3)) = 14.

The upper bound is the Fano coloring. The lower bound, that G has no proper 13-coloring, is proved below by an
exhaustive computer search, and the search is checked by a separate certificate checker (Section 4).

**Corollary (fair division).** By Theorem 2.1 of the source (with n = 5, c = 2), every instance with 10 goods,
monotone valuations, and any split of at most 13 agents into two nonempty groups admits a balanced EF2 allocation.
The source guarantees this for at most 9 agents, and the Fano coloring gives counterexamples with 14 agents, so 13 is
the exact threshold for 10 goods.

By Lemma 10.2 of the source, χ(G_{n,3}) is nonincreasing in n, so the theorem gives no lower bound for n ≥ 6. The
question stays open for n ≥ 6.

## 3. Proof
### 3.1 Reduction to covers by maximal families
Every 3-intersecting family lies in a maximal one. So G has a proper q-coloring if and only if its 252 vertices
are covered by q maximal 3-intersecting families. Overlaps are harmless, because a vertex covered twice can keep
either color.

**Fact 1 (computation).** There are exactly 1,078,812 maximal 3-intersecting families of 5-subsets of [10]. Their
sizes and counts are 26 (252), 21 (240), 18 (33,600), 14 (226,800), 12 (378,000), 10 (418,320) and 7 (21,600).

This list was found by Bron–Kerbosch enumeration in `search/bk.c`, again in Python (`search/check.py`), and a third
time by the certificate checker, which also checks that every listed family is 3-intersecting and maximal.

The two largest kinds:
- Size 26: F_S = {A : |A ∩ S| ≥ 4} for a 5-set S. There are 252 of them, forming one orbit.
- Size 21: the stars {A : A ⊇ T} and co-stars {A : A ∩ T = ∅} for a 3-set T. There are 240, forming one orbit.

The group Γ = S_10 × Z_2 acts on G: permutations of [10] act on the sets, and complementation A ↦ [10] \ A
preserves |A ∩ B| when |A| = |B| = 5. Because 13 · 18 = 234 < 252, every cover with at most 13 families contains a
family of size 21 or 26. There are two cases.
- **Case A:** the cover contains some F_S. By symmetry it contains one fixed family F_0 of size 26.
- **Case B:** the cover contains no family of size 26. Then it contains one fixed family F_0 of size 21.

### 3.2 Search nodes
Fix an order (an index) on the families. A node of the search is a list P_1 = F_0, P_2, …, P_c of chosen families.
Write C for their union, U for the uncovered vertices, r = q − c, and gain(F) = |F ∩ U|. Each node carries a list A of
candidate families. At the root, A is every family other than F_0 (Case A), or every family of size other than 26
other than F_0 (Case B). The list of a child that adds G, where G had gain g at its parent, consists of the families F
of the parent's list with 1 ≤ gain(F) ≤ g. Below the symmetry levels (depth greater than D) it must also satisfy:
if gain(F) = g, then F has a larger index than G.

A *completion* of a node is a set X ⊆ A of at most r families that covers U. A cover of G of the kind in the case
gives a completion of the root.

### 3.3 Branching
At a node below the symmetry levels, the search branches on every G ∈ A with gain(G) ≥ ⌈|U|/r⌉. This loses no
completion: list a completion X greedily, taking each time a member of largest gain, ties by smallest index. Its
first member G has gain at least |U|/r, and the rest of X (without members of gain 0) lies in the child's list, by
the two rules of 3.2.

At the symmetry levels (depth c < D, here D = 4) let H be the set of elements of Γ that fix each of P_1, …, P_c.
The search branches on one member of each H-orbit of the candidates with gain at least ⌈|U|/r⌉. Here the first
member G of X is any member of largest gain (no tie rule). If h ∈ H, then h(X) is again a completion (Lemma below)
and h(G) is a member of h(X) of largest gain, so the child that adds h(G) keeps a completion.

### 3.4 Pruning
Let y ≥ 0 be integer weights on U, and put load(F) = Σ_{v ∈ F∩U} y_v. If X is a completion, then
Σ_U y ≤ Σ_{F∈X} load(F), because X covers U.
1. If Σ_U y is larger than the sum of the r largest loads over A, the node has no completion.
2. Let T be the sum of the r − 1 largest loads. A family with load(F) < Σ_U y − T is in no completion, because the
   other members of X have total load at most T. Such families are removed from A, for the node and its subtree.
3. If r = 0, or a vertex of U lies in no family of A, the node has no completion.

With all weights 1, rule 1 is the bound "the r largest gains must reach |U|". The search programs choose the weights
by starting from y_v = 1/m(v), where m(v) is the largest gain of a candidate containing v, and raising them one vertex
at a time while every load stays at most 1 (a dual ascent on the fractional cover problem). The weights are kept as
integers in units of 2^-40, so all comparisons are exact.

**Lemma.** Let N be a node at a symmetry level, with list A_N, and h ∈ H. If X is a completion of N, then so is h(X).

*Proof.* h fixes C, so h(X) covers U and gains are preserved. Without the removals of rule 2, every list down to N is
H-invariant: the root list is (in Case B too, since h preserves sizes), and the rules of 3.2 above the symmetry levels
use only gains. So h(X) can fail to lie in A_N only if some member of h(X) was removed by rule 2, at N or at an
ancestor. Let M (depth m) be the first node on the path where this happens. Then h(X) together with P_{m+1}, …, P_c is a
set of at most r_M families from the list of M, before the removal, and it covers U_M. So it is a completion of M,
and rule 2 at M cannot have removed any member of it. This is a contradiction. ∎

The Lemma also shows that if one member of an H-orbit was removed from A_N, then no member of the orbit lies in a
completion of N. So an orbit with a removed member needs no child.

### 3.5 Result of the search
Starting from the root, the search closes every node by the rules of 3.4 or branches as in 3.3, and it never
reaches U = ∅. So there is no cover by 13 families, and χ(G) ≥ 14. The search counts were:

| q = 13 | nodes | program |
|---|---|---|
| Case B | 1,887,174 (`symd.c`); 15,980 (`fast7.c`, checked) | `symd.c`, `fast7.c` + checker |
| Case A | 107,850,866 (`fast7.c`, checked in 100 parts) | `fast5.c`, `fast6.c`, `fast7.c` + checker |

Case A was split into 100 parts by the 5,444 nodes at depth 4. The checker accepted every part, and
`aggregate.py` confirmed that each depth-4 subtree left out by one part was checked in full by another.

With the Fano coloring, χ(G) = 14. ∎

## 4. Certificate
`search/fast7.c` runs the search and writes the whole search tree to standard output: for each node, its children,
and the weights y it used. The checker `search/cert/certcheck.c` reads this stream in a pipe and checks the proof
of Section 3 step by step: it rebuilds every candidate list from the rules of 3.2, recomputes every gain and load in
exact integer arithmetic, checks every closing and removal by the rules of 3.4, checks that every node not closed
lists all children required by 3.3, and computes the orbits at the symmetry levels from its own list of the elements
of Γ. At start-up it checks Fact 1 (by its own Bron–Kerbosch enumeration), the inequality 13 · 18 < 252, that F_0's
orbit is all families of its size, and the stabiliser orders 28,800 (Case A) and 30,240 (Case B).

The search program only proposes the tree and the weights. An error in its pruning code would make the checker fail,
not accept. The checker was written by a separate Claude session from a written specification, without seeing the
search code. See [CHECKS.md](CHECKS.md) for its tests.

For a run split into parts, each part checks the top of the tree in full and marks the depth-4 subtrees it leaves to
other parts; `search/cert/aggregate.py` checks that each of these is checked in full by some part.

## 5. Lean status
Not formalized. The certificate checker is the natural target for a formal check.

## 6. Prior work
Checked on 2026-11-27, 2026-11-28 and 2026-11-30 against arXiv, Semantic Scholar citations of 2611.04486 (none), OpenAlex,
Zenodo, and the GitHub repositories s66lem/conjectures and 1337isnot1337/solved-conjectures. Nothing on χ(G_{5,3})
was found.

## References
- S. Alipour, A. Jafari, *Balanced Fair Division and Generalized Kneser Graphs*, arXiv:2611.04486 (2026).
- J. Balogh, D. Cherkashin, S. Kiselev, *Coloring general Kneser graphs and hypergraphs via high-discrepancy
  hypergraphs*, European J. Combin. 79 (2019), 228–236.
