# Erdős Problem 716: Ruzsa–Szemerédi (6,3) theorem

**Target:** `Erdos716.erdos_716` in [`FormalConjectures/ErdosProblems/716.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/716.lean)
([erdosproblems.com/716](https://www.erdosproblems.com/716)).

**Statement.** A 3-uniform hypergraph on n vertices in which no 6 vertices carry 3 edges has o(n²) edges.

**Proof idea.** Shadow graph of the hypergraph, plus Mathlib's triangle removal lemma. An edge that shares two vertices with another edge has a vertex in no other edge, so all but n edges form edge-disjoint triangles; every triangle of the shadow graph is an edge.

**Status.** Proved in Lean 4. The upstream statement is unchanged: the pull request only removes the `sorry` and adds private helper lemmas. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`. Submitted upstream as [PR #9138](https://github.com/google-deepmind/formal-conjectures/pull/9138) (open at the time of writing). This is a formal proof of a result already known in the literature, not a new mathematical result.

**Files.** `716.lean` is the full upstream file as submitted in the pull request (Apache-2.0, as in upstream). It builds inside a checkout of formal-conjectures with `lake build FormalConjectures.ErdosProblems.«716»`.
