# Erdős Problem 739: chromatic number ℵ₀ subgraphs

**Target:** `Erdos739.erdos_739.variants.aleph_zero` in [`FormalConjectures/ErdosProblems/739.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/739.lean)
([erdosproblems.com/739](https://www.erdosproblems.com/739)).

**Statement.** Every graph with chromatic number greater than ℵ₀ has a subgraph with chromatic number ℵ₀.

**Proof idea.** If every finite subgraph had a bounded colouring, the de Bruijn–Erdős compactness theorem (in Mathlib) would colour the whole graph; so finite subgraphs need arbitrarily many colours, and their union has chromatic number exactly ℵ₀.

**Status.** Proved in Lean 4. The upstream statement is unchanged: the pull request only removes the `sorry` and adds private helper lemmas. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`. Submitted upstream as [PR #9083](https://github.com/google-deepmind/formal-conjectures/pull/9083) (open at the time of writing). This is a formal proof of a result already known in the literature, not a new mathematical result.

**Files.** `739.lean` is the full upstream file as submitted in the pull request (Apache-2.0, as in upstream). It builds inside a checkout of formal-conjectures with `lake build FormalConjectures.ErdosProblems.«739»`.
