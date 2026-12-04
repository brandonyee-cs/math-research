# Erdős Problem 1048: sharpness of the diameter-2 bound

**Target:** `Erdos1048.erdos_1048.variants.diam_ge_two_is_best` in [`FormalConjectures/ErdosProblems/1048.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1048.lean)
([erdosproblems.com/1048](https://www.erdosproblems.com/1048)).

**Statement.** The bound diameter ≥ 2 in Erdős 1048 is best possible, witnessed by f(z) = zⁿ.

**Proof idea.** A direct computation of the level-set component of zⁿ.

**Status.** Proved in Lean 4. The upstream statement is unchanged: the pull request only removes the `sorry` and adds private helper lemmas. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`. Submitted upstream as [PR #8840](https://github.com/google-deepmind/formal-conjectures/pull/8840) (open at the time of writing). This is a formal proof of a result already known in the literature, not a new mathematical result.

**Files.** `1048.lean` is the full upstream file as submitted in the pull request (Apache-2.0, as in upstream). It builds inside a checkout of formal-conjectures with `lake build FormalConjectures.ErdosProblems.«1048»`.
