# Erdős Problem 723: projective planes of prime-power order

**Target:** `Erdos723.erdos_723.variants.prime_power_is_projplane_order` in [`FormalConjectures/ErdosProblems/723.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/723.lean)
([erdosproblems.com/723](https://www.erdosproblems.com/723)).

**Statement.** For every prime power q there is a finite projective plane of order q. (The main question of Erdős 723, whether every order is a prime power, is open and is not touched.)

**Proof idea.** The plane PG(2, F_q) on the projectivization of F_q³, using Mathlib's projective-plane instance and point count.

**Status.** Proved in Lean 4. The upstream statement is unchanged: the pull request only removes the `sorry` and adds private helper lemmas. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`. Submitted upstream as [PR #8965](https://github.com/google-deepmind/formal-conjectures/pull/8965) (open at the time of writing). This is a formal proof of a result already known in the literature, not a new mathematical result.

**Files.** `723.lean` is the full upstream file as submitted in the pull request (Apache-2.0, as in upstream). It builds inside a checkout of formal-conjectures with `lake build FormalConjectures.ErdosProblems.«723»`.
