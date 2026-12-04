# Erdős Problem 888: lower bound from the primes

**Target:** `Erdos888.erdos_888.variants.primes` in [`FormalConjectures/ErdosProblems/888.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/888.lean)
([erdosproblems.com/888](https://www.erdosproblems.com/888)).

**Statement.** The primes show that the extremal set in Erdős 888 can have size ≫ n / log n.

**Proof idea.** The set of primes up to n satisfies the problem's factorization-parity condition, and Chebyshev's lower bound π(n) ≥ n log 2 / log n − O(1) gives the growth.

**Status.** Proved in Lean 4. The upstream statement is unchanged: the pull request only removes the `sorry` and adds private helper lemmas. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`. Submitted upstream as [PR #9078](https://github.com/google-deepmind/formal-conjectures/pull/9078) (open at the time of writing). This is a formal proof of a result already known in the literature, not a new mathematical result.

**Files.** `888.lean` is the full upstream file as submitted in the pull request (Apache-2.0, as in upstream). It builds inside a checkout of formal-conjectures with `lake build FormalConjectures.ErdosProblems.«888»`.
