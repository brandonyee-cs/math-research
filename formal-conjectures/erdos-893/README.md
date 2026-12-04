# Erdős Problem 893: f(2n)/f(n) is unbounded

**Target:** `Erdos893.erdos_893.variants.unbounded` in [`FormalConjectures/ErdosProblems/893.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/893.lean)
([erdosproblems.com/893](https://www.erdosproblems.com/893)).

**Statement.** For f(n) = Σ_{k ≤ n} τ(2^k − 1), the ratio f(2n)/f(n) is unbounded (a result of Kovač and Luca).

**Proof idea.** An elementary argument written for this proof, not taken from the paper. Since 2^m − 1 and 2^m + 1 are coprime for m ≥ 1, τ(2^{2m} − 1) = τ(2^m − 1)·τ(2^m + 1), and τ(2^{2^i·3^t} + 1) ≥ t + 1 (the numbers 2^{2^i·3^s} + 1 for s < t give a chain of divisors). Hence τ(2^{2^j·3^t} − 1) ≥ (t+1)^j. If f(2n) ≤ B·f(n) for all n, take t ≥ 2B: iterating gives (t+1)^j ≤ B^j·f(3^t), so 2^j ≤ f(3^t) for every j, which is impossible.

**Status.** Proved in Lean 4. The upstream statement is unchanged: the pull request only removes the `sorry` and adds private helper lemmas. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`. Submitted upstream as [PR #9089](https://github.com/google-deepmind/formal-conjectures/pull/9089) (open at the time of writing). This is a formal proof of a result already known in the literature, not a new mathematical result.

**Files.** `893.lean` is the full upstream file as submitted in the pull request (Apache-2.0, as in upstream). It builds inside a checkout of formal-conjectures with `lake build FormalConjectures.ErdosProblems.«893»`.
