# Erdős Problem 477: two degree-2 variants

**Targets:** `Erdos477.erdos_477.variants.S_sq` and `Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero` in [`FormalConjectures/ErdosProblems/477.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/477.lean).

**Statement.** There is no set A ⊆ ℤ such that every integer is uniquely a + f(x) with a ∈ A, for f(x) = x², and for f(x) = ax² + bx + c with a | b, b ≠ 0.

**Proof idea.** Pigeonhole on residues modulo 4 (after a change of variable for the general case).

**Status.** Proved in Lean 4 (`SSq.lean`, standalone file importing the upstream module), standard axioms only. Not submitted: another contributor opened an upstream PR for `S_sq` first (#8831).
