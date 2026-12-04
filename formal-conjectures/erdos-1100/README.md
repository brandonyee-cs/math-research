# Erdős Problem 1100: τ⊥(n) = ω(n) for every number of prime factors

Lean 4 proof of `Erdos1100.erdos_1100.variants.eq_omega` from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `2ece0898`):
for every `k` there is a squarefree `n` with `ω(n) = k` and `τ⊥(n) = k`, where `τ⊥(n)` counts the pairs of
consecutive divisors of `n` that are coprime (Erdős–Hall 1978, p. 480).

`Challenge.lean` contains the definition and statement copied verbatim (with `sorry`); `Solution.lean` proves it.
Only `propext`, `Classical.choice` and `Quot.sound` are used. Palomar's `lake comparator` accepts the solution
locally.

**Proof.** Take `n = ∏ P` for a set `P` of `k` primes in which every prime exceeds the product of the smaller ones.
The lower bound `ω(n) ≤ τ⊥(n)` is the upstream lemma `omega_le` (copied). For the upper bound: if consecutive
divisors `x < y` are coprime then `y` is prime. Otherwise let `q` be the largest prime factor of `y`; every prime
factor of `x` is below `q`, so `x ≤ ∏_{r<q} r < q < y`, and `q` would be a divisor strictly between `x` and `y`.

**Build.** `lake exe cache get && lake build` (Lean v4.35.0, Mathlib v4.35.0).

**AI disclosure.** The proof was written with Claude Code (Anthropic) and reviewed by an independent AI reviewer;
see `formalization.yaml`.

License: Apache-2.0 (the statement is © The Formal Conjectures Authors, Apache-2.0).
