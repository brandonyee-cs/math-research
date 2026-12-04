# Erdős Problem 270, linear case: ∑ n!/(2n)! is irrational

Lean 4 proof of `Erdos270.erdos_270.variants.linear` from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `2ece0898`):
the series `∑ₙ 1/((n+1)(n+2)⋯(2n))`, i.e. `Erdos270.series id`, is irrational (observed by Kovač, 2026).

`Challenge.lean` contains the definition and statement copied verbatim (with `sorry`); `Solution.lean` proves it.
Only `propext`, `Classical.choice` and `Quot.sound` are used. Palomar's `lake comparator` accepts the solution
locally.

**Proof.** The `n`-th term is `1/d(n)` with `d(n) = (n+2)(n+3)⋯(2n+2)`, and `d(n+1) = 2(2n+3)·d(n)`. So `d(n) ∣ d(N)`
for `n ≤ N`, and the tail after `N` is at most `1/((4N+5)·d(N))`. If the sum were `a/b`, then `b·d(N)·tail` would be
a nonzero integer of absolute value `< 1` once `N ≥ |b|`.

**Build.** `lake exe cache get && lake build` (Lean v4.35.0, Mathlib v4.35.0).

**AI disclosure.** The proof was written with Claude Code (Anthropic) and reviewed by an independent AI reviewer;
see `formalization.yaml`.

License: Apache-2.0 (the statement is © The Formal Conjectures Authors, Apache-2.0).
