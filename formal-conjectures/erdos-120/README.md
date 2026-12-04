# Steinhaus: positive-measure sets contain affine copies of finite sets

Lean 4 proof of `Erdos120.erdos_120.variants.finite_set` from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `2ece0898`):
for a finite set `A ⊆ ℝ`, every measurable `E` of positive Lebesgue measure contains `a • A + b` for some `a ≠ 0`
(Steinhaus 1920; the finite case of Erdős Problem 120).

`Challenge.lean` contains the definition and statement copied verbatim (with `sorry`); `Solution.lean` proves it.
Only `propext`, `Classical.choice` and `Quot.sound` are used. Palomar's `lake comparator` (Lean kernel, nanoda,
con-ron) accepts the solution locally.

**Proof.** Cut `E` down to a bounded `E'` of positive finite measure. By continuity of translation in measure,
`μ(E' \ (E' - t x))` is small for all `x ∈ A` when `t` is small; so for some `t ≠ 0` the sets `E'` and
`E' - t x` (`x ∈ A`) have a common point `b`, and then `t • A + b ⊆ E`.

**Build.** `lake exe cache get && lake build` (Lean v4.35.0, Mathlib v4.35.0).

**AI disclosure.** The proof was written with Claude Code (Anthropic) and reviewed by an independent AI reviewer;
see `formalization.yaml`.

License: Apache-2.0 (the statement is © The Formal Conjectures Authors, Apache-2.0).
