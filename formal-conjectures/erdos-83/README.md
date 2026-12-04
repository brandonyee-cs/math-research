# Erdős Problem 83: the extremal family

Lean 4 proof of `Erdos83.erdos_83.variants.extremal` from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `2ece0898`):
for every `n` there is a family of `2n`-element subsets of `[4n]`, pairwise meeting in at least two points, with
exactly `(C(4n,2n) − C(2n,n)²)/2` members, so the bound in Erdős Problem 83 is attained.

`Challenge.lean` contains the statement copied verbatim (with `sorry`); `Solution.lean` proves it. Only `propext`,
`Classical.choice` and `Quot.sound` are used. Palomar's `lake comparator` accepts the solution locally.

**Proof.** Take all `2n`-subsets with at least `n + 1` elements in the first half `L = [2n]`; two of them share at
least two points of `L`. The half-swap `i ↦ i ± 2n` maps this family bijectively onto the subsets with at most
`n − 1` elements in `L`, and the subsets with exactly `n` elements in `L` number `C(2n,n)²`; so the family has
`(C(4n,2n) − C(2n,n)²)/2` members.

**Build.** `lake exe cache get && lake build` (Lean v4.35.0, Mathlib v4.35.0).

**AI disclosure.** The proof was written with Claude Code (Anthropic) and reviewed by an independent AI reviewer;
see `formalization.yaml`.

License: Apache-2.0 (the statement is © The Formal Conjectures Authors, Apache-2.0).
