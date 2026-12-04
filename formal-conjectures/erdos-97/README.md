# Danzer's polygon: three equidistant vertices from every vertex

Lean 4 proof of `Erdos97.erdos_97.variants.three_equidistant` from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `2ece0898`):
there is a nonempty convex-independent finite set `A ⊆ ℝ²` such that every point of `A` has three other points of
`A` at a common positive distance from it (Danzer's nine-point polygon; Erdős Problem 97, three-point variant).

`Challenge.lean` contains the notation, definitions and statement copied verbatim (with `sorry`); `Solution.lean`
proves it. Only `propext`, `Classical.choice` and `Quot.sound` are used. Palomar's `lake comparator` accepts the
solution locally.

**Proof.** The nine points are those given in the formal-conjectures file. Each has the form `(α√3, β)` with
`α, β ∈ ℚ`, so squared distances `3(α-α')² + (β-β')²` are rational and `norm_num` checks that every vertex has three
vertices at squared distance `12`, `259428/10927` or `379164/18529`. For convex independence, each vertex `v` is
separated from the other eight by a functional `(x, y) ↦ s√3·x + q·y` with small integers `s, q`
(strictly larger at `v`), so `v` is not in the convex hull of the others.

**Build.** `lake exe cache get && lake build` (Lean v4.35.0, Mathlib v4.35.0).

**AI disclosure.** The proof was written with Claude Code (Anthropic) and reviewed by an independent AI reviewer;
see `formalization.yaml`.

License: Apache-2.0 (the statement is © The Formal Conjectures Authors, Apache-2.0).
