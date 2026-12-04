# Proofs for google-deepmind/formal-conjectures

Lean 4 proofs of statements in Google DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) collection that are tagged
`research solved`: results known in the literature whose formal statement still had a `sorry`. These are
**formalizations of known results**, not new mathematics, except where a folder says the argument was written
independently.

All proofs use only `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no `native_decide`, and are
stated against the unmodified upstream declarations.

| Folder | Statement | Route | Status |
|---|---|---|---|
| [erdos-716](erdos-716/) | Ruzsa–Szemerédi (6,3) theorem: ex₃(n, F) = o(n²) | In-repo PR | [#9138](https://github.com/google-deepmind/formal-conjectures/pull/9138) open |
| [erdos-723](erdos-723/) | A projective plane of order q exists for every prime power q | In-repo PR | [#8965](https://github.com/google-deepmind/formal-conjectures/pull/8965) open |
| [erdos-739](erdos-739/) | Chromatic number > ℵ₀ forces a subgraph of chromatic number ℵ₀ | In-repo PR | [#9083](https://github.com/google-deepmind/formal-conjectures/pull/9083) open |
| [erdos-888](erdos-888/) | The primes give a set of size ≫ n / log n | In-repo PR | [#9078](https://github.com/google-deepmind/formal-conjectures/pull/9078) open |
| [erdos-893](erdos-893/) | f(2n)/f(n) is unbounded, f(n) = Σ τ(2^k − 1) | In-repo PR | [#9089](https://github.com/google-deepmind/formal-conjectures/pull/9089) open |
| [erdos-1048](erdos-1048/) | The diameter-2 bound is best possible | In-repo PR | [#8840](https://github.com/google-deepmind/formal-conjectures/pull/8840) open, approved by a reviewer |
| [erdos-97](erdos-97/) | Danzer's nine-point convex polygon: every vertex has three equidistant vertices | Standalone package for the Palomar registry | Verified by Palomar's intake; review pending (registry outage) |
| [erdos-554-556](erdos-554-556/) | Lower bounds for multicolour Ramsey numbers of odd cycles (includes a proof of the multicolour Ramsey theorem for cliques) | Palomar package | Verified by Palomar's intake; review pending |
| [erdos-120](erdos-120/) | Steinhaus's theorem for finite sets | Palomar package | Verified by Palomar's intake; review pending |
| [erdos-270](erdos-270/) | ∑ n!/(2n)! is irrational (linear case) | Palomar package | Verified by Palomar's intake; review pending |
| [erdos-83](erdos-83/) | The bound of Erdős 83 is attained: an explicit extremal 2-intersecting family | Palomar package | Verified by Palomar's intake; review pending |
| [erdos-1100](erdos-1100/) | For every k there is a squarefree n with ω(n) = τ⊥(n) = k | Palomar package | Verified by Palomar's intake; review pending |
| [erdos-477](erdos-477/) | No unique-representation set for f(x) = x² and for ax² + bx + c with a ∣ b | Local only | Not submitted (an earlier PR by another contributor covers `S_sq`) |

The Palomar packages follow the [Palomar](https://palomar-registry.org) layout: `Challenge.lean` holds the upstream
statement verbatim with `sorry`, `Solution.lean` proves it, and `lake comparator` checks that the two match.
