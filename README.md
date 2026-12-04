# Math research: proofs, formalizations and contributions

All of my research-mathematics work in one place: answers to open questions, Lean 4 formalizations of known results,
partial results on open problems, and contributions to other projects. Each entry is labelled with what kind of result
it actually is.

By Brandon Yee, with Claude (Anthropic) as an assistant throughout. See [Method and responsibility](#method-and-responsibility).

[Formal-conjectures proofs](formal-conjectures/) · [Results](results/) · [Attempts](attempts/) · [History](HISTORY.md)

## Answers to open questions

| Problem | Result | Verification |
| :--- | :--- | :---: |
| [Elser's hypercube-halving margin](results/elser-hypercube-margin/) (MathOverflow [448472](https://mathoverflow.net/questions/448472)) | Elser's two definitions of the worst margin agree, plus an explicit lower bound d_n ≥ ((n+1)ⁿ/4ⁿ⁻¹ − 1)^(−1/2) | ✅ |
| [Chromatic number of KG(10,5,3)](results/kneser-kg10-5-3/) (Alipour–Jafari, [arXiv:2611.04486](https://arxiv.org/abs/2611.04486), case n = 5) | χ(KG(10,5,3)) = 14; as a corollary, 13 is the exact threshold for balanced EF2 allocations of 10 goods | 🖥️ |
| [Equality in the Pólya bound for Dirichlet trees](results/dirichlet-tree-polya-equality/) (Harrell–Kennedy–Ramos, [arXiv:2603.26172](https://arxiv.org/abs/2603.26172), Open Problem 1.12(3)) | λ_k = π²k²/L² exactly when every edge length is a multiple of L/k (trees without degree-2 vertices). Lean proves the core argument (Steps 3–4) without `sorry`, assuming the eigenvalue-counting formula as a hypothesis | 🟡 |

None of these written or computer-assisted proofs has yet been checked by a human expert. The Lean proofs do not
depend on a reviewer; whether their statements match the questions is argued in each project's PROOF.md. For the
Dirichlet-tree result, the spectral input (standard quantum-graph theory not in Mathlib) is an explicit hypothesis, so
the Lean part is conditional on it.

## Formal proofs of known results (google-deepmind/formal-conjectures)

Thirteen statements tagged `research solved` in Google DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures), proved in Lean 4 against the unmodified
upstream statements. These formalize results already in the literature; they are not new mathematics. Details and
files are in [formal-conjectures/](formal-conjectures/).

| Problem | Statement proved | Verification | Upstream |
| :--- | :--- | :---: | :--- |
| [Erdős 716](formal-conjectures/erdos-716/) | Ruzsa–Szemerédi (6,3) theorem, ex₃(n, F) = o(n²) | ✅ | [PR #9138](https://github.com/google-deepmind/formal-conjectures/pull/9138) |
| [Erdős 723](formal-conjectures/erdos-723/) | Projective planes of every prime-power order exist | ✅ | [PR #8965](https://github.com/google-deepmind/formal-conjectures/pull/8965) |
| [Erdős 739](formal-conjectures/erdos-739/) | Chromatic number > ℵ₀ forces a subgraph with chromatic number ℵ₀ | ✅ | [PR #9083](https://github.com/google-deepmind/formal-conjectures/pull/9083) |
| [Erdős 888](formal-conjectures/erdos-888/) | The primes give the lower bound ≫ n / log n | ✅ | [PR #9078](https://github.com/google-deepmind/formal-conjectures/pull/9078) |
| [Erdős 893](formal-conjectures/erdos-893/) | f(2n)/f(n) is unbounded, f(n) = Σ τ(2^k − 1), by an elementary argument | ✅ | [PR #9089](https://github.com/google-deepmind/formal-conjectures/pull/9089) |
| [Erdős 1048](formal-conjectures/erdos-1048/) | The diameter-2 bound is best possible | ✅ | [PR #8840](https://github.com/google-deepmind/formal-conjectures/pull/8840) (approved) |
| [Erdős 97](formal-conjectures/erdos-97/) | Danzer's nine-point polygon: every vertex has three equidistant vertices | ✅ | Palomar package |
| [Erdős 554 and 556](formal-conjectures/erdos-554-556/) | Lower bounds for multicolour Ramsey numbers of odd cycles | ✅ | Palomar package |
| [Erdős 120](formal-conjectures/erdos-120/) | Steinhaus's theorem for finite sets | ✅ | Palomar package |
| [Erdős 270](formal-conjectures/erdos-270/) | ∑ n!/(2n)! is irrational | ✅ | Palomar package |
| [Erdős 83](formal-conjectures/erdos-83/) | The bound is attained by an explicit 2-intersecting family | ✅ | Palomar package |
| [Erdős 1100](formal-conjectures/erdos-1100/) | For every k, a squarefree n with ω(n) = τ⊥(n) = k | ✅ | Palomar package |
| [Erdős 477](formal-conjectures/erdos-477/) | No unique-representation set for x² or for ax² + bx + c with a ∣ b | ✅ | Not submitted |

All six pull requests were open at the time of writing. The Palomar packages passed Palomar's automated
verification; their reviews are waiting on the registry.

## Partial results on open problems

| Problem | Kind of result | What is shown | Verification |
| :--- | :--- | :--- | :---: |
| [Maxwell's conjecture, three equal charges](results/maxwell-three-equal-charges/) (formal-conjectures) | Reduction | The 3-D statement reduces in Lean to two planar cases of Tsai's theorem; merged into the open-math-agents registry | 🟡 |
| [Pittel's second-moment conjecture](results/pittel-stable-matching-moments/) (stable matchings, [arXiv:1701.08900](https://arxiv.org/abs/1701.08900)) | Partial theorem | Exact first and second moments for 2 firms and every m ≥ 2 workers; Monte Carlo evidence that the conjecture may be false | 🟡 |
| [Fanelli–Moscardelli roommates threshold](results/roommates-stability-threshold/) | Partial theorem, independent confirmation | K(N) ≤ ⌈N/2⌉ for all N; K(3..6) exactly; a checked SAT proof of K(7) = 3 agreeing with S. Levinstein's earlier disproof | 🟡 |
| [Catch-Up conjecture](results/catch-up-conjecture-lean/) (Isaksen–Ismail–Brams–Nealen) | Bounded verification | The conjecture for every N ≤ 16 via a certificate checker proved sound in Lean; an exact solver confirms N ≤ 39 | 🟡 |
| [Bayes–Nash equilibria in security games](results/bayes-nash-security-games-lean/) ([arXiv:2610.08796](https://arxiv.org/abs/2610.08796)) | Statement validation | The formal statement is faithful and its equilibrium predicate equals the standard one; the open question itself is untouched | 🟡 |
| [Sages and their anonymous slips, Question 12](results/sages-anonymous-slips/) (Khovanova–Knop, [arXiv:2610.33032](https://arxiv.org/abs/2610.33032)) | Incomplete certified search | 7,517 SAT sub-cases certified unsatisfiable by two LRAT checkers (98.87% of the reduced search tree); no verdict | 🖥️ |

## Contributions to other repositories

| Repository | Contribution | Status |
| :--- | :--- | :--- |
| [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | Proofs of Erdős 716, 723, 739, 888, 893, 1048 ([#9138](https://github.com/google-deepmind/formal-conjectures/pull/9138), [#8965](https://github.com/google-deepmind/formal-conjectures/pull/8965), [#9083](https://github.com/google-deepmind/formal-conjectures/pull/9083), [#9078](https://github.com/google-deepmind/formal-conjectures/pull/9078), [#9089](https://github.com/google-deepmind/formal-conjectures/pull/9089), [#8840](https://github.com/google-deepmind/formal-conjectures/pull/8840)) | Open; #8840 approved by a reviewer |
| [open-math-agents](https://github.com/lefttosolve2/open-math-agents) registry | Statement of MathOverflow 448472 ([#17555](https://github.com/lefttosolve2/open-math-agents/pull/17555)) | Merged 2026-11-29 |
| open-math-agents registry | Lean reduction for Maxwell's three-equal-charges case ([#4101](https://github.com/lefttosolve2/open-math-agents/pull/4101)) | Merged 2026-11-27 |
| open-math-agents registry | Proof of MathOverflow 448472 ([#113747](https://github.com/lefttosolve2/open-math-agents/pull/113747)) | Open; an independent proof by another contributor was merged first |
| [Palomar registry](https://palomar-registry.org) | Six proof packages for formal-conjectures (Erdős 83, 97, 120, 270, 554/556, 1100) | Passed automated verification; review pending |

## Attempts

Checked work that duplicates someone else's earlier result or stopped short: five OEIS problems from the
open-math-agents registry proved after others had already solved them, small Ramsey numbers R(3,3) and R(3,4), and a
classification of the two-state Turing machines behind OEIS A393317. See [attempts/](attempts/).

## Legend

- ✅ Fully verified in Lean 4: no `sorry`, no `native_decide`, only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- 🟡 Partly verified in Lean: the Lean part is complete, but it covers only part of the problem.
- 🖥️ Computer-assisted, with the computation checked by a separate certificate checker, not in Lean.
- ⬜ Written proof only, with symbolic and numerical checks.

## Method and responsibility

- **AI assistance.** This work was found and written with Claude (Anthropic). Independent checks were done by
  separate Claude sessions that had not seen the work, asked to find errors; their reports are in each project's
  `CHECKS.md`.
- **Human review.** No paper proof here has been checked by a human expert yet. Lean proofs are checked by the Lean
  kernel; whether a formal statement says what the informal problem says is discussed in each project.
- **Prior work.** Where someone else got a result first, the entry says so and links it.
- **Licence.** MIT for this repository's own material (see [LICENSE](LICENSE)). Files copied from formal-conjectures
  pull requests keep their Apache-2.0 headers.
