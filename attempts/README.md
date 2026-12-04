# Attempts, duplicates and abandoned directions

Work that was checked but is not a contribution on its own, either because someone else got there first or because
it stopped short. Kept for the record and as independent confirmations.

| Folder | What it is | Why it stopped |
|---|---|---|
| [oeis-registry-proofs](oeis-registry-proofs/) | Lean proofs (or a disproof) of five OEIS-derived problems in the [open-math-agents](https://github.com/lefttosolve2/open-math-agents) registry: A034387, A069972, A099976, A163250, and a disproof of the A145647 conjecture at n = 14. Each was accepted by the registry checker locally. | Other contributors' proofs were merged first (2026-11-27/28), so these were not submitted. They are independent confirmations, not first results. |
| [small-ramsey](small-ramsey/) | Lean proofs toward the `RamseyNumbers` statements in formal-conjectures: R(3,3) = 6 and R(3,4) = 9 compile with standard axioms (upper bounds by the neighbourhood recurrence and a parity argument, lower bounds by circulant graphs checked by the kernel). | An open upstream PR (#6953, another author) already links proofs of R(3,3), R(3,4), R(3,5) and R(4,4). The R(4,4) lower bound (Paley graph on 17 vertices) ran out of memory in the kernel check and was not finished. |
| [oeis-a393317](oeis-a393317/) | Exact simulation and classification of all 4,096 two-state, two-symbol Turing machines in OEIS A393317 (worst-case runtimes). The conjecture holds for n = 1..7. | A full proof needs a runtime bound for every halting-capable rule on every input length; estimated as a multi-day formalization and not started. Evidence only. |
