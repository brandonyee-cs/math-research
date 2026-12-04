# Sages and their anonymous slips: a certified partial SAT search for Question 12 (5R3E)

**Kind of result: incomplete certified search, plus independent confirmation of the paper's tables.
No verdict.** The open question is not settled here.

## Problem

T. Khovanova and K. Knop, *Sages and Their Anonymous Slips*,
[arXiv:2610.33032](https://arxiv.org/abs/2610.33032) (v1, 13 Oct 2026), Question 12:

> Can five sages in a row solve the anonymous-slip puzzle with three symbols without seat labels?
> In other words, is 5R3E solvable?

Five named sages sit in a row in an unknown order. Each sage sees its neighbours (an end sage
knows which end it is at) and writes one of three symbols. The slips are mixed, and everyone learns
only the multiset of symbols. The protocol succeeds if every sage can always reconstruct the whole
seating. The paper shows that 2 symbols are impossible and 4 suffice (3 ≤ r_E(5) ≤ 4); whether 3
suffice is open. The exact model used here, and why it matches the paper, is in
[NOTES.md](NOTES.md).

## Result

1. **Independent confirmation of the paper's tables.**
   - A brute-force checker written from the paper's definitions, sharing no code with the SAT
     encoder ([scripts/check_rule.py](scripts/check_rule.py)), accepts the paper's Appendix A
     (5R4E) and Appendix B (5R3L) tables.
   - It rejects corrupted tables, merged symbols and random 2-symbol rules.
   - SAT also finds fresh 5R3L and 5R4E rules from scratch, and the checker accepts them.
2. **Incomplete certified search for 5R3E.**
   - **Encoding:** the problem was encoded as SAT, with lex-leader symmetry breaking over sage
     renamings, reflection and symbol permutations, 1440 group elements in all.
   - **Split:** the search was split by cube-and-conquer on sage 0's views, down to depth 14.
   - **What was certified:** 7,517 sub-cases were proved unsatisfiable. Each was certified by an
     LRAT proof accepted by **both** [cake_lpr](https://github.com/tanyongkiam/cake_lpr) (a
     verified checker) and drat-trim's `lrat-check`. There were 0 rejections.
   - **Coverage:** weighted by tree size, these sub-cases close 98.87% of the symmetry-reduced
     search tree. That is a measure of tree coverage, not a probability that 5R3E is unsolvable.
     75,764 sub-cases remain open, all in the region where sage 0's first two views both
     get the third symbol.
   - **No rule found:** no sub-case was satisfiable.
   - **Without symmetry breaking:** five whole-instance CaDiCaL runs, with and without symmetry
     breaking and in two encodings, each hit a 10-hour timeout.

## Status (honest)

- **No verdict.** The remaining sub-cases could hide a rule. Nothing here shows that 5R3E is
  unsolvable, and nothing here shows that it is solvable.
- **Unaudited symmetry breaking.** An UNSAT verdict would rest on the lex-leader constraints
  being sound. The argument is in the docstring of [scripts/satgen.py](scripts/satgen.py). It has
  not been independently audited, and LRAT does not check it.
- **No Lean formalization.** The registry entry `arxiv-2610.33032` already holds a statement and
  proof of the paper's *proved* results. That statement's `SolvableRowE 5 3` is exactly 5R3E.
- **Stopped.** The search was stopped on 2026-11-30 because it was not converging: the queue grew
  faster than sub-cases closed.

## Reproducing

```bash
python3 -I scripts/check_rule.py --selftest            # needs the paper tables in scripts/data/
python3 -I scripts/satgen.py --model E --symbols 3 --enc onehot --lex 60 -o 5R3E_lex60.cnf --map 5R3E_lex60.map.json
sha256sum 5R3E_lex60.cnf                                # compare with search/BASE.sha256
# resume the search (CaDiCaL from the Lean 4 toolchain; LRAT proofs written per sub-case):
python3 -I scripts/cube.py 5R3E_lex60.cnf 5R3E_lex60.map.json search --tlim 120 --jump 2 --jobs 9 --lrat
# check proofs with cake_lpr and lrat-check (built in ~/checkers), then coverage once complete:
python3 -I scripts/check_proofs.py 5R3E_lex60.cnf 5R3E_lex60.map.json search --jobs 2
python3 -I scripts/cover_check.py search/journal.jsonl 3
```

The 1 GB of compressed LRAT proofs are not included. Every UNSAT sub-case in
`search/journal.jsonl` can be re-solved and re-certified from the base CNF plus its unit clauses.
The arXiv text dump used by `scripts/extract_tables.py` is not included either; download the paper
to rerun the extraction.

## Contents

| Path | What |
|---|---|
| [NOTES.md](NOTES.md) | Exact model, ambiguities, how the paper's tables were checked |
| [CHECKS.md](CHECKS.md) | Independent checks and their outcomes |
| `scripts/satgen.py` | CNF generator: one-hot, direct and row-multiset encodings, plus symmetry breaking |
| `scripts/check_rule.py` | Independent brute-force checker for a rule |
| `scripts/cube.py`, `split_heur.py` | Cube-and-conquer driver; split heuristic, tested and not used |
| `scripts/check_proofs.py` | Double LRAT checking of every UNSAT sub-case |
| `scripts/cover_check.py` | Coverage check of the UNSAT leaves, reading only the journal |
| `scripts/data/` | Paper tables (Appendix A and B, extracted from the paper) and SAT-found rules |
| `search/` | Journal of every sub-case, proof-check log, map and CNF hash |
| `logs/` | Checker self-test; open-status check of 2026-11-27 |

## References

- T. Khovanova, K. Knop, *Sages and Their Anonymous Slips*, arXiv:2610.33032 (2026).
- T. Khovanova, "Five Sages", blog post, 16 June 2026 (origin of the puzzle).
- Y. K. Tan, M. Heule, M. Myreen, *cake_lpr: verified LPR proof checking* (CakeML).
- M. Heule, *drat-trim / lrat-check*.
