# Independent checks — sages-anonymous-slips (5R3E)

## Rule checker (scripts/check_rule.py), written independently of the SAT encoder
- The paper's Appendix A (5R4E, 100 views) PASSES, and so does Appendix B (5R3L, 220 views).
  Compatible-set sizes match the paper's Lemma 1 (6, and 6/2 for the L model).
- Negative controls:
  - 20/20 random single-entry corruptions of Appendix A FAIL.
  - Merging symbol 4 of Appendix A into 1, 2 or 3 FAILS.
  - 200/200 random 2-symbol rules FAIL. They must, by counting.
- Log: `logs/check_rule_selftest.log`. Re-run on 2026-11-30 from this folder: same verdicts.

## SAT encodings (scripts/satgen.py)
- **One-hot, direct and row-multiset encodings, validated on known cases:**
  - 5R3L SAT, and the decoded rule passes check_rule.py.
  - 5R4E SAT, and the decoded rule passes check_rule.py.
  - 5R2E UNSAT.
- **Lex-leader symmetry breaking (60-variable prefix) is NOT independently audited.**
  - It only matters for an UNSAT verdict, which is not claimed.
  - Soundness argument: if f is a successful rule, so is the rule obtained by renaming the sages,
    reflecting, and permuting the symbols. The lexicographically least element of each orbit
    satisfies every constraint.

## LRAT certification of UNSAT sub-cases (scripts/check_proofs.py)
- **The two checkers:**
  - cake_lpr, commit 033aad5, built from `cake_lpr.S`; its sha256 matches the repository's
    published `cake_lpr.sha256`.
  - lrat-check, drat-trim commit 2e3b2dc.
  - A sub-case counts as certified only if both accept. cake_lpr exits 0 even when it rejects, so
    its `s VERIFIED UNSAT` line is parsed.
- **Checker controls on the 5R2E instance:** 7/7 genuine proofs accepted by both. A proof with one
  hint removed was rejected by both.
- **Result:** 7,517 / 7,517 UNSAT sub-cases certified by both checkers, 0 rejections.
  Record: `search/proofcheck.jsonl`.
- **Sub-case CNFs:** each one is rebuilt independently of the driver, as the base CNF plus unit
  clauses. The base CNF hash is in `search/BASE.sha256`.

## Coverage checker (scripts/cover_check.py)
- Tested on synthetic journals:
  - complete tree with mixed split views: covered;
  - a missing leaf: not covered;
  - a wrong split: not covered.
- On the real journal it reports *not covered*, as expected, since the search is incomplete.

## Literature / open status (2026-11-27)
- arXiv has only v1. Khovanova's blog has nothing newer.
- The registry lists the paper (`arxiv-2610.33032`) with the paper's proved results only.
- See `logs/open_status_2026-11-27.md`.

All checks were done by Claude (Anthropic) sessions; no human expert has reviewed this work.
