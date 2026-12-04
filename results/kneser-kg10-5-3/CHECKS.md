# Checks of the proof

The search programs and the write-up were made with the help of Claude, an AI model made by Anthropic. This file
lists how the result was tested. All checks so far were done by programs and by Claude sessions, not by a person
working in the field, and should be read in that light.

## 1. The certificate checker
`search/cert/certcheck.c` (424 lines) was written by a separate Claude session. It was given only a specification
of the search tree and of the rules in PROOF.md, Sections 3.2–3.4, and was told not to open the search programs or
the write-up. It did not see them. In writing it, that session pointed out two things that are now in PROOF.md:
- the proof needs the list of maximal families to be complete, not only correct, so the checker enumerates the
  maximal 3-intersecting families itself (Bron–Kerbosch) and confirms that they are exactly the listed ones;
- the argument that removals at the symmetry levels are compatible with the orbit reduction needs the "first
  removal on the path" step that is now the Lemma in Section 3.4.

**Tests of the checker.**
- On hand-made and generated streams: a root with no children (rejected), q = 1 (accepted), wrong header, extra
  data after the end, a truncated stream, a child not in the candidate list, a weight above 2^52 (all rejected).
- On streams from `fast7.c` for q = 12 Case B: accepted (7 nodes with the weights of bound 3; 14 nodes with
  bounds 1 and 2 only).
- On corrupted copies of the q = 12 Case B stream: every copy with a child subtree removed was rejected (5 of 5).
  Copies with one weight record removed, or with its largest half of weights set to 0, were rejected whenever the
  node needed that record to close; the accepted copies were nodes that had no candidate of large enough gain and
  so needed no weights.
- q = 12 Case A from `fast7.c`: accepted, `CHECK OK nodes=19415`, the same node count as `fast6.c`
  (`logs/cert_q12_m0_full/`). Split into 7 parts: all accepted, and the 384 depth-4 subtrees skipped by one part
  were each checked in full by another (`logs/cert_q12_m0/`).
- q = 13 Case B: accepted, `CHECK OK nodes=15980` (`logs/cert_q13_m1/`).
- q = 13 Case A, in 100 parts: every part accepted with exit codes 0, 107,850,866 nodes in all, about 189
  process-hours (longest part 27,613 s). The 5,444 depth-4 subtrees skipped by some part were each checked in full
  by another, and all parts used the same parameters (`aggregate.py`, `logs/cert_q13_m0/AGGREGATE.txt`). Finished
  2026-11-30.

## 2. Separate search programs
- `greedy.c`, `sym.c`, `symd.c`: the normal form with no symmetry, symmetry at level 2, and symmetry at levels 2 to
  D, with bound 1 only. They settle q ≤ 12 and q = 13 Case B.
- `fast2.c`: adds bound 2 and candidate lists. Settles q = 12 again (539,583 nodes).
- `check.py`, `check2.py`: Python versions written separately, which recompute the families and apply every
  stabiliser element instead of generators, with exact rational arithmetic. They settle q ≤ 11 and q = 12 in both
  cases (Case A in three parts, 53,744 + 10,183 + 221,514 nodes; `logs/py2_q12_*`).
- `fast5.c` (floating point, margin 10^-7) and `fast6.c` (exact integers): bound 3 and the removals of rule 2.
  `fast5.c` settles q = 13 Case A (`logs/f5_q13_m0/`, 100 parts, about 146 process-hours). `fast6.c` repeats it with
  exact weights: its q = 13 Case A run finished on 2026-11-29: all 100 parts exited normally with no cover, 1.08 · 10^8 nodes, about 141 process-hours. It lists 5,444 subtrees at level 4 against 5,445 for `fast5.c`: one subtree that `fast5.c` closes at its first node is removed one level higher by the exact weights. Logs in `logs/f6_q13_m0/`.

## 3. Controls
- *Maximum coverage.* With the target 252 replaced by T, the programs compute the largest number of vertices that 8
  families can cover: 192 in Case A, 164 in Case B, the same with symmetry at levels 2, 3, 5 and with none.
- *Fano cover.* The Fano 14-coloring is listed in the normal form. Forcing its first k families, the searches find
  a completion for k = 13, …, 7, with the same numbers of completions with and without bound 3 and rule 2
  (2, 4, 12, 20, 56, 168, 672), and 2,652 for k = 6 (`logs/ctrl5.log`). So the pruning does not discard known
  solutions.
- *n = 4.* The same method on KG(8,4,3) gives no cover with 13 families and a cover with 14, matching
  χ(G_{4,3}) = 14.
