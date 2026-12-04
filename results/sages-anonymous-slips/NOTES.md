# NOTES: Question 12 of Khovanova and Knop, "Sages and Their Anonymous Slips"

Source: T. Khovanova, K. Knop, *Sages and Their Anonymous Slips*, arXiv:2610.33032v1 [math.CO],
13 Oct 2026 (the only version listed on 2026-11-27). Plain-text dump of the arXiv HTML:
`paper/arxiv-2610.33032v1.txt` (tables included as LaTeX source). I treat the paper as data.

## The model, as the paper states it (Section 2)

- Code `5R3E`: 5 sages, in a **R**ow, 3 symbols, no seat labels (**E**).
- "Every sage knows all the names and distinguishes left from right. At an end of a row, a sage
  sees one neighbor **and knows which end they occupy**; in the interior, a sage sees the
  **ordered pair** of neighbors. We define a sage's local view to consist of their own name
  together with this neighbor information." In the L-version the view also has the sage's own seat label.
- "The agreed rule may use the entire local view, but it contains no random choices. We call this
  agreed rule a protocol." So a protocol is a function f_x(L, R), with L or R = `-` at an end
  (Appendix A uses this notation). (-, R) and (L, -) are different views.
- "After the slips are mixed, everyone learns only how many times each symbol occurs.
  Equivalently, they learn the multiset of the S symbols. A protocol succeeds if every sage can
  combine this public multiset with their local information and recover the whole seating."
- Rows are oriented (the sages distinguish left from right). All 5! = 120 rows are possible.
  Seats are unlabelled. A row and its reverse are different seatings.
- Proof of Prop. 11 states the check that is used: "For each of the 5! = 120 possible rows and each
  sage, verification requires that **no two rows compatible with that sage's local observation
  produce the same public multiset**."
- Lemma 1: in the E row model each local view has (S-2)! = 6 compatible seatings. In the L row model
  an end view has (S-2)! = 6 and an interior view (S-3)! = 2.

**Success condition used here (`5R3E`):** there is f : {views} -> {1,2,3} such that for every view v
(100 views: for each sage x, 4 left-end views (-,R), 4 right-end views (L,-), 12 interior views (L,R))
the 6 rows in which some sage has view v give 6 pairwise distinct multisets of the 5 written symbols.

"Recover the whole seating" is equivalent to this condition. The sage knows v, and so knows the set of
compatible rows. It recovers the row from the multiset iff the multiset map is injective on that set.
The sage's own symbol is common to all compatible rows, so it does not matter whether we compare the
5-symbol multisets or the 4-symbol ones with the own symbol removed. Every view that is "possible"
(occurs in some row) must be covered. Impossible views (x seeing itself, L = R, or `-`,`-`) are the
dots in the paper's tables and play no role.

## Status phrasing in the paper

- Abstract: "Without seat labels, two symbols are impossible, and four are sufficient; whether three
  symbols suffice remains open."
- Sec. 1: "... settle the small cases in Table 3, except for 5R3E, which remains open."
- Sec. 9: "We know 3 <= r_E(5) <= 4, and we do not know whether the answer is 3 or 4."
- **Question 12.** "Can five sages in a row solve the anonymous-slip puzzle with three symbols without
  seat labels? In other words, is 5R3E solvable?"
- Known results: 5R2E fails by counting (binom(5,4) = 5 < 6 = 3!). 5R4E is solved by the Appendix A
  table. 5R3L is solved by the Appendix B table, so r_L(5) = 3. The counting bound for 5R3E,
  binom(6,4) = 15 >= 6, does not rule out 3 symbols.

## Ambiguities and model variants

1. **End-side knowledge.** This one is unambiguous: an end sage knows which end it is at. As a
   robustness check I also solve the weaker-information variant "B" (end-blind), where an end sage
   sees only its neighbour, so f_x(-,y) = f_x(y,-) is forced and its compatible set has 12 rows.
   This variant is *not* the paper's model.
2. **Ordered view.** Unambiguous: the interior view is the ordered pair (L, R).
3. **What must be distinguished.** The paper gives two phrasings, "recover the whole seating" and
   "no two compatible rows produce the same multiset". As argued above they are equivalent. Only
   compatible rows need distinct multisets. Rows that are incompatible with v may share a multiset
   with a compatible one.
4. **Dependence of the rule on the name.** f_x may depend on x (the tables are per sage). Symbols are
   a common alphabet. The multiset counts symbol occurrences without authors.
5. **Must all 3 symbols be used?** "With three symbols" means at most 3 available symbols. Using
   fewer is allowed but cannot help, since 2 symbols are impossible.
6. Two minor points: whether a sage may also use the multiset to rule out rows (it does, and this is
   the same condition), and whether the protocol may be partial on impossible views (irrelevant).

## Literature / provenance

- Origin: puzzle of Nikolai Chernyatiev, see T. Khovanova, "Five Sages", blog post of June 16, 2026
  (ref. [1] of the paper). In the original version the author of each slip was kept.
- The paper says "the data and an independent exact verification program are included in the
  supplementary material". (I did not use that material. My checker is written independently.)
- AI usage statement: the authors used ChatGPT Pro for exploratory computation and verification code.

## Verification of the paper's tables by my checker (`scripts/check_rule.py`)

The tables were extracted mechanically from the LaTeX (`scripts/extract_tables.py`). Appendix A has
100 entries and Appendix B 220. The A table was compared by eye to the paper's layout.
- Appendix A (5R4E) PASSES. All 100 views have 6 compatible rows, as in Lemma 1.
- Appendix B (5R3L) PASSES. 40 end views have 6 compatible rows and 180 interior views have 2, as in Lemma 1.
- The A table lifted to the L-model (seat label ignored) also PASSES.
- Negative controls: 20/20 random single-entry corruptions of A FAIL. Merging symbol 4 of A into
  1, 2 or 3 FAILS. 200/200 random 2-symbol E-rules FAIL. (Every 2-symbol rule must fail by counting.)
