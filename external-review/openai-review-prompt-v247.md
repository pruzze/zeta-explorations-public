# Reviewer memo for Version 2.4.7-draft (6 September 2026, build 8cf25ff)

To accompany family-theorem-v2.4.7.pdf. The memo for 2.4.6
(openai-review-prompt-v246.md) still describes the paper, Part I and
Part II, and the Hua–Yang facts; read it first. This memo says what
changed and what we want read this time.

## 1. What changed from 2.4.6 to 2.4.7 (your review of 2.4.6 applied)

- Your item 2 (the 5/6 argument) was right: Section 5 now derives the
  distinct-zero bound from the variant s₁ + s₂ + p ≥ ½(4 tr Â − N(I′) −
  ‖Â‖²) proved with Lemma 3.2, averaged with the same inputs as the s₁
  chain; H_dist(λ) := (3 − m(λ))/2, N_{d,χ}, avg_χ and avg N are
  defined in Section 1.
- Your item 12 was right: Theorem S now states its 11/12 conclusion as
  a liminf under the hypothesis for every fixed ε.
- Your items 3–11 are applied (the uniformity-in-T paragraph is
  labelled an observation; "quasi-RH-hard" is scoped to the route
  analysed; the Part II wording is conditional throughout).
- Your item 1 (the conjugation identity) was an artifact of text
  extraction: the paper prints the conjugation bar over the whole left
  side, $\overline{L(\bar s,\chi)} = L(s,\bar\chi)$, which is correct.
  When an identity in extracted text looks false, please check the
  rendered PDF before reporting it.
- Found by our own verification of the repair, not by the review: the
  explicit error budget of Section 1 charged the buffer 4D₀/T, but the
  theorem's own quantity costs 6D₀/T (Lemma 3.2's s₁ counts the
  buffered window I′, the theorem counts (T,2T], and the return costs
  a further (2D₀/T)·avg N). The display, condition A8, its roots and
  the crossover moduli are corrected; the thresholds of Table 2 are
  unchanged.

## 2. What we want read this time: one quantity at a time, end to end

The last three real defects (the 5/6 heuristic, the buffer charge, an
over-precise remainder) all sat in the seam between a lemma and the
theorem, not inside any lemma. Please read in that mode. For each of
the following, follow the one quantity from where it is first bounded
to where it is used, and check every constant, every averaged input
and every window (I = (T,2T] against the buffered I′):

(a) avg N^s_0(T,2T): Lemma 3.2 → Section 5's first paragraph (the
    passage Â → Ĝ and the buffer return) → the chain display → the
    specialisation λ = λ(q) through Proposition 5.1 → the explicit
    error display of Section 1 and condition A8.
(b) avg N_d: the distinct-zero variant in Lemma 3.2's proof → Section
    5's distinct-zero paragraph → H_dist and Appendix E's 5/6 line.
(c) avg ‖Ĝ‖²_F = m(λ) avg N (1 + o(1)): Lemma 4.3 with step (R3), the
    (R1)–(R6) reduction of Section 6, Proposition 7.1 (the (R2) end
    effects) and Lemma 4.4; is the O(1/log q) remainder of Section 1's
    display complete, term by term?
(d) The thresholds: each of A1–A8 in Table 1 traced to the place that
    uses it, and the T-range gates of Appendix E.

Then, as before, anything a journal referee would return in Part I,
and the two positioning questions of the 2.4.6 memo if your view has
changed.

## 3. Known and queued, no need to repeat

The Part I/II split; a bibliography pass for the inline journal
references; the repository-proved statements of Sections 9–10; the
statement-level edits reserved for the restructured paper (theorem
titles, sentence splits inside statements); an optional sharper
buffer accounting through tr P₁ that would restore 4D₀/T (recorded,
not executed).

## 4. Report format

As before: severity (FATAL / SERIOUS / MINOR / TASTE), section or
line, quoted text, what is wrong, proposed replacement; claims about
Hua–Yang or Alpöge–Furman checked against the arXiv PDFs; a summary
with counts, the three worst items, and one paragraph on whether Part
I would survive a specialist referee.
