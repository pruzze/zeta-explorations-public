# AF26 version 2 (arXiv:2608.13637v2, 19 August 2026): what changed, and what it means for this deposit

**Date:** 2026-09-04 23:49. **Trigger:** the verify-at-source pass
(`PHASE0-citations.md`, item 12) noticed a version 2 that the repository
copy predates. Downloaded (md5 `c1f9fd5629e3935501f8c9b25dde0374`,
archived as `external-review/alpoge-furman-2608.13637v2.pdf`), text
extracted, compared with v1 (md5 `4713f663…`) statement by statement, and
read; the bandwidth sentence of Remark 7.2 checked on the page image
(pdftotext cannot order a stacked fraction).

## 1. Facts

- Submission history: v1 Thu 13 Aug 2026 17:44:42 UTC (24 KB); v2 Wed
  19 Aug 2026 18:17:52 UTC (31 KB). The v2 title page is dated
  August 21, 2026. arXiv's metadata title is the short form ("More than two
  thirds of the zeta zeros are simple and on the critical line"); the PDF
  title is the long form the bibliography prints.
- **Unchanged:** every numbered statement of v1 is in v2 with the same
  number and at the same position (Lemma 2.1 … Remark 7.1); Theorems A and
  B and their constants; Lemma 2.2; Proposition 5.2's printed error term
  O_χ(N log L/L²) (erratum E2 of `af-review.md`, not corrected);
  Proposition 5.5's ≪_χ L²√X (erratum E1, not corrected). The erratum note
  reached Alpöge on 19 Aug 22:38 CEST, two hours after v2's submission
  (20:17 CEST); no inference about its reception is possible, and no reply
  is on record (mailbox searched 4 Sep).
- **Added in v2:** (i) an expanded introduction placing the result against
  Aryan, Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh and
  Goldston–Suriajaya (the unconditional pair-correlation input and the
  o(1/log T) hypothesis); (ii) Appendix B, "On the discovery of the
  result"; (iii) acknowledgments naming the human co-author of the
  argument, the Lean orchestrator, the author of the bandwidth-one
  ceiling, and "The family-average extension of §7.3 was computed by
  Easley and Schrittwieser"; (iv) **Remark 7.2 (Dirichlet L-functions, on
  average)**, verbatim (p. 14–15):

  > Summing the chain (1.2) over primitive χ mod q, q ≤ Q, with smooth
  > modulus weights (1 − q/Q)², the Montgomery–Vaughan diagonal bound of
  > Proposition 5.4 may be replaced by a weighted large-sieve inequality
  > whose constant, for this weight, is 1.263… times the number of
  > harmonics (in place of Q²), valid for X ≤ Q^{2−ε}: the extremal
  > configuration for the sharp cut-off is the single Farey spoke
  > {1/q}_{q≤Q} near 1/Q, and a weight vanishing at q = Q removes it. The
  > effect is to raise the admissible bandwidth (the parameter λ of
  > Remark 6.1) to 3/2, and with a Gevrey taper in §2.2 in place of the C²
  > ramp (so that the analogue of Proposition 4.3 holds for T a power of
  > log Q), the resulting family-average proportions are ≥ 0.811 simple
  > and on the line and ≥ 0.905 distinct, unconditionally. The weighted
  > constant is the sharp form of the Kδ principle of Davenport and Wolke
  > [Wol71] for Farey points (cf. [Bai06, MV74, Ram09, BZ05] and, for prime
  > moduli, Iwaniec [Iwa22]); we are not aware of it in the literature with
  > an explicit constant. We record only the outcomes; the details follow
  > the template of §§2–6 with the indicated substitutions and are omitted.
  > This has been checked by independent derivations but is not included
  > in the Lean formalisation of Appendix A.

  and, in the introduction: "Averaging over primitive Dirichlet characters
  with smooth modulus weights raises the proportion to 0.811 simple and on
  the line and 0.905 distinct (Remark 7.2)."
- v2 does not mention this deposit, its author, doi 10.5281/zenodo.21980224,
  or Hua–Yang (text search: no hits).
- Timeline: the first deposit of this manuscript, with the Gevrey-2 window
  as the device that makes the tail estimate hold at polylogarithmic height
  (Sections 1 and 3, Appendix A; the C³ ramp named as the obstruction from
  the source's Remark 7.2(iii)), is dated 17 Aug 2026; the letter to Alpöge
  presenting it with the DOI was sent 17 Aug 18:14 CEST (16:14 UTC); v2 was
  submitted 19 Aug 18:17 UTC.

## 2. What the remark claims, in this deposit's terms

- **Family.** All primitive characters mod q ≤ Q with weights (1 − q/Q)² —
  the conductor-averaged family of the extended summary's first axis (the
  CLLR / Conrey–Iwaniec–Soundararajan / Sono family), not the fixed prime
  modulus of Theorem 1.1. The cell of Theorem 1.1 is not touched; the
  neighbouring cell's best unconditional figure becomes 0.811 (from
  0.6044) if the remark's omitted details hold.
- **Height.** T a power of log Q, obtained by the Gevrey taper replacing
  the C² ramp — the window device of this deposit (17 Aug), introduced in
  v2 without citation.
- **Bandwidth.** λ = 3/2 in the normalization of their Remark 6.1
  (X = (T/2π)^λ for ζ; in the family the reference is "X ≤ Q^{2−ε}", i.e.
  X ≍ Q^{3/2+o(1)}). Part II's certificate at saturation gives
  H₂(3/2) = 1 − 4/27 = 0.852 (simple, on the line) and 0.926 (distinct)
  under the hypothesis P(λ); their 0.811 / 0.905 sit between the
  unconditional 2/3, 5/6 and those conditional values, consistent with a
  large-sieve upper bound carrying the constant 1.263 in place of an
  asymptotic.
- **Route.** An upper bound for the family second moment with a constant
  loss, valid for X ≤ Q^{2−ε}, in place of the asymptotic P(λ); the
  rank–trace certificate tolerates an upper bound, the second moment
  entering with a minus sign. This is not the route the obstruction
  analysis of the 17–24 August versions ruled quasi-RH-hard ("any route
  bounding the small-conductor blocks in absolute value"): it bounds the
  whole family sum at once. A keyword search of the Part II notes
  (part2-inertia-port.md, strip-theorem.md, the-landing.md, NEXT-PAPER.md,
  part2-dispersion-draft.md) finds no discussion of a lossy whole-family
  large-sieve route; whether it was considered must be settled by reading,
  not by grep.
- **Status.** Outcomes only, details omitted, "checked by independent
  derivations", not formalised. Under the project's rule it is a candidate
  until verified; the article reports it as their claim, dated.

## 3. Consequences for the article (queued for 2.4.4)

- E1 `\bibitem{AF26}`: add v2 (19 Aug; title page 21 Aug), the repository
  copy, and that v2 adds Appendix B and Remark 7.2.
- E2 Notes on the two primary sources: "Its Dirichlet content is Theorem B
  alone — there is no family average, no character orthogonality and no
  polylog window in it" is true of v1 only; v2's Remark 7.2 records a
  conductor-averaged family average at polylog height, outcomes only. The
  renumbering line's "Remark 7.2(iii)" (v1-only) gains the note that v2's
  Remark 7.2 is a different remark.
- E3 Lemma 3.4's proof, "(v1 only: the remark is absent from \cite{AF26})"
  → the source preprint's Remark 7.2(iii); version 2 of AF26 carries a
  different Remark 7.2.
- E4 Section 2: a second dated paragraph, neutral, with the facts of §1–2.
- E5 Extended summary, positioning: the conductor-averaged class's figure
  gains the dated v2 outcome.
- E6 Abstract: one clause after "neither implies the other".
- E7 Section 9 (Part II outlook): one sentence — the route of v2's
  Remark 7.2 is not among those the obstruction analysis examined; if its
  omitted details hold, the unconditional completion in the
  conductor-averaged family is not quasi-RH-hard, at the price of the
  constant (0.811 against H₂(3/2) = 0.852).
- E8 Section 8 footnote and the Notes: the Lean repository is now
  `anthropics/formal-math` (project `zeta23`); commit 3635e74 at tag v1.0.
- E9 `PHASE0-mechanical.md`, M17: the "Remark 7.2 absent" check was against
  v1 (corrected there).

## 4. Decisions for Fredrik (recorded in PLAN-HUMAN)

- D1 Correspondence. v2 uses the deposit's polylog device two days after
  the letter with the DOI, without citation. Options: nothing; a short
  factual note to Alpöge (their v2 date, the deposit date, the device,
  Section 1/Appendix A) asking whether a citation in a v3 would be
  appropriate; or folding it into the erratum thread if a reply comes.
  Verifiable public facts only; Claude drafts on request and sends nothing.
- D2 Part II positioning in the restructured paper: their 0.811
  (unconditional, outcomes only) in the CLLR family against the conditional
  H₂(λ); the outline's §7 and the obstruction narrative need a paragraph.
  A hostile Fable check of whether the lossy whole-family route reproduces
  0.811 — and what this deposit's certificate gives with the constant
  1.263 — is a candidate night task: it decides whether Part II's
  obstruction analysis missed a route.
- D3 The standing rule on AF26's Propositions 5.2 and 5.5 (cite at proof
  level only) stands: v2 did not correct the errata.
