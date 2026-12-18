# First reading of the ChatGPT report "Inför en arXiv-inlämning" (arxiv-andringsforslag-v25.pdf, 15 Nov 2026)

Fredrik asked ChatGPT whether the document is fit for arXiv, on the
draft family-theorem-v2.5-draft-after-review.pdf with the four source
PDFs. Twelve pages, in Swedish. Archived as
external-review/arxiv-andringsforslag-v25.pdf (md5
c1ea90503f84b48369310532b8c329a8). It arrived as 2.5 was being
deposited and is input for the arXiv edition, not for 2.5.

STATUS: read once, 16 November 00:17. NOTHING below has been verified
against the manuscript or the sources yet. Per the standing rule each
item is checked first and then adopted or rejected with reasons; this
file is the list to work from.

## Its verdict

A larger revision before submission. The subject is identifiable and
the analytic work extensive; the weakness for a specialist is that the
main theorem follows from Hua–Yang while the paper's own contribution
is spread over transfers, appendices and process documentation. The
Part I edition is the right starting point, presented as a
contribution to proof and estimates for a family already treated. If
no substantial difference survives the comparison, "a reworked
technical or expository note is more honest than a text that reads as
a new record".

## Six local corrections it says can be made directly (its R1–R6)

These concern Part I of the deposited 2.5. None is a claim that
Theorem 1.1 is false; the report says so. To be verified:

- R1 (Section 1): the ramp's normalizing integral I_b is printed as
  the decimal 7.0299·10⁻³ inside the definition; define it as the
  integral and give the decimal as a numerical value.
- R2 (Section 4): "It is L-, q- and χ-independent", said of
  b = L⁻¹∫φ⁴, which depends on L; uniform bounds 1 − 2w/L ≤ b ≤ 1.
- R3 (Section 6 (R2) and the summary "Decoupling"): "fully uniform in
  τ" for the majorant, where Lemma F(iv) gives logarithmic growth on
  the whole line and the bounded form on |τ| ≤ 2T.
- R4 (Proposition 7.1 and B.6): the ratio (E₁+E₂)/(L²M̄) written with
  ≍ after only upper bounds were given; should be ≪ on |E₁|+|E₂|.
- R5 (Appendix E): "what q₀ provides is that the statement is
  non-vacuous" against the appendix's own statement that the tables
  are nominal.
- R6 (Appendix D.1(v) against D.6, Table 3): C₂ ≤ 31.3 becomes
  C₂ ≤ 32.6 for the product window while D.6 calls Ψ₀ "unchanged".

R4 touches the wording of a proposition; if it is confirmed it is a
statement-level edit and goes through the freeze and the mirrored-
statement rules.

### First pass against the deposited text (16 November, 00:23; by me, one reading, not yet a hostile verification)

- R1: as described. The display of Section 1 prints
  "I_b = 7.0299·10⁻³" inside the definition of the ramp. Already in
  the public 2.4.1.
- R2: as described. "b := L⁻¹∫φ⁴ ∈ [1 − 2w/L, 1]. It is L-, q- and
  χ-independent and equals 1 + O(1/L)": the sentence contradicts
  itself. Already in 2.4.1.
- R3: as described. Section 6: "The majorant B̄(τ)² ≪ l² is proved in
  Appendix B (Lemma F), fully uniform in τ"; Lemma F(iv) gives
  l + log(2 + |τ|/T), and the text a few lines earlier says "bounded
  ≪ l² on" the window. Already in 2.4.1.
- R4: as described, and the one that matters most. The display in the
  statement of Proposition 7.1 writes the relative error
  (E₁ + E₂)/(L²M̄) with ≍ after upper bounds only. The proposition is
  new since 2.4.6, so this is first public in 2.5. Only the upper
  bound is used downstream.
- R5: as described. Appendix E: "what q₀ provides is that the
  statement is non-vacuous", against the same appendix's "necessary
  condition for a non-vacuous explicit budget". The word was in 2.4.1.
- R6: the constants 31.3 and 32.6 are as the report says (D.1); the
  sentence of D.6 that calls Ψ₀ unchanged was not located in this
  pass.

None of the six bears on the truth of Theorem 1.1. Four of the six
phrasings have been public since 23 August. They are candidates for a
2.5.1 after a proper verification and the usual gates; R4 is a
statement-level edit.

## Checks it asks for before a positive recommendation (its Section 6)

The end-effect transfer (Proposition 7.1, B.6) printed in full, with
kernel, regions and scaling, and compared with Lemma 6.3 of
arXiv:2609.27808; the passage from fixed bandwidth to λ(q) made
uniform on λ₀ ≤ λ < 1 with every constant dependence stated; a full
transfer list for the Montgomery–Taylor variant; sharp side claims
(the supremum 0.02981 of Proposition 7.3(b), the constant 0.704570)
proved or removed.

## Structural proposals

A contribution paragraph with two or three delimited contributions and
a comparison with Hua–Yang lemma by lemma (it names Lemma F against
their Lemma 6.2, Proposition 7.1/B.6 against their Lemma 6.3); the
Montgomery–Taylor variant as the main theorem if its transfers are
fully verified (this is the open decision of 7 September); one error
certificate collecting trace, second-moment, tail and buffer costs
before any parameter is chosen (it writes one out; to be checked
against Lemma 3.2 and Section 5); a consistent level of quantitative
ambition (asymptotic theorem, explicit partial estimates, nominal
tables, effective theorem) with the tables labelled nominal and moved
out of the first presentation; one status for the wider height range
of Appendix E (a theorem with proof, or a remark); Part II and
Appendix C out; the verification status as a table; the AI statement
in one place; process history out of the article; two candidate titles
and a draft abstract.

## What it did not do

It did not build or inspect the repository; its Lean table repeats
Appendix A.5. Its numerical value for I_b is a check, not an interval
certificate, as it says.
