# Reviewer memo for Version 2.5.1-draft (16 November 2026, build id pending)

To accompany family-theorem-v2.5.1-draft.pdf when it is given to an
external AI reviewer. Written by Claude for Fredrik; the assessment of
the review that comes back goes to openai-critique-v251.md.

Attached:

1. family-theorem-v2.5.1-draft.pdf (50 pages; the text under review)
2. family-theorem-v2.5-deposited.pdf (49 pages; Version 2.5 as
   deposited, doi:10.5281/zenodo.24264790)
3. family-theorem-2.5-to-2.5.1.diff.txt (the complete difference
   between the two LaTeX sources, prose included)
4. changed-statements-2.5-to-2.5.1.md (every display, table and
   theorem-class statement that is not byte-identical, before and
   after)
5. arxiv-andringsforslag-v25.pdf (your report of 15 November, "Inför
   en arXiv-inlämning")
6. claude-2026-more-than-two-thirds.pdf (the preprint of 10 August
   2026 that the article calls "the source"; its Lemma 5.4 and
   Propositions 5.5 and 5.6 are cited in the changed text)

## 1. What this is

Version 2.5.1 is a corrective version of the deposited 2.5. It answers
the six local corrections R1–R6 of your report and those parts of the
four proof checks of its Section 6 that concern statements false or
unproved as printed. Theorem 1.1 and Corollary 1.2 are meant to be
untouched. The structural proposals of your report (contribution
paragraph, main theorem, error certificate, tables, title) are for a
later edition and are not in 2.5.1; please do not repeat them.

In this project each correction has so far been the place where the
next error was found. Read the changed text as new text, against the
sources, and not as confirmed corrections. The diff is complete:
nothing outside it changed.

## 2. Task A: your R1–R6

For each of R1–R6: is the passage correct as now printed? And does the
same wrong claim survive anywhere else in the 2.5.1 PDF? Search in
particular for: a two-sided ≍ for the end-effect ratio, for
E_1 + E_2 or for the lattice tail; "uniform in τ" said of the
majorant B̄; "profile-free", "window-free", "unchanged", "cancels" in
Appendix D; L-independence of b; "non-vacuous" in Appendix E; a
rounded decimal printed with an equality sign.

## 3. Task B: mathematics that is new in 2.5.1

Verify each from scratch. A place where you cannot follow a step is a
finding.

B1. Appendix B.6, the bound for E_2 (new; about twenty lines and one
new display). Check it against the proof of the source's Lemma 5.4:
the inequality K_d² ≤ aL²|K_d| ≤ L² Σ_{k<d} ψ(τ−τ_k)ψ(τ′−τ_k); the
product display for |E_2|; the two ranges of each factor
(|τ′−τ_k| ≤ 2T and > 2T; Δ ≤ 2T and > 2T); the two bounds for
σ(τ); the use of 2 ≤ Ψ_0 ≪ L; the conclusion
|E_2| ≪ C_2 L³ l² Ψ_0 (log T + log Ψ_0 + O(1)).

B2. Appendix B.6, the supremum B̄_I over |τ| ≤ 4T:
B̄_I ≤ 0.4775 l + 1.34 + log(3/2)/2π ≤ 0.4775 l + 1.41; then, for
l ≥ 63, B̄_I² ≤ l²/4 and B̄(τ) ≤ l/2 + log⁺(|τ|/4T) for all real τ.
Check both against Lemma F(iv) as it is stated, the second also for
|τ| > 4T.

B3. Appendix B.3, Step 6: from Binet's second formula,
|Re ψ(z) − log(|τ|/2)| ≤ 2α²/τ² + 1/|τ| + 1/(12α|τ|) ≤ 2.24 for
z = α + iτ/2, α ∈ {1/4, 3/4}, |τ| ≥ 1, hence
|μ_κ(τ) − (1/2π) log(q|τ|/2π)| ≤ 0.36. Is the derivation right, and
are the constants of Lemma F(iv) consistent with 0.36?

B4. Proposition 7.3(b) and its proof: the remainder is O(τ⁻²) on
|τ| ≥ 1 with an absolute constant, by the asymptote −τ⁻²/(48π) for
both parities and continuity.

B5. Appendix D.7: the integral form of a for the product window; a
nondecreasing in L and nonincreasing in λ; a ≥ (1 − 2/L) cos(1/√2)
≥ 0.5068 for L ≥ 6, λ ≤ 1, hence 1/a ≤ 2.

B6. Section 5, proof of Proposition 5.1: the errors of (R3) and (R4),
O(l² log L) and O(L² log L), against M̄ ≍ (b/2π) L T l², said to be
O(log L/(LT)) relative. Check against the source's Proposition 5.5
and paragraph D of the proof of its Proposition 5.6.

B7. Proposition 5.1(e): θ_0 ≪_{K,ε_0} (log q)^{−K} for every fixed K.
Is this the form that Corollary 3.5 proves, and does every later use
need only one fixed K?

B8. Appendix D.6 and D.7: Ψ_0 ≤ 4 + 2 log(C_2 L/4w) rises by
2 log(32.6/31.3) < 0.09; "C_2 enters no admissibility condition";
condition A8's congruence term moves "by a factor at most 1.72".

## 4. Task C: numbers to recompute independently

State method and precision for each, and say whether your value is
certified (interval arithmetic) or floating point.

C1. I_b = ∫_0^1 exp(−1/t − 1/(1−t)) dt. The text prints
7.0298584066…·10⁻³; the digits shown must be a truncation.

C2. C_ϱ² = (2 e^{9/2}/I_b)² ≤ 6.56·10⁸, and
(C_ϱ^MT)² = κ_MT² C_ϱ² ≤ 7.24·10⁸ with κ_MT ≤ 1.05.

C3. sup over |τ| ≥ 1 and κ ∈ {0, 1} of
τ² |μ_κ(τ) − (1/2π) log(q|τ|/2π)|. The text gives 0.02981, at τ = 1,
κ = 0, labels it numerical and does not use it.

C4. For the Montgomery–Taylor window of D.1: a = 0.7636 at L = 6,
λ = 1, and a ≥ 1/2 for every L ≥ 2.3745.

C5. The threshold l ≥ 63 from (0.4775 l + 1.41)² ≤ l²/4.

## 5. Task D: regression

D1. Does any change alter a hypothesis, a constant or a step used in
the proof of Theorem 1.1 or Corollary 1.2?

D2. 2.5 had l ≥ 60 where 2.5.1 has l ≥ 63. Is l ≥ 63 implied by the
admissibility conditions and thresholds of Appendix E as they stand,
or does a condition or a threshold have to move?

D3. Is the lower-bound half of a former ≍ (for the end-effect ratio,
for the lattice tail, for Ψ_0 against log L) used anywhere in the
article?

D4. The status clause of the Montgomery–Taylor theorem now says that
it inherits Propositions 7.1–7.3 "as stated, with the window
constants of D.6". Is that accurate for each of the three, given
which constants move for the product window?

D5. The end-effect bounds are stated in Section 6, in Proposition 7.1,
in Appendix B.6, in Proposition 5.1(f), in Table 3 and in Appendix E.
Do the six agree?

## 6. Form of the answer

One entry per item (A: R1–R6; B1–B8; C1–C5; D1–D5): verdict CORRECT,
INCORRECT or NOT VERIFIED; the place (section and page of the 2.5.1
PDF); the reasoning or the computation. Keep apart what you derived or
computed and what you only read. Errors found outside the changed text
go in a separate list at the end. Swedish or English, as you prefer.
