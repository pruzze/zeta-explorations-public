# Assessment of the ChatGPT 6 Pro review of paper 2

Report: external-review/openai-report-paper2.md (verbatim, 7 December
2026). Memo: external-review/openai-review-prompt-paper2.md. Text
reviewed: after-grh/paper2/xu-family.pdf at commit 8a9e523.

Verdict of the reviewer: favourable on the new transfer after the
corrections; no structural defect forcing a smaller c_2 or a larger
lower endpoint for T; the certificate reproduced byte for byte with
`python3 -I`; the mixed main term matches Xu's density (5.2); the
deduction keeps the counting with multiplicity. Revision requested,
not acceptance unchanged.

Every finding was checked against the text and, where a source is
named, against the source. All nine are accepted; one further error
found during the check is added (item 10).

| # | Finding | Checked against | Decision |
|---|---------|-----------------|----------|
| 1 | Prop. 5.1 assumes only sigma >= 1, T2 <= L^A; for sigma >> T2 the bound int log^2(q(|t|+2)) abs(w~(c+it)) dt << T2 L^2 fails (the Gaussian spreads the weight to ordinates ~ sigma) | Prop. 5.1 (iii); P1 Definition 2.2 | ACCEPTED. The statement now assumes A-admissibility, which gives sigma <= T1 <= T2; the only application (proof of Prop. 4.3) is for admissible triples. Proof (iii) now says "since sigma <= T2 <= L^A". |
| 2 | Lemma 2.2 proof: inner sum << (n'/n)^{1/2}(1 + log(n'/n)) has a negative right side for n' < n/e | Lemma 2.2 proof, off-diagonal terms | ACCEPTED. Replaced by (1 + abs(log(n'/n))). For n'/n < 1 the sum is << (n'/n)^{1/2} (Gaussian in log m centred at log(n'/n) < 0, m >= 2); the total bound qT_2YL e^{-xi_0^2/8} is unchanged since abs(log(n'/n)) <= L. |
| 3 | Prop. 5.1: coefficient bound only for n >= 2, majorant tau_3(n) log^2 n vanishes at n = 1 | Prop. 5.1 and its application, alpha_2(1) = b(1) = P(1) | ACCEPTED. Hypothesis now abs(alpha_j(n)) <= C tau_3(n) log^2(2n) for n >= 1; proofs (i) and (iii) use the same majorant. |
| 4 | Prop. 5.1 (ii): abs(ell_kappa(s)) << log(q(abs(t)+2)) asserted on all of 1 < Re s <= 3/2; ell_0 has a pole at s = 1 | P1 Lemma 2.1 | ACCEPTED. The bound is now stated on c <= Re s <= 3/2, c = 1 + 1/L, which is the slab the contour shift uses. |
| 5 | Remark 1.3: the CLLR/Xu family does not have zeros of height O(1/log Q); the weight abs(Phi-hat(i gamma))^2 is a fixed function of the ordinate, 1/log Q is the scale of the normalised differences | CLLR arXiv:1211.6725v2, p. 2: N_Phi(Q) = sum W(q/Q)/phi(q) sum* sum_gamma abs(Phi-hat(i gamma_chi))^2 ~ (A/2pi) Q log Q int abs(Phi-hat(ix))^2 dx; F_Phi has Q^{i gamma alpha} | ACCEPTED, sentence rewritten; the conclusion (neither result contains the other) stands. Paper 1's Remark 1.4(c) says "weights favouring the low-lying zeros", which is not false (the weight decays in gamma); to be read again for paper 1 version 2. |
| 6 | Remark 1.3: Kim's ceiling stated for "the route through the pair-correlation function", broader than Kim's statement about one linear-programming objective | Kim Corollary A.2 as recorded in after-grh/kim-ep1-ceiling.md and kim-ep1-hostile-check.md | ACCEPTED. The sentence now attaches the ceiling to the linear-programming bound of the short paper, which uses the pair correlation on abs(alpha) <= 1 and non-negativity elsewhere. |
| 7 | Remark 1.3: Liu's f is a non-negative band-limited Schwartz function | external-review/liu-2611.00509-note-check.md, items 4 and 14 (Liu Cor. 2, p. 6) | ACCEPTED, wording completed. |
| 8 | Section 7: after-grh/ is not a retrievable fixed record; "certified complete by the argument principle" overstates a Gauss-Legendre quadrature without rigorous error bound | after-grh/paper2-identity-test.md, item 3 (Gauss-Legendre, integer returned) | ACCEPTED. The wording is now "checked by a numerical evaluation of the argument principle (Gauss-Legendre quadrature, without a rigorous error bound)". Reproducibility: at release the notes, checks and scripts go into paper2-provenance.zip with the commit named in Section 7 (the open `% GAP (provenance)`), as for paper 1. |
| 9 | Section 2.1 should restate the weight and admissibility | P1 Definition 2.2 | ACCEPTED. Definition restated in one display and one clause, token-faithful to P1. |
| 10 | (found in this check, not by the reviewer) Remark 1.3 cites the CLLR pair correlation as "Theorem 1.1" | CLLR arXiv:1211.6725v2: Theorem 1 is 11/12, Theorem 2 the pair correlation | CORRECTED to Theorem 2. |

Also adopted from the report's Task D: the proof of Theorem 5.6 now
fixes epsilon with 8 epsilon < min{1 - psi, 1 - 2 theta}, so every
power of q in the remainders saves a fixed exponent (the reviewer's
suggestion; checked by the hostile reader below).

Not acted on:
- Moving the account of model instances in Section 7 to supplementary
  material (report, Task F): a decision for the journal version, not
  for the Zenodo working paper, which keeps the full account as paper 1
  does.
- Knausgard: the reviewer asks for a stable URL and a pinpoint; the
  CITE-CHECK on the alphaXiv URL stays open and is resolved before
  release.
- Hua-Yang and the short paper: the reviewer could not open the
  primary texts; they were checked against the primary texts in
  after-grh/variants-scouting-2026-12-07.md and the short paper's own
  source, so nothing changes.

What the reviewer did not check (its list): the full proofs of P1; the
Lean development; the small-q numerical checks; Hua-Yang v2 and the
short paper from the full texts; Knausgard's earlier paper; an
exhaustive novelty search in MathSciNet or zbMATH.

## Hostile check of the changes

A Fable instance, instructed to refute, read the uncommitted diff
(7 December 2026). Verdict: HOLDS WITH MINOR POINTS. Every hunk is
correct and at least as correct as the text it replaces; no new
inconsistency. It checked: the only application of Proposition 5.1
(proof of Proposition 4.3) is for admissible triples, and the n = 1
coefficients there are beta_0(1) = P(1), beta_1(1) = beta_2(1) = 0;
the bound for ell_kappa on c <= Re s <= 3/2 for both parities (the
pole of ell_0 at s = 1 is at distance >= 1/L); the inner sum of
Lemma 2.2 is in fact << (n'/n)^{1/2} uniformly; the restated weight is
token-identical to P1 Definition 2.2; the epsilon condition against
every power of q in Theorem 5.6; the CLLR numbering against the arXiv
text (the Q. J. Math. numbering was not checked).

Its three points, all applied:
1. Theorem 4.9 and Proposition 5.4 require epsilon <= 1/16, which
   8 epsilon < min{1 - psi, 1 - 2 theta} does not imply; the proof of
   Theorem 5.6 now fixes epsilon in (0, 1/16].
2. The proof of Proposition 4.3 stated the coefficient bound only for
   n >= 2; it now reads tau_3(n) log^2(2n) for n >= 1, with the values
   at n = 1.
3. "for A >= 1" added to the restated admissibility, as in P1.
