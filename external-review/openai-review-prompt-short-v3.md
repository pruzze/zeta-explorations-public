# Reviewer memo for version 3 of "Simple zeros in the family of Dirichlet L-functions to a prime modulus" (5 December 2026)

To accompany the files below when they are given to an external AI reviewer. Written by Claude for Fredrik; the assessment of the review that comes back goes to after-grh/paper/openai-critique-short-v3.md.

Attached (folder external-review/short-v3-review/):

1. grh-family-simple-zeros-v3-draft.pdf (14 pages; the text under review)
2. grh-family-simple-zeros-v2-deposited.pdf (version 2 as deposited, doi:10.5281/zenodo.24665041)
3. v2-to-v3.diff.txt (the complete difference between the two LaTeX sources; nothing outside it changed)

## 1. What this is

Version 2 proves N* <= (c_0 + O(E)) N with c_0 = 1.3207644... for the non-principal Dirichlet L-functions modulo a prime q, hence at least 0.679235 - O(E) of the zeros are simple and 0.839617 - O(E) distinct, using GRH(q), which holds by a Lean theorem. Version 3 changes no statement or proof. It adds:

- a closing paragraph of Remark 1.3 on which forms of the Riemann hypothesis are assumed in the related results that the remark cites, and that they hold by the same Lean theorem;
- a closing paragraph of Remark 5.1: by a lower bound of C. Kim for the extremal constant C_1 of Carneiro, Milinovich and Ramos, Proposition 2.1 gives no constant below 1.3200964, for any admissible test function f and any beta;
- the date line, one sentence in Section 6, and two references (Carneiro-Milinovich-Ramos; Kim).

Two readers of one model family (Claude) have read the changes against the sources; you are the first of another. Read the new text as new text, against its sources.

## 2. Task A: the closing paragraph of Remark 1.3

Check against the sources that each form of the Riemann hypothesis assumed in items (a), (b) and (d) of Remark 1.3, in Chirre-Goncalves-de Laat (arXiv:1810.08843, Theorems 1 and 5) and in de Laat-Rolen-Tripp-Wagner (arXiv:1908.04876, Theorems 1.1 and 1.2) concerns zeta and Dirichlet L-functions only, and that for an abelian field K the zeros of zeta_K in the critical strip are zeros of Dirichlet L-functions. Is the claim that the Lean theorem quoted in Section 6 (LFunction_eq_zero_re; https://math.mit.edu/~drew/grh/) implies all of them correct, including "for the modulus 1 it is the Riemann hypothesis" (Mathlib, Mathlib/NumberTheory/LSeries/DirichletContinuation.lean, LFunction_modOne_eq)? Is the list "(a), (b) and (d)" right? Is it misleading that the paragraph is silent on Chandee-Klinger-Logan-Li (L-functions of Gamma_1(q), cited in (e))?

## 3. Task B: the closing paragraph of Remark 5.1

Check the mathematics: for f and r as in Proposition 2.1(b), h(x) = \hat f(x/r) is even, continuous, non-negative and integrable, \hat h(u) = r f(ru), and Z(f) of (2.3) equals (\hat h(0) + \int_{-1}^{1} |u| \hat h(u) du)/h(0); the reduction for beta < 1; the non-negativity of the last term of (2.4); and the closing claim that c_0 exceeds Kim's bound by less than 6.7 * 10^{-4}.

Check the citations: Kim, Corollary A.2 (Zenodo doi:10.5281/zenodo.24779863, version 0.2.7; also Hexagon 2612.00309v1): the class of h, the functional, the constant 13200964896831/10^13. Carneiro-Milinovich-Ramos, Math. Comp. 94 (2025), arXiv:2310.01913v2, equation (2.3): the definition of C_1. Kim's paper is a recent unrefereed preprint, written with AI assistance; is it acceptable to cite it for this bound, given that Section 6 says its certificate was recomputed independently? Should the paragraph say more, or less, about the status of Kim's result?

Is the phrase "Without an input of this kind beyond |alpha| <= 1" exact, given that hypothesis (2.1) of Proposition 2.1 is on |alpha| <= beta <= 1?

## 4. Task C: regression

Does anything in the diff change a displayed formula, a constant, a statement or a proof? Are all cross-references and citations in the changed text correct? Is the new sentence of Section 6 accurate as a description of what was done?

## 5. Task D: is the change worth a version?

Both additions are remarks. Is either of them unnecessary or better left out, for a reader who is an analytic number theorist?

## Form of the answer

A list of findings, each with: the page and line or the quoted passage, what is wrong, the source you checked, and a proposed replacement. Mark each as an error (false or unsupported) or an imprecision or a matter of style. Say what you did not check.
