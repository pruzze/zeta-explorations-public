# Reviewer memo, round 2: "Simple zeros of Dirichlet L-functions to a prime modulus at polylogarithmic height: the Conrey-Ghosh-Gonek bound" (revised draft, 6 December 2026)

To accompany the files below when they are given to an external AI reviewer. Written by Claude for Fredrik; the assessment of the review that comes back goes to after-grh/paper1/openai-critique-paper1-round2.md.

Attached (folder external-review/paper1-review-round2/):

1. cgg-family-revised.pdf (26 pages; the text under review)
2. cgg-family-reviewed.pdf (26 pages; the version you reviewed in round 1)
3. reviewed-to-revised.diff.txt (the complete difference between the two LaTeX sources; nothing outside it changed)

Not attached; use your own access to Conrey, Ghosh, Gonek, Proc. London Math. Soc. (3) 76 (1998) 497-522, and to Bui, Heath-Brown, arXiv:1302.5018.

## 1. What this is

In round 1 you reviewed the earlier draft and recommended, as the last step of your order of revision, "another independent review focused specifically on the repaired contour arguments". This is that review. Your round-1 findings 1, 3 and 8 were accepted and repaired, and several smaller ones applied; your finding 2 (the three-circles argument in Lemma 4.6) was not accepted, because the text has centre 1 + eps/2 and radii eps/4 <= r_2 <= 1/2, while the report read 1 + 2 eps and 4 eps (the inline fractions); the proof is unchanged except that the fractions are now written with slashes and the half-planes of the two circles are stated. Please check that decision too.

Numbering: Section 1 now has Corollary 1.2, so the former Remark 1.2 is Remark 1.3. All other numbers are as in round 1.

## 2. Task A: Lemma 4.15 (the principal discrete moment)

The proof now moves the w'-line to Re w' = -1/20, treats the residue at w' = 0 as a function of w with poles only at w = 0 and w = x, and in the remaining integral moves the w-line to Re w = -1/20, crossing w = 0, w = x and the pole w = -w' of zeta(1 + w + w'). It bounds the residue at w = -w' by O(q L^{2-i}). Is the contour argument complete and correct, including what is crossed, the analyticity of the Euler product A^(2) where it is used, the horizontal limits, and the power of L? Does the statement of Lemma 4.15 follow, and hence Theorem 4.17?

## 3. Task B: Lemma 5.5(a) and Theorem 5.6

Lemma 5.5(a): the residue at z = -w is now shown to be O((log y)^{-2}) by the vanishing of the residue of the leading model and B - 1 = O(r). Correct?

Theorem 5.6: the diagonal now restores the terms with q | l (which vanish) with an explicit bound O(y) after the factor (q-1)/2, instead of inserting the factor (1 - q^{-z}); and the end of the proof states that the identity holds on the whole polydisc by continuity and that the remainder is holomorphic. Is this a correct alternative to your proposed zeta_q repair, and is the error term of Theorem 5.6 unchanged?

## 4. Task C: the other changes

- Lemma 6.6: proved by Cauchy's inequality, with the closed form C_s(theta, P_theta) = 1 - (1 + theta)^{-3} (your round-1 suggestion).
- Theorem 1.1 and Theorem 6.7 now assume GRH for Dirichlet L-functions (defined after Theorem 1.1 for primitive characters, modulus 1 included); Corollary 1.2 removes the hypothesis by the Lean theorem of Section 7 (your round-1 suggestion). Is the logic right, and are the three cases listed after Theorem 1.1 exactly what the proof uses?
- Section 1: the height range of Theorem 5.6 (asymptotic for |t| <= q^{1 - 2 theta - eps}); Remark 1.3: Liu's hypothesis, Dickinson (arXiv:2211.06264), Xu's 0.7127406684 for zeta.
- Section 7, condensed; the detailed record is in the project repository.

## 5. Task D: anything new

Read the revised text as a whole for anything wrong that round 1 did not catch. Do not repeat round-1 findings that the diff resolves.

## Form of the answer

Answer in the chat itself; do not produce a separate typeset PDF (in round 1 a generated PDF lost mathematical symbols, shown as "?", and differed from the answer in the chat). Write mathematics in plain text (<=, >=, <<, alpha, theta) or in LaTeX. A list of findings, each with: the page and the label or the quoted passage, what is wrong, the source you checked, and a proposed replacement. Mark each as an error (false or unsupported), a gap (true but not proved in the text), an imprecision, or a matter of style. Say what you did not check.
