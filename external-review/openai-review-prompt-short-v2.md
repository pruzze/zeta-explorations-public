# Reviewer memo for version 2 of "Simple zeros in the family of Dirichlet L-functions to a prime modulus" (29 November 2026)

To accompany the files below when they are given to an external AI reviewer. Written by Claude for Fredrik; the assessment of the review that comes back goes to after-grh/paper/openai-critique-short-v2.md.

Attached:

1. grh-family-simple-zeros-v2-draft.pdf (13 pages; the text under review)
2. grh-family-simple-zeros-v1-deposited.pdf (13 pages; version 1 as deposited, doi:10.5281/zenodo.24465531)
3. v1-to-v2.diff.txt (the complete difference between the two LaTeX sources; nothing outside it changed)

## 1. What this is

Version 1 proved, under the generalised Riemann hypothesis GRH(q) for the non-principal characters modulo a prime q, that N* <= (c_0 + O(E)) N with c_0 = 1.3207644..., hence at least 0.679235 - O(E) of the zeros are simple and 0.839617 - O(E) distinct. Version 2 changes one thing: the status of GRH(q). A Lean 4 development released on 20 November 2026 proves GRH for all Dirichlet L-functions; its checks are reported as finished by A. Sutherland (https://math.mit.edu/~drew/grh/). Version 2 states Theorem 1.1 for every prime q >= 3, drops "under GRH" from the title, and says in Section 1 and in a new paragraph of Section 6 how the theorem depends on the Lean theorem. The proofs are not meant to change. The diff is complete.

Read the changed text as new text, against its sources, not as confirmed corrections. Two readers of one model family (Claude) have read it; you are the first of another.

## 2. Task A: the logical status

Is the status of Theorem 1.1 and Corollary 1.2 stated correctly and exactly once: proved in the paper for every prime q satisfying GRH(q), and for every prime q >= 3 resting in addition on the Lean theorem? Does any sentence of the PDF still say or imply that the result is conditional, or, conversely, claim more than that (for example that the paper proves GRH(q), or that its proof is complete without the Lean theorem)? Check the abstract, the title, Section 1 (including the sentence listing what is quoted and what is proved below), Remarks 1.3 and 1.4, the proof of Theorem 1.1 in Section 5, Remark 5.1, and Section 6.

Is it good practice, for a paper of this kind, to state the theorem without the hypothesis in this way, or should the hypothesis stay in the statement? Give your reasons; a recommendation either way is welcome.

## 3. Task B: the facts about the Lean theorem

Check against the sources:

- The statement of the Lean theorem LFunction_eq_zero_re as given in Section 6 (https://math.mit.edu/~drew/grh/, "What was verified").
- That Mathlib's DirichletCharacter.LFunction is, for a non-principal character, the usual L(s, chi) (https://github.com/leanprover-community/mathlib4, Mathlib/NumberTheory/LSeries/DirichletContinuation.lean), and that "with M = q the theorem implies GRH(q)" is right against the paper's definition of GRH(q) in Section 1.
- What Sutherland reports about the comparison with the challenge file, the axioms and the checkers, for the release and for the shorter development (https://math.mit.edu/~drew/shortgrh/, github.com/lsernau/grh-lean).
- The two written accounts cited (Hexagon 2611.01218 and 2611.01236): titles, authors, dates, and that neither is refereed.

## 4. Task C: comparison with other results

Remark 1.3(c) compares Theorem 1.1 with the unconditional results of Hua and Yang (arXiv:2608.16034, arXiv:2609.27808) for the same family. Is the comparison still correct now that Theorem 1.1 has no hypothesis? Is anything else in Remark 1.3 made inaccurate by the change?

## 5. Task D: regression

Does anything in the diff change a displayed formula, a constant, or a statement other than the removal of "satisfying GRH(q)" from Theorem 1.1? Are all cross-references and citations in the changed text correct?

## Form of the answer

A list of findings, each with: the page and line or the quoted passage, what is wrong, the source you checked, and a proposed replacement. Mark each as an error (false or unsupported) or an imprecision or a matter of style. Say what you did not check.
