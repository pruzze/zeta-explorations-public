# Reviewer memo for "Simple zeros of Dirichlet L-functions to a prime modulus at polylogarithmic height: the Conrey-Ghosh-Gonek bound" (draft, 6 December 2026)

To accompany the files below when they are given to an external AI reviewer. Written by Claude for Fredrik; the assessment of the review that comes back goes to after-grh/paper1/openai-critique-paper1.md.

Attached (folder external-review/paper1-review/):

1. cgg-family.pdf (26 pages; the text under review)

Not attached; use your own access to Conrey, Ghosh, Gonek, Proc. London Math. Soc. (3) 76 (1998) 497-522, and to Bui, Heath-Brown, arXiv:1302.5018.

## 1. What this is

Theorem 1.1: for q prime, fixed A >= 1 and eps_0 > 0, uniformly for (log q)^{1/2+eps_0} <= T <= (log q)^A, at least 19/27 - o(1) of the zeros of the q - 2 non-principal Dirichlet L-functions modulo q with ordinate in [-T, T], counted with multiplicity, are simple. The proof transfers the mollifier argument of Conrey-Ghosh-Gonek (19/27 for zeta under RH and the generalised Lindelof hypothesis), as completed by Bui-Heath-Brown, to the average over chi mod q, with smooth weights in the height in place of the sharp contour, mollifier length y = q^theta for every fixed theta < 1/2, and GRH for Dirichlet L-functions, which holds by a Lean 4 proof (Section 7). The constant exceeds the bound 0.67990 that C. Kim proved for the pair-correlation linear-programming method in this setting.

Two readers of one model family (Claude) have checked each part against its sources, and one has read the whole draft; you are the first reader of another family. Read the text as new text.

## 2. Task A: the reduction (Sections 2 and 6)

Is the contour identity (Proposition 2.4) correct, including the residues at s = 0 and s = 1 (Remark 2.5: the claim that one residue term vanishes identically for every character), and the use of an entire weight on two vertical lines instead of a rectangle? Does the deduction of Theorem 1.1 from the two moment asymptotics (Theorem 6.2, the zero count of Proposition 6.3, the Cauchy-Schwarz step of Lemma 6.4 with multiplicities, the passage from the weight to the sharp count over [-T, T] in Theorem 6.7 and Remark 6.8) prove exactly what Theorem 1.1 states, including the lower bound on T?

## 3. Task B: the kernels and the discrete sums (Sections 3 and 4)

The average over chi turns the root number into an additive character e(nk-bar/q), and reciprocity into e(-nq-bar/k) with k <= y. Check Lemmas B, C and the exact formula (Proposition 4.3). Check the Mellin bound for the kernels (Theorem 3.5), on which every contour shift depends, and the requirement sigma >= 1. Check the non-principal part: the decomposition into characters psi mod K following CGG (5.6)-(5.15), the GRH bounds for the twisted Dirichlet series and the mollifier partial sums (Theorem 4.8), and the claim that no theta < 1/2 is lost. Check the principal part: the reduction to a residue at s = 1, the Euler product, and the main terms (Theorem 4.17) against Bui-Heath-Brown (4)-(5) and CGG pp. 518, 521, with T/2pi replaced by (q - 1) m(w) and log(T/2pi) by L.

## 4. Task C: the continuous sums (Section 5)

The mollified twisted second moment with shifts is derived from the approximate functional equation, orthogonality by parity and a counting lemma (Lemma 5.4) for the off-diagonal classes mh = +-nk mod q, without Conrey's 1983 formula. Is the off-diagonal bound correct and uniform in |t| <= (log q)^A? Are the diagonal residues, the mollifier sum under RH for zeta, the derivatives in the shifts and the final constants of Theorems 5.6 and 5.9 correct (CGG (3.26)-(3.27))?

## 5. Task D: the constant

Check the chain from the coefficients of the two moments to lambda(theta, P), the optimisation over P (Lemma 6.6) and the value 19/27 at theta -> 1/2.

## 6. Task E: context and presentation

Is Remark 1.2 (related results: T. Z. Liu, Hexagon 2611.00509; Hua-Yang; Wu; the results averaged over moduli by Chandee-Lee-Liu-Radziwill, Sono, Chirre-Goncalves-de Laat, Johns, D'Souza; Kim's ceiling) accurate and fair, with no overclaim of novelty? Is anything known that anticipates the theorem? Are the three forms of GRH listed in Section 1 the only ones used, and does the Lean theorem quoted in Section 7 give each of them? Is Section 7 an adequate account of how the paper was produced and checked? What would a referee for a journal in analytic number theory strike or ask to add?

## Form of the answer

A list of findings, each with: the page and the label or the quoted passage, what is wrong, the source you checked, and a proposed replacement. Mark each as an error (false or unsupported), a gap (true but not proved in the text), an imprecision, or a matter of style. Say what you did not check.
