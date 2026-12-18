# Reviewer memo for "Simple zeros of Dirichlet L-functions to a prime modulus: Xu's local multiplicity test in the family" (working draft, 7 December 2026)

To accompany the files below when they are given to an external AI reviewer (ChatGPT 6 Pro, submitted by Claude through Fredrik's logged-in browser, on Fredrik's yes of 7 December 2026). The answer is saved verbatim as external-review/openai-report-paper2.md; its assessment goes to external-review/openai-critique-paper2.md.

Attached (folder external-review/paper2-review/):

1. xu-family.pdf (21 pages; the text under review; commit 8a9e523)
2. certificate.py (the script of Lemma 6.3; Python standard library only)
3. certificate.log (its output)
4. cgg-family.pdf (the author's earlier paper [P1], doi:10.5281/zenodo.24908201, 26 pages)

Not attached; use your own access to Y. Xu, arXiv:2611.34546, and to Conrey, Ghosh, Gonek, Proc. London Math. Soc. (3) 76 (1998) 497-522.

## Message sent with the files

You are a referee for a research article in analytic number theory. The attached PDF xu-family.pdf is a working draft. Its Theorem 1.1: for q prime, fixed A >= 1 and eps_0 > 0, uniformly for (log q)^{1/2+eps_0} <= T <= (log q)^A, at least c_2 - o(1) of the zeros of the q - 2 non-principal Dirichlet L-functions modulo q with ordinate in [-T, T], counted with multiplicity, are simple, where c_2 = 0.70736457689990... is the rational number Xu obtains for zeta under RH (arXiv:2611.34546, Theorem 4.5). It assumes GRH for Dirichlet L-functions, which holds by a Lean 4 proof (Corollary 1.2, Section 7). The proof transfers Xu's local multiplicity test to the family, on top of the mollified moments of the author's earlier paper cgg-family.pdf (attached, cited as [P1]; it proves 19/27). Readers of one model family (Claude) have checked each part against its sources; you are the first reader of another family. Please be critical: read it as new text and do not accept a step because it is written down.

Task A, the local inequality (Section 3). Check the explicit formula for L(s, chi) with a non-negative window (Proposition 3.1) and the inequality at a zero, Theorem 3.2, against Xu Lemma 3.1: the gamma factor for even and odd chi, the length q^psi of the witness and why psi < 1 is needed, the uniformity in chi and in the height, and the constraint at a multiple zero (Corollary 3.3) and its use with the weight (Lemma 3.4, Xu Lemma 4.1).

Task B, the moments of the witness (Section 2). Check Lemma 2.1 (the Fourier transform of the weight on a vertical line) and Lemma 2.2 (the first and second moments of the witness J over the family), including the prime-power terms and the contribution of the principal character.

Task C, the main term of the mixed moment (Section 4). The mixed moment of J with the mollified detector involves Dirichlet polynomials of total length q^{theta+psi} > q. Check the contour identity (Proposition 4.1) with the witness J(1-s, chi-bar), the prime powers (Lemma 4.2), the right line (Proposition 4.3), the left line (Lemma 4.4, Proposition 4.5), the residue (Lemmas 4.6, 4.7, Proposition 4.8) and Theorem 4.9, against Xu Section 4 and [P1] Proposition 2.4 and Section 4. Is the main term the one Xu has for zeta, with T/2pi replaced by the family's conductor scale?

Task D, the remainders (Section 5). Check the off-diagonal of the right line (Proposition 5.1), the non-principal characters (Lemmas 5.2, 5.3, Propositions 5.4, 5.5) and Theorem 5.6. Is each remainder o(1) uniformly in the stated range of T, and is every use of GRH one of the three forms listed in Section 2.1?

Task E, the certificate and the deduction (Section 6). Check Corollary 6.1, Theorem 6.2, Lemma 6.3 (including the algebra kappa = Delta/(1+Delta) and the sign conditions gap > 0, beta*_13 > 0), Lemma 6.4 and the passage to sharp counts (Theorem 6.5). Run certificate.py (it uses only the Python standard library, exact rationals) and check that it computes the matrices Lemma 6.3 describes, with Xu's definitions, and returns Xu's fraction 42877250366431111605585433888831/60615489899628230622489900636273. Does the deduction prove exactly what Theorem 1.1 states, including the lower bound on T and the counting with multiplicity?

Task F, context. Is Remark 1.3 accurate and fair (Hua-Yang, the author's short paper, Liu, Kim's ceiling, Xu Section 8.3, Chandee-Lee-Liu-Radziwill), with no overclaim of novelty? Is the Knausgard citation fair? Do you know of anything that anticipates the theorem? Is Section 7 an adequate account of how the paper was produced and checked? What would a referee for a journal in analytic number theory strike or ask to add?

Form of the answer. Answer in the chat itself; do not produce a separate typeset PDF or a downloadable file (a generated PDF loses mathematical symbols). Write mathematics in plain text (<=, >=, <<, alpha, theta) or in LaTeX. Give a list of findings, each with: the page and the label or the quoted passage, what is wrong, the source you checked, and a proposed replacement. Mark each as an error (false or unsupported), a gap (true but not proved in the text), an imprecision, or a matter of style. End with a short verdict and a list of what you did not check.
