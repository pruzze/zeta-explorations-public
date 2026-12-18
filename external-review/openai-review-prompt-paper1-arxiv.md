# Reviewer memo for the arXiv edition of paper 1 (7 December 2026)

To accompany the file below when it is given to an external AI reviewer (ChatGPT 6 Pro, submitted by Claude through Fredrik's logged-in browser; the plan approved by Fredrik on 7 December 2026, "Ja, bra plan!", includes this review before the endorsement letter). The answer is saved verbatim as external-review/openai-report-paper1-arxiv.md; its assessment goes to external-review/openai-critique-paper1-arxiv.md.

Attached (folder external-review/paper1-arxiv-review/):

1. cgg-family-arxiv.pdf (32 pages; commit 8399d8e; md5 4c4fe518d17be74983d1e0bbeadf7159)

## Message sent with the file

You are a referee for a research article in analytic number theory, and in addition an arXiv moderator for math.NT. The attached PDF cgg-family-arxiv.pdf is the edition of a paper intended for arXiv. Its mathematics was released earlier on Zenodo (doi:10.5281/zenodo.24942381, version 2, 39 pages), where it was organised as a proof of a weaker theorem followed by a section of replacements; a review of that version by ChatGPT 6 Pro found no fatal error. This edition proves the main result directly: Theorem 1.1, under GRH for Dirichlet L-functions, at least 19/27 - o(1) of the zeros of the q - 2 non-principal L(s, chi) modulo a prime q with |gamma| <= T, counted with multiplicity, are simple, uniformly for T_0 <= T <= (log q)^A. Remark 1.2 states that the hypothesis is a Lean 4 theorem. Corollary 1.3 (distinct zeros) and Proposition 8.1 (at least 6/7 - O((log q)^{-1/2}) of the characters have ord_{s=1/2} L(s, chi) <= 1) complete it. Readers of one model family (Claude) have checked the reorganisation; you are the first reader of another family of this edition. Please be critical.

Task A, the reorganisation. The merge changed some arguments: the line of integration is Re s = 3/2 throughout (the strip -1/2 <= Re s <= 3/2, Lemma 2.1, the horizontal segments in Proposition 2.4, every later use of that line); the holomorphy at s = 1 in Proposition 2.4 by pole orders; the congruence classes n = jq +- 1 in Lemma 7.1; the constants of Section 3 written as <<, with K <= q^{7/omega^2}; omega = max(3, log L) fixed; Lemma 4.15 (the residue at w = -w'); the residue table of Proposition 4.16; Lemmas 4.7 and 4.11 by citation of Titchmarsh, used uniformly in the conductor K; Lemma 5.2; Section 6 (the zero counts from the explicit formula). Is each step right, and does every result keep the hypotheses it uses (sigma -> 0, T bounded below only by T_0)?

Task B, the end of the proof (Section 7). Does it give exactly Theorem 1.1, with the stated dependence of o(1), and the value 19/27 (lambda = 57/64)?

Task C, Section 8. Check Proposition 8.1 and Lemma 8.2: the variance bound proved in the text (orthogonality, the diagonal, the pairs n n-bar = 1 mod q including prime powers), the use of the explicit formula for the Fejer function, Cantelli at the exact mean.

Task D, as a referee. What would you strike or ask to add? Is the level uniform; are standard steps cited rather than proved; is Remark 1.4 a fair account of related work (Hua-Yang, the modulus-averaged results with CLLR's weight, Wu, Kim, BPRZ, Dickinson)?

Task E, as an arXiv moderator for math.NT. Would you accept this submission in math.NT as it stands, or reclassify it (math.GM) or put it on hold? Consider: the author is an independent researcher with no arXiv record; the paper discloses that its mathematics and text were produced with an AI system under the author's direction (title-page footnote and closing note); the hypothesis is stated as GRH, and Remark 1.2 says GRH is a theorem of a Lean 4 development released in November 2026 and accepted by independent proof checkers; some references are Zenodo deposits. Name every feature that would weigh against acceptance and the smallest change that would remove it.

Form of the answer. Answer in the chat itself; do not produce a separate typeset PDF or a downloadable file. Write mathematics in plain text or LaTeX. Give a list of findings, each with: the page and the label or the quoted passage, what is wrong, the source you checked, and a proposed replacement; mark each as an error, a gap, an imprecision or a matter of style. End with a short verdict as referee, a separate verdict as moderator, and a list of what you did not check.
