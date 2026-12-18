# Reviewer memo for Version 2.6-draft (6 December 2026)

To accompany the files below when they are given to an external AI
reviewer (ChatGPT, submitted by Claude through Fredrik's logged-in
browser, on Fredrik's yes of 6 December 2026). The answer is saved
verbatim as external-review/openai-report-v26.md; its assessment goes
to external-review/openai-critique-v26.md.

Attached (folder external-review/v26-review/):

1. family-theorem-v2.6-draft.pdf (53 pages; the text under review;
   md5 c6fa32df...)
2. family-theorem-2.5.1-to-2.6.diff.txt (the complete difference of
   the LaTeX source between Version 2.5.1-draft, commit 56db7be, and
   the text under review; prose included; md5 5b025c31...)

## Message sent with the files

You are a referee for a research article in analytic number theory.
The attached PDF is Version 2.6-draft of "Two thirds of the zeros of
Dirichlet L-functions at polylogarithmic height are simple and on the
critical line, on average". Version 2.5 is public on Zenodo
(doi:10.5281/zenodo.24264790). An AI reviewer read the intermediate
Version 2.5.1-draft on 16 November 2026; everything that changed since
is in the attached diff. Nothing outside the diff has changed. Please
be critical: do not accept a change because it is there.

Task A, the explicit rate. The bandwidth parameter is now
lambda(q) = 1 - C loglog q / log q with a fixed C >= 2 + eps_0 (it was
1 - 1/loglog q), and Theorem 1.1, Corollary 1.2 and the
Montgomery-Taylor theorem (Appendix) now state the rate
2/3 - O(loglog q/log q + (log q)^(-eps_0)), and 5/6 - O(...) for the
distinct zeros. Follow every consumer of lambda(q) in the text: do the
admissibility conditions of Appendix "Admissibility conditions and
thresholds" (A1-A8) hold for this lambda(q), are the thresholds of
Table 2 consistent with them, and does the stated rate follow? Is the
lower bound C >= 2 + eps_0 what the proof needs, no more and no less?

Task B, certified values. Three values are now called certified by
interval arithmetic (Arb): the bound C_rho^2 = (2 e^(9/2)/I_b)^2 <=
6.56 * 10^8 (Section 5), and the values named in Appendix
"Admissibility conditions and thresholds". The certificates are not
attached. Check that each certified value is used only where the text
claims it, that no value still called numerical is used as if
certified, and that the inequalities have the right direction.

Task C, Remark 3.6 (Connes's spectral realisation, new). It claims an
identification with Connes, Selecta Math. 5 (1999), arXiv:math/9811068,
Section III, Theorem 1 and Corollary 2. Use your own access to that
paper. Is the identification correct and stated with the right
hypotheses (delta > 1, the trace form, multiplicities), and does the
remark claim more than it shows?

Task D, the correction batch. The diff contains about 25 corrections
from a hostile reading of the whole text (statements, proofs,
inconsistencies between sections, the citation of Hua-Yang's companion
paper arXiv:2609.27808, Lemmas 6.2 and 6.3). Read each changed passage
in context. Is each correction right, and did any of them make the
text worse or introduce an inconsistency with an unchanged passage?

Task E, currency. Since the text was last changed (23 November 2026)
the following became public: a Lean 4 proof of the Riemann hypothesis
and of GRH for Dirichlet L-functions (released 20 November 2026,
accepted by several independent proof checkers; A. Sutherland,
https://math.mit.edu/~drew/grh/); O. D'Souza's unweighted
moduli-averaged results (github.com/Oliverds321/simple-zeros, release
v1.0); the author's papers doi:10.5281/zenodo.24903044 (0.6792 simple
zeros for one prime modulus) and doi:10.5281/zenodo.24908201 (19/27
for one prime modulus at polylogarithmic height); Y. Xu,
arXiv:2611.34546 (0.7127 for zeta under RH). List every sentence of
the text that these make false, incomplete or misleading (for example
a statement that a result is conditional, or that a bound is the best
known), with a proposed replacement. Do not propose new mathematics.

Task F, anything new. Report any other error you find in the changed
passages, and any error elsewhere that bears on the main theorem.

Form of the answer. Answer in the chat itself; do not produce a
separate typeset PDF or a downloadable file (a generated PDF loses
mathematical symbols). Write mathematics in plain text (<=, >=, <<,
alpha, theta) or in LaTeX. Give a list of findings, each with: the
page and the label or the quoted passage, what is wrong, the source
you checked, and a proposed replacement. Mark each as an error (false
or unsupported), a gap (true but not proved in the text), an
imprecision, or a matter of style. End with a short verdict and a list
of what you did not check.
