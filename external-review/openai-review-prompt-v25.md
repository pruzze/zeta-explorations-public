# Reviewer memo for Version 2.5-draft (15 November 2026, build id pending)

To accompany family-theorem-v2.5-draft.pdf when it is given to an
external AI reviewer. Written by Claude for Fredrik; the assessment of
the review that comes back goes to openai-critique-v25.md. This memo
is self-contained: the memos for 2.4.6 and 2.4.7 are superseded, and
Section 3 of the 2.4.6 memo carried an error about Hua and Yang's
method (corrected there on 7 September).

Attached with the manuscript, so that every claim about another paper
can be checked against that paper and not from memory:

- hua-yang-2608.16034.pdf (version 1, 17 August 2026)
- hua-yang-2608.16034v2.pdf (version 2, 24 August 2026)
- hua-yang-2609.27808v1.pdf (their second paper on the family)
- johns-dirichlet-critical-zeros-42c1fda.pdf (N. Johns,
  doi:10.5281/zenodo.23070759, the paper at commit 42c1fda of
  github.com/nic410/dirichlet-critical-zeros)

## 1. What you are reviewing

A 49-page manuscript. Part I (Sections 1–7, Appendices A–E): for a
prime modulus q and the window (T, 2T] with T = (log q)^{2+ε},
averaged over the non-principal characters mod q, at least
2/3 − O(1/log log q) of the zeros are simple and on the critical
line, at least 5/6 − O(1/log log q) are distinct; explicit constants
and thresholds. Part II (Sections 9–10): a conditional counterpart at
bandwidth between one and two for a conductor-averaged family
(Theorem S, under a zero-free-strip hypothesis). Zenodo concept DOI
10.5281/zenodo.21980224; first deposit 17 August 2026. Nothing in it
has been refereed by a human expert.

Version 2.5 changes no theorem or lemma statement, no display of
Part I, no constant and no proof against Version 2.4.8. It records
three developments in the literature. All of its new text is
therefore about other people's papers, and that is what we ask you to
read.

## 2. What changed

From 2.4.7 (the last version an external reviewer saw) to 2.4.8, 6–7
September: the congruence term of the explicit error budget in
Section 1 was corrected to the scale of the certificate (it had been
printed a factor a²L² too large since 2.4.5; the crossover moduli
were removed; Table 2 is unchanged); Appendix B.6's envelope is the
source's four-fold minimum; Lemma 3.2's statement carries the
distinct-zero inequality; the description of Hua and Yang's prime
side was corrected.

From 2.4.8 to 2.5, 15 November, by location:

- Abstract: the two Hua–Yang papers with their dates; one clause on
  Johns.
- Introduction: the paragraph on adjacent results (Hua–Yang rewritten;
  a clause on Johns) and one sentence in the Part II paragraph.
- Section 2: a note dated 15 November 2026, two paragraphs (the
  second Hua–Yang paper; Johns).
- Section 7, last paragraph: one clause.
- Section 9: one sentence removed after the paragraph on Remark 7.2
  of Alpöge–Furman; a paragraph dated 15 November 2026 with one new
  display.
- Bibliography: two entries.

## 3. What we want read this time: every sentence about another paper, at its source

Three errors of exactly this kind were found in drafts of this batch
by our own verification, each one a statement that agreed with an
abstract or with an earlier note of ours and disagreed with the
section of the source that does the work. Assume that more remain.
For each sentence of the new text, find the theorem, lemma, remark or
equation in the attached PDF that supports it, and report every
sentence for which you cannot.

(a) Hua–Yang, arXiv:2608.16034, version 1 against version 2. What the
    text attributes to each version: the height range of each; which
    of compression, character orthogonality below the modulus, the
    argument of (7.9)–(7.10), the rank–trace inequality, the
    variational step, Selberg's estimate and the Hiary–Zhao
    zero-density estimate is present in which version; what lowers
    the height floor in version 2; whether version 2 contains
    Theorem 1.1 of this manuscript as a statement.

(b) Hua–Yang, arXiv:2609.27808. The hypotheses of its Theorem 2.2 and
    Corollary 2.3 as Section 2 gives them; Remark 2.4; the method as
    the paper describes it; whether it uses a zero-density input;
    what the proof of its Lemma 6.1 uses; what it cites for
    polylogarithmic height, and that it does not cite this deposit.

(c) The dates. arXiv:2608.16034v1 is stamped 17 August 2026,
    03:01 UTC; our first Zenodo deposit followed on the same day
    (about 13:50 UTC by our log; the PDFs cannot show this, the
    Zenodo record can); arXiv:2609.27808v1 carries the date 18 August
    2026 under a September identifier; version 2 of 2608.16034 is of
    24 August. Is the order of events stated correctly and completely
    in the abstract, the Introduction and Section 2?

(d) Johns. The family and the weights; the statements quoted from his
    Theorems 1.1, 1.2, 1.4 and Corollary 1.5 with their quantifiers
    and height ranges; every constant printed in Section 9 (0.9322,
    1.2688 and 0.8859, 4.175 and 0.7382, 5.5657 and 0.7224); the
    three steps of his route as Section 9 describes them, with the
    pointers to his Lemmas 5.6, 5.7 and 6.22 and Propositions 6.21
    and 6.24; for which form, and on which vectors, he proves a
    constant tending to 1; what his Section 8.6 says about Remark 7.2
    of Alpöge–Furman; what his AI-use statement says; which of his
    theorems the paper says are formalized in Lean.

(e) The one new display, in Section 9: the extremal problem written
    there, the claim that the constant profile evaluates it to
    H₂(λ) = 1 − 1/(3λ²) at F = min(β, 1), and the claim that the
    majorant with C = 1 raises 11/12 to 0.9322. Is the display
    Johns's problem as he states it, and is the relation to this
    manuscript's closed form correct?

(f) The sentence removed from Section 9 ("If the remark's omitted
    details hold, that family admits an unconditional completion
    without zero-free-strip input, at the price of the constant") and
    its replacement. Is anything true lost, and is anything in the
    replacement stronger than Johns's paper supports?

## 4. Positioning: three questions

1. Would Hua and Yang accept, as fair and complete, each sentence the
   manuscript now writes about their two papers and about the order
   of events? The text claims independence only for the proof at
   polylogarithmic height and says that their version 1 came first.
   Name any sentence that still over-claims, and any that under-claims.

2. Would Johns accept each sentence about his paper? Does any sentence
   of Sections 9–10 still read as an open problem or a live programme
   that his result has overtaken? Theorem S is kept, as a conditional
   statement for a different weight; is that said clearly enough?

3. The next edition is Part I alone, for arXiv (math.NT). Its main
   statement is contained in two Hua–Yang papers with a better
   constant. State in one paragraph what a specialist would accept as
   the contribution of such a paper, and what in the present abstract
   and Introduction would have to change for it.

## 5. Reading conventions

- Alpöge–Furman, arXiv:2608.13637, is released on arXiv, not
  published. Its version 2 (19 August 2026) adds Remark 7.2, stated
  without proof.
- Check the arXiv listings before asserting a new version of any of
  these papers. The text was written against versions 1 and 2 of
  2608.16034 and version 1 of 2609.27808.
- When an identity in extracted text looks false, check the rendered
  PDF before reporting it.
- The build id on the title page and in the provenance note reads
  "@@BUILD@@": it is set at the release commit. Not a finding.

## 6. Known and queued, no need to repeat

The Part I/II split (it is the arXiv edition; question 3 above); the
bibliography pass for inline journal references; the
repository-proved statements of Sections 9–10; the theorem hierarchy
(whether the Montgomery–Taylor theorem of Appendix D should be the
main theorem); statement-level edits reserved for the restructured
paper; the length of Section 8; the version label. The proofs inside
the three attached papers are outside this review, as they were
outside ours: the manuscript reports what they state.

## 7. Report format

One entry per finding: severity (FATAL = a false assertion; SERIOUS =
a gap, a lost fact or an unfair attribution; MINOR = a local defect;
TASTE), the section, the quoted text, what is wrong with a page or
equation reference into the attached PDF, and a proposed replacement.
A summary at the end: counts per severity, the three worst items, and
your answers to the three questions of Section 4. If you also read
Part I again, mark those findings separately; Part I's mathematics is
unchanged since 2.4.8, and the congruence term of Section 1 with
condition A8 is the one piece no external reviewer has seen.
