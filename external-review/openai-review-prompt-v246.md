# Reviewer memo for Version 2.4.6-draft (6 September 2026, build 6f9a684)

To accompany family-theorem-v2.4.6.pdf when it is given to an external
AI reviewer. Written by Claude for Fredrik; the assessment of the
review that comes back goes to openai-critique-v246.md.

## 1. What you are reviewing

A 46-page manuscript: the family-averaged two-thirds theorem for
Dirichlet L-functions at polylogarithmic height. Prime modulus q,
window (T, 2T] with T = (log q)^{2+ε}, average over the non-principal
characters mod q. Deposited under the Zenodo concept DOI
10.5281/zenodo.21980224; first deposit 17 August 2026. This edition
follows a four-phase internal audit and three hostile referee
readings. Nothing in it has been refereed by a human expert.

## 2. Part I and Part II: how we think about them

Part I is Sections 1–7 with Appendices A–E: the unconditional
theorem at bandwidth below one (X = e^{λl} < q/2). At least
2/3 − O(1/log log q) of the zeros in the window are simple and on the
critical line, at least 5/6 − O(1/log log q) are distinct. The method
is the inertia method of Alpöge and Furman for ζ, adapted to the
character family; the prime side is character orthogonality and
congruence counting; the constants and thresholds are explicit
(Appendix E); finite and combinatorial components are formalized in
Lean 4 (Appendix A.5: 163 theorem declarations, one intentional
sorry for the main-theorem specification; the involution step of
Lemma 4.4 is not formalized).

Part II is Sections 9–10: the family window at bandwidth between one
and two, conditional. Section 9 is an outlook. The rank–trace
inequality evaluates in closed form to H₂(λ) = 1 − 1/(3λ²), the
Özlük–CLLR function, obtained here from Sylvester inertia without
GRH, under a named prime-side hypothesis P(λ). Section 10 states one
conditional theorem (Theorem S) under a zero-free-strip hypothesis
ZFS(λ, δ, B). Parts of those proofs live in repository notes, not in
the paper. We know this is a referee-level exposure for a journal;
the 2.4.6 referees flagged it, and it is queued.

The decision so far: the paper is not split in this version, on
purpose. Two candidate targets exist for the next paper. (A) The same
theorem as an independent, self-contained proof with a uniformity
proposition, with Part II and the threshold audit split off. (B) A
structural paper (height floor, Carleman attainment, function-field
obstruction) with the polylogarithmic proof as the worked
application. That choice is open. "Split the paper" is therefore a
known recommendation. What would help is a judgement on two
questions: does the conditional material, packaged as it is (an
outlook and one conditional theorem, labelled as such), harm the
credibility of Part I; and does any sentence of Sections 9–10 make a
claim that is not clearly marked conditional?

## 3. Hua–Yang version 2: the facts and our position

Facts, checked against the arXiv PDFs. Hua and Yang, arXiv:2608.16034:
version 1 on 17 August 2026 (the same day as our first deposit),
titled "... at mesoscopic shrinking height"; version 2 on 24 August
2026 extends their height range to (log Q)^{1+η}/Q ≤ T ≤ Q^{A₀} with
Q = log q, which contains our window. Their theorem reaches the
Montgomery–Taylor constant 0.6725... by a different prime side
(Selberg's family-averaged argument estimate and a zero-density
deletion in place of congruence counting), so their statement contains
the statement of our Theorem 1.1. Their introduction cites our deposit
for the polylogarithmic-height case; their acknowledgements say that
questions from our correspondence prompted the re-examination of
uniformity that produced the extension. There is no version 3 (arXiv
lists v1 and v2 as of 5 September 2026).

Our position, as printed in the abstract, the Introduction and
Section 2: the contribution is an independent proof by a different
method, deposited before the Hua–Yang extension. The constant is
weaker (2/3 against 0.6725) and the text says so. We do not claim
priority for the statement in the extended range. A companion note
(doi:10.5281/zenodo.22096771, 25 August 2026) lowers their height
floor further by a window-class replacement and was under their
independent check when deposited.

Alpöge and Furman, arXiv:2608.13637 (AF26), version 2 of 19 August
2026, adds Remark 7.2: a conductor-averaged family variant (q ≤ Q,
weights (1 − q/Q)², bandwidth 3/2, proportions ≥ 0.811 and ≥ 0.905),
stated without proof and outside their Lean formalisation. That
family is not ours (fixed prime modulus). Section 2 and the source
notes record it. The previous review of 2.4.5 missed this remark and
reported a Hua–Yang version 3 that does not exist; please check the
arXiv listings before asserting a new version of either paper.

What would help: is the relation to Hua–Yang stated with the right
weight, neither over- nor under-claiming, in the abstract (one
sentence), the Introduction (one paragraph) and Section 2 (the dated
note)? Is "independent proof" the right description, given that their
theorem contains ours as a statement?

## 4. Reading conventions

- AF26 is released on arXiv, not published. The source preprint of
  10 August 2026 (Claude/Anthropic, cited as [paper]) is cited only for
  four items absent from AF26; the renumbering table is in the notes
  at the end. Two AF26 statements, its Propositions 5.2 and 5.5, carry
  known errata and are consumed at proof level only (Appendix B.6,
  B.7).
- Changes since 2.4.5: Lemma 4.4 is proved by an involution argument
  with the bound 4πbL(L+2) (the threshold q₀(0.5) moves from 10^3357
  to 10^362); the former Table 3 and the items (G1)–(G3) are now
  Propositions 5.1 and 7.1–7.3 with proofs; the admissibility audit is
  Appendix E; the explicit error display of Section 1 carries the
  remainder O(1/log q) (the 1/L taper terms; Theorem 1.1 unaffected);
  the prose was restyled to about 17 words per sentence.

## 5. What we would like from this review, in priority order

(a) Mathematical errors in Part I. In particular: Lemma 4.4's
involution proof (Section 4); Propositions 5.1 and 7.1–7.3, new in
this version; the explicit error display of Section 1 and its
remainder; Corollary 1.2's aggregation; the uniformity-in-T paragraph
of Appendix E.

(b) Anything a journal referee would return in Part I: an undefined
symbol, a forward reference, a claim without a home, a step that
cites the source paper for something the source paper does not
contain.

(c) The two positioning questions in Sections 2 and 3 of this memo.

Known and queued, no need to repeat: the Part I/II split; a
bibliography pass for the inline journal references in Appendices B–C
and Section 3; the repository-proved statements of Sections 9–10; a
list of statement-level edits (theorem titles, sentence splits inside
statements) reserved for the restructured paper.

## 6. Report format

One entry per finding: severity (FATAL = a false assertion; SERIOUS =
a gap or a lost fact; MINOR = a local defect; TASTE), the section or
line, the quoted text, what is wrong, and a proposed replacement.
Claims about Hua–Yang or Alpöge–Furman are checked against the arXiv
PDFs, not from memory. A summary at the end: counts per severity, the
three worst items, and one paragraph on whether Part I would survive a
specialist referee.

**Correction (7 September 2026).** Section 3 of this memo, and the
2.4.6/2.4.7 texts it described, said that Hua and Yang's prime side
"proceeds by different means (Selberg's family-averaged argument
estimate and a zero-density deletion in place of congruence counting)".
That is wrong. Their Section 7 evaluates the family second moment by
exact character orthogonality below the modulus and bounds the class
nm ≡ 1 (mod q) by the partial-permutation Cauchy–Schwarz argument of
their (7.9)–(7.10), which is the involution argument of Lemma 4.4;
Selberg and Hiary–Zhao enter their counting denominator and good–bad
decomposition. Corrected in 2.4.8 (abstract, Introduction, Section 2,
Remark 4.5(iii)); found by the cold referee reading audit-247/COLD-READ.md.
