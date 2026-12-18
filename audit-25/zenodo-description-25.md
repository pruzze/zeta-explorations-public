# Draft: Zenodo description for the 2.5 deposit

Status: DRAFT for Fredrik. The record's current description is that of
2.4.1-draft (23 August 2026); nothing between 2.4.2 and 2.4.8 was
deposited, so the paragraph below has to cover everything since
2.4.1. It supersedes `audit-242/zenodo-description-248.md`, whose
sentence on the congruence term predates the correction of 2.4.8.
Flow as before: Claude prepends the paragraph and replaces the Lean
and Files sentences in Chrome; Fredrik drags the tarball and clicks
Publish; STAGING FREEZE announced first. The build id is set at the
build-id bump.

## Prepend paragraph

Version 2.5-draft (16 November 2026, build 73dc454). This edition
makes public the corrections of a four-phase audit and of four
end-to-end chain audits of the text (repository, audit-242/ and
audit-247/), and it records three developments. (1) Hua and Yang prove
the Montgomery–Taylor constant 0.6725… for this family at every height
(log q)^A, A > 1, in arXiv:2609.27808 (arXiv date 18 August 2026) and
in version 2 of arXiv:2608.16034 (24 August 2026), by the same
architecture; the statement of Theorem 1.1 follows from either. The
first version of arXiv:2608.16034, at shrinking height, appeared on
17 August 2026; the first deposit of this record, with an
independently developed proof at polylogarithmic height, followed
later on the same day.
Their version 2 cites this deposit. (2) Alpöge and
Furman's version 2 (19 August) adds a conductor-averaged family
remark at polylogarithmic height, stated without proof. (3) N. Johns
(doi:10.5281/zenodo.23070759, 30 September 2026) proves unconditional
bounds, 0.9322 − ε at suitable weights, for a weighted
conductor-averaged family; the conditional Part II of this manuscript
(Theorem S, under a zero-free-strip hypothesis) is therefore no longer
the strongest statement available for families of that kind. An
independent rebuild and audit of the Lean formalization of Johns's two
headline theorems is in the repository (johns-assessment/). Changes to
Part I since 2.4.1: Lemma 4.4 bounds the congruence classes
mn ≡ ±1 (mod q) by 4πbL(L+2), uniformly in T, by the involution
argument that is (7.9)–(7.10) of Hua and Yang (arXiv:2608.16034, both
versions; it entered this manuscript on 5 September); on the
scale of the certificate the term is of order (log q)^{−3−ε₀}, the
explicit error of Theorem 1.1 is the buffer term 6D₀/T, and the
threshold q₀(0.5) moves from 10^{3357} to 10^{362} (q₀(1) = 10^{170}
and q₀(2) = 10^{78} are unchanged). Lemma 3.4 carries the hypothesis
1 ≤ D₀ ≤ T/4 that its proof uses; Lemma 4.4 carries q prime and
X < q/2; the distinct-zero bound is derived from the inequality proved
with Lemma 3.2; every external citation is verified at its source and
every printed constant is recomputed by independent code. The
uniformity facts and the three uniform transfers are Propositions 5.1
and 7.1–7.3 with proofs; the admissibility audit is Appendix E. The
running prose was rewritten in a terse register with the mathematics
frozen mechanically at each step.

## Replacement for the Lean sentence

163 theorem declarations in the project's own Lean 4 files are
machine-checked, all in the build (one intentional sorry: the
main-theorem specification); a further 1063 declarations are vendored
from the source paper's formalisation and PrimeNumberTheoremAnd. The
analytic argument as a whole is not formally verified.

## Files paragraph

Files: family-theorem-v2.5.pdf (the manuscript, 49 pp.);
review-package-v2.5.pdf (the reviewer's package, mirrored statements,
21 pp.); zeta-explorations-snapshot-76b9a9d.tar.gz (the repository at
the deposit commit, with audit-242/, audit-247/, audit-25/,
johns-assessment/ and the Lean project; third-party PDFs and the
correspondence files are not included).

## Also at deposit time

- Record title: update to the manuscript's current title (PLAN-HUMAN
  item of 18 August, still open on the record).
- Related works: keep "References" 10.5281/zenodo.22096771 (the
  Carleman note); add "Is referenced by" arXiv:2608.16034 (Hua–Yang
  version 2 cites the concept DOI in its introduction) and
  10.5281/zenodo.23070759 (Johns lists the deposit in his Table 1 and
  cites it in his §1.5); add "References" arXiv:2609.27808 and
  10.5281/zenodo.23070759.
- Before the tarball is built: the sweep for private mail quotations
  and correspondence strategy (standing rule), and the third-party
  manifest check that no third-party PDF is redistributed.

## Carried over from the 2.4.8 draft without re-verification today

The counts 163 and 1063, the thresholds, and the list of Part I
changes are those of the 2.4.8 log entry and of the article's own
text (Appendix A.5, Table 2, Section 5); they were verified in
September and not recomputed on 15 November.
