# Draft: Zenodo description for the 2.6 deposit

Status: DRAFT, 7 December 2026 (release on Fredrik's word, 7
December). A new version of record 24264790 (concept
doi:10.5281/zenodo.21980224). Flow as for 2.5: Claude prepends the
paragraph below to the description of 2.5 and replaces the Files
paragraph in Chrome; Fredrik drags the tarball (over 10 MB) and clicks
Publish; STAGING FREEZE announced first. The build id is set at the
build-id bump.

## Fields that change

- Version: 2.6-draft. Publication date: the day of publication.
- Related works, added (cites): arXiv:2611.34546 (Xu),
  doi:10.5281/zenodo.24903044 and doi:10.5281/zenodo.24908201 (this
  author), https://math.mit.edu/~drew/grh/ (Sutherland),
  arXiv:math/9811068 (Connes). The six related works of 2.5 are kept.
- Files: family-theorem-v2.6.pdf, review-package-v2.6.pdf,
  zeta-explorations-snapshot-230d3b5.tar.gz.

## Prepend paragraph

Version 2.6-draft (7 December 2026, build 8c80567). The error term of
Theorem 1.1 is now explicit: with the bandwidth λ(q) = 1 − C log log q/log q,
C ≥ 2 + ε₀, at least 2/3 − O(log log q/log q + (log q)^{−ε₀}) of
the zeros in (T, 2T], T = (log q)^{2+ε₀}, are simple and on the
critical line, and 5/6 − O(·) are distinct; the thresholds of Table 2
are recomputed (q₀ = 10^314, 10^148, 10^71 at ε₀ = 0.5, 1, 2). Statements
of 2.5 that were false or unproved as printed are corrected (the
change record is audit-25/CHANGES-251.md in the snapshot); three
constants are certified by interval arithmetic (Arb), with the
certificates in audit-25/certs/. New: a remark on Connes's spectral
realisation (Remark 3.6). The text was read end to end by an AI
instance that had not seen it, and then reviewed by an AI of another
model family (OpenAI's ChatGPT 6 Pro); every finding was checked
against the text and the sources before it was applied or rejected
(external-review/openai-critique-v26.md), and the changes were read
again. Dated notes record what became public after 2.5: the Lean 4
proof of the Riemann hypothesis and of GRH for Dirichlet L-functions
(released 20 November 2026), under which the zero-free-strip
hypothesis of Part II holds, while the prime-side implication its proof
uses is outlined and not proved in the article, so no unconditional
claim is made for Part II; Liu's Hexagon preprint 2611.00509; the
unweighted conductor-averaged results of O. D'Souza; Xu's 0.7127 for
ζ (arXiv:2611.34546); and the author's later papers for the same
prime-modulus family (doi:10.5281/zenodo.24903044 and
doi:10.5281/zenodo.24908201). Theorem 1.1 is unchanged in its
constant 2/3.

## Files paragraph

Files: family-theorem-v2.6.pdf (the manuscript, 54 pp.);
review-package-v2.6.pdf (the reviewer's package, mirrored statements,
22 pp.); zeta-explorations-snapshot-230d3b5.tar.gz (the repository at
the deposit commit, with audit-242/, audit-247/, audit-25/,
johns-assessment/, dsouza-assessment/, the assessments of the AI
reviews and the Lean project). Third-party PDFs, the correspondence
files and the directory after-grh/ are not included in the snapshot
(the notes behind the later papers are deposited with those papers);
external-review/THIRD-PARTY-MANIFEST.md records the URLs and md5
hashes of the third-party files.
