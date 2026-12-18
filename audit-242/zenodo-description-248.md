# Draft: Zenodo description for the 2.4.8 deposit

Status: DRAFT for Fredrik's decision (PLAN-HUMAN, "A 2.4.8 deposit?").
The record's current description (2.4.1-draft, 23 August) ends its
Lean sentence with "Seventy supporting lemmas are machine-checked in
Lean 4" and its positioning predates Hua–Yang v2 and Alpöge–Furman v2.
Flow as before: Claude prepends the paragraph below and replaces the
Lean and Files sentences in Chrome; Fredrik drags the tarball and
clicks Publish; STAGING FREEZE announced first. The build id below is
the 2.4.6 content commit (set at the build-id bump).

## Prepend paragraph

Version 2.4.8-draft (7 September 2026, build c5311a2). This edition
closes a four-phase final audit of the text (repository, audit-242/)
and integrates its one mathematical improvement: Lemma 4.4 now bounds
the congruence off-diagonal classes mn ≡ ±1 (mod q) by 4πbL(L+2),
uniformly in T, by an involution argument verified in a separate
hostile pass. The 16π(log q)^{−ε₀} term of Theorem 1.1's explicit
error becomes 8π²λ(λl+2)/T ≍ (log q)^{−1−ε₀}, condition A8 no longer
binds, and the threshold q₀(0.5) moves from 10^{3357} to 10^{362}
(q₀(1) = 10^{170} and q₀(2) = 10^{78} are unchanged). The audit's other
findings are executed: Lemma 3.4 carries the hypothesis 1 ≤ D₀ ≤ T/4
that its proof uses; Lemma 4.4 carries q prime and X < q/2; every
external citation is verified at its source (the sharp additive large
sieve N − 1 + δ⁻¹ is Selberg's; Sono's window begins at (log Q)²);
every printed constant is recomputed by independent code; the Lean
inventory is exact (163 theorem declarations in the project's own
files, all built at toolchain v4.33.0-rc2, one intentional sorry: the
main-theorem specification; the parity-block file committed unfinished
on 24 August repaired); two blind hostile readings found no fatal
defect and one serious one (the bilinear sum G_χ was never displayed),
fixed. Presentation: the uniformity facts of the former Table 3 and
the three uniform transfers (G1)–(G3) are Propositions 5.1 and 7.1–7.3
with proofs; the admissibility audit is Appendix E; the abstract, the
introduction and the title-page note are rewritten; the running prose
was restyled sentence by sentence (about 17 words per sentence,
from 30–60) with the mathematics byte-frozen against 2.4.5 except for
the sharpening above. Developments recorded: Hua and Yang's version 2
(24 August) contains this theorem's window and cites this deposit;
Alpöge and Furman's version 2 (19 August) adds a conductor-averaged
family remark at polylogarithmic height, stated without proof. A
second external review of the restyled text (6 September) is applied:
the distinct-zero bound is derived from the inequality proved with
Lemma 3.2 rather than from a per-site heuristic, the explicit error
budget charges the buffer as 6D₀/T (the return from the buffered
window was not separately charged before; thresholds unchanged), and
the conditional Part II statements are labelled more carefully.

## Replacement for the Lean sentence

163 theorem declarations in the project's own Lean 4 files are
machine-checked, all in the build (one intentional sorry: the
main-theorem specification); a further 1063 declarations are vendored
from the source paper's formalisation and PrimeNumberTheoremAnd. The
analytic argument as a whole is not formally verified.

## Files paragraph

Files: family-theorem-v2.4.8.pdf (the manuscript, 46 pp.);
review-package-v2.4.8.pdf (the reviewer's package, mirrored
statements); zeta-explorations-snapshot-<commit>.tar.gz (the
repository at the deposit commit, with audit-242/ and the Lean
project).

## Also at deposit time

- Record title: update to the manuscript's current title (PLAN-HUMAN
  item of 18 August, still open on the record).
- Related works: keep "References" 10.5281/zenodo.22096771 (the
  Carleman note) and add "Is referenced by" arXiv:2608.16034 (Hua–Yang
  v2 cites the concept DOI in its introduction).
