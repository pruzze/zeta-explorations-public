# ZetaGap

Lean 4 + Mathlib formalization of the finite, algebraic and combinatorial
components of the draft theorem in the parent repository (see `../../README.md`):
at least 2/3 − o(1) of the low-lying zeros of Dirichlet *L*-functions are
simple and on the critical line, on average over the non-principal characters
mod a prime q.

The Lean formalization of paper 1 is archived on Zenodo as a Software record: version 1.1.0 (19 December 2026, Lean v4.37.0), doi:10.5281/zenodo.25416450, a snapshot of the public repository https://github.com/pruzze/zeta-explorations-public; version 1.0.0 (18 December 2026, Lean v4.35.0), doi:10.5281/zenodo.25375796, the snapshot at commit 4825e3c; concept DOI 10.5281/zenodo.25375795 for all versions.

**Scope, stated precisely:** formal verification was used extensively for the
finite, algebraic and combinatorial components of the proof. *The analytic
argument as a whole has not been formally verified.* This library does not
prove the family theorem; it proves the engines underneath it. (Paper 1,
a different theorem, is formalized in full from GRH: see the section on
paper 1 below.)

## Status

**2,841 theorems in the project's own files, 1 intentional `sorry`** (165
for the family theorem, 2,676 under `ZetaGap/Paper1/` for paper 1) — plus
1,175 declarations vendored under `ZetaGap/Upstream/` from
`anthropics/zeta-23-lean` (tag v1.0) and PrimeNumberTheoremAnd, imported and
not claimed (see `ZetaGap/Upstream.lean` and the NOTICE file). Counted on
12 December 2026 as `theorem`/`lemma` declarations (including private ones
and ones with attributes); the build is green at toolchain v4.37.0 with Mathlib
b19a33db3379 (19049 jobs, 4 minutes on 18 cores with 12 threads; bumped on 19 December 2026 from v4.35.0 /
56a005855ea1, grh-compact's pins, to the exact pins of
leanprover-community/riemann-hypothesis at commit 7debf309, proof repairs
only, no statement changed; on 17 December 2026 from v4.33.0-rc2 /
51e6992efd06). Since this Mathlib hides the arithmetic of `ℝ` through the
module system rather than through `irreducible_def`, which a non-`module`
project does not see, `ZetaGap/Prelude/RealIrreducible.lean` restores the
irreducibility (an elaboration hint; it is imported by every root module).

The single `sorry` is the specification of the main theorem itself, in
`ZetaGap/FamilyTheorem.lean` — it is deliberate and documented in place.
Every lemma it would depend on is fully proved. A build that reports any
other `sorry` is a regression.

## Contents

| File | Contents |
| --- | --- |
| `ZetaGap/CauchyEnvelope.lean` | The Appendix A core: the exact Leibniz Cauchy bound behind the Gevrey-2 envelope. |
| `ZetaGap/Lemma44.lean` | All four congruence engines of Lemma 4.4, including the sharpened case (iv) and the project's Mertens-type bounds (`vonMangoldt_div_self_sum_le`, `vonMangoldt_sq_div_self_sum_le`). |
| `ZetaGap/Lemma42.lean` | Character orthogonality: full, pairwise, and parity-resolved. |
| `ZetaGap/DecouplingLemma.lean` | The R2 decoupling identity — exact (`sum_nonprincipal_normSq`), averaged (`decoupling_identity`), and the two drop-the-correction corollaries. Fully proved. |
| `ZetaGap/PartII.lean` | The counting core of the family averaging: the 2^ω(q) bound, ω(q) ≤ log₂ q, congruence characterization, moduli counting. |
| `ZetaGap/FamilyTheorem.lean` | The specification, the H₂(λ) = 1 − 1/(3λ²) endgame in closed form with its endpoints and monotonicity, and the prime-q Möbius layer. Carries the one `sorry`. |
| `ZetaGap/ParityDecoupling.lean` | Lemma F(ii): the decoupling identity on the even and odd parity blocks. |
| `ZetaGap/BbarBound.lean` | Lemma F(iii)–(iv): the τ-uniform (R2) majorant, `avg_χ |S_χ(τ)|²` and the `0.229·l²` bound. |
| `ZetaGap/InnerIntegralWeight.lean` | The (R5) inner-integral weights (the source's (5.10)) and their combination with the Lemma 4.4 counting layer. |
| `ZetaGap/RankTraceCertificate.lean` | Lemma 3.2, Step 3: the per-character certificate inequality over the vendored matrix inequality. |
| `ZetaGap/GevreyOptimize.lean` | The scalar optimisation behind Appendix A.3 (the `e^{-(2/3)√x}` envelope from the Gevrey-2 constants). |
| `ZetaGap/FamilyInputs.lean` | The family input bundle: every uniform constant the analytic chain consumes, carried explicitly. |
| `ZetaGap/HeightAxis.lean` | Elementary pieces of the height-axis extension (experiment-height-axis/), not used by the article. |
| `ZetaGap/Upstream.lean`, `ZetaGap/Upstream/**` | Vendored upstream material (rank–trace/inertia layer, taper and Gevrey files, Gamma facts, RvM counting, Theorem E chain, PNT+ prefix). |
| `ZetaGap/Basic.lean` | Shared definitions. |
| `ZetaGap/Paper1.lean`, `ZetaGap/Paper1/**` | Paper 1 (simple zeros to a prime modulus, the 19/27 theorem), milestones M1-M8: Theorem 1.1 proved from the GRH statement alone (`theorem11_M8`). No `sorry`. See the section on paper 1 below and the records `PAPER1-*.md`. |

## Building

Requires [`elan`](https://github.com/leanprover/elan). The toolchain and the
Mathlib revision are both pinned to `v4.33.0-rc2`.

```bash
lake exe cache get      # optional but strongly recommended: prebuilt Mathlib .oleans
lake build              # the root module imports PartII, so this covers the library
```

The first build without the cache compiles Mathlib from source and takes
hours; with the cache it is minutes.

## Paper 1 (milestones M1-M8, 10-12 December 2026)

`ZetaGap/Paper1/` (200 files, about 64,000 lines) formalizes paper 1
(`after-grh/paper1-arxiv/cgg-family-arxiv.tex`, Theorem 1.1: under GRH, at
least 19/27 − o(1) of the zeros of the L(s,χ), χ non-principal mod a prime
q, with |γ| ≤ T are simple, uniformly for T₀ ≤ T ≤ (log q)^A). Theorem 1.1
is a `def Theorem11 : Prop` (Statement.lean), with the hypothesis in the
form Remark 9.1 cites (`DirichletLZerosOnLine`, GRHStatements.lean, copied
verbatim from grh-lean). The statement has not changed since its hostile
review at M1.

`theorem11_M8 : Theorem11` (M8Final.lean) proves it from the GRH hypothesis
alone, with no hypothesis structure and no `sorry`; `#print axioms
theorem11_M8` gives only `propext`, `Classical.choice`, `Quot.sound`. The
route: M1 the statement and the assembly over an input structure; M2-M2b
Section 6 and Appendix B; M3a-M3c Section 2 and the explicit formula; M4a-M4d
Section 3 (the kernels); M6a-M6f Section 4 (the discrete sums); M5a-M5e
Section 5 (the continuous sums); M7 Theorem 7.2 and Lemma lem:R1; M8 the two
Titchmarsh §14.2 inputs (Lemmas lem:zetaRH and lem:lindelof) from GRH, by
Borel–Carathéodory and three circles. Each milestone has a record
`PAPER1-<milestone>.md` (statement tables, deviations from the paper,
verification output).

Review status. M1-M4d were proved by Fable and passed Fable hostile
statement reviews (`PAPER1-*-HOSTILE.md`). M5a-M5e, M6a-M6f, M7 and M8 were
proved by Opus while the Fable limit was reached. Their hostile statement
reviews ran twice, blind: with Opus (12 December 2026, sealed) and with Fable
(16 December), same commits and prompt (`REVIEW-COMPARISON-PROTOCOL.md`;
`PAPER1-{A..G}-HOSTILE-{OPUS,FABLE}.md`; comparison in
`REVIEW-COMPARISON-OPUS-FABLE.md`). Neither found a FAIL; the documentation
points were applied on 17 December (records and docstrings only). A further
Fable review of the top statement alone (`PAPER1-TOP-HOSTILE-FABLE.md`) found
it faithful to Theorem 1.1 and not vacuous: its hypothesis
`DirichletLZerosOnLine` is equivalent to GRH for primitive characters
(`dirichletLZerosOnLine_iff_primitive`, GRHBridge.lean), and the conclusion
has no junk-value proof.

## Without the GRH hypothesis

`../Unconditional` is a separate lake project that composes `theorem11_M8`
with the Lean proof of GRH for Dirichlet L-functions (as a pinned
dependency: grh-lean's compact edition on 18 December 2026, the Lean
community's maintained edition leanprover-community/riemann-hypothesis
since 19 December 2026): `Unconditional.theorem11 : Theorem11Conclusion`,
standard axioms only. See its README for the pins and the trust base.
