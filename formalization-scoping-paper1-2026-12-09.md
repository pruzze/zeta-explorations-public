Status: 2026-12-09 21:32 CET, by Claude (Opus subagent) for Fredrik. Scoping study only: no Lean was written, nothing was built, no repository file other than this one was changed. Not committed. Nobody has checked this report.

# Formalizing "GRH => Theorem 1.1 of paper 1" in Lean 4: scoping study

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition, 2647 lines, read in full including Appendices A and B, Section 8 and Remark 9.1). Theorem 1.1 is lines 73-82.

## Verdict

- **Feasible, but months, not weeks.** Nothing in paper 1 is out of reach of Lean 4 + Mathlib; every input is classical complex analysis or elementary number theory. Estimated new Lean: about 80,000 lines (range 55,000-120,000) on top of what we already have, which I judge at 3-8 months of sustained agent work (see Estimate). A year is the pessimistic end, not the central estimate.
- **The GRH side is cheap and clean.** Alpöge's five theorems are stated with Mathlib's own `DirichletCharacter.LFunction`; the paper's three uses of the hypothesis (Section 1, lines 88-94) are direct instances of `LFunction_eq_zero_re` and `LFunction_ne_zero_of_half_lt_re`. No mismatch in substance (details in Draft statement).
- **The practical dependency is not the 17-million-line archive but its Apache-2.0 rewrite** `lsernau/grh-lean` (compact edition 112,827 lines, Lean v4.35.0, Mathlib `56a00585`), checked by Sutherland with the same five statements. The original archive has no license and cannot reasonably be built as a dependency.
- **We are better placed than expected:** our vendored zeta-23-lean layer already has the conductor-uniform local zero count, uniform Riemann-von Mangoldt for primitive χ, the reflection seam, conductor-uniform Gamma facts and a weighted argument principle on rectangles (all sorry-free, at our exact toolchain).
- **The big missing pieces** are Section 4 (principal-character main terms, especially Lemma 4.15), a Lindelöf-under-GRH bound uniform in the conductor (Lemmas 4.7 and 4.11, Titchmarsh 14.2; formalized nowhere I looked), complex Stirling, and the twisted second moment (Section 5).
- **Recommendation: go with a reduced first target** (milestone M1 below, 1-2 weeks: formal statement + GRH bridge + hypothesis-carrying assembly + algebraic core), then the Section 6 zero counts as the first analytic milestone, and re-estimate from the measured pace before committing to Sections 3-5.

## Alpöge's development

### Where it is published (official sources)

- The note `http://alpo.ge/remark.pdf` (4 pp.; md5 `d61417f86060f4bfd51159ce360d7933`, byte-identical to our copy of 20 November) gives the archive in its footnote: `https://alpo.ge/lean.tar.gz.part01, ..., part14`. The home page `https://alpo.ge/` (fetched today) is Levent Alpöge's personal page but does not link the note or the archive.
- Downloaded today: 14 parts, joined 239,275,554 bytes, SHA-256 `9631b4f0...f49c7fc`, md5 `9dcd1b06...c33737`. Identical to the hash on Sutherland's page and to our 20 November download, so the archive is unchanged.
- The joint statement of the Lean FRO and the Mathlib Initiative (`leanprover-community.github.io/blog/posts/riemann-hypothesis/`, dated 2026-11-21 13:55, read today) names Levent Alpöge, says "The codebase depends directly only on Mathlib", and certifies statement and proof of Mathlib's `RiemannHypothesis`. **It does not mention the Dirichlet L-function theorems.** These are covered by Sutherland's checks (`math.mit.edu/~drew/grh/`, last updated 2026-11-27 17:27 UTC, read today): all five theorems in `Main.lean`, with Comparator, con-leche/con-ron `--compare`, nanoda, the Lean kernels and lean4lean.
- A mirror `github.com/Deicyde/riemann-hypothesis` is "byte-identical to the archive apart from the Comparator files it adds" according to Sutherland. I did not check this.

### License

- Original archive: **no license.** No LICENSE, README or NOTICE file. A case-insensitive search for `licen[cs]e|copyright|SPDX` over all 175,187 source files gives zero hits, and the note contains no license wording. Copying any of its lemmas into our Apache-2.0 repository would need the author's permission. That is a decision for Fredrik; I contacted nobody.
- Rewrite `github.com/lsernau/grh-lean` (single commit `72fead10`, Luke Sernau, 25 November 2026): Apache 2.0, "Copyright 2026 Anthropic, PBC" (`README.md`, `grh/NOTICE`). The README says: "The proof is based on Levent Alpöge's, with Claude ... This repository is a shorter version, produced in collaboration with my colleagues at Anthropic, and Claude." Its `git archive HEAD` SHA-256 `9138cf2f...ba57c` equals the one on Sutherland's page for this proof (`math.mit.edu/~drew/shortgrh/`).

### The exact statements

`src/Statements.lean` (lines 1-16; identical text in the archive, in both grh-lean editions and on Sutherland's pages) imports only `Mathlib`:

```lean
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```

The file also defines `RiemannZetaZerosOnLine` and `PrimitiveDirichletLZerosOnLine`. `src/Main.lean` proves `riemannHypothesis : RiemannHypothesis` (Mathlib's), `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf`, `LFunction_eq_zero_re : DirichletLZerosOnLine` (the theorem cited in Remark 9.1) and `LFunction_eq_zero_re_of_isPrimitive`. All five are root-namespace theorems.

### Versions and distance to ours

| Development | Lean | Mathlib | Date of Mathlib commit |
| --- | --- | --- | --- |
| ours, `lean/ZetaGap` (and vendored zeta-23-lean v1.0) | v4.33.0-rc2 | `51e6992e` (tag v4.33.0-rc2) | 3 Aug 2026 (git log of our cache) |
| Alpöge's archive | v4.33.1 | `0df444a3` (tag v4.33.1) | 21 Aug 2026 (Sutherland) |
| grh-lean (both editions) | v4.35.0 | `56a00585` | 13 Oct 2026 (Sutherland) |
| Mathlib master today | v4.37.0-rc2 | `0fa285c9` | 9 Dec 2026 (sparse clone) |

Our pin is 18 days from Alpöge's and about 10 weeks from grh-lean's. The module system (`module` / `public import`) is already in our pin (all 8,302 Mathlib files have the header), so that churn is behind us.

### How one would depend on it

- **Original archive: not practical.** It ships no oleans, no slim module and no lake package metadata beyond a lakefile (`name = "tree"`). `Statements.lean` imports only Mathlib, but `Main.lean` imports `Supplements.Kernels.MainTheoremsAll`, whose closure is the entire tree (prior map `after-grh/lean-archive-map.md`, section C). A full build is CPU-days; our sandboxed attempt reached 117,349 of 175,187 modules and 289 GB of disk before it was stopped (`external-review/alpoge-rh-claim-inspection.md`). Sutherland publishes the kernel export (7.7 GB compressed, 61.6 GB unpacked), which is for checkers, not for `import`.
- **grh-lean compact edition: practical.** It is a lake project `GRH` in the subdirectory `grh-compact/` with libraries `Lib`, `New`, `Main` (roots `Statements`, `Main`) and Mathlib pinned to `56a00585`. A downstream lakefile can `require` it from git with `subDir = "grh-compact"` at commit `72fead10`. No prebuilt oleans are published for it (Mathlib's cache applies). Build time: 33 min 32 s on 16 cores per Sutherland; "one to two hours on 12 cores with 24 GB" per its README.
- Constraint 1: our project must move to Lean v4.35.0 / Mathlib `56a00585` for the capstone, or wait for a rebase. The repository says "Not maintained and not accepting contributions."
- Constraint 2: building it executes third-party metaprograms. That needs Fredrik's explicit decision and a sandbox, as with the November build.
- Constraint 3: its top-level module names (`Main`, `Statements`, `Lib.*`, `New.*`) must not collide with ours.
- Constraint 4: its `Lib/Speed.lean` changes instance priorities and the default `simp` set, and its own `GUIDE.md` section 5 says these settings reach "every importing file". I did not verify the Lean semantics myself. The consequence is that the import must be confined to a one-line capstone file that does no proof work.

### Reusable analytic infrastructure (judged by reading source, not by building)

- **grh-lean (Apache-2.0)**, `grh/src/Lib/Analytic` (`CONTENTS.md` lines 534-548):
  - `norm_gaussSum_of_isPrimitive` (|τ(χ)| = √q) and `polya_vinogradov` (`PolyaVinogradov.lean:29,182`);
  - theta series, Poisson summation and L(s,χ) as a Mellin transform (`DirichletTheta.lean`);
  - a linear growth bound `norm_regularL_le_linear` (‖L‖ ≤ 1 + 4N‖s‖ on Re s ≥ 1/2; `LFunctionGrowth.lean:213`);
  - a zero-free region near Re s = 1, Landau's lemma, and PNT in progressions.
  - It has no zero counting, no explicit formula, no Hadamard product, and no partial fractions for L'/L. The proof's analytic core is a Landau-type one-sided criterion (`New/Reduction/Zeros`), which is of no use to us.
- **Original archive** (no license; all files below import only Mathlib; closures computed by a text script over the import lines):

| Declaration | File (under `src/Development/`) | Import closure |
| --- | --- | --- |
| `logDeriv_LFunction_strip` | `AbelianVarietyTheory/Proofs/GlobalInterpolation/LogDerivLFunctionStrip.lean:73` | 5 modules, 832 lines |
| `zeroCount_holds` | `.../ZeroCountHolds.lean:7` | 14 modules, 1,740 lines |
| `logDeriv_LFunction_functional_equation` | `AutomorphicSpectrum/Proofs/GlobalProofs/DirichletLogDerivReflectionFormula.lean` | 1 module, 137 lines |
| `hybrid_large_sieve` | `.../HybridLargeSieve.lean` | 107 modules, 24,154 lines |
| `explicit_formula_closed` | `.../ExplicitFormulaClosed.lean` | 314 modules, 50,898 lines |

  - `logDeriv_LFunction_strip` is uniform in q, for every χ ≠ 1 and −1 ≤ Re s ≤ 2: L'/L(s) equals the sum of ord(w)/(s − w) over zeros with |w − (2+it)| ≤ 7/2, plus O(log q(|t|+2)), and the number of those zeros is O(log q(|t|+2)). **This is exactly the Davenport Chapter 16 input** of Proposition 2.4 and Appendix B.
  - `zeroCount_holds` is the local count for primitive χ, uniform in q; `logDeriv_LFunction_functional_equation` is the functional equation of L'/L for primitive χ, with digamma.
  - Both explicit formulas are sharp-cutoff (Perron type); the archive has no smooth (Weil/Guinand) explicit formula, no Riemann-von Mangoldt asymptotic and no Hadamard product (prior map, section D, confirmed by my searches).
  - I found no Lindelöf-type bound under GRH: the 34 files matching `Lindel` are about Lindelöf spaces or Phragmén-Lindelöf. These lemmas are small and portable, but only usable with the author's permission.

## Inventory table

Size classes are new Lean lines we would write: S < 500, M 500-3000, L 3000-15000, XL > 15000. "Ours/Upstream" means `lean/ZetaGap/ZetaGap/Upstream` (vendored zeta-23-lean v1.0 + PNT+ prefix, at our exact toolchain); file:line references were read. "zeta-23 full" means the zeta-23-lean v1.0 tag, of which we vendored a subset.

### External inputs

| Input (where used) | Exists | Missing work | Size |
| --- | --- | --- | --- |
| L(s,χ), functional equation for primitive χ, root number, Gamma factor (2.1), Sections 2 and 5 | Mathlib pin: `LFunction` (`DirichletContinuation.lean:61`), `gammaFactor` (:207), `rootNumber` (:272), `IsPrimitive.completedLFunction_one_sub` (:284) | Rewrite as X(s,χ) with Γ(s)(e^{−πis/2}+χ(−1)e^{πis/2}) (Gammaℝ duplication/reflection), derivative form (2.2), ℓ_κ = −X'/X | M |
| Non-principal ⇒ primitive for prime q | Ours: `conductor_eq_iff_ne_one` (`FamilyTheorem.lean:290`) | none | - |
| Non-vanishing on Re s ≥ 1 (Lemma 2.1) | Mathlib pin: `LFunction_ne_zero_of_one_le_re` (`Nonvanishing.lean:398`) | none | - |
| Conjugation L(s̄,χ̄) = conj L(s,χ), zero reflection with multiplicity | Upstream: `L_reflect_zero`, `LSeam_of` (`ThmE/SeamL.lean:296-376`) | none (primitive χ) | - |
| Davenport Ch. 16: N(t+1,χ) − N(t,χ) ≪ log q(\|t\|+2) uniformly | Upstream: `localCountChi_uniform_proof` (`ThmE/LocalCountChi.lean:78`), `reZeroSetL_card_le_uniform` (`ReZeroCountChi.lean:68`) | none | - |
| Davenport Ch. 16: L'/L = sum over near zeros + O(log q\|t\|), choice of U_j (Prop. 2.4, App. B) | Archive `logDeriv_LFunction_strip` (no license); Upstream has the disc-counting engine behind `reZeroSetL_card_le_uniform` | Prove ourselves on the Upstream engine (or obtain permission) | M (S with permission) |
| Uniform Riemann-von Mangoldt for primitive χ | Upstream: `mainChi_uniform_aux` (`MainTermChi.lean:269`), discharged in `mainChi` (:523) | Not sufficient: per-character error O(log q(T+2)) is as large as the main term for bounded T; the paper's family-averaged explicit formula is needed | - |
| Residue theorem / argument principle on rectangles | Upstream: `rectangleIntegral'_mul_logDeriv_of_poles` and `rectangleIntegral'_mul_logDeriv` (`Analytic/RectangleLogDeriv.lean:177,361`), PNT+ `ResidueCalcOnRectangles` | Limit to vertical lines with Gaussian weights | M |
| Explicit formula, smooth weight (Prop. 6.1, App. B) | zeta-23 full: `EF_lit_chi_L` (`ThmE/MainChi.lean:37`), but only for h = Fourier transform of C²_c test functions (`ThmE/EFLitChi.lean:46`) | Paper needs entire w with Gaussian decay, ŵ not compactly supported: adapt the contour proof | M-L |
| Titchmarsh §14.2, Thm 14.2: \|L(s,ψ)\|^{±1} ≪ (K(\|t\|+3))^ε for σ ≥ 1/2+ε under GRH, uniform in K; same for ζ with s = 1 handled (Lemmas 4.7, 4.11) | Nowhere checked (Mathlib pin/master, grh-lean, archive, PNT+ file names). Pieces: Mathlib `borelCaratheodory` (`Analysis/Complex/BorelCaratheodory.lean:109`), Jensen; convexity-type input: Upstream `LFunction_growth_right_uniform` (`ThmE/LGrowth.lean:343`) | Holomorphic log on zero-free discs, Hadamard three circles (not found), Borel-Carathéodory argument, derivatives by Cauchy | L |
| Complex Stirling log Γ(z) = (z−½)log z − z + ½log 2π + O(1/\|z\|), ψ = log z − 1/2z + O(\|z\|^{−2}); Binet's second formula (Lemmas 3.6, 5.2) | Mathlib: only n! Stirling; `digamma` basics. Upstream: `GammaFacts/StirlingVert.lean` (Re ψ on vertical lines), `gammaFactsChi_uniform`. PNT+: `GammaStirlingAux`, `StripBounds` (names only) | Uniform complex version in sectors/strips, Γ-ratio bounds | L |
| Γ facts: \|Γ(a+iu)\| ≤ Γ(a), product formula, \|Γ(½+iu)\|² = π/cosh (Lemma 3.1) | Mathlib: `Gamma_mul_Gamma_one_sub` (`Beta.lean:398`), `Gamma_conj` (`Basic.lean:355`) | Weierstrass-product inequality | M |
| Mellin and Fourier inversion (Thm 3.5(iii), Prop. 3.4) | Mathlib: `mellinInv_mellin_eq` (`Analysis/MellinInversion.lean:93`), Fourier inversion, `FourierTransformDeriv` | Hypothesis plumbing | S |
| Perron-type (2πi)^{−1}∫_(1) x^w w^{−j−1}dw = 1_{x≥1}(log x)^j/j!, j ≥ 1 (Thm 4.8, Lemma 5.5, (4.6)) | Not in Mathlib; PNT+ `PerronFormula.lean` has shifting lemmas, not this formula | Prove | M |
| CGG (5.6)-(5.13): e(−m/k) as primitive characters (Lemma 4.6) | Mathlib `gaussSum_mulShift_of_isPrimitive` (`DirichletCharacter/GaussSum.lean:57`); ours `sum_conductor_fiber`, `conductor_changeLevel_of_isPrimitive` | CGG's derivation from scratch, then the squarefree specialization | M-L |
| Divisor bounds τ_j(n) ≪ n^ε, Σ τ_3(n) ≤ x(1+log x)² (Lemma 4.4, Lemma 5.4, Props 4.9, 4.10) | Mathlib: only `card_divisors_le_self` | Prove | M |
| Chebyshev/Mertens (Props 6.2, 8.1) | Upstream `Chebyshev.lean`; ours `vonMangoldt_div_self_sum_le` (`Lemma44.lean`) | none | - |
| Convexity bound for ζ on Re ≥ 0.85 (Lemma 4.15) | Upstream `FromPNTPlus/ZetaBounds.lean` (not read in detail) | Check form | S |
| Character orthogonality, parity-resolved (Lemmas 4.1, 5.3, Prop. 6.2) | Mathlib `sum_char_inv_mul_char_eq` (`Orthogonality.lean:80`); ours `Lemma42.lean`, `ParityDecoupling.lean` | Gauss-sum version of Lemma 4.1 | S |
| erf/erfc (Lemma 2.3(b),(d), Cor. 6.3, Thm 7.6) | Not in Mathlib pin (no `erf` found) | Gaussian tail bounds directly | S |

### The paper's own results

| Paper result | Content | Existing support | Size |
| --- | --- | --- | --- |
| Lemma 2.1 (+ App. A) | Zeros/poles in −½ ≤ Re ≤ 3/2; L'(0,χ) | Mathlib FE, non-vanishing | M |
| Def. 2.2, Lemma 2.3 (a)-(f) | Entire weight w, bounds, Fourier transform, m(w) | Mathlib parametric integrals, Fourier | L |
| Prop. 2.4 | Contour identity S₁ = R₁ − I₁(χ̄), S₂ = M₁+M₂−2Re I₂ | Upstream argument principle, uniform local count, seam | L |
| Lemmas 3.1, 3.2, Props 3.3, 3.4, Thm 3.5, Lemma 3.6, Prop. 3.7 | Kernels V±, W±, Mellin transform bound with 𝒦, behaviour near 1 | Mathlib Mellin/Gamma | L |
| Lemmas 4.1, 4.2, Prop. 4.3, (4.2) | Character average, exact formula | Mathlib Gauss sums | M |
| Lemma 4.4, Prop. 4.5 | Coefficient bounds, E' | divisor bounds (missing) | M |
| Lemma 4.6, (4.4) | CGG decomposition | see above | M-L |
| Lemma 4.7, Thm 4.8, Prop. 4.9, Prop. 4.10 | Non-principal characters: Lindelöf-under-GRH, mollifier partial sums, A_ν continuation, E_ν bound | Lindelöf (missing, L) | L |
| Lemmas 4.11, 4.12, Props 4.13, 4.14, (4.6)-(4.7) | Principal characters: RH bounds for ζ, D_ν, reduction to the residue, Euler product G_f = Z·A | - | L |
| Lemma 4.15 | Iterated residues in x, w, w', α, β, γ with radii; Z = Z₀(1+O(1/L)) | - | L (upper end) |
| Prop. 4.16, Thm 4.17 | Q₁, Q₂ via iterated residues and Taylor sums; main terms | algebra | M |
| Prop. 5.1, Lemma 5.2 | Approximate functional equation, Stirling bounds, ℓ_κ(½+it) − L | Stirling (missing) | M + (Stirling) |
| Lemmas 5.3, 5.4 | Parity orthogonality, congruence pair counts | ours | S-M |
| Lemma 5.5 | S(ξ,η) asymptotic under RH | - | L |
| Thm 5.6 | Twisted second moment, holomorphic across α+β = 0 | - | L |
| (5.1), Lemmas 5.7, 5.8, Thm 5.9 | M*, Gamma quotient, trivial bounds, continuous sums | - | M-L |
| Prop. 6.1 (App. B) | Explicit formula for weights in (H) | zeta-23 full EF machinery | M-L |
| Prop. 6.2, Cor. 6.3 | Family-averaged explicit formula, W_in/W_out counts | orthogonality, Chebyshev | M |
| Lemma 7.1, Thm 7.2 | R₁ sum, moment assembly | - | M |
| Lemma 7.3, Cor. 7.4 | Cauchy-Schwarz over simple zeros | Mathlib Cauchy-Schwarz (needs tsum version) | S |
| Lemma 7.5 | 1 − (1+θ)^{−3}, 19/27. Only the value at P_θ is needed for Thm 1.1, not maximality | - | S |
| Thm 7.6, proof of Thm 1.1 | Sandwich, uniformity in T ∈ [T₀, L^A], θ → ½ | - | M |
| **Out of scope:** Cor. 1.2 | Needs [Short] Thm 1.1(ii), the pair-correlation bound N* ≤ (c₀+CE₂)N of another paper | - | XL (a second paper) |
| **Out of scope:** Prop. 8.1 | Hughes-Rudnick Thms 3.1 and 4.1 cited, Mertens + partial summation, modular-inverse pairs, Cantelli. zeta-23's EF would need extending from C² to the Lipschitz triangle f̂ | - | M-L (4-6k lines) plus HR Thm 3.1 |

Hughes-Rudnick enters the main chain only as attribution for (6.1); the paper proves its own version in Appendix B. Murty, Zhao, HR Theorems 3.1/4.1 and [Short] are used only in Section 8 and Corollary 1.2.

## Draft statement

The draft is not compiled and not checked. The counts follow `FamilyTheorem.lean:32-57` and zeta-23's `ThmE/Statement.lean`. They are stated as a `def ... : Prop`, as Alpöge's `Statements.lean` does, so the standing rule (no `sorry` except `FamilyTheorem.lean`'s spec) is kept.

```lean
import Mathlib
open Complex

namespace Paper1

/-- Zeros of L(s,χ) in the open strip with |Im ρ| ≤ T. -/
def zerosUpTo {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

/-- Multiplicity = analytic order (finite, since L(·,χ) ≢ 0 for χ ≠ 1). -/
noncomputable def mult {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt χ.LFunction ρ

/-- N(T,χ), with multiplicity. -/
noncomputable def N {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ zerosUpTo χ T, mult χ ρ

/-- N_s(T,χ), simple zeros. -/
noncomputable def Ns {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℕ :=
  {ρ ∈ zerosUpTo χ T | mult χ ρ = 1}.ncard

/-- Theorem 1.1: "at least 19/27 − o(1)", uniformly for T₀ ≤ T ≤ (log q)^A,
the o(1) depending only on q, A, T₀. Finiteness is part of the conclusion. -/
def Theorem11 : Prop :=
  ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∀ ε > (0 : ℝ), ∃ Q₀ : ℕ,
    ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ∀ T : ℝ, T₀ ≤ T → T ≤ Real.log q ^ A →
      (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → (zerosUpTo χ T).Finite) ∧
      (19 / 27 - ε) * ∑ χ ∈ Finset.univ.filter (· ≠ (1 : DirichletCharacter ℂ q)), (N χ T : ℝ)
        ≤ ∑ χ ∈ Finset.univ.filter (· ≠ (1 : DirichletCharacter ℂ q)), (Ns χ T : ℝ)

/-- Alpöge's two statements, copied verbatim into our namespace (Mathlib-only). -/
def DirichletLNonvanishingRightOfHalf : Prop := ...   -- text of Statements.lean
def DirichletLZerosOnLine : Prop := ...               -- text of Statements.lean

theorem theorem11_of_grh (h : DirichletLNonvanishingRightOfHalf) : Theorem11 := ...
end Paper1
```

Capstone, in a separate lake project on Lean v4.35.0 / Mathlib `56a00585` that requires grh-lean `grh-compact` at `72fead10` and our library, in a file that does nothing else:

```lean
import Main            -- grh-lean: riemannHypothesis, LFunction_ne_zero_of_half_lt_re, ...
import Paper1.Theorem
theorem paper1_theorem11 : Paper1.Theorem11 :=
  Paper1.theorem11_of_grh LFunction_ne_zero_of_half_lt_re   -- defeq by unfolding the copied def
```

Points to flag:

1. **One hypothesis suffices.** The half-plane form `DirichletLNonvanishingRightOfHalf` gives all three of the paper's forms. Forms (2) and (3) are direct instances: primitive ψ mod K, and N = 1 with `LFunction_modOne_eq` for ζ. Form (1), zeros on the line, follows by the functional equation, as grh-lean's 32-line `New/Main.lean` (`New.zeros_on_line`) does. Taking both statements as hypotheses is also harmless.
2. **No substantive mismatch with the paper's GRH.** Both restrict to 0 < Re s < 1. Trivial zeros (s = 0 for even χ, Lemma 2.1(a)) and the zeros of imprimitive characters on Re s = 0 are outside both statements. Alpöge's statements cover all moduli and all characters, which is more than the paper uses. For prime q every non-principal χ is primitive (`conductor_eq_iff_ne_one`). The exclusion (χ = 1, s = 1) is Mathlib's junk value at the pole and is irrelevant here.
3. **Junk-value loophole, closed by design.** `∑ᶠ` over an infinite set is 0. Without the finiteness conjunct, a reader could not exclude "N = 0 by junk", which would make the left side 0 and the inequality trivial. `Ns` via `ncard` can only err towards falsity. An auditor should read these two definitions.
4. **Which Lean proof to cite.** If the capstone uses grh-lean, it is a different artifact (Sernau/Anthropic, Lean v4.35.0, Mathlib `56a00585`) from the one Remark 9.1 cites (alpo.ge, Mathlib `0df444a3`). Statement text and theorem names are identical, and Sutherland's comparison of the two challenge exports finds `riemannZeta`, `DirichletCharacter`, `DirichletCharacter.LFunction`, `ZMod.LFunction`, `HurwitzZeta.hurwitzZeta`, `mellin`, `Complex.Gamma` the same terms. But 10,750 lower-level Mathlib declarations differ, so "the same statement" holds only up to that Mathlib difference. Remark 9.1 would need a sentence if the formal capstone is built on grh-lean.
5. Theorem 1.1's "o(1) depends only on q, A, T₀" is captured by the order of quantifiers: Q₀ depends on A, T₀, ε, and T ranges over the whole window after q.

## Estimate and milestones

### Size

| Block | New lines (central) |
| --- | --- |
| Foundations: FE in X-form, Lemma 2.1, Γ/digamma/Stirling toolkit, L'/L partial fractions, Perron with w^{−j−1}, divisor bounds, vertical-line/Fubini toolkit | 15,000 |
| Lindelöf under GRH (Lemmas 4.7, 4.11) | 4,000 |
| Weight and kernels (Lemma 2.3, Section 3) | 9,000 |
| Contour identity (Prop. 2.4) | 4,000 |
| Section 4 (discrete sums), of which Lemma 4.15 about 8,000 and Props 4.14/4.16 about 5,000 | 25,000 |
| Section 5 (continuous sums) | 14,500 |
| Section 6 (zero counts) | 5,000 |
| Section 7 (assembly), statement, capstone | 5,000 |
| **Total** | **about 80,000 (range 55,000-120,000)** |

For scale: zeta-23-lean v1.0 is 102,265 lines (`formalization-plan.md` §0.2) for the fixed-q theorem with comparable classical inputs. These are judgments; no Lean was written to calibrate them.

### Time

- Our measured pace (git log, 11-24 August 2026): about 6,500 own lines, 163 theorems, in two weeks of day and night shifts. These were finite and combinatorial; analytic work is slower per line.
- At 1,000-1,500 sorry-free lines a day (Fable-heavy, sustained shifts): 2-4 months of work.
- At 500 a day: 5-8 months.
- Hostile verification, plan corrections at kernel contact and the project's other work push the calendar towards **4-9 months**.

### Critical path

Foundations (Stirling, L'/L, FE) → kernels (Thm 3.5) → Section 4 principal characters (Props 4.13-4.14, Lemma 4.15, Thm 4.17) → Thm 7.2 → Thm 7.6 → Thm 1.1. The Lindelöf-under-GRH block feeds Sections 4 and 5 and can run in parallel from day one.

### Hardest pieces

1. Lemma 4.15: six complex variables, iterated contour shifts with uniform errors, the residue at w = −w'.
2. Lemmas 4.7/4.11: Titchmarsh 14.2, uniform in the conductor. Needs a holomorphic logarithm on zero-free regions, Borel-Carathéodory and three circles; formalized nowhere I looked.
3. Thm 5.6 with Lemma 5.5: double contours, cancellation of the poles at u₀, u₁, holomorphy across α+β = 0.
4. Lemma 2.3 with Thm 3.5: the entire weight and the Mellin bound with the constant 𝒦 = (1+T)⁴σ^{−1}e^{5/(2σ)+25/(4σ²)} tracked exactly.
5. Complex Stirling uniform in strips.

### Milestones (each sorry-free)

| Milestone | Content | Size | Calendar |
| --- | --- | --- | --- |
| **M1: statement, bridge, skeleton, algebra (first target)** | `Theorem11` and Alpöge's statements as Props (above); derivation of the paper's three hypothesis forms from `DirichletLNonvanishingRightOfHalf`; Thm 7.6 ⇒ Thm 1.1 and Thm 1.1 ⇐ (moment asymptotics + counting bounds) as hypothesis-carrying theorems over a `Paper1Inputs : Prop` structure (zeta-23's `PaperInputs` pattern); Lemma 7.3, Cor. 7.4, Lemma 7.5 at P_θ (19/27, λ = 57/64), Prop. 4.16 (Q₁, Q₂), Lemmas 4.1, 4.2, 5.3 | 3,000-5,000 lines | 1-2 weeks |
| **M2: zero counts** (first analytic milestone, unconditional) | FE in X-form, Lemma 2.1, Prop. 6.1 for (H)-weights, Prop. 6.2, Cor. 6.3. Delivers Σ_χ N(T,χ) ≤ (q−2)(T/π)L(1+o(1)) and the outside-window bound, discharging those fields of `Paper1Inputs` | 6,000-10,000 lines | 3-5 weeks |
| Decision point | Re-estimate from M2's measured pace; fix the pin (see Risks) | - | - |
| M3: Lindelöf under GRH | Lemmas 4.7, 4.11, uniform in conductor; parallel with M4 | 4,000-6,000 lines | 3-4 weeks |
| M4: weight, kernels, contour identity | Lemma 2.3, Section 3, Prop. 2.4, Lemma 7.1 | 12,000-18,000 lines | 6-8 weeks |
| M5: discrete sums | Section 4 complete (Thm 4.17, Props 4.5, 4.10) | 20,000-30,000 lines | 8-12 weeks |
| M6: continuous sums | Section 5 complete (Thm 5.9) | 12,000-18,000 lines | 6-8 weeks |
| M7: assembly and capstone | Thm 7.2 → Thm 1.1 with no inputs left; separate capstone project on grh-lean, built once in a sandbox on Fredrik's decision | 3,000-5,000 lines | 2 weeks |

M1 is the natural "small first milestone": it fixes the exact formal target, puts the whole trust boundary into one readable `Paper1Inputs` file, and every later milestone discharges named fields of it. M2 is the better first test of analytic pace, because Section 6 is unconditional, self-contained, and reuses the most upstream material.

## Risks

1. **Version drift.**
   - Our pin (v4.33.0-rc2, 3 Aug) is about 10 weeks behind grh-lean's (`56a00585`, 13 Oct), and the capstone must sit on grh-lean's Mathlib; grh-lean is unmaintained.
   - Developing 80,000 lines on our pin and porting at the end is the expensive order. Better: move to `56a00585` at the decision point after M2, porting our 6,488 own lines and the 26,276 vendored Upstream lines once.
   - Alternative: develop on a newer Mathlib and keep the capstone as the only file on grh-lean's pin. That would need our library to build on `56a00585` too, so it does not avoid the port.
2. **A missing deep input.**
   - The Lindelöf-under-GRH bound uniform in the conductor (Titchmarsh 14.2) and complex Stirling exist in no library checked. Both are classical and known to be formalizable, but sizable.
   - Hadamard three circles was not found in Mathlib; PNT+ has a Hadamard factorization and Borel-Carathéodory files that may help (not read).
3. **Imported global settings and module names from grh-lean** (instance priorities, simp set; modules `Main`, `Statements`, `Lib`, `New`). Mitigation: one-line capstone file, no proof work after the import.
4. **Licensing.** The original archive has no license, so its directly useful lemmas (`logDeriv_LFunction_strip` and others) cannot be vendored without permission. grh-lean (Apache-2.0, Anthropic PBC) can, with NOTICE entries.
5. **Third-party build.** The capstone requires building grh-lean, which executes its metaprograms: 1-2 h and 24 GB per its README; no prebuilt oleans. It needs a sandboxed run on Fredrik's decision, and again on every pin change.
6. **Mathlib API churn** across 4 months of Mathlib if we track master; every bump costs repair time. Pin once and stay.
7. **The paper itself.** Its error terms were never numerically tested (paper, "Note on the preparation", lines 2439-2441), and it has had no human specialist read. Formalization may find gaps that force changes to paper 1. That is a benefit, but schedule risk.
8. **Scale and effort risk.** The estimate is a judgment ±50%. Lemma 4.15 and Thm 5.6 could each double.

## What was not checked

- Nothing was built: not our project, not grh-lean, not the archive. No statement above was elaborated by Lean; closure sizes come from a text scan of `import` lines.
- The Lean semantics of grh-lean's global `attribute` settings: I relied on its `GUIDE.md` §5 wording.
- The Deicyde mirror's identity with the archive (relied on Sutherland). The Lean Zulip thread linked from the blog. The Xena post with the "four criteria".
- Mathlib at `56a00585` itself: I checked our pin and today's master only.
- PrimeNumberTheoremAnd beyond file and lemma names (it may contain complex Stirling or Perron variants that would shrink the foundations block).
- zeta-23-lean tags after v1.0.
- grh-lean's attribution claims and its derivation from Alpöge's proof (relied on its README and NOTICE).
- The archive's `zeroCount_holds` definition `GlobalTheory.Mem.An.ZeroCount` was not opened; its description comes from the earlier map.
- Pages 3-4 of `remark.pdf` were searched for licence wording only.
- No estimate was calibrated by writing Lean.

## Sources read

- Paper 1: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`, lines 1-2647 (all).
- Repository: `lean/ZetaGap/README.md`; `lean/ZetaGap/lakefile.toml`, `lean-toolchain`, `lake-manifest.json`; `lean/ZetaGap/ZetaGap/FamilyTheorem.lean` lines 25-60, 359-372; `formalization-plan.md` lines 1-245; `external-review/alpoge-rh-claim-inspection.md` (all); `after-grh/lean-archive-map.md` (all); `WORKLOG.md` lines 5428-5480, 5625-5660, 6010-6040; git log of `lean/ZetaGap/ZetaGap/*.lean`.
- Our vendored Upstream: `ThmE/Statement.lean` (lines 1-159), `ThmE/Hypotheses.lean` (lines 1-140), `ThmE/LocalCountChi.lean:78-84,246-250`, `ThmE/MainTermChi.lean:269-280,523-530`, `ThmE/ReZeroCountChi.lean:68-72,292-300`, `ThmE/LGrowth.lean:343-350`, `ThmE/SeamL.lean:296-300`, `Analytic/RectangleLogDeriv.lean:170-200,355-395`; declaration lists of `WeilEF/*.lean`, `Analytic/*.lean`, `RvM/LocalCount.lean`.
- Mathlib at our pin (`.lake/packages/mathlib`, `51e6992e`): `NumberTheory/LSeries/DirichletContinuation.lean` lines 200-300 and declaration list; `Nonvanishing.lean` declaration list; `DirichletCharacter/{GaussSum,Orthogonality}.lean` declaration lists; `Analysis/Complex/BorelCaratheodory.lean:86,109`; `Analysis/SpecialFunctions/Gamma/{Basic,Beta}.lean` greps.
- Mathlib master (sparse clone, `0fa285c9`, 9 Dec 2026): `LSeries/` file list and diff against the pin; `RiemannZetaLogDeriv.lean` lines 1-40; `Analysis/Complex/Hadamard.lean` header (three lines, not factorization); `Analysis/Complex/JensenFormula.lean` declaration list; `Analysis/MellinInversion.lean` declaration list; `Analysis/SpecialFunctions/Gamma/Digamma.lean` declaration list.
- Web, fetched today:
  - `https://alpo.ge/` (index), `http://alpo.ge/remark.pdf` (pp. 1-2 in full, all pages searched);
  - `https://leanprover-community.github.io/blog/posts/riemann-hypothesis/` (full);
  - `https://math.mit.edu/~drew/grh/` (full);
  - `https://math.mit.edu/~drew/shortgrh/` (full).
- Downloads (each in its own new directory under `.../scratchpad/lean-scope/`):
  - alpo.ge archive parts 01-14, joined and hashed, extracted:
    - `lean/lean-toolchain`, `lakefile.toml`, `lake-manifest.json`;
    - `src/Statements.lean`, `src/Main.lean`;
    - `.../GlobalInterpolation/LogDerivLFunctionStrip.lean:1-12,73-81`;
    - `.../ZeroCountHolds.lean` (all);
    - text scans for licence words, `Lindel`, import closures.
  - `lsernau/grh-lean` at `72fead10`:
    - `README.md`, `LICENSE` header, `grh/NOTICE`, `grh/README.md`, `grh/GUIDE.md` (all);
    - `grh/CONTENTS.md` (analytic sections), `grh/ATTRIBUTION.md` (first 60 lines);
    - both `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`;
    - `grh/src/Statements.lean`, `grh/src/Main.lean`;
    - declaration lists of `grh/src/Lib/Analytic/{DirichletTheta,EntireLFunction,ZeroSymmetry,PolyaVinogradov,PrimeNumberTheorem/LFunctionGrowth}.lean` and `grh/src/New/Main.lean`;
    - `grh/src/Lib/Speed.lean` lines 1-25;
    - attribute counts in both editions.
  - `anthropics/zeta-23-lean` at v1.0 (`3635e748`): `Zeta23/ThmE/EFLitChi.lean:44-71`, `Zeta23/ThmE/MainChi.lean:37-43`.
  - PrimeNumberTheoremAnd (blobless, `471f10c8`, 26 Nov 2026): file list; declaration names in `GammaStirlingAux`, `StripBounds`, `GammaBounds`, `PerronFormula`, `IEANTN/HadamardLogDerivative`.
