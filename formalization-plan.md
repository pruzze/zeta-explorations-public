# formalization-plan — closing the intentional `sorry`

Campaign plan for the project's declared next work package: discharging the
single intentional `sorry` at `lean/ZetaGap/ZetaGap/FamilyTheorem.lean:372`
(`family_averaged_two_thirds`, the specification of Theorem 1.1) by
formalizing the analytic chain of `latex/family-theorem.tex` §3–§6 in Lean 4.

Written 19 August 2026. No `.lean` file was modified in producing it.

**Reference frame.** Article section numbering is the one in
`latex/family-theorem.tex`: §3 = the zero side (`lem:blocks`,
`lem:ranktrace`, `lem:gevrey`, `lem:tail`, `cor:tail`), §4 = the averaged
trace and second moment (`lem:trace`, `lem:chars`, `lem:diag`,
`lem:offdiag`), §5 = assembly and endgame, §6 = the reduction (R1)–(R6),
§7 = declared gaps, Appendix A = Gevrey constants, Appendix B = the R2
decoupling (Lemma F, B.6, B.7), Appendix C = `C_HLS = 16`.

**The one-sentence finding.** After a full inventory of `zeta-23-lean`
@ `v1.0`, the analytic spine of §3–§6 is *far* more heavily pre-formalized
upstream than the article's own status note suggests — the rank–trace
inequality, Sylvester, von Neumann, the Gabor full-grid Poisson identity,
the χ-explicit formula in an L-function-free form, the conductor-uniform
zero density, `μ_κ,q` with conductor-uniform Stirling, Montgomery–Vaughan,
and even our exact Gevrey ramp `ϱ_B` are all there and `sorry`-free.
What is *not* there, anywhere, is **any average over a character family**,
and the **stretched-exponential Fourier decay** that the Gevrey window is
in the paper to provide. Those two are the campaign.

---

## 0. The two ground libraries, and what they already give

### 0.1 `lean/ZetaGap` (ours)

70 declarations, 69 proved, one intentional `sorry`. Toolchain
`leanprover/lean4:v4.33.0-rc2`; Mathlib pinned in `lakefile.toml` as
`rev = "v4.33.0-rc2"`, resolved in `lake-manifest.json` to
`51e6992efd0612…`.

*Correction 17 December 2026:* the project now sits on
`leanprover/lean4:v4.35.0` with Mathlib pinned by sha to
`56a005855ea17e0b0958f73ec801ae140b0a1679`, the exact pins of grh-lean's
compact edition, so that `theorem11_M8` can be composed with its GRH theorem
in one build (proof repairs only; WORKLOG 17 December).

*Correction 19 December 2026:* the pins are now `leanprover/lean4:v4.37.0`
and Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, those of
leanprover-community/riemann-hypothesis at commit 7debf309 (the Lean
community's maintained edition of the GRH proof, which `lean/Unconditional`
now requires in place of lsernau/grh-lean). At this Mathlib the arithmetic
of `ℝ` is hidden by the module system rather than by `irreducible_def`, which
a non-`module` project does not see; `ZetaGap/Prelude/RealIrreducible.lean`
restores the irreducibility (an elaboration hint only) and is imported by
every root module. Proof repairs only; no statement changed (WORKLOG
19 December).

What is already formal, by article location:

| Article | ZetaGap declarations |
| --- | --- |
| App. A.1 (Cauchy envelope) | `pow_self_le_exp_mul_factorial`, `pow_mul_exp_neg_le`, `cauchy_envelope_bound` |
| §4 `lem:chars` | `sum_nonprincipal_characters`, `sum_nonprincipal_char_pairs`, `parity_dichotomy`, `char_neg`, `sum_even_characters`, `sum_odd_characters` |
| §4 `lem:offdiag` (i)–(iv) | `far_pairs_sum_le_sharp`, `near_pairs_bound`, `opp_sign_near_pairs_le`, `same_sign_pairs_sum_le_sharp`/`_sharper`, `choice_inv_sum_le`, `fib_of_class_choice`, `case3_class_eq`, `cycle_inv_sum_le`, `ap_inv_sum_split`, `lemma44_total` |
| §4 Step 3 prime sums | `ap_vonMangoldt_sum_le`, `vonMangoldt_sum_le`, `ap_rsqrt_sum_le`, `ap_rsqrt_sum_mem_le`, `ap_rsqrt_sum_le_of_lb`, `far_class_lower`, `ap_count_le` |
| App. B.2 (Lemma F(i)–(iii)) | `sum_nonprincipal_normSq`, `decoupling_identity`, `sum_nonprincipal_normSq_le`, `decoupling_le` |
| App. B.3 diagonal input | `vonMangoldt_div_self_sum_le`, `vonMangoldt_sq_div_self_sum_le`, `sum_vonMangoldt_le` |
| §5 endgame | `Hfun_le`, `Hfun_endgame` |
| Part II certificate | `mF_integral_left`, `mF_integral_right`, `certificate_closed_form`, `certificate_one`, `certificate_two`, `certificate_mono`, `family_mean_square`, `family_mean_square_le` |
| §1 counting defs | `IsNontrivialZero`, `zeroMult`, `zerosIn`, `Ncount`, `N0simple`, `nonprincipal`, `height` |
| Prime-`q` Möbius layer | `conductor_changeLevel_of_isPrimitive`, `sum_conductor_fiber`, `sum_primitive_characters_nat`, `conductor_eq_iff_ne_one`, `sum_primitive_characters_of_prime` |

Read against the chain below, ZetaGap covers **the finite/arithmetic
leaves and the two endpoints**. Crucially it covers the *only* thing
`zeta-23-lean` does not: everything that involves summing over the
character group.

### 0.2 `zeta-23-lean` @ `v1.0` (upstream, Anthropic PBC)

Cloned shallow into scratch (not into this repo). Root module `Zeta23`:
**316 files, 102 265 lines, 4 586 theorem/lemma declarations, 632 defs,
75 structures, zero `sorry`s, zero axioms** (`#print axioms` on all 33
headline theorems returns only `propext, Classical.choice, Quot.sound`).
Apache-2.0, with a `NOTICE` recording the `PrimeNumberTheoremAnd`
derivation under `Zeta23/FromPNTPlus/`.

**Toolchain and pin: identical to ours.** `lean-toolchain` is
`leanprover/lean4:v4.33.0-rc2`; `lakefile.toml` pins mathlib by
`rev = "51e6992efd06126df61a496bebf8f49482a4e129"` — byte-identical to the
revision our `v4.33.0-rc2` tag resolves to. There is no
Mathlib-compatibility work to do.

**Architecture.** A strict four-layer sandwich, and it is the reason so
much transfers:

1. **Abstract data** (`Zeta23/Defs.lean`): `ZeroConfig` (carrier in the
   closed strip, `mult`, invariance under `ρ ↦ 1 − ρ̄`, local finiteness),
   `Params` (taper parameters `ϱ, lam, w` with `L T`, `d T`, `tau T k`,
   `a T`, `b T`), `paperFT`, `mu/PiX/PX/nuX`, `Gz/Gp/Gentry`, and all six
   counting functions. No ζ, no χ.
2. **Hypothesis Props** (`Zeta23/Hypotheses.lean`, `ThmE/Hypotheses.lean`):
   every classical input is a `structure … : Prop` over an abstract
   `ZeroConfig`. The header states the design explicitly: there are no
   Lean `axiom`s; hypotheses are fields of `PaperInputs`, and the trust
   boundary *is* that file.
3. **Abstract theorems**: proved of an abstract `Z : ZeroConfig` given
   `PaperInputs Z` / `PaperInputsChi κ q c Z` — e.g. `thmE_A_abstract`,
   `thmE_BC_core`, `thm_traces_chi`, `rank_trace_ineq`,
   `count_certificate`.
4. **Seam**: `LSeam χ` — a small structure of classical facts, discharged
   from Mathlib by `LSeam_of hq hprim`.

Theorem E itself is proved with **no hypotheses**:

```
Zeta23/ThmE/Final.lean
  theorem thmE_A₀ (hq : 1 < q) (hprim : χ.IsPrimitive) :
      ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        (2 / 3 - ε) * (NcountL χ T (2 * T) : ℝ) ≤ N0starL χ T (2 * T)
```

**This is not our theorem, and the difference is exactly the work.**
`thmE_A₀` fixes `q` and `χ` and sends `T → ∞`; `T₀` may depend on `q`
arbitrarily. Theorem 1.1 runs the quantifiers the other way: `q → ∞` with
`T = (log q)^{2+ε₀}`, a *polylogarithmic* height, where the per-character
prime side is `O(√X) = O(q^{λ/2})` — a fatal power of `q` — and only the
family average over the `q−2` non-principal characters recovers it (§4
Step 3, "the prime side is new"). The inventory confirms the article's
claim from the other side: **there is no `∑_{χ mod q}`, no orthogonality
relation and no large sieve anywhere in `zeta-23-lean`.** The word
"Family" in `Zeta23/XiPrime/` means a height-indexed family of *test
windows* (`Pf : ℝ → Params`, `FamilyHyps`) or of *Dirichlet coefficients*
(`CoeffFamily`, indexed by `T` not by `χ`) — not a family of L-functions.

Concretely reusable, names verified in the clone:

| Need | `zeta-23-lean` declaration | File | Note |
| --- | --- | --- | --- |
| §3 Step 1, general `c` | `RHLinalg.rank_trace_ineq` | `LinAlg/RankTrace.lean` | pure matrix; `P.PosSemidef`, `Q.IsHermitian`, `P.rank ≤ r`, `posIndex hQ ≤ b`, `0 < c` |
| the `c = 2` case | `RHLinalg.rank_trace_ineq_two` | same | `2·rtrace P + 4·rtrace Q − 4b − frobSq (P+Q) ≤ r` |
| von Neumann trace ineq. | `RHLinalg.vonNeumann_trace_ineq` | `LinAlg/VonNeumann.lean` | **not in Mathlib** |
| Sylvester, both directions | `posIndex`, `finrank_le_posIndex_of_posDefOn`, `posDefOn_range_hermPosPart`, `posIndex_eq_max_finrank_posDefOn`, `posIndex_conj_le`, `posIndex_add_le` | `LinAlg/{Sylvester,PosIndex,Inertia}.lean` | pure matrix |
| multiplicity-aware certificate | `rank_trace_mult`, `rank_trace_mult_k_le`, `sum_kc_two_nat`, `sum_kc_three_nat` | `ZeroSide/RankTraceMult.lean` | pure matrix |
| block structure | `ZeroBlockData ι d`, `blockP`, `blockQ`, `rank_blockP_le`, `posIndex_blockQ_le`, `Non_add_two_p_le_Ncount` | `ZeroSide.lean` | combinatorial, character-blind |
| **Gabor full-grid identity** | `Taper.hasSum_phiHatR_sq` : `HasSum (fun k : ℤ ↦ phiHatR ϱ L w (γ − (T + k·2π/L))^2) (aConst ϱ L w * L^2)`; `Params.tsum_phiHatR_sq` | `Poisson.lean` | this is AF26 Lemma 2.1, `∑_{k∈ℤ} φ̂(τ−τ_k)² = aL²`, proved; needs φ continuous, even, `supp ⊂ [−L/2,L/2]`, `‖φ̂(s)‖(1+s²)` bounded |
| **our exact Gevrey ramp** | `theta x = expNegInvGlue x * expNegInvGlue (1−x)`, `rhoTwo = (∫₀ˣ θ)/(∫₀¹ θ)`, `gevreyProfile_rhoTwo : GevreyProfile 2 (36/e) (2e⁸) rhoTwo`, `gevrey_expNegInvGlue`, `Theta_one_ge` | `Taper/Gevrey.lean` | `rhoTwo` **is** the article's `ϱ_B`; the header says it exists for "the family / q-aspect version" |
| Gevrey L¹ derivative bound | `Taper.integral_abs_iteratedDeriv_phi_le`, `Params.gevreyPhiBound_of_profile`, `GevreyPhiBound` | `Taper/GevreyRamps.lean`, `GevreyPhi.lean` | `∫\|φ^{(k)}\| ≤ 2Bw(A/w)^k k^{2k}` |
| strip factor | `Taper.norm_phiHat_le : ‖phiHat ϱ L w z‖ ≤ exp(\|z.im\|·L/2)·L` | `Taper/Strip.lean` | App. A.4 |
| window constants | `integral_phiHatR_sq = 2πaL`, `integral_PhiR_sq = 2πbL`, `g_zero = bL`, `Aphi_zero = aL`, `half_le_a`, `three_quarters_le_b`, `aConst_le_one`, `one_sub_le_bConst` | `Taper.lean`, `Taper/{Params,Norms}.lean` | our `a` and `b` exactly |
| **χ-explicit formula, L-free** | `EF_lit_chi (κ q : ℕ) (c : ℕ → ℂ) (Z : ZeroConfig) : Prop`, `literatureRHSchi`, `explicitFormulaPaperChi_of_lit` | `ThmE/EFLitChi.lean` | parametrised by parity, modulus, coefficient sequence and abstract `ZeroConfig`; **never mentions `LFunction`** |
| …discharged for Mathlib's L | `EF_lit_chi_L (hq : 1 < q) (hprim : χ.IsPrimitive)` | `ThmE/MainChi.lean` | |
| archimedean density | `muq (κ q : ℕ) (τ : ℝ)`, `ell1q q T = log(qT/2π) + 2log2 − 1`, `PXc`, `nuXc` | `ThmE/Hypotheses.lean` | *literally* our `μ_κ`, `ℓ₁,χ`, `P_{X,χ}`, `ν_{X,χ}` |
| …its facts bundle | `structure GammaFactsChi (κ q : ℕ)` (9 fields: even, smooth, monotone, Stirling, `\|μ′\|`, `∫μ`, `∫μ²`, …), discharged by `GammaChi.gammaFactsChi (hκ : κ ≤ 1) (hq : 1 ≤ q)` | `ThmE/GammaFactsChiProof.lean` | explicit constants `20/2π`, `24/π` |
| …**conductor-uniformly** | `gammaFactsChi_uniform : ∃ C, ∀ κ q, κ ≤ 1 → 1 ≤ q → GammaFactsChiBounded κ q C`; `int_muq_uniform`, `int_muq_sq_uniform` | same, `ThmE/IntMuChi.lean` | one constant for all parities and all moduli |
| **conductor-uniform density** | `localCountChi_uniform_proof : ∃ A₀, 1 ≤ A₀ ∧ ∀ q [NeZero q] (χ), 1 < q → χ.IsPrimitive → ∀ t, (NcountL χ t (t+1) : ℝ) ≤ A₀ · log (q·(\|t\|+3))` | `ThmE/LocalCountChi.lean` | **exactly `lem:tail`'s input**, `A₀ = max 1 (10/log(0.95/0.84))` |
| RvM(χ), uniform | `mainChi_uniform_aux`, `reZeroSetL_card_le_uniform`, `backlund_horizontalChi_uniform`, `LFunction_growth_right_uniform`, `rvmChi` | `ThmE/{MainTermChi,ReZeroCountChi,LGrowth,RvMChi}.lean` | |
| **the seam, incl. reflection** | `LFunction_conj`, `analyticOrderAt_LFunction_conj`, `analyticOrderAt_LFunction_one_sub`, `L_reflect_zero`, `L_mult_reflect`, `LSeam_of`, `rootNumber_ne_zero` | `ThmE/SeamL.lean` | this is `lem:blocks`'s involution, proved |
| Montgomery–Vaughan | `MVHilbert`, `MVDiag`, `mvDiag_thirteen : MVDiag 13`, `mv_hilbert : ∃ C, 0 < C ∧ MVHilbert C` (C = 26), `spacing_sq`, `spacing_four`, `two_point`, `Uform_le`, `eigenBound_thirteen` | `MV/*`, `MV.lean` | pure finite-index inequality, character-blind |
| MV consumers | `O1_bound`, `O1_bound_chi`, `O1_bound_w`, `PPKernel.*`, `sumA2gCoprime`, `sumA2gCoprime_upper/lower`, `prop_PP_chi_uniform` | `PrimeSideB/PP*.lean`, `ThmE/PPChi.lean`, `XiPrime/PrimeSide/PP.lean` | `prop_PP_chi_uniform`'s docstring: "the ∃ C T₀ sit outside (q, c)" |
| prime-side ends, ν-generic | `lem_ends_nu`, `lem_ends_nu_W` (any continuous ν with `NuBound p B ν`; `C, T₀` depend only on `cϱ, lam`) | `PrimeSideA/Ends.lean` | **density-generic — the hook for a family density** |
| …its χ instance | `lem_ends_chi (hΓq) (hcheb) (hc) (hlam) (hq)` | `ThmE/PrimeSideChi.lean` | constant depends on `q` via `muq_nuBound`'s `C₀ ≳ log q` |
| per-χ trace / cross / μμ | `prop_trace_chi`, `eq_Msplit_chi`, `prop_cross_muP_chi_proved`, `prop_mumu_chi` | `ThmE/{PrimeSideChi,CrossMuPChi,MuMuChi}.lean` | fixed χ |
| **abstract assembly** | `thmE_A_abstract (Z κ q cf P …)`, `thmE_BC_core`, `Assembly.count_certificate`, `count_certificate_c3`, `N0star_lower_moment`, `Assembly.eps_form_twoThirds` | `ThmE/AssemblyQ.lean`, `Assembly/Certificate.lean` | fully abstract in `(Z, κ, q, cf, P)`; no χ, no L-function |
| trace bundles | `TracesBoundsChi`, `ThmTracesHypChi`, `mainTr2Chi T = T·L/(2π)·(ell1q² + L²/3)`, `lam1q T = L T / ell1q q T`, `thm_traces_chi`, `tracesBoundsChi_of_factsChi` | `ThmE/{TracesHypChi,TracesChi}.lean` | `mainTr2Chi` normalises to `1/λ₁ + λ₁/3` — **our `m(λ)`** |

Three things the inventory establishes that were *not* obvious from the
article:

- **The article's `μ_κ`, `ℓ₁,χ`, `ν_{X,χ}` and `ϱ_B` are already Lean
  objects upstream, under the names `muq`, `ell1q`, `nuXc`, `rhoTwo`.**
  There is no need to redefine any of them.
- **`m(λ) = 1/λ + λ/3` is already the upstream trace main term**, in the
  form `mainTr2Chi T = T·L/(2π)·(ell1q q T² + L T²/3)` read at
  `lam1q T = L T / ell1q q T`. §4 `lem:diag` is therefore much less of a
  bespoke computation than the article's presentation suggests.
- **The conductor-uniform zero density that `lem:tail` Step 4 asks for
  exists verbatim** (`localCountChi_uniform_proof`), one absolute `A₀`
  over all primitive `χ` mod all `q > 1`. This was the single largest
  open risk in a first reading and it resolves affirmatively.

And two things it establishes on the debit side:

- **The stretched-exponential decay is not proved anywhere.** `Taper`'s
  decay is *polynomial*: `|φ̂(r)| ≤ ψ(r) = min(L, 2/|r|, c_ϱ/(w r²))`
  (`abs_phiHatR_le_psi`, `psi` in `Zeta23/Defs.lean`). The Gevrey layer
  supplies only the L¹ derivative bounds that would *imply*
  `|φ̂(r)| ≪ e^{−c√(w|r|)}`; the optimization over `k` is absent. This is
  node Z12 and it is the hardest window item.
- **The `q`-uniformity bottleneck is where the authors say it is.**
  `ThmE/TracesHypChi.lean`'s own docstring: *"all constants may
  additionally depend on q (q fixed in [thm:E]; recorded for the
  hybrid-range question [rem:otherL](i))"*. So `TracesChi.lean` and
  `AssemblyQ.lean` are exactly the files node A5 must re-do, and
  `PaperInputsChiBounded` does not exist (the `Bounded` variants stop at
  `GammaFactsChiBounded` and `ChebyshevMertensCoprimeBounded`).

### 0.3 Mathlib coverage, verified against the pinned revision

Spot-checked by grepping the local cache at
`lean/ZetaGap/.lake/packages/mathlib/Mathlib` (7 GB, present).

**Present** (verified, exact names):

- `DirichletCharacter.LFunction`, `LFunction_eq_LSeries`,
  `differentiable_LFunction`, `gammaFactor`, `completedLFunction`,
  `rootNumber`, `LFunction_eq_completed_div_gammaFactor`, and the
  functional equation `DirichletCharacter.completedLFunction_one_sub`
  (`Mathlib/NumberTheory/LSeries/DirichletContinuation.lean:284`), plus
  `ZMod.completedLFunction_one_sub_even` / `_odd`.
- `DirichletCharacter.sum_char_inv_mul_char_eq`
  (`Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:80`) —
  already consumed by `Lemma42.lean`.
- **Sylvester's law of inertia** in quadratic-form language:
  `QuadraticMap.sigPos`, `sigNeg`, `sigPos_isGreatest`,
  `exists_finrank_eq_sigPos_and_posDef`, `le_sigPos_of_posDef`,
  `QuadraticMap.Equivalent.sigPos_eq`, `sigPos_add_sigNeg_add_radical`
  (`Mathlib/LinearAlgebra/QuadraticForm/Signature.lean`). Upstream's
  `posIndex` is the matrix-side equivalent and is what we will actually use.
- Hermitian spectral theory: `Matrix.IsHermitian.spectral_theorem`,
  `Matrix.IsHermitian.eigenvalues`, `Matrix.IsHermitian.trace_eq_sum_eigenvalues`
  (`Mathlib/Analysis/Matrix/Spectrum.lean:141,65,238`), `Matrix.PosSemidef`
  (`Mathlib/Analysis/Matrix/PosDef.lean`), `Matrix.rank`
  (`Mathlib/LinearAlgebra/Matrix/Rank.lean:134`), `Matrix.frobenius_norm_def`
  (`Mathlib/Analysis/Matrix/Normed.lean:550`).
- Poisson summation: `Real.tsum_eq_tsum_fourier_of_rpow_decay`,
  `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable`,
  `SchwartzMap.tsum_eq_tsum_fourier`
  (`Mathlib/Analysis/Fourier/PoissonSummation.lean:206,195,220`) — the
  route upstream's `Poisson.lean` already took.
- `ArithmeticFunction.vonMangoldt` with notation `Λ`, `vonMangoldt_le_log`,
  `vonMangoldt_apply_prime`, …
  (`Mathlib/NumberTheory/ArithmeticFunction/VonMangoldt.lean`).
- `Finset.sum_mul_sq_le_sq_mul_sq` (Cauchy–Schwarz,
  `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean:159`).
- `Complex.digamma := logDeriv Gamma`, `digamma_apply_add_one`,
  `meromorphic_digamma`
  (`Mathlib/Analysis/SpecialFunctions/Gamma/Digamma.lean`).
- `MulChar.inv_apply'` (`Mathlib/NumberTheory/MulChar/Basic.lean:323`).

**Absent** (checked, do not assume) — every one of these has an upstream
substitute named above:

- **von Neumann's trace inequality** — nothing in the pinned Mathlib.
- **Weil's explicit formula**, in any form.
- **Riemann–von Mangoldt / zero counting** for ζ or for `L(s,χ)`.
- **Chebyshev's `ψ(X) ≪ X`** — `Mathlib/NumberTheory/Chebyshev.lean` is
  Chebyshev *polynomials*. Our `sum_vonMangoldt_le` and upstream's
  `Zeta23/Chebyshev.lean` are the substitutes.
- **Any large sieve**, hybrid or additive. Appendix C's `C_HLS = 16` has
  no Mathlib *or* upstream ancestor; it is off the critical path for
  Theorem 1.1 (it feeds Theorem S in §10) and is excluded from this plan.
- **Complex Stirling in a strip / asymptotics of `log Γ`.**
  `Analysis/SpecialFunctions/Stirling.lean` is only `n! ∼ √(2πn)(n/e)ⁿ`;
  `Digamma.lean` carries no asymptotic expansion. Upstream's
  `GammaFacts/StirlingVert.lean` (`re_digamma_stirling'`, stated for a
  general abscissa `a ∈ (0,1]`, which is precisely why parity `κ` and the
  conductor cost it nothing) is the substitute.
- **Conjugation symmetry of `LFunction`** — not in
  `DirichletContinuation.lean`, but proved upstream as
  `Zeta23.ThmE.LFunction_conj` in `ThmE/SeamL.lean`.

---

## 1. The dependency DAG as the main theorem actually needs it

**42 nodes**, in five layers. Status legend:

- **[done]** — proved in `lean/ZetaGap`
- **[z23]** — importable/adaptable from `zeta-23-lean` (declaration named)
- **[mathlib]** — Mathlib-supported (lemmas named and verified in §0.3)
- **[new]** — genuinely new

Arrows read "consumes". Grades S/M/L/XL are defined in §2.

### Layer D — setup and definitions (§1)

| # | node | §-ref | consumes | status | grade |
| --- | --- | --- | --- | --- | --- |
| D1 | `window`: the Gevrey flat-top `φ` with integral-of-bump ramp `ϱ_B`, `I_b`, `w = 1`, `a = L⁻¹∫φ²` | §1, App. A.2 | — | **[z23]** `rhoTwo`, `gevreyProfile_rhoTwo`, `Params.phi`, `Taper.aConst` | M |
| D2 | `lattice`: `τ_k = T + 2πk/L`, `d = ⌊LT/2π⌋`, `X = e^L`, `l = log(qT/2π)`, `λ`, `L = λl` | §1 | — | **[z23]** `Params`, `Params.tau/L/d`, `Zeta23.l`, `ell1q` | S |
| D3 | `gram`: Weil-form Gram matrix `G_χ` on `f_k = φ(u)e^{−iτ_k u}`; `Ĝ_χ = G_χ/(aL²)`; near-window `Â_χ`, tail `Ê_χ` | §1 | D1, D2, P1 | **[z23]** `Gz/Gp/Gentry`, `AssemblyQ.GpChi`, `GentryChi` | M |
| D4 | `counts`: `N_χ`, `N⁰ˢ_χ`, `s₁`, `s₂`, `p`, `N_on`, buffered `I′` | §1 | — | **[done]** partly; **[z23]** `NcountL`, `N0starL`, `N0simpleL`, `NdistL`, `NsimpleL`, `ZeroBlockData` | S |

### Layer Z — the zero side (§3)

| # | node | §-ref | consumes | status | grade |
| --- | --- | --- | --- | --- | --- |
| Z1 | `LFunction_conj`: `conj (L(s̄, χ)) = L(s, χ⁻¹)` | §3 `lem:blocks`, `lem:tail` Step 4(b) | — | **[z23]** `ThmE.LFunction_conj` (`SeamL.lean`) | S |
| Z2 | `zero_reflection`: `ρ ↦ 1 − ρ̄` preserves `zerosIn χ` with multiplicity | §3 `lem:blocks` | Z1 | **[z23]** `L_reflect_zero`, `L_mult_reflect`, `analyticOrderAt_LFunction_one_sub`, `LSeam_of` | S |
| Z3 | `blocks`: `Â_χ = P_χ + Q_χ`, `P ⪰ 0`, `rank P ≤ s₁+s₂`, `tr P ≤ N_on`, `n₊(Q) ≤ p` | §3 `lem:blocks` | Z2, D3 | **[z23]** `ZeroBlockData`, `rank_blockP_le`, `posIndex_blockQ_le`, `Non_add_two_p_le_Ncount` | M |
| Z4 | `posIndex` / Sylvester's law | §3 Steps 1–2 | — | **[z23]** `LinAlg/{Sylvester,PosIndex,Inertia}.lean` | S |
| Z5 | `vonNeumann_trace_ineq` | §3 Step 1 | — | **[z23]** `LinAlg/VonNeumann.lean` | S (import) / XL (reprove) |
| Z6 | `rank_trace_matrix`: `‖P+Q‖²_F ≥ c·tr P − (c²/4)r + 2c·tr Q − c²b` | §3 Step 1 | Z4, Z5 | **[z23]** `rank_trace_ineq`, `rank_trace_ineq_two`, `rank_trace_mult` | S |
| Z7 | `fullgrid`: `∑_{k∈ℤ} φ̂(τ−τ_k)² = aL²` (AF26 Lemma 2.1) | §3 Step 2, §4 Step 1 | D1, D2 | **[z23]** `Taper.hasSum_phiHatR_sq`, `Params.tsum_phiHatR_sq` | M |
| Z8 | `regroup`: `P₁ := (aL²)⁻¹∑_{ρ∈S₁}u_ρu_ρᵀ`; `rank P₁ ≤ s₁`, `tr P₁ ≤ s₁`, `n₊(Q′) ≤ s₂+p` | §3 Step 2 | Z3, Z4, Z7 | **[new]** (our one-notch-finer refinement of `ZeroBlockData`) | L |
| Z9 | `ranktrace`: `s₁(χ) ≥ 4 tr Â_χ − 2N_χ(I′) − ‖Â_χ‖²_F` | §3 `lem:ranktrace` | Z6, Z8 | **[new]**; cf. **[z23]** `Assembly.count_certificate` | M |
| Z10 | `ranktrace_distinct`: the `5/6` branch | §3 Step 3 | Z6, Z8 | **[z23]** `count_certificate_c3` | S |
| Z11 | `gevrey_leibniz`: `‖ϱ_B^{(k+1)}‖ ≤ I_b⁻¹(k+1)(k!)²9^k`, and the L¹ form | App. A.2 | **[done]** `cauchy_envelope_bound` | **[z23]** `gevrey_expNegInvGlue`, `gevreyProfile_rhoTwo`, `integral_abs_iteratedDeriv_phi_le` | M |
| Z12 | `gevrey_transform`: `\|φ̂(r)\| ≤ C_ϱ(1+w\|r\|)\|r\|⁻¹e^{−(2/3)√(w\|r\|)}` | App. A.3, §3 `lem:gevrey` | Z11, D1 | **[new]** — the `k ≈ ⅓√(w\|r\|)` optimization is *absent upstream*; only the polynomial `ψ`-envelope exists | XL |
| Z13 | `gevrey_strip`: the `\|Im z\| ≤ ½` version, factor `e^{L\|y\|/2}` | App. A.4, §3 `lem:gevrey` | Z12 | **[z23]** `Taper.norm_phiHat_le` + Z12 | M |
| Z14 | `density_uniform`: `N_χ(t+1) − N_χ(t) ≤ A₀ log(q(t+3))`, one `A₀` for all `χ` mod all `q` | §3 `lem:tail` Step 4 | — | **[z23]** `localCountChi_uniform_proof` | S |
| Z15 | `rank_one_trace_norm`: `‖uuᵀ‖₁ = ‖u‖₂²` | §3 `lem:tail` Step 1 | **[mathlib]** `Matrix.PosSemidef` | **[z23]** `Tail/RankOne.lean` | S |
| Z16 | `tail`: `‖Ê_χ‖₁ ≪ C_ϱ²X^{1/2}L D₀ log(qT) e^{−2c_ϱ√(wD₀)}` | §3 `lem:tail` | Z13, Z14, Z15, D3 | **[new]** — upstream `Tail/*` is built for the polynomial envelope | XL |
| Z17 | `tail_cor`: `θ₀ = O((log q)^{−K})` ∀K at `D₀ = (3λ/8)²(1+ε₀/4)²l²`; `D₀l = o(Tl)` | §3 `cor:tail` | Z16 | **[new]** | M |

### Layer P — the averaged trace and second moment (§4)

| # | node | §-ref | consumes | status | grade |
| --- | --- | --- | --- | --- | --- |
| P1 | `EF_gabor`: `tr Ĝ_χ = ∫ S dν_{X,χ}`, `ν = μ_κ + P_{X,χ}`, prime sum terminating at `n ≤ X`, **no pole term** | §4 Step 1 | D1–D3, Z7 | **[z23]** `EF_lit_chi`, `explicitFormulaPaperChi_of_lit`, `EF_lit_chi_L`, `GzGpChi.EFrhs_eq_GpChi` | L |
| P2 | `S_props`: `0 ≤ S ≤ 1`, `∫ S = 2πd/L = T + O(1)` | §4 Step 1 | Z7 | **[new]**, small | S |
| P3 | `mu_kappa`: `μ_κ` even/smooth/monotone/Stirling/`\|μ′\|`/`∫μ`/`∫μ²` | §4 Step 2, App. B.2–B.3 | — | **[z23]** `muq`, `GammaFactsChi`, `gammaFactsChi`, `gammaFactsChi_uniform` | S |
| P4 | `RvM_chi`: `N_χ(T,2T) = (T/2π)ℓ₁,χ + O(log qT)` | §4 Step 2, App. B.4 | Z14, P3 | **[z23]** `rvmChi`, `mainChi_uniform_aux` | M |
| P5 | `riemann_sum`: `(aL²)⁻¹∑_{k<d}∫φ̂²μ_κ = ∫_T^{2T}μ_κ + O(l) = N_χ(1+O(l/T))` | §4 Step 2 | P3, P4, Z7, Z12 | **[z23]**-assisted (`prop_trace_chi`, `prop_mumu_chi`) | L |
| P6 | `chars`: the three character-sum identities | §4 `lem:chars` | — | **[done]** | — |
| P7 | `prime_avg`: `\|avg_χ ∫ S·P_{X,χ}\| ≪ T log X(√X/q + q^{−1/2})` | §4 Step 3 | P2, P6, **[done]** `ap_vonMangoldt_sum_le`, `vonMangoldt_sum_le`, `ap_rsqrt_sum_mem_le`, `far_class_lower` | **[new]** — *nothing upstream averages over χ* | M |
| P8 | `trace`: `(q−2)⁻¹∑_χ tr Ĝ_χ = ⟨N⟩(1 + O(𝒯_q))`, `𝒯_q ≪ l/T + q^{−1/2+o(1)}` | §4 `lem:trace` | P1, P5, P7 | **[new]** assembly | L |
| P9 | `window_functional`: `g = φ²⋆φ²`; the finite-`L` shape `a²(b + λ₁²J_T)` and its limit | §4 `lem:diag`, `gevrey-window-functional.md` | D1 | **[z23]** `Taper.g`, `Aphi`, `integral_PhiR_sq = 2πbL`, `mainTr2Chi` | L |
| P10 | `diag`: coefficient `[φ(q)−1]/(q−2) = 1` exactly; `(T/π)∑_{(n,q)=1}Λ(n)²/n·g(log n) + O((log q)²/q)`; `m(λ) = 1/λ + λ/3`, read at `λ₁ = L/ℓ₁,χ` | §4 `lem:diag`, §6 (R4) | P6, P9, **[done]** `vonMangoldt_sq_div_self_sum_le` | **[z23]** `sumA2gCoprime`, `sumA2gCoprime_upper/lower`, `diag_estimate_chi` + **[new]** family coefficient | L |
| P11 | `weights` (R5): `\|∫(n/m)^{iτ'}\| ≤ min(T, 2/\|log(m/n)\|)`, same-sign `2/log(mn)`, outer `2πbL`; `b := L⁻¹∫φ⁴` | §6 (R5), §7 (G2) | D1 | **[new]**; cf. **[z23]** `Aminus`, `AminusPh`, `inv_two_mul_le_abs_log_sub` | M |
| P12 | `offdiag`: four congruence classes `≪ X(log X)³/q + √X(log X)³/√q + (log qX)³ = o(Tl)` | §4 `lem:offdiag` | P11, **[done]** `lemma44_total` et al. | **[new]** glue only | S |

### Layer R — the reduction through §5 of the source (§6)

| # | node | §-ref | consumes | status | grade |
| --- | --- | --- | --- | --- | --- |
| R0 | `second_moment_identity`: `L²·tr G̃_χ² = ∬ K(τ,τ′)²ν_χ(τ)ν_χ(τ′)` (source (5.6)) | §6 preamble | D3, P1 | **[z23]** `trGtildeSqChi`, `eq_Msplit_chi`, `Mform` | M |
| R1 | `O1_O2`: the `−(q−2)⁻¹`-weighted unrestricted bilinear sums, `𝒪₁ ≪ L²X/(q−2)`, `𝒪₂ ≪ XL/(q−2)` | §6 (R1), App. B.7 | P6, P11, R0 | **[z23]** `O1_bound_chi`, `O2_estimate_chi`, `mv_hilbert` + **[new]** the `(q−2)⁻¹` weighting | M |
| R2 | `Bbar` (Lemma F): `avg_χ\|S_χ(τ)\|² ≤ (1+1/(q−2))∑Λ²/n ≤ (1+…)L(L+2)`, τ-uniform; `B̄_I² ≤ 0.229 l²` | App. B.2 | — | **[done]** `decoupling_le` + `vonMangoldt_sq_div_self_sum_le`; parity blocks and (iv) to state | S |
| R3 | `end_effects`: Lemma 5.4 under the function-valued majorant `B̄(τ)B̄(τ′)`; `\|ℰ₁\| ≪ L³B̄_I²Ψ₀`, `\|ℰ₂\| ≪ L³B̄_I²Ψ₀ log T` | §6 (R2), App. B.6, §7 (G1) | R0, R2, Z12 | **[new]**; the ν-generic `lem_ends_nu` is the hook — it takes *any* continuous ν with `NuBound p B ν` | L |
| R4 | `arch_square` (R3): Prop. 5.5 per parity → the `2πbL∫μ̄²` term | §6 (R3) | P3 (`int_mu_sq`), P6 | **[z23]** `prop_mumu_chi`, `int_muq_sq_uniform` | M |
| R5 | `parity_cross` (R6): `μ_κ × P` cross terms → single prime sums over `n ≡ ±1` | §6 (R6) | **[done]** `sum_even_characters`, `sum_odd_characters`; P7 | **[z23]** `prop_cross_muP_chi_proved` + **[new]** averaging | M |

### Layer A — assembly and endgame (§5)

| # | node | §-ref | consumes | status | grade |
| --- | --- | --- | --- | --- | --- |
| A1 | `A_to_G`: `Â_χ → Ĝ_χ` costing `O(‖Ê_χ‖₁(1+‖Ĝ_χ‖_F))` plus buffer return `N_χ(I′∖I) ≪ D₀l` | §5, §3 Step 4 | Z16, Z17, D3 | **[z23]** `TailInputs`, `Weyl.weyl_posIndexAbove_le` | M |
| A2 | `average_certificate`: linearity in `tr`, `‖·‖²_F` with χ-free coefficients ⇒ termwise family average | §5, §3 "per-character adaptation (b)" | Z9, A1 | **[new]** | S |
| A3 | `H_lower`: `⟨s₁⟩/⟨N⟩ ≥ H(λ) − o(1)` | §5 | A2, P8, P10, P12, R1, R3, R4, R5 | **[new]**; skeleton from **[z23]** `thmE_A_abstract` | L |
| A4 | `Hfun`: `H(λ) ≤ 2/3`; `H(1−δ) ≥ 2/3 − 2δ` | §5 | — | **[done]** `Hfun_le`, `Hfun_endgame` | — |
| A5 | `admissibility`: conditions A1–A8, and Table 4's uniformity of every error at `λ(q) = 1 − 1/loglog q` | §1, §5 | all of Z, P, R | **[new]**, cross-cutting; upstream flags `TracesHypChi`/`AssemblyQ` as exactly this bottleneck | XL |
| A6 | `main`: discharge `family_averaged_two_thirds`; `5/6` variant via Z10 | §1 Thm 1.1 | A3, A4, A5 | **[new]** | M |

### DAG shape and status distribution

Of the 42 nodes: **6 done** (D4 partial, P6, P12-inputs, R2, A4, and the
Cauchy envelope inside Z11), **18 importable/adaptable from
`zeta-23-lean`**, **3 Mathlib-supported outright**, **15 genuinely new**.

The graph is acyclic as written — §6 (R5), "What the decoupling
establishes", removes the edge that would close the cycle
(R2) → family kernel bound → `lem:offdiag` → (R5) → (R2), by proving
Lemma F from orthogonality, a Chebyshev–Mertens diagonal bound and
`X < q/2` alone. Our node R2 is already `sorry`-free in
`DecouplingLemma.lean`, so that acyclicity is machine-witnessed rather
than asserted.

Three critical paths dominate, and after the inventory only two of them
are long:

```
D1 → Z11 → Z12 → Z13 → Z16 → Z17 → A1 → A3 → A6      (the tail path — XL, XL)
P6 → P7 → P8 → A3 → A6                                (the family path — the new mathematics)
R2 → R3 → A3 → A6                                     (the (G1) path)
```

The explicit-formula path `D1,D2 → Z7 → P1 → P5 → P8` and the diagonal
path `D1 → P9 → P10` are, on the evidence of the inventory, largely
import-and-instantiate.

---

## 2. Difficulty grades

Scale, calibrated against the ZetaGap corpus already in the repo:
**S** ≤ ~80 lines / one sitting; **M** ~80–300 lines, one focused
session; **L** ~300–800 lines, several sessions, real mathematical
content; **XL** > 800 lines and/or an open-ended analytic estimate whose
Lean shape is not yet obvious.

One-line justifications for the non-obvious grades:

- **D1 (M)** — `rhoTwo` *is* `ϱ_B`, but upstream normalises the Gevrey
  constants as `GevreyProfile 2 (36/e) (2e⁸)` where Appendix A uses
  `(k!)²9^k` with `I_b = 7.0299·10⁻³`. Reconciling the two normalisations
  (and checking that `36/e` does not degrade the exponent below `2/3`) is
  the work.
- **Z3 (M)** — `ZeroBlockData` has the pairing involution, `blockP`,
  `blockQ` and `Non_add_two_p_le_Ncount` already; the work is
  instantiating it at `LZeros` and at our buffered window `I′`.
- **Z7 (M)** — the identity is proved; the hypotheses
  (`‖φ̂(s)‖(1+s²)` bounded, `2w ≤ L` resp. `8w ≤ L`) must be discharged
  for our profile, which is where Z11 feeds in.
- **Z8 (L)** — genuinely ours: upstream's `blockP` carries *all* on-line
  zeros, while §3 Step 2 regroups "one notch finer" so that `P₁` carries
  the **simple** on-line zeros only. That refinement is what turns the
  `4`-charge into the `3`-charge and is the source of the `2/3`.
- **Z5, Z6 (S if imported)** — verbatim reusable; **XL if reproved**, since
  von Neumann's trace inequality needs the doubly-stochastic/monovariance
  route that `LinAlg/VonNeumann.lean` builds over three files.
- **P1 (L, was XL)** — downgraded because `EF_lit_chi` is stated for an
  abstract `(κ, q, c, Z)` and never mentions `LFunction`. See H-runner-up
  below for what remains.
- **P10 (L, was XL)** — downgraded because `mainTr2Chi` already *is*
  `1/λ₁ + λ₁/3` and `sumA2gCoprime_upper/lower` already handle the
  coprimality-restricted diagonal. What remains is the family coefficient
  `[φ(q)−1]/(q−2) = 1` and the `λ₁`-vs-`λ` reading.
- **P12 (S)** — the counting is entirely done in `Lemma44.lean`; only the
  weight (P11) and the division by `Tl` are missing.
- **R3 (L, was XL)** — `lem_ends_nu` and `lem_ends_nu_W` are *density-
  generic*: they accept any continuous `ν` with `NuBound p B ν`, and their
  `C, T₀` depend only on `(cϱ, lam)`, not on `ν` or `B`. Substituting the
  averaged kernel is therefore an instantiation, not a re-proof — which
  is exactly what item (G1) asked and could not verify from prose.

### The three hardest nodes

Note that after the inventory the ranking changed. `P1` (explicit formula)
and `P9/P10` (the diagonal), which a first reading puts at the top, both
drop — upstream carries them. What remains hardest is the two places the
article's own window departs from upstream's, plus the uniformity spine.

#### H1 — Z12, the stretched-exponential transform decay (XL)

*Why hard.* This is the one node the inventory certifies is **absent
upstream**, and it is load-bearing for everything downstream on the tail
path. Upstream proves the polynomial envelope
`|φ̂(r)| ≤ ψ(r) = min(L, 2/|r|, c_ϱ/(w r²))` (`abs_phiHatR_le_psi`) and
separately the Gevrey L¹ derivative bound
`∫|φ^{(k)}| ≤ 2Bw(A/w)^k k^{2k}` (`integral_abs_iteratedDeriv_phi_le`).
The step joining them — `k`-fold integration by parts to get
`|φ̂(r)| ≤ 2w‖ϱ_B^{(k)}‖(w|r|)^{−k}|r|^{−1}`, then *optimizing over `k`* at
`k ≈ ⅓√(w|r|)` — is not there. It is hard in Lean for three separate
reasons: the optimum is at a non-integer `k` so the discrete minimisation
needs a floor/ceiling argument; the Gevrey-2 base must come out as `9`
(the crude `2^k` Leibniz form gives base `18` and hence exponent
`2/√18 = 0.4714` instead of `2/3`, which the article flags explicitly);
and Stirling has to be applied to `k^{2k}` in a direction Mathlib's
`Stirling.lean` does not directly supply.

*Strategy.* Split into a **pure scalar optimization lemma** and an
**analytic transfer**. The scalar lemma —
`∀ r ≥ 1, ∃ k, C·A^k·k^{2k}·(wr)^{−k} ≤ C′·e^{−(2/3)√(wr)}` — is
real-variable only, has no Fourier content, and can be attacked
immediately (see W3). The transfer is then `k`-fold integration by parts
against a compactly supported `C^∞` function, which Mathlib supports via
`intervalIntegral.integral_deriv_mul_eq_sub` iterated, or more cleanly by
`Real.fourierIntegral` and `iteratedDeriv`. Keep the polynomial prefactor
`(1 + w|r|)` rather than discarding it — the article's Step 2 of
`lem:tail` uses it.

*De-risking intermediates.* (i) `pow_two_pow_le_exp_neg_sqrt`: the scalar
optimum, S/M. (ii) `fourier_iterated_parts`: `|φ̂(r)| ≤ ∫|φ^{(k)}|·|r|^{−k}`
for compactly supported `C^∞` `φ`, M — reusable and independently useful.
(iii) `gevrey_base_nine`: that the exact Leibniz evaluation
`∑_j j!(k−j)! ≤ (k+1)k!` gives base `9` not `18`, S — this is the step
the article says an earlier draft got wrong, and it is cheap to pin.

#### H2 — Z16, the trace-norm tail against that envelope (XL)

*Why hard.* Four nested estimates, each of which is where the article
records a past correction, and upstream's `Tail/*` (36 theorems) is built
for the *polynomial* envelope, so it gives the shape but not the content.
(a) The strip factor `e^{L|y|} ≤ X^{1/2}` enters here and nowhere else and
must be paid for by the stretched exponential — the whole role of the
`(1+ε₀/4)²` slack in `D₀`. (b) The monotone-sum comparison
`∑_{k<d}F(|γ−τ_k|) ≤ F(D) + h⁻¹∫_D^∞F` needs `F` decreasing, proved by an
explicit `(log F)′ < 0`, then the isolated term absorbed via
`F(D)/F(D+1) ≤ 4e^{2/3}`. (c) The shell sum splits at `j = T`, and that
split is the *only* consumer of condition A6 (`D₀ ≤ T`); the `j > T` block
pays a `√j` out of half the stretched exponential. (d) The density (Z14)
enters through three blocks, the third needing the `χ ↔ χ̄` reflection (Z1)
because `L(s,χ)` zeros are not conjugation-invariant. The article's own
footnote records that the polynomial factor is `D₀ ≍ l²`, not the `√D₀`
earlier drafts carried — the bookkeeping has already gone wrong once in
prose.

*Strategy.* Bottom-up, four separately-stated lemmas with explicit
constants and **no `≪`**: `tail_shape_decreasing`, `tail_isolated_absorb`,
`tail_integral_eval` (the exact
`∫_D^∞ e^{−2c√(wr)}dr = w⁻¹(√(wD)/c + 1/(2c²))e^{−2c√(wD)}` via `r = s²/w`),
`tail_shell_sum`. Carry a single `TailBounded` structure with the
constants as fields, mirroring `GammaFactsChiBounded`. Prove Z17
(`cor:tail`) **before** Z16 as a conditional lemma over an abstract
`‖Ê‖₁ ≤ …` hypothesis, so A1 and the assembly can be built and tested
while Z16 is still open.

*De-risking intermediates.* (i) `sqrt_succ_sub_sqrt_le_half`:
`√(D+1) − √D ≤ ½` for `D ≥ 1`, S — the hinge of (b). (ii)
`exp_neg_sqrt_integral`: the exact evaluation, M, standalone, reusable in
R3. (iii) `A7_holds`: condition A7 with `C_ϱ = 2e^{9/2}/I_b = 6.56·10⁸`
restored rather than absorbed — the article stresses this is a genuine
condition, not a formality, and having it as a checked inequality early
prevents an `O(·)`-swallowed constant from hiding a false threshold.

#### H3 — A5, the `λ(q)`-uniformity spine (XL)

*Why hard.* At `λ = λ(q) = 1 − 1/loglog q`, the bandwidth depends on `q`,
so every `∃ C` and `∃ T₀` produced anywhere in Z, P, R must be uniform in
`(q, χ, λ)`. This is the same failure mode `thmE_A₀`'s `∃ T₀` embodies,
and it is why that theorem is not importable. The inventory pins the
bottleneck precisely: upstream *has* uniform versions of the Gamma side
(`gammaFactsChi_uniform`), the density (`localCountChi_uniform_proof`),
Backlund (`backlund_horizontalChi_uniform`), the main term
(`mainChi_uniform_aux`), Chebyshev (`chebyshevMertensCoprimeBounded`),
growth (`LFunction_growth_right_uniform`) and the prime product
(`prop_PP_chi_uniform`) — but **not** of `lem_ends_chi` (whose constant
carries `C₀ ≳ log q` through `muq_nuBound`), **not** of `TracesBoundsChi`
(whose own docstring says "all constants may additionally depend on q"),
and there is **no `PaperInputsChiBounded`** bundle at all.

*Strategy.* Make it a design decision on day one, not a cleanup at the
end. Declare a `FamilyInputs`/`…Bounded` structure whose every field
carries the constant as an explicit parameter, in the shape upstream
already uses for `GammaFactsChiBounded κ q C`, and **never write `∃ C`
inside a node A5 must later re-quantify**. Table 4 of §5 then becomes one
proof obligation per row rather than a global re-audit.

*De-risking intermediates.* (i) `FamilyInputsBounded` itself, assembled
from the six uniform theorems that already exist — one session, and it is
week-one item W2 below. (ii) `muq_nuBound_uniform`: making `lem_ends_chi`'s
`C₀` explicit in `log q` so the `q`-dependence is visible rather than
existential, M — the inventory identifies this as "one lemma". (iii) A
`Table4` file that states each of the six rows as a separate `theorem …
: … = o(1)` with the constant exposed, written early against `sorry`s and
discharged as the nodes land — it converts A5 from a final audit into a
running checklist.

### Runners-up, and why they did not make the three

- **P8 / P7, the family average** — this is the *new mathematics* (nothing
  upstream sums over a character group) but per node it is M/L, because
  ZetaGap's 69 theorems are precisely the arithmetic it needs and
  `sum_nonprincipal_characters` does the orthogonality in one step. It is
  the campaign's intellectual centre, not its formalization cost.
- **P1, the Gabor-state explicit formula** — dropped to L. What remains:
  reconciling upstream's `EF_lit_chi` (a transcription of [IK04, Thm 5.12],
  carrying an explicit "faithfulness caveat" in `ThmE/Final.lean`) with
  the article's citation of AF26 (2.2), and proving the sharp cutoff
  `n ≤ X = e^L` from `supp φ ⊂ [−L/2, L/2]` rather than assuming it —
  Appendix B.1(b) insists that cutoff is exact, not an approximation.

---

## 3. Campaign order, milestones, effort

**Assumptions behind the numbers.** One *agent-session* = one focused
Claude Code session against a warm Mathlib cache, producing on the order
of 80–250 lines of compiling Lean for routine material and 40–80 for hard
analysis, including the `lake build` loop. Calibration: `lean/ZetaGap` is
3 243 lines / 69 theorems and, per `PLAN.md` and `WORKLOG.md`, took
roughly 25–35 such sessions between 11 and 15 August. The estimates assume
the vendoring decision of §4 goes through; if it does not, add ~70 %
(the import surface is now the majority of the plan).

Ordering principle: **first the nodes that de-risk the most per session**
— those that (a) unlock already-formalized ZetaGap material, (b) test the
vendoring decision cheaply, or (c) settle a constant the article has
already had to correct.

| # | milestone | nodes | sessions |
| --- | --- | --- | --- |
| M0 | **Import spike + uniformity bundle.** Vendor `LinAlg/*`, `ZeroSide*`, `Poisson.lean`, `Taper/{Gevrey,GevreyRamps,GevreyPhi,Strip,Norms,Params}`, `ThmE/{Hypotheses,GammaFactsChiProof,IntMuChi,SeamL,LocalCountChi}` into `ZetaGap/Upstream/` with provenance headers; add `NOTICE`; confirm `lake build` green on our pin; declare `FamilyInputsBounded` and discharge its six already-uniform fields. | Z1, Z2, Z4, Z5, Z6, Z14, Z15, P3, D2 | 10–16 |
| M1 | **Certificate arithmetic formal.** The rank–trace chain above the matrix inequality, over abstract hypotheses, needing no analysis: Step 3 assembly, both branches. | Z9, Z10 | 4–6 |
| M2 | **Weights formal → §4 `lem:offdiag` closed.** The (R5) inner-integral bound and `b := L⁻¹∫φ⁴`; glue onto the existing `Lemma44` counting; divide by `Tl`. *Closes an entire article lemma from material already in this repo.* | P11, P12 | 8–12 |
| M3 | **Zero-side algebra formal.** Block structure at `LZeros`, the finer regrouping, the full-grid identity for our profile. Milestone: *"zero side, algebraic layer formal"*. | Z3, Z7, Z8, D3, D4 | 15–22 |
| M4 | **Window formal.** `rhoTwo` reconciled to Appendix A's constants; **Z12**; strip. Milestone: *"Appendix A fully formal"*. | D1, Z11, Z12, Z13 | 25–40 |
| M5 | **Tail formal.** The four tail sub-lemmas, `cor:tail`, condition A7. Milestone: *"zero side fully formal"* (M3 + M4 + M5 ⇒ §3 complete). | Z16, Z17 | 28–42 |
| M6 | **Explicit formula + archimedean trace.** Gabor-state bridge, `S` properties, Riemann sum, RvM(χ). | P1, P2, P4, P5 | 22–35 |
| M7 | **Prime side, family average.** The averaged prime part and the trace lemma. Milestone: *"§4 `lem:trace` formal"* — the first place the family average does real work, and the first thing in the project that upstream cannot do. | P7, P8, R2 (finish), R5 | 18–28 |
| M8 | **Diagonal.** Autocorrelation, the family coefficient, the `λ₁` reading. Milestone: *"m(λ) = 1/λ + λ/3 formal"*. | P9, P10 | 14–22 |
| M9 | **Reduction (R0)–(R4).** The (5.6) identity, `𝒪₁/𝒪₂` under the `(q−2)⁻¹` weighting, the Lemma-5.4 substitution via `lem_ends_nu`, the archimedean square. | R0, R1, R3, R4 | 20–30 |
| M10 | **Assembly, uniformity, discharge.** `Â → Ĝ`, family averaging, `H` lower bound, A1–A8 and Table 4, then the `sorry`. | A1, A2, A3, A5, A6 | 25–40 |

**Total: 189–293 agent-sessions; central estimate ≈ 240.**

Three intermediate deliverables worth naming, because each is a
publishable state short of the full theorem:

- **After M2 (≈ 22–34 sessions):** §4 `lem:offdiag` is formal end to end
  and the §3 certificate arithmetic is machine-checked. This roughly
  doubles ZetaGap's theorem count using material already in the repo plus
  one vendoring pass, and lets §7's status note say something materially
  stronger.
- **After M7 (≈ 125–190 sessions):** a **hypothesis-bundled Theorem 1.1** —
  the main theorem proved relative to a declared `FamilyInputs` structure
  whose remaining fields are exactly the estimates of M8–M9. This is the
  honest analogue of upstream's `thmE_A` (as opposed to `thmE_A₀`), it is
  reachable at ~55 % of the full cost, and it would be the first formal
  statement anywhere of a family-averaged result of this kind.
  **Recommend treating this as the real target**, with M8–M10 as the
  follow-on that removes the hypotheses.
- **After M10:** the `sorry` is gone.

---

## 4. The import question: lake dependency vs vendoring

**Recommendation: vendor selected files into `ZetaGap/Upstream/`, do not
add a lake dependency.** Reasons, in order of weight.

**License.** `zeta-23-lean` is Apache-2.0 (`LICENSE`, plus a `NOTICE`
recording the `PrimeNumberTheoremAnd` and mathlib derivations under
`Zeta23/FromPNTPlus/`). Apache-2.0 permits vendoring with attribution;
§4 of the licence requires retaining copyright/notice and stating
modifications. So, per vendored file: keep the
`Copyright (c) 2026 Anthropic, PBC … SPDX-License-Identifier: Apache-2.0`
header, add a line naming the upstream path and the `v1.0` tag, and
describe local changes — precisely the convention `Zeta23/FromPNTPlus/`
itself uses, so we copy their own practice. A top-level `NOTICE` must be
added to this repo. No obstacle, but a real obligation, to be executed
once and deliberately in M0.

**Mathlib-pin compatibility: perfect, and that is not an argument for the
dependency.** Their pin is
`rev = "51e6992efd06126df61a496bebf8f49482a4e129"`; ours is
`rev = "v4.33.0-rc2"`, which `lake-manifest.json` resolves to
`51e6992efd0612…` — the same commit. Toolchains are both
`leanprover/lean4:v4.33.0-rc2`. Either route compiles today. The question
is what happens next: their pin is a frozen SHA on a released `v1.0` tag
with no maintenance promise, while ours moves when we next bump Mathlib.
A lake dependency would then force us either to stay frozen with them or
to fork them anyway. Vendoring makes that fork explicit and diffable from
day one.

**Build cost.** `Zeta23` is 316 files / 102 265 lines, and its default
target pulls the whole `FromPNTPlus` PNT prefix, `PairCeiling`'s
`decide`-checked 256-element certificate, `XiPrime` (1 674 theorems) and
both `ThmD`/`ThmDE` towers. Our chain needs perhaps 25–40 of those files.
A lake dependency buys a multi-hour build and a large `#print axioms`
surface for material we never call. (Upstream's own `lakefile.toml`
deliberately keeps its `comparator/` libs out of `defaultTargets` for the
same reason.)

**What to vendor, in order:**

1. `LinAlg/{PosIndex,HermitianPosPart,VonNeumann,Sylvester,Inertia,RankTrace,Weyl}.lean`
   plus `ZeroSide.lean`, `ZeroSide/RankTraceMult.lean` — self-contained
   matrix algebra in `namespace RHLinalg`, no number theory. Hands us Z3,
   Z4, Z5, Z6, Z10 outright. Highest value per line.
2. `Poisson.lean` + `Poisson/PaperFT.lean` — node Z7, character-blind.
3. `Taper/{Gevrey,GevreyRamps,GevreyPhi,Strip,Norms,Params,Basic,Fourier,Decay}.lean`
   **for the ramp and the L¹/strip machinery only** — see the caveat below.
4. `ThmE/{Hypotheses,GammaFactsChiProof,IntMuChi,SeamL,LocalCountChi}.lean`
   (+ `GammaFacts/*` as the import cone requires) — nodes Z1, Z2, Z14, P3,
   including `gammaFactsChi_uniform` and `localCountChi_uniform_proof`.
5. `MV/*` + `MV.lean`, `PrimeSideB/{PPKernel,PPOffDiag}.lean` — node R1.
6. `ThmE/EFLitChi.lean` and its cone (`FullLineChi*`, `ContourChi`,
   `HorizontalChi`, `VerticalLineChi`, `LandauChi`, `GzGpChi`, `MainChi`)
   — node P1. The big one; defer to M6 and re-evaluate, since it may be
   cheaper to depend on the *statement* `EF_lit_chi` (which is
   L-function-free) and vendor its proof cone lazily.
7. `PrimeSideA/{Defs,Basic,EndsCore,Ends}.lean` — node R3, for
   `lem_ends_nu`'s density-generic form.
8. `ThmE/AssemblyQ.lean`, `Assembly/Certificate.lean` — node A3's skeleton.

**Vendor `Taper` with care, and do not inherit its decay.** Upstream's
`Params`-level window is a general `TaperProfile` with a free `w` and
`Valid` requiring `1 ≤ w`, `2w ≤ L` — the same fixed-`w` semantics §1
insists on, so the *convention* matches and `a`, `b`, `aConst_le_one`,
`one_sub_le_bConst` transfer. But its **decay** is the polynomial
`ψ(r) = min(L, 2/|r|, c_ϱ/(w r²))`, not our stretched exponential, and
`Zeta23/Taper/Params.lean` instantiates at `taperProfile_smoothstep`, not
at `rhoTwo`. Take `rhoTwo`, `gevreyProfile_rhoTwo`, `gevrey_expNegInvGlue`
and the L¹ bounds; leave `psi` behind and prove Z12 ourselves. §1 of the
article is explicit that the window convention is load-bearing, and
silently inheriting a decay envelope is the single most likely way to
formalize a false theorem.

**How their fixed-χ statements need generalizing.** Four patterns:

- *Already family-ready, instantiate and go.* `LinAlg/*`, `ZeroSide*`,
  `MV/*`, `Poisson.lean`, `Taper/*` are character-blind.
  `GammaFactsChi κ q`, `muq`, `ell1q`, `PXc`, `nuXc` are already indexed
  by parity and conductor. `gammaFactsChi_uniform`,
  `localCountChi_uniform_proof`, `prop_PP_chi_uniform`,
  `chebyshevMertensCoprimeBounded`, `mainChi_uniform_aux`,
  `reZeroSetL_card_le_uniform`, `backlund_horizontalChi_uniform` already
  quantify over all `(κ, q, χ)` with the constant outside. Nothing to
  generalize — instantiate inside `∑ χ ∈ nonprincipal q`.
- *Already density-generic, substitute the averaged kernel.*
  `lem_ends_nu` / `lem_ends_nu_W` take **any** continuous `ν` with
  `NuBound p B ν`, and their `C, T₀` depend only on `(cϱ, lam)`. Node R3
  substitutes `avg_χ[ν_χ(τ)ν_χ(τ′)] ≤ B̄(τ)B̄(τ′)` here. This is the
  mechanism the article's (G1) closure asserts and could not check from
  prose; upstream's statement shape makes it checkable.
- *Needs the average taken outside — the genuinely new work.*
  `lem_ends_chi`, `prop_trace_chi`, `prop_cross_muP_chi_proved`,
  `prop_mumu_chi` and the `TracesChi` layer are stated for one `χ` through
  `coeff χ` and a `CoeffOK q c` / `CoeffUnimodular q c` bundle, and
  per-character their bounds carry `O(√X)` — fatal at polylogarithmic `T`.
  These are **not** importable as bounds. What *is* importable is their
  decomposition: which terms exist, with which weights (`eq_Msplit_chi`
  splits `MtotalChiA` into `μμ + PP + 2μP`, exactly the article's
  (R3)/(R1)/(R6)). Reuse the skeleton; insert
  `sum_nonprincipal_characters` first; reprove the bound after averaging.
  This is where ZetaGap's 69 theorems already live.
- *Needs the `∃ T₀` inverted.* Everything ending in
  `∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, …` must be restated with
  `T = (log q)^{2+ε₀}` and the threshold moved onto `q`. Mechanically:
  replace `∃ C` by an explicit field in a `Bounded` structure and
  re-derive. Budgeted inside M0 and A5.

**Risk register** (revised after the inventory).

- **R-1 (medium, unchanged).** `EF_lit_chi_L` carries a "faithfulness
  caveat" in `ThmE/Final.lean`: its statement transcribes [IK04, Thm 5.12]
  for `L(s,χ)`, not displayed in the source paper, while §4 Step 1 cites
  AF26 (2.2) — a different normalization. Reconciling them is real work
  inside M6.
- **R-2 (low).** Upstream's `NcountL` uses `∑ᶠ` (`finsum`) where our
  `Ncount` uses `∑'` (`tsum`). Trivial, but settle it once and early or
  every bridge lemma pays.
- **R-3 (RESOLVED — was the largest risk).** The short-interval,
  conductor-uniform density is proved: `localCountChi_uniform_proof` gives
  `∃ A₀ ≥ 1, ∀ q, ∀ primitive χ mod q, ∀ t, N_χ(t, t+1) ≤ A₀ log(q(|t|+3))`
  with `A₀ = max 1 (10/log(0.95/0.84))`. Node Z14 is S, not XL.
- **R-4 (new, high).** The stretched-exponential decay is *absent*
  upstream — only the polynomial `ψ`-envelope and the Gevrey L¹ bounds
  exist. Node Z12 is genuinely new and everything on the tail path waits
  on it. Mitigation: week-one item W3 isolates its scalar core.
- **R-5 (new, medium).** `PaperInputsChiBounded` does not exist, and
  `TracesHypChi`'s docstring concedes that its constants may depend on `q`.
  A5's work is therefore concentrated in `TracesChi.lean` and
  `AssemblyQ.lean` rather than spread thin. Mitigation: W2.
- **R-6 (new, low).** Upstream's Gevrey constants are
  `GevreyProfile 2 (36/e) (2e⁸)`; Appendix A's are `(k!)²9^k` with
  `I_b = 7.0299·10⁻³`. Check early that the upstream base does not degrade
  the exponent below `c_ϱ = 2/3`, since the article notes base `18` would
  give only `0.4714`.

---

## 5. Week one: the first five lemmas

Chosen for maximum de-risking per session. Each is self-contained; W2, W3
and W5 each attack a different one of the three hardest nodes (A5, Z12,
and the import decision that H1–H3 all rest on); W1 and W4 each close an
article statement from material this repo already owns.

Note the inventory removed two obvious candidates from an earlier draft of
this list: conjugation symmetry of `LFunction` and the composite
involution on zeros are **already proved upstream**
(`ThmE.LFunction_conj`, `L_reflect_zero`, `L_mult_reflect`,
`analyticOrderAt_LFunction_one_sub` in `ThmE/SeamL.lean`). They are
imports, not lemmas to write.

Signatures are sketches against the pinned Mathlib and the existing
`ZetaGap` namespaces; they are meant to be edited on first contact with
the elaborator, not pasted.

### W1 — the (R5) inner-integral weight

Closes node P11's core and with it the last missing hypothesis of the
already-proved `Lemma44` counting. Self-contained calculus; nothing
upstream states it in this form.

```lean
/-- §6 (R5) / source (5.10): the inner `τ'`-integral of a pure frequency
    over an interval of length at most `T` is bounded both trivially and
    by the reciprocal of the log-frequency. -/
theorem inner_freq_integral_le {T : ℝ} (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (a b : ℝ) (hab : a ≤ b) (hlen : b - a ≤ T) :
    ‖∫ τ in a..b, Complex.exp (τ * Complex.I * Real.log ((n : ℝ) / m))‖
      ≤ min T (2 / |Real.log ((m : ℝ) / n)|)
```

with the two corollaries `opp_sign_weight_le` (the `min(T, 2/|log(m/n)|)`
form, `m ≠ n`) and `same_sign_weight_le` (the `2/log(mn)` form on
`mn ≡ ±1 (q)`, where `mn ≥ q − 1` makes the second branch active).
Compare upstream `PrimeSideB/PPKernel.inv_two_mul_le_abs_log_sub` and
`ThmE/PPChi.AminusPh` for the kernel shape.


**[CORRECTED 20/8, week-one contact.]** The sketched inner-weight
inequality is false at m = n (Lean: 2/|log 1| = 0 while the LHS is
b−a); the proved form (`InnerIntegralWeight.lean`) carries m ≠ n.
Second sketch-falsity of week one, same species as W3's. Delivered
beyond the sketch: three of Lemma 4.4's four classes combined
end-to-end with the proved counting layer (`lemma44_weighted_total`);
case (ii)'s weighted form deferred as reindexing glue (P12/M2), and
the outer 2πbL scalar belongs to the b-node. `four_le_of_residue`'s
nm ≠ 1 side condition is exactly the m = n = 1 diagonal corner —
P12 must not lose it.

### W2 — the family input bundle, and its already-uniform fields

Node A5's mitigation, and the thing the inventory says does not exist
upstream. One session, and it fixes the convention for every later node.

```lean
/-- The family analogue of `Zeta23.ThmE.PaperInputsChi`, with every
    constant carried explicitly so that it sits OUTSIDE `(q, χ, λ)` — the
    shape §5 Table 4 needs at `λ = λ(q)`.  Upstream stops at
    `GammaFactsChiBounded` / `ChebyshevMertensCoprimeBounded`; there is no
    `PaperInputsChiBounded`. -/
structure FamilyInputsBounded (C : ℝ) : Prop where
  gamma   : ∀ κ q : ℕ, κ ≤ 1 → 1 ≤ q → Zeta23.ThmE.GammaFactsChiBounded κ q C
  density : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q →
              χ.IsPrimitive → ∀ t : ℝ,
              (Zeta23.ThmE.NcountL χ t (t + 1) : ℝ) ≤ C * Real.log (q * (|t| + 3))
  rvm     : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q →
              χ.IsPrimitive → ∀ T : ℝ, C ≤ T →
              |(Zeta23.ThmE.NcountL χ T (2 * T) : ℝ)
                 - T / (2 * Real.pi) * Zeta23.ThmE.ell1q q T|
                ≤ C * Real.log (q * (T + 2))
  chebq   : ∀ q : ℕ, 1 ≤ q → Zeta23.ThmE.ChebyshevMertensCoprimeBounded q C
  mv      : Zeta23.MVHilbert C

/-- …and it is inhabited, from theorems that already exist upstream. -/
theorem familyInputsBounded_exists : ∃ C : ℝ, FamilyInputsBounded C
```

The proof is an assembly of `GammaChi.gammaFactsChi_uniform`,
`localCountChi_uniform_proof`, `mainChi_uniform_aux`,
`chebyshevMertensCoprimeBounded` and `mv_hilbert` — five existing
theorems, one `max`. It is cheap, it is the M0 acceptance test for the
vendoring, and from then on no node may introduce a bare `∃ C`.


**[DELIVERED 20/8, with two signed-off deviations.]** The five
upstream inhabitants turned out NOT to be in the M0 vendoring set;
all five statements transcribed verbatim from the v1.0 source as
statement-carrying Props (M3 discharges each by exact). Deviations,
approved in the main session: chebq carries C·(1+log q)² (the
upstream truth — a flat C is arguably false; q-dependence now in
the type per the A5 rule), and a one_le field mirrors upstream. New
M3 obligations recorded: vendor ThmE/{GammaFactsChiProof,
LocalCountChi,MainTermChi,ChebCoprime} + MV/*, and the finsum/tsum
bridge (needs window-finiteness of the zero set).

### W3 — the scalar core of the Gevrey optimization

Node Z12's hard kernel, isolated to a real-variable statement with no
Fourier content. This is the gap the inventory certifies is absent
upstream, and it is worth knowing in week one whether the `2/3` is
comfortable or tight.

```lean
/-- App. A.3, the optimization step.  For a Gevrey-2 family of bounds
    `M k = B * A ^ k * (k ! : ℝ) ^ 2` (equivalently `k ^ (2 * k)` up to
    Stirling), the best choice `k ≈ ⅓√s` gives a stretched exponential.
    With `A = 9` this is exactly `c_ϱ = 2 / √9 = 2/3`; the crude Leibniz
    base `18` would give only `2/√18 = 0.4714…`. -/
theorem gevrey_optimize {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {s : ℝ} (hs : 1 ≤ s) :
    ∃ k : ℕ, 1 ≤ k ∧
      B * A ^ k * (Nat.factorial k : ℝ) ^ 2 / s ^ k
        ≤ B * Real.exp 3 * Real.exp (-(2 / Real.sqrt A) * Real.sqrt s)
```

**[CORRECTED 19/8, week-one contact — the sketch above is FALSE as
stated.]** Stirling's *lower* bound forces the discrete minimum over
k to carry a factor ≍ √s relative to the pure exponential (verified
numerically: at s = 10⁶ the minimum exceeds the sketched RHS). The
statement proved in `ZetaGap/GevreyOptimize.lean` instead carries
the polynomial prefactor `(1+s)` on the RHS — which is exactly what
the article's A.3 keeps as `(1 + w|r|)`, so the corrected form
cancels against A.2/A.3 verbatim and reproduces C_ϱ = 2e^{9/2}/I_b.
Proved form (A = 9 specialized, constant e^{9/2}, threshold s ≥ 1;
plus `_factorial` and `_weighted` variants): witness k = ⌊√s/3⌋+1,
c_ϱ = 2/3 with ~5× margin (best constant ≈17.5 vs e^{9/2} ≈ 90) —
the week-one question is answered: **comfortable, not tight**. All
three theorems depend only on [propext, Classical.choice,
Quot.sound].

Then the transfer lemma, stated but not necessarily proved in week one:

```lean
/-- `k`-fold integration by parts for a compactly supported smooth window. -/
theorem norm_fourier_le_iteratedDeriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (hsupp : HasCompactSupport φ) (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ‖∫ u, (φ u : ℂ) * Complex.exp (-(u * r) * Complex.I)‖
      ≤ (∫ u, |iteratedDeriv k φ u|) / |r| ^ k
```

### W4 — Lemma F(iv), the numeric majorant `B̄_I² ≤ 0.229 l²`

Node R2's missing piece. Everything it needs is already proved in this
repo; it is pure assembly, and it pins a constant that §7's (G1) closure
record and Table 4 both cite.

```lean
/-- Appendix B.2 Lemma F(iv): the family-averaged prime density has a
    `τ`-uniform majorant `≤ 0.229 · l²` on the window.  Assembled from
    `decoupling_le` (the exact identity, principal correction dropped)
    and `vonMangoldt_sq_div_self_sum_le` (`∑_{n≤X} Λ(n)²/n ≤ L(L+2)`). -/
theorem Bbar_sq_le (q X : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hX2 : 2 ≤ X)
    (hXq : 2 * X < q) (l : ℝ) (hl : Real.log X ≤ l) (τ : ℝ) :
    (1 / ((q : ℝ) - 2)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ‖∑ n ∈ Finset.Icc 1 X,
             ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
               (n : ℂ) ^ (-(1/2 : ℂ) - τ * Complex.I) * χ (n : ZMod q)‖ ^ 2
      ≤ 0.229 * l ^ 2
```

The `0.229` is the article's own recorded value; if it does not come out,
that is itself a finding worth having in week one rather than at M9.
State the parity-block variants (`avg^even`, `avg^odd`, denominators
`q−3`) at the same time — they are Lemma F(ii), and condition A1
(`q ≥ 5`) exists precisely for them.


**[DELIVERED 20/8.]** Bbar_sq_le proved at the article's exact
0.478/0.229 with explicit thresholds q ≥ 5000, l ≥ 4000 — and the
threshold is STRUCTURAL (3/2π = 0.47746 leaves ≈5.3e-4 per unit l
below 0.478 against an additive O(1) ≈ 1.88), not proof slack.
Queued: a softer-constant corollary (0.48/0.2304, l₀ ≈ 750) for the
accounting chain's comfort; the isolated hstirling hypothesis (the
archimedean Γ'/Γ display of F(iv) — ν is abstract in the tree; wire
via the future archimedean node); and Lemma F(ii)'s parity blocks as
a DecouplingLemma-sized separate session (parametrize the expansion
by the orthogonality kernel — subset monotonicity alone gives twice
the article's parity constant).

### W5 — the rank–trace certificate over abstract hypotheses

Nodes Z9 and Z10, and simultaneously the cheapest possible test of the
vendoring decision: if `RHLinalg.rank_trace_ineq_two` imports and builds
on our pin, M0's largest item is de-risked in one session.

```lean
open RHLinalg in
/-- §3 `lem:ranktrace`, Step 3.  Purely arithmetic over the matrix
    inequality: given the Step-2 regrouping data, the counting inequality
    follows.  `Ahat` is the near-window truncation; `s₁ s₂ p` count simple
    on-line / double on-line / off-line-pair sites in the buffered `I'`. -/
theorem ranktrace_certificate {n : Type*} [Fintype n] [DecidableEq n]
    {Ahat P₁ Q' : Matrix n n ℂ} (hsplit : Ahat = P₁ + Q')
    (hP₁ : P₁.PosSemidef) (hQ' : Q'.IsHermitian)
    {s₁ s₂ p N : ℕ}
    (hrank : P₁.rank ≤ s₁) (htr : rtrace P₁ ≤ s₁)
    (hpos : posIndex hQ' ≤ s₂ + p)
    (hN : s₁ + 2 * s₂ + 2 * p ≤ N) :
    4 * rtrace Ahat - 2 * (N : ℝ) - frobSq Ahat ≤ (s₁ : ℝ)

/-- The distinct-zero branch, giving `5/6` at `λ → 1`. -/
theorem ranktrace_certificate_distinct
    (hsplit : Ahat = P₁ + Q') (hP₁ : P₁.PosSemidef) (hQ' : Q'.IsHermitian)
    (hrank : P₁.rank ≤ s₁) (htr : rtrace P₁ ≤ s₁)
    (hpos : posIndex hQ' ≤ s₂ + p) (hN : s₁ + 2 * s₂ + 2 * p ≤ N) :
    (4 * rtrace Ahat - (N : ℝ) - frobSq Ahat) / 2 ≤ (s₁ + s₂ + p : ℝ)
```

Both are `rank_trace_ineq_two` plus the regrouping arithmetic
`3s₁ + 4s₂ + 4p ≤ s₁ + 2N` resp. `= 2(s₁+s₂+p) + (s₁+2s₂+2p)` — `linarith`
territory once the matrix inequality is in hand. Compare upstream
`Assembly.count_certificate` and `count_certificate_c3`, which may already
be these statements in `ZeroConfig` clothing; if so, W5 collapses to a
bridge and that is a good outcome to discover on day one.

---

## 6. What this plan does not cover

- Appendix C (`C_HLS = 16`) and §10's Theorem S: off the critical path for
  Theorem 1.1, and no large sieve exists in Mathlib *or* upstream.
- Appendix D (the Montgomery–Taylor variant, `0.6725007` / `0.8362503`):
  §1 states it is deliberately not the theorem; formalizing it means a
  second window profile and a second `m*(λ)`.
- Part II (§9, §11, Lemma D): `PartII.lean` already carries the `H₂`
  certificate; the four-wall map is declared open in the article itself.
- Effectivity. Theorem 1.1's `o(1)` is not effective as written (§1,
  "Status of this audit"), and parts of the tail estimates still carry
  implicit `≪`-constants. A Lean proof forces all of them to become
  explicit — a benefit, but it means node A5 will surface constants the
  prose currently leaves open, and some may not be small. Upstream's
  practice of carrying a single `C` in a `Bounded` structure and taking
  `max` is the pattern to follow; it keeps the constants honest without
  making every lemma statement carry six of them.
