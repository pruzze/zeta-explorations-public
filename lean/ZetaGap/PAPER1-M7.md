Status: 2026-12-12 11:58 CET, by Claude (Opus subagent, the M7 prover, with two Opus helper subagents) for the coordinator. Worked in the git worktree `wt-m5a` (branch `lean-m5a` at 9a470ed), in parallel with the M6f prover in the main tree. Not committed (the coordinator commits); not yet reviewed by anyone. No statement or definition of a committed file was changed; the only committed file touched is the umbrella `ZetaGap/Paper1.lean` (seven import lines and an M7 header paragraph). The new statements are candidates until a separate hostile statement review. (Update 17 December 2026: committed in f04b3a8, with M7Final.lean added in ce388d2 after the merge with M6f; reviewed in the statement reviews of group F, no FAIL; see the last section.)

# Paper 1 in Lean 4, milestone M7: Theorem 7.2 (thm:moments) and the trust boundary of Theorem 1.1

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition); line numbers refer to it and were checked with `sed -n`/`awk` for this record (Section 7 starts at 2026; Lemma lem:R1 2028-2034, proof 2036-2068, the move to Re s = 1/2 at 2059-2067; Theorem thm:moments 2070-2086, proof 2088-2113, "Fix ε with 8ε < 1/2 − θ" at 2103, "Since 𝔪 ≥ T/2π ≥ T₀/2π" at 2111). Previous records: `PAPER1-M3c.md` (MomentsInput), `PAPER1-M4d.md` (What_bound, Kcal_le_q_rpow), `PAPER1-M5e.md` (thm_cont, lemTrivial), `PAPER1-M6b.md` (split_one, split_two, Eprime), `PAPER1-M6c.md` (propNonprincipal), `PAPER1-M6d.md`, `PAPER1-M6e.md` (thmPrincipal, ScalingConclusion).

Result: the trust boundary `theorem11_of_moments : MomentsInput → Theorem11` is closed modulo the three hypothesis structures,

```lean
theorem momentsInput_of_bounds (hZ : ZetaRHBounds) (hL : LindelofBounds)
    (hS : ∀ (θ : ℝ) (P : Polynomial ℝ), 0 < θ → θ < 1 / 2 → AdmissibleP P →
      ScalingConclusion θ P) : MomentsInput

theorem theorem11_of_bounds (hZ : ZetaRHBounds) (hL : LindelofBounds)
    (hS : ∀ (θ : ℝ) (P : Polynomial ℝ), 0 < θ → θ < 1 / 2 → AdmissibleP P →
      ScalingConclusion θ P) : Theorem11
```

`momentsInput_of_bounds` is `⟨moments_M7 hZ hL hS⟩`, where `moments_M7` has exactly the type of the field `moments` (the anonymous constructor checks this; MomentsInput.lean is unchanged). The hypothesis `hS` is weaker than `∀ θ P, 0 < θ → P.eval 0 = 0 → ScalingConclusion θ P` (the form of M6f's `scalingConclusion_holds hZ hθ hP0`, coordinator note of today), so after the merge it is discharged by `fun θ P hθ _ hP => scalingConclusion_holds hZ hθ hP.1`.

## The proof map (paper → Lean)

The paper's proof of Theorem 7.2 (lines 2088-2113), step by step:

| Paper | Lean |
| --- | --- |
| "Sum Proposition prop:identity over χ" (2089): S₁(χ) = R₁(χ) − I₁(χ̄), S₂(χ) = M₁(χ) + M₂(χ) − 2 Re I₂(χ) | `contour_identity_strong` (M4a, ContourProof.lean; needs only σ > 0), summed in `sum_S1_eq_M7`, `sum_S2_eq_M7` |
| "use (eq:split)" (2089-2091): Σ_χ I₁(χ̄) = Main₁ + E₁ + E'₁, Σ_χ I₂(χ) = Main₂ + E₂ + E'₂ | `split_one`, `split_two` (M6b), with q̄ from `exists_qbar_M7` (k ≤ y < q, q prime) |
| "Main₂ is real because W = 2 Re W₊" | not needed: S₂ is handled through Re(Main₂ + E₂ + E'₂), and Re is bounded by the norm (`s2_final_M7`) |
| Lemma lem:R1 (2028-2068) | **proved in this milestone**: `lemR1_M7` (M7R1.lean), see below |
| Theorem thm:principal | `thmPrincipal` (M6e), with ε = 1/16 and its `ScalingConclusion θ P` supplied by `hS` |
| Theorem thm:cont | `thm_cont` (M5e), with ε_c = min(1/2−θ, 1/4)/6 |
| "q − 1 = (q−2)(1 + O(1/q))" | the differences 𝔪L²(1/2 + θ∫P) and 𝔪L³λ are absorbed for q ≥ 2 + (‖1/2+θ∫P‖ + ‖λ‖)/(ε/20) (`absorb_const_M7`) |
| coefficient of (q−2)𝔪L² in S₁: 1 − (1/2 − θ∫P) | `Q1_zero_admissible` is inside `thmPrincipal`; here log y = θL (`hlogy`) and `ring` |
| coefficient of (q−2)𝔪L³ in S₂: −(1+J/θ) + 3(1/2+θI₂+J/3θ) − 2Q₂^{(0)} = λ (Proposition prop:Q) | `lam_eq_of_Q2` (M6d) in `s2_identity_M7` |
| "relative error O(log(T+e⁴)/L) = O(log(T+2)/L)", o(1) in the window | `eventually_log_le_M7`: log(T+e⁴) + 6 ≤ ηL for T ≤ L^A; `absorb_log_M7`, `cont_log_small_M7` |
| "Fix ε with 8ε < 1/2 − θ" (2103-2104) | ε_n = min(1/16, (1/2−θ)/40) for Lean's `propNonprincipal`, whose exponents y^{1+13ε}q^{1/2+7ε} are Lean's (the paper's prop:nonprincipal, line 1041, has y^{1+ε}q^{1/2+ε}; the renaming of ε happens inside the paper's proof of that proposition) |
| "By Theorem thm:mellin and e^{1/σ²} = q^{1/ω²}" (2104-2105) | `exp_div_sigma_sq_M7` (the named lemma asked for in PAPER1-M4d.md), `exp_inv_sigma_sq_le_M7` (e^{1/σ²} ≤ q^{1/9}, ω ≥ 3), `Kcal_le_q_rpow'` (M4d) with `eventually_seven_div_omega_sq_le_M7` |
| E_ν ≤ q^{1/2+θ+7/ω²+2ε} (prop:nonprincipal) | `propNonprincipal` (M6c) and `nonprincipal_pow_small_M7`: exponent ≤ 1 − (1/2−θ)/4 |
| E'_ν ≤ q^{θ+1/ω²}L^C (prop:Eprime) | `Eprime_a1_le`, `Eprime_a2_le` (M6a/M6b) and `eprime_pow_small_M7`: q^{θ+1/9}(1+T)^{3/2}L⁵ ≤ q^{11/18}·4L^{2A+5} |
| thm:principal's q^{1/2+7/ω²+ε} | `principal_pow_small_M7`: 𝒦q^{1/2+1/16} ≤ q^{11/16} |
| lem:R1's q^{1/ω²}L^{3A+2} | `r1_term_le_M7`, `r1_pow_small_M7`, `tail_small_M7` |
| thm:cont's q^{1−δ} | `thm_cont` with δ = min(1/2−θ,1/4)/2 > 0 and `eventually_pow_le_M7` |
| "Since 𝔪 ≥ T/2π ≥ T₀/2π and 7/ω² → 0, each is o(q𝔪L^{−1})" (2111-2112) | `le_mw_of_admissible` (M3) and `absorb_M7`: every power-type term is ≤ (ε/20)(T₀/2π)(q/3) ≤ (ε/20)(q−2)𝔪L^k; admissibility of σ(q) for T in the window by `eventually_admissible_M7` |

The proof of Lemma lem:R1 (lines 2036-2068) → Lean:

| Paper | Lean |
| --- | --- |
| on Re s = 3/2 the integrand is Σ χ(n)n^{−s}c_κ(n;s)w̃(s), c_κ = ℓ²β₀ + 2ℓβ₁ + β₂, β₀ = 1*b, β₁ = −log*b, β₂ = Λ*log*b (2037-2042) | `beta0M7`, `beta1M7`, `beta2M7` (M7R1Defs); `LFunction_mul_M_eq_M7`, `deriv_LFunction_mul_M_eq_M7`, `logDeriv_mul_deriv_mul_M_eq_M7` (M7R1Series); `G1_eq_M7`: G₁ = (ℓ_κ² + E_χ)w̃ with E_χ the series without the n = 1 term (`bcoef_one_M7`: b(1) = P(1) = 1) |
| c_κ(1;s) = ℓ², \|c_κ(n;s)\| ≪_P τ₃(n)log²n log²(q(\|t\|+2)) (2042-2043) | `beta*M7_one`, `abs_beta*M7_le`: \|β_j(n)\| ≤ B_P τ(n)(1+log n)²; `norm_ell_three_half_le_M7`: \|ℓ_κ(3/2+it)\| ≤ (L + C)(1+\|t\|) |
| terms with q ∣ n vanish; sum over χ by parity with lem:orth (b = 1) (2044-2045) | `paritySumM7`, `sum_parity_Aser_M7` (interchange), `norm_paritySumM7_le` (from M5c's `orth_nat`) |
| \|w̃(3/2+it)\| ≤ 81e^{1/σ²}w(t) (2045-2046) | `norm_wtilde_three_half_le_M7` (from M4b's `norm_wtilde_le_wR`) |
| the terms n ≡ ±1 (mod q), n ≥ q−1, give ≪ e^{1/σ²}q^{−1/2+ε}(1+T)³L²; the term −1_{κ=0} gives ≪ e^{1/σ²}(1+T)³L² (2048-2054) | `tail_sum_le_M7`, `norm_parity_tsum_le_M7`, `norm_sum_Echi_le_M7`, `norm_err_le_M7`: crude, ≤ 162 B_P(1+q^{3/4})S₅ e^{1/σ²}(L+C+1)²((T+2)²𝔪 + 𝒯) (Deviation 1) |
| the n = 1 part Σ_κ ((q−1)/2)(2πi)^{−1}∫_{(3/2)}ℓ_κ²w̃ (2055-2058) | `sum_lineInt_ell_sq_M7` with `paritySumM7_one` ((q−1)/2 − 1_{κ=0} characters of parity κ) |
| move to Re s = 1/2; for κ = 0, s = 1 is not a pole (double pole of ℓ₀², double zero of w̃) (2059-2061) | `lineInt_ell_sq_wtilde_M7` (M7R1Shift, through `Preg` and `lineIntegral_shift` of M3b/M4a) |
| on \|t\| ≤ T+1, ℓ_κ(1/2+it)² = L²(1 + O(log(\|t\|+2)/L)); \|t\| > T+1 by Lemma 2.3(f) (2062-2067) | `abs_ellHalf_sq_sub_le_M7`, `abs_integral_ellHalf_sq_sub_M7`, `abs_J_sub_M7`, `abs_J_le_M7` (M7R1Weight, M7R1), through M5e's `abs_integral_mul_wR_le_sct` and M3's `ellHalf_sub_Lq_le` |

## Files

| File | Lines | Content | Author |
| --- | --- | --- | --- |
| `ZetaGap/Paper1/M7R1Defs.lean` (new) | 37 | β₀, β₁, β₂; the parity sum Σ_{χ≠χ₀, χ(−1)=(−1)^κ} χ(n) | prover |
| `ZetaGap/Paper1/M7R1Series.lean` (new) | 310 | the three Dirichlet series on Re s > 1; values at 1; coefficient bounds; Σ τ(n)(1+log n)²n^{−5/4} < ∞; the parity-sum bound; the tail sum | helper A (statements fixed by the prover) |
| `ZetaGap/Paper1/M7R1Shift.lean` (new) | 254 | ℓ_κ on Re s = 3/2 (bound, continuity); integrability of ℓ_κ²w̃ there; the line shift to Re s = 1/2 | helper B (statements fixed by the prover) |
| `ZetaGap/Paper1/M7R1Weight.lean` (new) | 113 | the tail factor 𝒯 (`tailM7`); integrals against w of functions of growth (1+\|t\|)² and of ℓ_κ² − L² | prover |
| `ZetaGap/Paper1/M7R1.lean` (new) | 640 | Lemma lem:R1 (`lemR1_M7`) and its steps | prover |
| `ZetaGap/Paper1/M7Asymp.lean` (new) | 152 | e^{c/σ²} = q^{c/ω²}; e^{1/σ²} ≤ q^{1/9}; 7/ω² → 0; log(T+e⁴) = o(L) in the window; q^{1−δ}L^D = o(q); σ(q) admissible in the window; 𝒯 ≤ C L^{14A}e^{−1/(2σ²)} | prover |
| `ZetaGap/Paper1/M7Moments.lean` (new) | 742 | q̄; the two sums over χ; absorption lemmas; Theorem 7.2 (`moments_M7`); `momentsInput_of_bounds`, `theorem11_of_bounds` | prover |
| `ZetaGap/Paper1.lean` (umbrella) | +18 | seven import lines, M7 header paragraph | prover |

Total 2,248 new lines in seven files; 74 public theorems and 8 definitions (`beta0M7`, `beta1M7`, `beta2M7`, `paritySumM7`, `tailM7`, `S5M7`, `cM7`, `EchiM7`; helper-internal lemmas of M7R1Series/M7R1Shift are `private`, prefixes `m7A_`, `m7B_`). Naming: every new public declaration carries the suffix `M7`, except `momentsInput_of_bounds` and `theorem11_of_bounds` (names fixed by the coordinator's brief).

Imports of committed files: S4Coef, S4Exact, S4Split, S5Orth, S5Divisor (`exists_card_divisors_le`), S5TrivialPrep (`sum_nonprincipal_parity`), S5TwistExpand (`kappa_eq_of_parity`), ContourProof, EFLines, S5Cont, S5ContB, FamilyAverage, KernelKcal, MomentsInput, S4Principal, S4Nonprincipal, S4Eprime. No S4 file of M6f (the main tree) is imported; no committed file was modified except the umbrella.

## Statement table

| Paper (lines) | Lean name | Relation to the paper; hypotheses carried |
| --- | --- | --- |
| Theorem 7.2 (2070-2086) | `moments_M7 hZ hL hS` | **exactly the type of `MomentsInput.moments`** (checked by `⟨moments_M7 hZ hL hS⟩ : MomentsInput`). Carries `ZetaRHBounds`, `LindelofBounds`, `hS`. Uses the field's own hypothesis "L(s,ψ) ≠ 0 on Re s > 1/2 for primitive ψ of conductor 1 < K ≤ q^θ" (for `propNonprincipal`); does not use the field's `RiemannHypothesisStrip` (its consequences are in `ZetaRHBounds`) |
| the trust boundary | `momentsInput_of_bounds`, `theorem11_of_bounds` | MomentsInput, resp. Theorem11, from the three hypotheses |
| Lemma lem:R1 (2028-2034) | `lemR1_M7 hθ hP` | ∃ C ≥ 0 ∀ prime q ≥ 3, 0 < σ ≤ 1, T > 0: ‖Σ_χ R₁(χ) − (q−1)𝔪(w)L²‖ ≤ (q−1)𝔪(w)(2L + D₀)D₀ + C(L+C)²(q𝒯 + (1+q^{3/4})e^{1/σ²}((T+2)²𝔪(w) + 𝒯)), D₀ = log(T+3) + 6, 𝒯 = 32√π C₁₄(1+T)^{14}σe^{−1/(2σ²)}. Unconditional (no hypothesis structure), for 0 < θ, P admissible; no θ < 1/2, no y < q needed. The first error term is of the paper's form (q−1)𝔪L²·O(log(T+2)/L) when log(T+3) ≪ L, in particular in the window T ≤ L^A, not for every T. **Weaker than the paper** in the second error term (Deviation 1), sufficient for Theorem 7.2 |
| β₀, β₁, β₂ (2040-2041) | `beta0M7`, `beta1M7`, `beta2M7` | definitions, as in the paper (ArithmeticFunction ℝ) |
| LM = Σβ₀χn^{−s}, L'M = Σβ₁χn^{−s}, (L'/L)L'M = Σβ₂χn^{−s} (2038-2041) | `LFunction_mul_M_eq_M7`, `deriv_LFunction_mul_M_eq_M7`, `logDeriv_mul_deriv_mul_M_eq_M7` | exact on Re s > 1, every χ modulo q ≥ 1 |
| \|c_κ(n;s)\| ≪_P τ₃(n)log²n … (2042-2043) | `abs_beta0M7_le`, `abs_beta1M7_le`, `abs_beta2M7_le` | \|β_j(n)\| ≤ B_P τ(n)(1+log n)², every n |
| lem:orth with b = 1 used as a bound (2045, 2048-2050) | `norm_paritySumM7_le` | ‖Σ_{χ≠χ₀, parity κ} χ(n)‖ ≤ 1 + ((q−1)/2)1_{n ≥ q−1} for q ≥ 3 prime, n ≥ 2 |
| the count of characters of each parity | `paritySumM7_one` | (q−1)/2 − 1_{κ=0}, q ≥ 3 prime |
| the move of ∫ℓ_κ²w̃ to Re s = 1/2 (2059-2061) | `lineInt_ell_sq_wtilde_M7` | exact: q prime, χ ≠ 1, σ > 0 (T > 0 carried, unused) |
| \|ℓ_κ(1/2+it)² − L²\|, the split at \|t\| = T+1 (2062-2067) | `abs_ellHalf_sq_sub_le_M7`, `abs_integral_ellHalf_sq_sub_M7`, `abs_J_sub_M7` | ≤ (log(\|t\|+2)+6)(2L + log(\|t\|+2)+6); integral ≤ (2L+D₀)D₀∫w + 2(L+7)²𝒯 |
| e^{1/σ²} = q^{1/ω²} (2105) | `exp_div_sigma_sq_M7` | exact for every real c, q ≥ 2: e^{c/σ²} = q^{c/ω²} |
| 7/ω² → 0 (2112) | `eventually_seven_div_omega_sq_le_M7` | eventually 7/ω² ≤ η |
| "uniformly in T" | `InWindow A T₀ q T` (the field's form) | as in MomentsInput |

## Hypotheses carried

* `ZetaRHBounds` (Lemma lem:zetaRH, ZetaRH.lean): through `thmPrincipal` and `thm_cont` only.
* `LindelofBounds` (Lemma lem:lindelof, S4Lindelof.lean): through `propNonprincipal` only.
* `hS : ∀ θ P, 0 < θ → θ < 1/2 → AdmissibleP P → ScalingConclusion θ P` (the conclusion of Lemma lem:scaling, S4Principal.lean): through `thmPrincipal` only. It is used at the θ, P of the field (0 < θ < 1/2, P admissible), so no stronger form is needed.
* The field's own hypotheses: the GRH-type nonvanishing for primitive ψ of conductor 1 < K ≤ q^θ is passed to `propNonprincipal` (via `isPrimitive_def`: primitive ↔ conductor = K); `RiemannHypothesisStrip` is introduced and not used.
* Nothing else: no new hypothesis structure, no new field. lem:R1, the Dirichlet-series identities, the line shift, the asymptotics and the assembly are unconditional.

## Verification

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged):

```
Build completed successfully (8972 jobs).
```

The `error:` text in the build log is the pre-existing docstring lint warning of `ZetaGap/Upstream/Analytic/Stirling.lean:61`. Remaining warnings in the new files are style lints only: three long lines in M7R1Series, a flexible `simp at`, two `show` lints and one long line in M7R1Shift, and the unused binder `hT` of `integrable_ell_sq_wtilde_M7` and `lineInt_ell_sq_wtilde_M7` (the statements were fixed before the proofs; T > 0 turned out unnecessary). M7Moments uses `set_option maxHeartbeats 400000 in` for `moments_M7` only (one long declaration; commented in the file).

Greps (`grep -nE "sorry|admit|native_decide|^axiom"` over the seven new files and `ZetaGap/Paper1.lean`): no output, exit status 1.

Axioms: scratch file `m7/ax_m7.lean` in the session scratchpad (outside the tree) importing `ZetaGap.Paper1`, with `#print axioms` for every public theorem of the seven new files (names by `grep -oE "^(theorem|lemma) [^ ]+"`; private helper lemmas are covered by the public theorems that use them) and for `theorem11_of_moments`, run with `lake env lean`: 75 lines, all `[propext, Classical.choice, Quot.sound]` (full output `m7/ax_m7_out.txt`). Main names:

```
'ZetaGap.Paper1.lemR1_M7' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.moments_M7' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.momentsInput_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The helpers reported the same for their twelve (M7R1Series) and four (M7R1Shift) theorems; these are included in the 75 lines.

Parenthesisation: `#check`/`#print` with `set_option pp.parens true` of `lemR1_M7`, `momentsInput_of_bounds`, `theorem11_of_bounds`, `exp_div_sigma_sq_M7`, `G1_eq_M7`, `lineInt_ell_sq_wtilde_M7`, `LFunction_mul_M_eq_M7`, `logDeriv_mul_deriv_mul_M_eq_M7`, `norm_paritySumM7_le`, `beta0M7`-`beta2M7`, `paritySumM7`, `tailM7`, `EchiM7` (scratch `m7/pp_m7.lean`, output `m7/pp_m7_out.txt`): in lem:R1 the bound is ((((q−1)·𝔪)·(((2L) + (log(T+3)+6))·(log(T+3)+6))) + ((C·((L+C)²))·((q·𝒯) + (((1 + q^{3/4})·e^{1/σ²})·(((T+2)²·𝔪) + 𝒯))))); G₁ = ((ℓ² + E_χ)·w̃); β₀ = (ζ * b), β₁ = −(log * b), β₂ = (a₁ * b); the parity sum is Σ_{χ ∈ nonprincipal, χ(−1) = (−1)^κ} χ(n). As intended.

Junk values: every `tsum` in a new statement or proof has its summability proved (`summableCoef_of_le_M7` for the coefficient series on Re s = 3/2, `tail_sum_le_M7` for the majorant, `Summable.tsum_finsetSum` with per-character summability for the interchange); every integral is of an integrable function (`integrable_G1_line` (M4a), `integrable_ell_sq_wtilde_M7`, `integrable_mul_wR_sct`); `logDeriv` appears only on Re s = 3/2 (L ≠ 0); `ell` on Re s = 3/2 and Re s = 1/2 only, where the digamma arguments are never poles (for the line shift the regular `Preg` is used); divisions by θ, L, ω², 6(C₁+max(K,0)+1) are by positive quantities.

Files outside the new files: only the umbrella. Scratch files (stubs, bisection copies, axiom and pp checks) are in the session scratchpad under `m7/`.

## Deviations

1. **lem:R1's second error term** is C(L+C)²(q𝒯 + (1+q^{3/4})e^{1/σ²}((T+2)²𝔪(w) + 𝒯)) instead of O_P(e^{1/σ²}(1+T)³L²): the terms n ≥ 2 with n ≡ ±1 (mod q) are bounded by summing over all n ≥ q−1 with n^{−3/2} ≤ (q/2)^{−1/4}n^{−5/4} (factor q^{3/4} instead of the paper's q^{−1/2+ε}); the ℓ-factor on Re s = 3/2 is bounded polynomially, (L+C)²(1+\|t\|)², instead of log²(q(\|t\|+2)), which the Gaussian decay of w absorbs; the tail \|t\| > T+1 of the n = 1 part is kept as (q−1)·2(L+7)²𝒯 instead of the paper's O(𝔪L). In the window of Theorem 1.1 all three are o(q𝔪L) (e^{1/σ²} ≤ q^{1/9}, so q^{3/4}e^{1/σ²} ≤ q^{31/36}), which is what Theorem 7.2 needs. The first term is the paper's relative error (q−1)𝔪L²·O(log(T+2)/L) with an explicit constant.
2. **The o(1) of Theorem 7.2** is the field's: ∀ ε > 0 ∃ Q₀ ∀ prime q ≥ Q₀ ∀ T in the window, ‖Σ S_ν − main‖ ≤ ε·(q−2)𝔪L^{ν+1}; the paper's O(log(T+2)/L) + o(1) is not stated separately (log(T+2)/L ≤ (A log L + O(1))/L → 0 uniformly in the window, so it is part of the o(1)).
3. **ε choices**: thmPrincipal at ε = 1/16, prop:nonprincipal at ε_n = min(1/16, (1/2−θ)/40) (chosen for the exponents 1+13ε, 1/2+7ε of Lean's `propNonprincipal`; the paper's "8ε < 1/2 − θ" is for the ε of y^{1+ε}q^{1/2+ε}, line 1041), thm:cont at ε_c = min(1/2−θ, 1/4)/6; e^{1/σ²} is bounded by q^{1/9} (ω ≥ 3) rather than q^{1/ω²} → q^{o(1)} where that suffices (E'_ν, lem:R1).
4. **"Main₂ is real"** (line 2091) is not used: only Re(Main₂ + E₂ + E'₂) enters, through Proposition 2.4's real form of S₂.
5. **`RiemannHypothesisStrip`** (a hypothesis of the field) is not used by the proof; all uses of RH go through `ZetaRHBounds`.
6. Helper statements carry an unused T > 0 (`integrable_ell_sq_wtilde_M7`, `lineInt_ell_sq_wtilde_M7`); harmless.

## Paper findings

No error found in Lemma lem:R1 or in the proof of Theorem 7.2.

1. Remark (not an error), line 2045: "the terms with q ∣ n vanish; for the others sum over χ by parity with Lemma lem:orth (b = 1)": confirmed (`norm_paritySumM7_le`, `paritySumM7_one`); for q ≥ 3 the indicators 1_{n≡1} and 1_{n≡−1} are disjoint and, for n ≥ 2, force n ≥ q−1.
2. Remark, lines 2059-2061: the line shift for κ = 0 crosses s = 1 with no residue: confirmed (ℓ₀(s)s(1−s) is holomorphic near s = 1, `Preg`, and w̃ = (s(1−s))²hw).
3. Remark, line 2105: e^{1/σ²} = q^{1/ω²} holds exactly for q ≥ 2 (`exp_div_sigma_sq_M7`); with ω ≥ 3 it gives e^{1/σ²} ≤ q^{1/9} for every q, which already suffices for E'_ν (q^{θ+1/9} with θ < 1/2) and for lem:R1.
4. Checked: the coefficient arithmetic of lines 2093-2099 (1 − (1/2 − θ∫P) = 1/2 + θ∫P with log y = θL; −(1+J/θ) + 3(1/2+θI₂+J/3θ) − 2Q₂^{(0)} = 1/2 + 3θI₂ − 2Q₂^{(0)} = λ), and that each additive error of lines 2103-2111 is o(q𝔪L^{−1}) for the ε of line 2103 (`nonprincipal_pow_small_M7`: exponent θ(1+13ε) + 1/2 + 7ε + 7/ω² ≤ 1 − (1/2−θ)/4).

## What is left

Update 17 December 2026: all three items below are done. The corollary is `M7Final.lean` (commit ce388d2): `theorem11_of_RHbounds : ZetaRHBounds → LindelofBounds → Theorem11` and `momentsInput_of_RHbounds : ZetaRHBounds → LindelofBounds → MomentsInput`; milestone M8 (`PAPER1-M8.md`) proves both structures (`zetaRHBounds_of_GRH`, `lindelofBounds_holds`) and gives `theorem11_M8 : Theorem11`; the statement reviews are `PAPER1-F-HOSTILE-OPUS.md` and `PAPER1-F-HOSTILE-FABLE.md`.

* After the merge with M6f: `theorem11_of_bounds hZ hL (fun θ P hθ _ hP => scalingConclusion_holds hZ hθ hP.1)` gives Theorem11 from `ZetaRHBounds` and `LindelofBounds` alone (a one-line corollary; not added here because `scalingConclusion_holds` is not in this branch).
* The two remaining hypothesis structures, `ZetaRHBounds` (Titchmarsh-type consequences of RH for ζ) and `LindelofBounds` (Lindelöf-type bounds for L(s,ψ) under GRH), are carried; discharging them is outside M7.
* The hostile statement review of the new files.

## Points for the hostile statement review

1. **`moments_M7` against `MomentsInput.moments`**: the type equality is checked by the constructor; the review should confirm that nothing in the proof depends on an accidental strength of an input (e.g. the quantifier order of `thmPrincipal`'s C₂(ε) and q₀(A), used at ε = 1/16 after A is fixed).
2. **`hS`** in `momentsInput_of_bounds`: that it is used only at the θ, P of the field and that M6f's `scalingConclusion_holds` (stated with 0 < θ and P(0) = 0) discharges it.
3. **`lemR1_M7`** against lines 2028-2034: the form of the error (Deviation 1), the quantifiers (C depends on θ, P only), and that σ ≤ 1, T > 0 are the only conditions (no admissibility).
4. **`norm_paritySumM7_le`** and **`paritySumM7_one`** against Lemma lem:orth (lines 1522-1529) at b = 1.
5. **`lineInt_ell_sq_wtilde_M7`** (helper B) against lines 2059-2061, and **`G1_eq_M7`** (the role of b(1) = P(1) = 1, which needs θ > 0, q ≥ 2).
6. **The β_j** (M7R1Defs) against lines 2040-2041 (corrected 17 December 2026 from 2039-2040), in particular the sign of β₁ (L' = −Σ χ(n) log n n^{−s}) and β₂ = Λ*log*b (= −(L'/L)·(−L')·M).
7. **The eventual conditions** of `moments_M7` (seventeen, in one `filter_upwards`): that each is a genuine "for all large q" statement uniform in T in the window, and that `eventually_admissible_M7` uses the committed `Admissible` (c₂ = 600).

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group F (`PAPER1-F-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-F-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) found no FAIL. Changes (documentation only; no Lean statement changed):

* Status line and "What is left": the record now says that it was committed, that M7Final.lean (`theorem11_of_RHbounds`, `momentsInput_of_RHbounds`) composes `theorem11_of_bounds` with `scalingConclusion_holds`, and that M8 discharges both structures (both reviews).
* The renaming of ε and the exponents 1+13ε, 1/2+7ε belong to Lean's `propNonprincipal`, not to the paper's statement (line 1041 has y^{1+ε}q^{1/2+ε}); corrected in the proof-map row "Fix ε with 8ε < 1/2 − θ" and in Deviation 3 (both reviews).
* Line numbers (Fable): β₂ := Λ*log*b is TeX line 2041 (β₀, β₁ are on 2040), cited as 2039-2040 (record) and 2039/2040 (M7R1Defs.lean, where β₀, β₁ also said 2039, found here); e^{1/σ²} = q^{1/ω²} is line 2105, cited as 2104 (record and M7Asymp.lean). Also corrected here: "Fix ε with 8ε < 1/2 − θ" is lines 2103-2104 and "By Theorem thm:mellin and e^{1/σ²} = q^{1/ω²}" lines 2104-2105.
* `lemR1_M7`'s first error term (statement table): it is of the paper's form only when log(T+3) ≪ L, in particular in the window (Fable; checked here from the formula (q−1)𝔪(2L+D₀)D₀, D₀ = log(T+3)+6).
* M7Moments.lean header: `ScalingConclusion` is no longer "the one statement of Section 4.5 not yet proved"; it is proved by `scalingConclusion_holds` (Fable).
* Not applied (optional cleanups that would change statements): the unused `hT` and the stronger-than-needed `hq`, `hχ` of the two M7R1Shift lemmas (both reviews; Deviation 6 already records the unused T > 0). Opus's wording remark on the paper's lines 352-353 is taste and concerns the paper, which is not changed.
