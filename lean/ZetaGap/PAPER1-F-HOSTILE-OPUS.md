# Hostile statement review, group F: milestone M7 of the paper 1 formalization

Status. Reviewer: Claude (Opus subagent), 2026-12-12, sealed Opus run of the protocol in lean/ZetaGap/REVIEW-COMPARISON-PROTOCOL.md (group F). Commit ce388d2, detached worktree `scratchpad/wt-review-f` (clean, `git status` empty; `lake build --no-build ZetaGap.Paper1` reports "All targets up-to-date (8941 jobs)"). Read: the record lean/ZetaGap/PAPER1-M7.md; all eight M7 Lean files (M7R1Defs, M7R1Series, M7R1Shift, M7R1Weight, M7R1, M7Asymp, M7Moments, and M7Final, which the coordinator added in the merge commit f90ba6f and which carries the final form of the trust boundary); the definitions and hypothesis structures the M7 statements rest on (MomentsInput.lean, Statement.lean `Theorem11`, Defs.lean, GRHBridge.lean, GRHStatements.lean, ZetaRH.lean `ZetaRHBounds`, S4Lindelof.lean `LindelofBounds`, S4Principal.lean `ScalingConclusion`, S4ScalingFinal.lean `scalingConclusion_holds`, ContourStatement.lean `lineInt`/`R1`, ContourIdentity.lean `G1`, ContourDefs.lean `ell`, ExplicitFormula.lean `ellHalf`/`kappa`, S4Coef.lean `bArith`/`a1`/`Pbound`, S4Exact.lean `Aser`, WeightTail.lean `Admissible`); the signatures of the inputs consumed by `moments_M7` (`thmPrincipal`, `thm_cont`, `propNonprincipal`); and the paper after-grh/paper1-arxiv/cgg-family-arxiv.tex at lines 62-96 (Theorem 1.1), 346-360 (standing assumptions), 395-412 (prop:identity), 807-815 (eq:split), 833-848 (prop:Eprime), 932-953 (lem:lindelof), 1036-1046 (prop:nonprincipal), 1082-1099 (lem:zetaRH), 1421-1433 (thm:principal), 1522-1534 (lem:orth), 1816-1832 (thm:cont), 2026-2113 (lem:R1, thm:moments and their proofs). Run (scratch files in `scratchpad/review-scratch-F/`, with `lake env lean` from lean/ZetaGap): (a) `#print axioms` on all 76 public theorems of the eight M7 files and on `theorem11_of_moments` (77 lines of output, every one `[propext, Classical.choice, Quot.sound]`); (b) a MetaM check that the type of `moments_M7` after its three hypotheses is syntactically equal (`Expr` `==`) to the type of the field `MomentsInput.moments` (true), and that `MomentsInput.moments` is syntactically equal to `Paper1InputsRest3.moments` (true); (c) `#check`/`#print` with `set_option pp.parens true` of `lemR1_M7`, `moments_M7`, `theorem11_of_RHbounds`, `lineInt_ell_sq_wtilde_M7`, `G1_eq_M7`, `beta0M7`-`beta2M7`, `paritySumM7`, `EchiM7`, `tailM7`; (d) consumer tests, all of which elaborate: `(DirichletLZerosOnLine → ZetaRHBounds) → LindelofBounds → Theorem11` from `theorem11_of_RHbounds` in one line, `hS` discharged by `scalingConclusion_holds`, and two non-vacuity tests: for 1 ≤ A, 0 < T₀, eventually in q every T in the window has `0 < mw (sigma q) T`, and the window `InWindow A T₀ q T₀` is eventually nonempty. No file in the worktree or the main repository was modified.

## Verdicts

| # | Item | Verdict |
| --- | --- | --- |
| 1 | `moments_M7` (Theorem 7.2, thm:moments) against lines 2070-2086 | HOLDS |
| 2 | `momentsInput_of_bounds`, `theorem11_of_bounds` (M7Moments) | HOLDS |
| 3 | `theorem11_of_RHbounds`, `momentsInput_of_RHbounds` (M7Final) | HOLDS WITH MINOR POINTS |
| 4 | The hypothesis `hS` (conclusion of lem:scaling) | HOLDS |
| 5 | `ZetaRHBounds` as a hypothesis of the M7 trust boundary: truth under RH, non-vacuity | HOLDS |
| 6 | `LindelofBounds` as a hypothesis of the M7 trust boundary: truth, uniformity in the modulus, imprimitive characters | HOLDS |
| 7 | The field's own hypotheses (`NonvanishingRightOfHalfPrimitive`, `RiemannHypothesisStrip`) and quantifier order | HOLDS |
| 8 | `lemR1_M7` (Lemma lem:R1) against lines 2028-2034 | HOLDS WITH MINOR POINTS |
| 9 | Definitions `beta0M7`, `beta1M7`, `beta2M7` against lines 2037-2042 | HOLDS |
| 10 | `LFunction_mul_M_eq_M7`, `deriv_LFunction_mul_M_eq_M7`, `logDeriv_mul_deriv_mul_M_eq_M7`, `beta*M7_one` | HOLDS |
| 11 | `abs_beta0M7_le`-`abs_beta2M7_le`, `summable_divisors_log_M7`, `S5M7`, `summableCoef_of_le_M7` | HOLDS |
| 12 | `paritySumM7`, `norm_paritySumM7_le`, `paritySumM7_one` against lem:orth (lines 1522-1529) at b = 1 | HOLDS |
| 13 | `sum_parity_Aser_M7`, `norm_parity_tsum_le_M7`, `tail_sum_le_M7` | HOLDS |
| 14 | `cM7`, `EchiM7`, `bcoef_one_M7`, `G1_eq_M7`, `R1_eq_M7` | HOLDS |
| 15 | `norm_ell_three_half_le_M7`, `continuous_ell_three_half_M7`, `integrable_ell_sq_wtilde_M7`, `lineInt_ell_sq_wtilde_M7` against lines 2055-2061 | HOLDS WITH MINOR POINTS |
| 16 | `tailM7` and M7R1Weight (`abs_integral_poly2_mul_wR_le_M7`, `abs_ellHalf_sq_sub_le_M7`, `abs_integral_ellHalf_sq_sub_M7`), `abs_J_sub_M7`, `abs_J_le_M7`, `norm_wtilde_three_half_le_M7` against lines 2045-2046, 2062-2067 | HOLDS |
| 17 | `sum_lineInt_ell_sq_M7`, `norm_sum_Echi_le_M7`, `norm_err_le_M7`, `R1_collapse_M7`, `mw_nonneg_M7` | HOLDS |
| 18 | M7Asymp: `exp_div_sigma_sq_M7`, `exp_inv_sigma_sq_le_M7`, `eventually_le_omega_M7`, `eventually_seven_div_omega_sq_le_M7`, `eventually_log_le_M7`, `eventually_pow_le_M7`, `eventually_admissible_M7`, `tailM7_le_M7` | HOLDS |
| 19 | `exists_qbar_M7`, `sum_S1_eq_M7`, `sum_S2_eq_M7` against lines 2089-2091 | HOLDS |
| 20 | The algebraic absorption lemmas of M7Moments (`absorb_M7`, `absorb_log_M7`, `absorb_const_M7`, `r1_term_le_M7`, `rpow3_le_M7`, `s1_final_M7`, `s2_final_M7`, `window_sq_le_M7`, `principal_pow_small_M7`, `nonprincipal_pow_small_M7`, `eprime_pow_small_M7`, `tail_small_M7`, `r1_pow_small_M7`, `le_sq_add_one_M7`, `mul_self_le_sq_add_one_M7`, `cont_log_small_M7`, `s2_identity_M7`) | HOLDS |
| 21 | The six declared deviations of the record | HOLDS |
| 22 | The record's "no paper error" claim and its four remarks on the paper | HOLDS WITH MINOR POINTS |
| 23 | `#print axioms` | HOLDS |
| 24 | Parenthesisation and coercions | HOLDS |
| 25 | Junk-value sweep over the M7 statements | HOLDS |

No FAIL. No rule violation found (no sorry/admit/native_decide/axiom, no committed statement changed, axioms standard). The minor points are documentation only.

## 1. `moments_M7` against Theorem 7.2 (lines 2070-2086)

Lean: M7Moments.lean 433-448. The MetaM check confirms that its type after `hZ hL hS` is syntactically identical to the field `MomentsInput.moments` (MomentsInput.lean 33-46), which in turn is identical to `Paper1InputsRest3.moments`. So the fidelity question is that of the field.

Against the paper: "Assume that L(s,ψ) ≠ 0 for Re s > 1/2 for every primitive ψ of conductor 1 < K ≤ q^θ, and the Riemann hypothesis" (2071-2073) is the pair of hypotheses `(∀ K [NeZero K], 1 < K → K ≤ q^θ → NonvanishingRightOfHalfPrimitive K)` and `RiemannHypothesisStrip`, placed after q (correct: they are hypotheses about the modulus at hand). "Under the standing assumptions" (346-351): 0 < θ < 1/2, P admissible (P(0) = 0, P(1) = 1, line 224), σ = σ(q) = ωL^{-1/2} with ω = max(3, log L) (`sigma`, `omega`, Defs.lean 69-72), T₀ ≤ T ≤ L^A (`InWindow`). "As q → ∞, uniformly in T": ∀ ε ∃ Q₀ ∀ prime q ≥ Q₀ ∀ T in the window; Q₀ is chosen before q and T and before the GRH hypotheses, so it depends on θ, P, A, T₀, ε only, matching "Implied constants and q₀ depend at most on θ, P, A and T₀" (359-360). Main terms: (q−2)𝔪L²(1/2 + θ∫P) and (q−2)𝔪L³λ(θ,P), with `lam` (Defs.lean 139-140) exactly the λ of 2074-2076, and `intP` = ∫₀¹P. The comparison is in the complex norm of Σ_χ S_ν(χ) minus the real main term, which is at least as strong as the paper's (S₂(w) is real only under GRH, Lemma lem:CS).

Error form: the paper's relative error is O(log(T+2)/L) + o(1). In the window, log(T+2)/L ≤ (A log L + log 3)/L → 0 uniformly in T, so on the paper's domain the paper's statement and the field's "ε-for-all-large-q" form are equivalent. The rate O(log(T+2)/L) is not stated separately; its only consumer, Theorem 1.1 (via `theorem11_of_moments`), uses only the o(1), and that consumer is proved. This is Deviation 2 of the record and is correct.

Non-vacuity: Q₀ is followed by "∀ prime q ≥ Q₀", infinitely many; the window is eventually nonempty (scratch test); the scale (q−2)·mw(σ(q),T)·L^k is eventually positive (scratch test via `eventually_admissible_M7` and `le_mw_of_admissible`), so the inequality cannot be met by a junk zero scale; and the tsums S₁(χ), S₂(χ) are summable by `moments_summable_holds` (MomentsSummable.lean 144-150), so they are not junk zeros. Verdict HOLDS.

## 2. `momentsInput_of_bounds`, `theorem11_of_bounds`

M7Moments.lean 730-741: `⟨moments_M7 hZ hL hS⟩ : MomentsInput` and `theorem11_of_moments (momentsInput_of_bounds hZ hL hS) : Theorem11`. `Theorem11 := DirichletLZerosOnLine → Theorem11Conclusion` (Statement.lean 45-63) was compared with lines 73-82 of the paper: "Fix A ≥ 1 and T₀ > 0", ∀ ε ∃ Q₀ ∀ prime q ≥ Q₀ ∀ T in the window, (19/27 − ε)ΣN ≤ ΣN_s, with finiteness of the zero sets asserted so that the finsum is not junk. It says what the paper says (the detailed review of Statement.lean belongs to M1). HOLDS.

## 3. `theorem11_of_RHbounds`, `momentsInput_of_RHbounds` (M7Final.lean 17-22)

`theorem11_of_bounds hZ hL (fun _θ _P hθ _ hP => scalingConclusion_holds hZ hθ hP.1)`. The final trust boundary of Theorem 1.1 is therefore `ZetaRHBounds → LindelofBounds → Theorem11`, and `#print axioms` gives the standard three. Consumer test: `example (f : DirichletLZerosOnLine → ZetaRHBounds) (hL : LindelofBounds) : Theorem11 := fun h => theorem11_of_RHbounds (f h) hL h` elaborates, so the form the literature actually supplies (Titchmarsh: RH implies the bounds) composes in one line.

Minor points (documentation): (i) `ZetaRHBounds` is not an unconditional literature statement; it implies ζ(s) ≠ 0 on Re s > 1/2, s ≠ 1 (`ZetaRHBounds.riemannZeta_ne_zero`, ZetaRH.lean 102-112), i.e. it contains RH. The phrase "Theorem 1.1 from ZetaRHBounds and LindelofBounds alone" (M7Final docstring, WORKLOG 12 Dec) is correct as a Lean statement, but the carried literature input is the implication RH ⇒ `ZetaRHBounds`, not `ZetaRHBounds` itself; the one-line form above would state this directly. (ii) PAPER1-M7.md does not mention M7Final.lean or these two theorems (its "What is left" still lists the corollary as not added, and its status line still says "Not committed"). HOLDS WITH MINOR POINTS.

## 4. The hypothesis `hS`

`hS : ∀ θ P, 0 < θ → θ < 1/2 → AdmissibleP P → ScalingConclusion θ P` (M7Moments 434-435). In `moments_M7` it is used once, as `hS θ P hθ hθ2 hP` for `thmPrincipal` (M7Moments 454), at the θ, P of the field. It is weaker than the form `scalingConclusion_holds hZ hθ hP0` provides (S4ScalingFinal.lean 40-41: only 0 < θ and P(0) = 0), and the scratch example discharges it. The record's claim is correct. HOLDS.

## 5. `ZetaRHBounds` (ZetaRH.lean 69-97) as a hypothesis of M7

Compared with lem:zetaRH (1082-1091). Field by field, under RH:
* `zeta_pm` (σ ≥ 1/2+ε, |t| ≥ 2: ζ ≠ 0, |ζ|^{±1} ≤ C(|t|+3)^ε): Titchmarsh Theorem 14.2 gives log ζ(s) = O((log t)^{2−2σ+δ}) uniformly in 1/2 < σ₀ ≤ σ ≤ 1, hence |ζ|^{±1} ≤ C(ε)t^ε uniformly on σ ≥ 1/2+ε (for σ ≥ 2, |ζ| ≤ ζ(2) and |1/ζ| ≤ ζ(2)). True.
* `deriv_bounds` (σ ≥ 1/2+2ε, |t| ≥ 2, j ≤ 3, same exponent ε): Cauchy on the circle of radius ε, which stays in σ ≥ 1/2+ε; where the circle dips into 2−ε ≤ |t| < 2 the functions are bounded by continuity (no zero, no pole there). The `iteratedDeriv` of `fun z => (riemannZeta z)⁻¹` at s is the genuine derivative because 1/ζ is holomorphic on a neighbourhood of s (RH; s far from 1). True.
* `logDeriv_bound`: product of the two bounds. True.
* `compact_bounds` on {1/2+2ε ≤ σ ≤ 2, |t| ≤ 2, |s−1| ≥ 1/4}: compact subset of the open set {Re s > 1/2} ∖ {1} where ζ is holomorphic and, under RH, zero-free (ζ is real and negative on (1/2,1)); the iterated derivatives are continuous there, so bounded. True.
* `inv_bounded_low` on {σ ≥ 1/2+ε, |t| ≤ 2, s ≠ 1}: 1/ζ extends continuously by 0 to s = 1, is bounded on the compact part with σ ≤ 2, and |1/ζ| ≤ ζ(2) for σ ≥ 2. The explicit s ≠ 1 avoids the junk value `riemannZeta 1`. True.

Uniformity: one C per ε, as in the paper. Non-vacuity in the intended use: `DirichletLZerosOnLine` at N = 1 gives RH for ζ (the L-function of the character mod 1 is ζ), and RH gives the structure by the above. The structure is exactly as strong as needed and no stronger than the cited result. HOLDS. (The truth argument rests on Titchmarsh §14.2 as standardly stated; the book itself was not re-read for this review, see the last section.)

## 6. `LindelofBounds` (S4Lindelof.lean 54-60) as a hypothesis of M7

Statement: ∀ 0 < ε ≤ 1/16 ∃ C ∀ K ≥ 2 ∀ ψ mod K, ψ ≠ 1, (∀ s, Re s > 1/2 → L(s,ψ) ≠ 0) → ∀ s, σ ≥ 1/2+ε → |L(s,ψ)| ≤ C(K(|t|+3))^ε and |L(s,ψ)|^{-1} ≤ C(K(|t|+3))^ε. This is lem:lindelof (932-937), first two bounds, with the paper's quantifier order.

Truth. For primitive ψ the standard argument (Titchmarsh 14.2 transplanted, as the paper's proof 944-952 says): under the per-ψ hypothesis, log L(s,ψ) is holomorphic on σ > 1/2; the convexity bound |L(s,ψ)| ≤ 10(K(|t|+1))^{1/2} on 1/2 ≤ σ ≤ 4 (partial summation, uniform in K) and |log L| ≤ log ζ(1+η) on σ ≥ 1+η feed Borel-Carathéodory and Hadamard's three circles, giving |log L(s,ψ)| ≤ ε log X + O_ε(1) on σ ≥ 1/2+ε with a constant independent of K. Only the given ψ's nonvanishing is used, so the per-ψ hypothesis suffices.

Imprimitive ψ (which the Lean statement admits; Mathlib's `LFunction ψ` is then L(s,ψ*)∏_{p|K}(1 − ψ*(p)p^{-s})): the Euler factors have zeros only on Re s = 0, so the hypothesis is equivalent to the same for ψ*, and on σ ≥ 1/2+ε they lie between ∏_{p|K}(1 − p^{-1/2}) and ∏_{p|K}(1 + p^{-1/2}), both K^{o(1)} since ω(K) ≪ log K/log log K; with X built from the modulus K ≥ conductor, the bound only gets easier. ψ ≠ 1 mod K forces ψ* ≠ 1, so L(s,ψ) is entire and no pole junk occurs; (LFunction ψ s)⁻¹ is evaluated only where L ≠ 0 by hypothesis. The degenerate K = 2 has no nontrivial character, so it is vacuous, not false.

The structure is therefore a true (unconditional, hypothesis-carrying) statement; it is not vacuous for the consumers, since `propNonprincipal` applies it to primitive ψ of conductor ≤ q^θ whose nonvanishing GRH supplies. HOLDS.

## 7. The field's hypotheses and the quantifier order

`NonvanishingRightOfHalfPrimitive K` (GRHBridge.lean 39-41) quantifies ψ with `ψ.IsPrimitive` and Re s > 1/2: the paper's form (2) (lines 91-93). It is used for `propNonprincipal`, whose hypothesis is stated with `ψ.conductor = K` and `K ≤ ylen θ q = q^θ` (same range). `RiemannHypothesisStrip` is introduced and unused (`fun q _ hq hQ hgrh _ T hTw`, M7Moments 518); RH enters through `ZetaRHBounds`. Both are derived from `DirichletLZerosOnLine` in GRHBridge (consumed by the proved `theorem11_of_rest3'`), so neither is vacuous. Constants: `thmPrincipal`'s q₀ is ∀A ∃q₀ ∀ε (uniform in ε, used at ε = 1/16 after A is fixed); `thm_cont` is used with ε_c = min(1/2−θ,1/4)/6; `lemR1_M7`'s C depends on θ, P only; all are fixed before the `filter_upwards` that produces Q₀ (M7Moments 450-518), and every eventual condition is a statement ∀ᶠ q, with T universally quantified inside where T occurs. HOLDS.

## 8. `lemR1_M7` against lem:R1 (lines 2028-2034)

Lean (M7R1.lean 575-584, checked with pp.parens): for 0 < θ and P admissible, ∃ C ≥ 0 ∀ prime q ≥ 3 ∀ 0 < σ ≤ 1 ∀ T > 0,
‖Σ_{χ≠χ₀} R₁(χ) − (q−1)𝔪L²‖ ≤ ((q−1)𝔪)·((2L + D₀)·D₀) + (C(L+C)²)·(q𝒯 + ((1+q^{3/4})e^{1/σ²})·((T+2)²𝔪 + 𝒯)), D₀ = log(T+3)+6, 𝒯 = `tailM7 σ T`.

`R1` is `lineInt (G1 …) (3/2)` with `lineInt f c = (2π)^{-1}∫ f(c+it) dt` = (2πi)^{-1}∫_{(c)} f ds (ds = i dt; correct orientation and normalisation), and `G1` = [ℓ²L + 2ℓL' + (L'/L)L']Mw̃, as in prop:identity (406-408).

First term: (q−1)𝔪L²·(2D₀/L + D₀²/L²); in the window D₀ ≪ log(T+2) and D₀ ≤ L for large q, so this is the paper's (q−1)𝔪L²·O(log(T+2)/L). Second term: weaker than the paper's O_P(e^{1/σ²}(1+T)³L²) by the factor q^{3/4} (crude treatment of n ≡ ±1 mod q) and by the q𝒯 term (Deviation 1). In the window e^{1/σ²} = q^{1/ω²} ≤ q^{1/9}, (T+2)²𝔪 ≪ L^{3A}, and 𝒯 ≪ L^{14A}e^{−L/(2ω²)}, which is smaller than every negative power of L; so the whole second term is O(q^{31/36}L^{O(1)}) + o(q), which is o(q𝔪L²) as Theorem 7.2 needs. The domain is larger than the paper's (no σ = σ(q), no window, no θ < 1/2, no y < q), and C depends on θ, P only.

Minor point (documentation): the Lean lemma is strictly weaker than the paper's lem:R1 in the second error term, so it must not be cited as "lem:R1" at statement level outside its consumer; the record says this (Deviation 1, statement table), and the only consumer, `moments_M7`, is proved with it. HOLDS WITH MINOR POINTS.

## 9. `beta0M7`, `beta1M7`, `beta2M7` (M7R1Defs.lean 20-31)

β₀ = ζ * b, β₁ = −(log * b), β₂ = a₁ * b with a₁ = Λ * log (S4Coef.lean 27) and b = `bArith` = `bcoef` (μ(n)P(log(y/n)/log y) for n ≤ y, 0 otherwise; b(0) = 0). Paper 2039-2040: β₀ := 1*b, β₁ := −log*b, β₂ := Λ*log*b. Signs: L' = −Σχ(n)log n n^{-s}, so L'M has coefficients −(log*b)χ; L'/L = −ΣΛχn^{-s}, so (L'/L)L'M has coefficients +(Λ*log*b)χ, using complete multiplicativity of χ. The definitions match the paper. HOLDS.

## 10. The three Dirichlet-series identities (M7R1Series 30-51, 64-72)

On Re s > 1, for every χ mod q (including χ = 1, where L has no pole on Re s > 1): LM = Aser(β₀), L'M = Aser(β₁), logDeriv(L)·L'·M = Aser(β₂), with `Aser a χ s = Σ' a(n)χ(n)n^{-s}`; the n = 0 term vanishes since β_j(0) = 0. `logDeriv` is evaluated on Re s > 1 only, where L ≠ 0. β₀(1) = b(1), β₁(1) = β₂(1) = 0 (log 1 = Λ(1) = 0). Exact. HOLDS.

## 11. Coefficient bounds and summability

|β_j(n)| ≤ Pbound(P)·τ(n)(1+log n)² for every n (M7R1Series 91-117), Pbound = Σ|coeff| bounding |P| on [0,1] (the argument log(y/n)/log y lies in [0,1] for 1 ≤ n ≤ y). The paper's |c_κ(n;s)| ≪_P τ₃(n)log²n log²(q(|t|+2)) (2042-2043) is split differently (ℓ-factor separately) but is implied for the β-part. Σ τ(n)(1+log n)²n^{-5/4} < ∞ (140-141) is correct (τ(n) ≪ n^{1/16}). `S5M7` is a tsum of a summable nonnegative family, so not junk. HOLDS.

## 12. Parity sums against lem:orth at b = 1

`paritySumM7 q κ n = Σ_{χ ∈ nonprincipal q, χ(−1) = (−1)^κ} χ(n)` (M7R1Defs 33-35); pp.parens shows the filter and the cast n ↦ (n : ZMod q). lem:orth (1522-1528) with b = 1, (a,q) = 1: (q−1)/2 (1_{a≡1} + (−1)^κ 1_{a≡−1}) − 1_{κ=0}; for q | n the sum is 0. `norm_paritySumM7_le` (M7R1Series 169-171): ‖·‖ ≤ 1 + ((q−1)/2)·1_{n ≥ q−1} for q ≥ 3 prime, n ≥ 2: true, since n ≡ 1 forces n ≥ q+1 and n ≡ −1 forces n ≥ q−1 when n ≥ 2 (the two indicators are disjoint for q ≥ 3). `paritySumM7_one` (M7R1 153-154): (q−1)/2 − 1_{κ=0}, the number of nonprincipal characters of parity κ (check at q = 5: one even nonprincipal character, two odd). Both are faithful consequences of lem:orth; the bound drops the sign information, which the consumer does not need. HOLDS.

## 13. Interchange and tail

`sum_parity_Aser_M7` (M7R1 89-92) interchanges the finite character sum with the tsum under `SummableCoef` on Re s = 3/2: a genuine identity, no junk (summability hypothesis). `norm_parity_tsum_le_M7` (105-109) requires c(1) = 0 and the τ(1+log)² coefficient bound; conclusion B(1+q^{3/4})S₅. `tail_sum_le_M7` (M7R1Series 279-285) asserts summability as a conjunct and bounds the tsum, using n^{-3/2} ≤ (q/2)^{-1/4}n^{-5/4} on n ≥ q−1. All three are exact or correct bounds. HOLDS.

## 14. `cM7`, `EchiM7`, `bcoef_one_M7`, `G1_eq_M7`, `R1_eq_M7`

`cM7` is β₀ with the n = 1 term removed, β₁, β₂; `EchiM7 = ℓ²Aser(c₀) + 2ℓAser(c₁) + Aser(c₂)` (pp.parens confirmed). `bcoef_one_M7`: b(1) = P(1) = 1 needs θ > 0 and q ≥ 2 (so y ≥ 1 and log y ≠ 0; with θ = 0 the division log(y/1)/log y would be a junk 0/0); both are hypotheses. `G1_eq_M7` (219-222): G₁(s) = (ℓ_κ(s)² + E_χ(s))w̃(s) on Re s = 3/2, i.e. c_κ(1;s) = ℓ² (2042). `R1_eq_M7` (319-325) splits R₁ into the n = 1 line integral and the E_χ integral, with integrability of the latter as a conjunct, so the split is not a junk-integral identity. HOLDS.

## 15. ℓ_κ on Re s = 3/2 and the line shift (M7R1Shift)

`ell κ q s = log(q/π) + ½ψ((1−s+κ)/2) + ½ψ((s+κ)/2)` (ContourDefs 216-218); on Re s = 3/2 the digamma arguments are never non-positive integers, on Re s = 1/2 `ellHalf` is the real form (ell_half). `norm_ell_three_half_le_M7` (34-35): |ℓ_κ(3/2+it)| ≤ (L + C)(1+|t|), weaker than the paper's log(q(|t|+2)) but sufficient (absorbed by the Gaussian weight). `lineInt_ell_sq_wtilde_M7` (238-241): (2πi)^{-1}∫_{(3/2)}ℓ_κ²w̃ ds = (2π)^{-1}∫ℓ_κ(1/2+it)²w(t)dt, exactly the shift of lines 2058-2061 (no residue at s = 1 for κ = 0: w̃(s) = (s(1−s))²·h(s) has a double zero there, ℓ₀² a double pole). The right-hand integral is genuine (integrability of (ℓ²−L²)w and of w is proved in M7R1Weight), so the identity is not a junk equality.

Minor points: the hypotheses `hT : 0 < T` of `integrable_ell_sq_wtilde_M7` and `lineInt_ell_sq_wtilde_M7` are unused (declared, Deviation 6), and χ enters only through `kappa χ`, so `hq : q.Prime` and `hχ : χ ≠ 1` are stronger than needed. Harmless for the consumer. HOLDS WITH MINOR POINTS.

## 16. The weight integrals and the n = 1 main term

`tailM7 σ T = 32√π·C₁₄·(1+T)^{14}·σ·e^{−1/(2σ²)}` (M7R1Weight 22-25), the Lemma 2.3(f) tail with j = 10. `abs_ellHalf_sq_sub_le_M7` (51-53): |ℓ_κ(1/2+it)² − L²| ≤ (log(|t|+2)+6)(2L + log(|t|+2)+6), the quantitative form of "ℓ_κ(1/2+it)² = L²(1+O(log(|t|+2)/L))" (2063-2064). `abs_integral_ellHalf_sq_sub_M7` and `abs_J_sub_M7` (M7R1 383-387) give the integral with an integrability conjunct and the split at |t| = T+1 (2064-2067). `norm_wtilde_three_half_le_M7` (427-428): |w̃(3/2+it)| ≤ 81e^{1/σ²}w(t), exactly 2045-2046 (lem:weight(a) with x' = 3/2: (2·3/2)⁴e^{1/σ²} = 81e^{1/σ²}); the Lean domain (σ > 0, T ≥ 0) is larger than the paper's. HOLDS.

## 17. Assembly of lem:R1

`sum_lineInt_ell_sq_M7` (351-357): Σ_χ (n = 1 part) = ((q−1)/2 − 1)·J₀ + ((q−1)/2)·J₁, the parity count of item 12; `norm_sum_Echi_le_M7`, `norm_err_le_M7` (437-445: 162·B_P(1+q^{3/4})S₅·e^{1/σ²}(L+C+1)²((T+2)²𝔪 + (2π)^{-1}𝒯)), `R1_collapse_M7` (pure real-number algebra). All are correct bounds or identities with every integral integrable and every tsum summable. HOLDS.

## 18. Asymptotics (M7Asymp)

`exp_div_sigma_sq_M7` (19-20): e^{c/σ²} = q^{c/ω²} for q ≥ 2 and every real c; exact, since σ² = ω²/L with L > 0. `exp_inv_sigma_sq_le_M7`: e^{1/σ²} ≤ q^{1/9} (ω ≥ 3). `eventually_seven_div_omega_sq_le_M7`: 7/ω² → 0. `eventually_log_le_M7` (63-65): eventually, for every 0 ≤ T ≤ L^A, log(T+e⁴)+6 ≤ ηL, uniform in T as required. `eventually_pow_le_M7`: Kq^{1−δ}L^D ≤ ηq eventually. `eventually_admissible_M7` (110-111): σ(q) is `Admissible` (the committed definition with c₂ = 600, WeightTail.lean 304-305) for every T in the window, eventually; this is the standing-assumptions sentence "σ is admissible for T when q ≥ q₀(A,T₀)" (355-356). `tailM7_le_M7`: (1+T)^{14} ≤ 2^{14}L^{14A}. All hold with the paper's meaning; the quantifiers put T inside the eventual statement. HOLDS.

## 19. q̄ and the two sums over χ

`exists_qbar_M7` (35-36): for q prime and y < q, inverses of q modulo every k ≤ y exist (k < q prime, so (k,q) = 1). `sum_S1_eq_M7` (58-64) and `sum_S2_eq_M7` (73-81): Σ_χ S₁ = Σ_χ R₁ − (Main₁ + E₁ + E'₁) and Σ_χ S₂ = ΣM₁ + ΣM₂ − 2Re(Main₂ + E₂ + E'₂), with a₁ for ν = 1 and a₂ for ν = 2; this is the first sentence of the proof (2089-2091), with Σ_χ I₁(χ̄) = Σ_χ I₁(χ) handled inside the M6b split. Hypotheses σ(q) ∈ (0,1], T > 0, y < q are the paper's for prop:identity (397-398). HOLDS.

## 20. Algebraic absorption lemmas

These are hypothesis-carrying real inequalities (and one identity) used only inside `moments_M7`; their statements are self-contained and none claims a paper result. Spot checks: `s2_identity_M7` (410-416) is the coefficient identity of 2097-2099, given 1/2 + 3θI₂ − 2Q₂ = λ: expanding the right side gives the left side (−(1+J/θ) + 3(1/2+θI₂+J/(3θ)) − 2Q₂ = 1/2 + 3θI₂ − 2Q₂). `nonprincipal_pow_small_M7` (255-259): with ε_n ≤ (1/2−θ)/40 and K ≤ q^{(1/2−θ)/4}, the exponent θ(1+13ε_n) + 1/2 + 7ε_n + (1/2−θ)/4 ≤ 1 − (1/2−θ)/4 holds (13θε_n + 7ε_n ≤ 13.5ε_n < (1/2−θ)/2). `absorb_M7` uses 𝔪 ≥ m₀ = T₀/(2π), the paper's "𝔪 ≥ T/2π ≥ T₀/2π" (2111). HOLDS.

## 21. The declared deviations

1. lem:R1's second error term weaker: true, and sufficient (item 8).
2. o(1) form of Theorem 7.2: equivalent in the window (item 1).
3. ε choices (1/16 for thm:principal; min(1/16,(1/2−θ)/40) for prop:nonprincipal; min(1/2−θ,1/4)/6 for thm:cont, giving δ = min(1/2−θ,1/4)/2 > 0; e^{1/σ²} ≤ q^{1/9} where enough): internal to the proof, each admissible for the cited input; no statement depends on them.
4. "Main₂ is real" not used: only Re(Main₂ + E₂ + E'₂) enters; correct and harmless.
5. `RiemannHypothesisStrip` unused: confirmed (item 7).
6. Unused T > 0: confirmed (item 15).

Each is either no weaker than the paper on the paper's domain or sufficient for its only consumer, which is proved. HOLDS.

## 22. The record's remarks on the paper

The record says no error in lem:R1 or the proof of Theorem 7.2. Checked against the TeX: the bound 81e^{1/σ²}w(t) (2045-2046); n = jq ± 1 ≥ jq/2 for j ≥ 1 and the resulting q·Σ_j(jq/2)^{−3/2+ε} ≪ q^{−1/2+ε} (2048-2052); the −1_{κ=0} term (2052-2054); the no-residue claim at s = 1 (2059-2061); the coefficient arithmetic (2093-2099); and each additive error of 2103-2111 being o(q𝔪L^{−1}) with 8ε < 1/2−θ (E_ν: 𝒦y^{1+ε}q^{1/2+ε} ≤ q^{1/2+θ+7/ω²+2ε} using θε ≤ ε). I agree: no error.

Minor points (documentation): (i) the record's table writes ε_n "(the paper's '8ε < 1/2 − θ' after its renaming of ε)". The paper does not rename ε; prop:nonprincipal is stated with y^{1+ε}q^{1/2+ε} (1041-1043) and the proof of Theorem 7.2 uses it with the same ε. The exponents 1+13ε, 1/2+7ε are those of the Lean `propNonprincipal` (a deviation of M6c), and ε_n is chosen for those. (ii) Remark 3 of the record (e^{1/σ²} = q^{1/ω²} exact for q ≥ 2) is correct; the paper's own wording at 352-353, "For q ≥ q₀ one has ω ≤ L^{1/4}, so that e^{c/σ²} = q^{c/ω²}", attaches the exact identity to a condition it does not need (ω ≤ L^{1/4} is needed only for e^{−c/σ²} ≤ e^{−cL^{1/2}}). This is a presentation nit in the paper, not an error, and the record mentions only line 2104. HOLDS WITH MINOR POINTS.

## 23. Axioms

`#print axioms` on all 76 public theorems of the eight M7 files plus `theorem11_of_moments`: every line `[propext, Classical.choice, Quot.sound]`; in particular `lemR1_M7`, `moments_M7`, `momentsInput_of_bounds`, `theorem11_of_bounds`, `theorem11_of_RHbounds`, `momentsInput_of_RHbounds`. Grep of the M7 files for sorry/admit/native_decide/axiom/unsafe/implemented_by/extern/opaque: nothing; the only `set_option` is `maxHeartbeats 400000` on `moments_M7` (M7Moments 426). The merge f90ba6f against main ca3c6f3 touches only the M7 files, M7Final, the umbrella and the record: no committed statement was changed. HOLDS.

## 24. Parenthesisation and coercions

pp.parens output for `lemR1_M7` and `moments_M7` is as described in items 1 and 8. Subtractions are in ℝ or ℂ (`((q : ℝ) − 2)`, `((q : ℝ) − 1)`, `((q : ℂ) − 1)/2`), never in ℕ. `Lq q ^ 2`, `^ 3` are monoid powers; `(q : ℝ) ^ (3/4)`, `(q : ℝ) ^ θ`, `Real.log q ^ A` are rpow with nonnegative base. The real main terms are coerced to ℂ once, outside the products. `Real.exp (1 / (σ ^ 2))` and `Real.exp ((−1) / (2 * (σ ^ 2)))` parse as intended. HOLDS.

## 25. Junk-value sweep

* tsum: every tsum in an M7 statement is either accompanied by a summability conjunct (`tail_sum_le_M7`), a summability hypothesis (`sum_parity_Aser_M7`), or is of a family proved summable (`S5M7`, `Aser` on Re s = 3/2 via `summableCoef_of_le_M7`, S₁/S₂ via `moments_summable_holds`).
* Integrals: `R1_eq_M7`, `abs_integral_ellHalf_sq_sub_M7`, `abs_integral_poly2_mul_wR_le_M7` carry integrability conjuncts; `mw` is the integral of the integrable w, and is ≥ T₀/2π > 0 eventually (scratch test).
* logDeriv only on Re s = 3/2; digamma never at a pole (items 14-15); `riemannZeta 1` and its inverse do not occur in M7 statements (the hypothesis structure avoids them, item 5).
* Division: by θ > 0 (`lam`, `s2_identity_M7` with θ ≠ 0), by log y ≠ 0 (`bcoef_one_M7`), by ω² ≥ 9, by L > 0 (q ≥ 2).
* cpow: n^{−s} with n = 0 only multiplied by β_j(0) = 0 or c(0) = 0.
No statement holds only because of a junk value. HOLDS.

## Documentation points

1. PAPER1-M7.md does not record M7Final.lean, `theorem11_of_RHbounds` or `momentsInput_of_RHbounds`; its status line ("Not committed; not yet reviewed") and "What is left" (corollary not added) are stale after f90ba6f.
2. `ZetaRHBounds` contains RH (`ZetaRHBounds.riemannZeta_ne_zero`), so "Theorem 1.1 from ZetaRHBounds and LindelofBounds alone" should be read as: the carried literature inputs are RH ⇒ `ZetaRHBounds` (Titchmarsh 14.2) and `LindelofBounds` (unconditional, hypothesis-carrying). The form `(DirichletLZerosOnLine → ZetaRHBounds) → LindelofBounds → Theorem11` is a one-line corollary (tested) and would state this directly. Taste, not a rule.
3. `lemR1_M7` is weaker than the paper's lem:R1 in the second error term; any future use outside `moments_M7` must cite it at proof level, not as the paper's statement.
4. The record's phrase "the paper's '8ε < 1/2 − θ' after its renaming of ε" misattributes the renaming: the 13ε/7ε exponents are the Lean `propNonprincipal`'s (M6c), not the paper's.
5. Paper, lines 352-353: "so that e^{c/σ²} = q^{c/ω²}" follows from the definitions for every q ≥ 2, not from ω ≤ L^{1/4}; a wording nit for the next paper revision, not an error.
6. Unused hypotheses `hT` (and the stronger-than-needed `hq`, `hχ`) in `integrable_ell_sq_wtilde_M7` and `lineInt_ell_sq_wtilde_M7`.

## What was not checked

* The proofs (kernel-checked; only statements were reviewed). The private helper lemmas of M7R1Series/M7R1Shift (`m7A_*`, `m7B_*`) were not read individually; they are covered by the axiom check of the public theorems using them.
* The statements of the upstream inputs consumed by `moments_M7` (`thmPrincipal`, `thm_cont`, `propNonprincipal`, `Eprime_a1_le`/`Eprime_a2_le`, `split_one`/`split_two`, `contour_identity_strong`, `Kcal_le_q_rpow'`, `ScalingConclusion`, `scalingConclusion_holds`, `lam_eq_of_Q2`) beyond their signatures: they belong to other review groups, and since they are kernel-checked consequences of `ZetaRHBounds` and `LindelofBounds`, any accidental strength in them cannot affect the truth of the M7 statements, only the truth of those two structures, which was reviewed here (items 5-6).
* The full fidelity of `Theorem11Conclusion`, `S1`, `S2`, `mw`, `w`, `M`, `bcoef` and the zero counts (M1-M3 scope); they were read and compared with lines 62-82 and 224-237 at the level needed for item 1.
* Titchmarsh's book itself: the truth of `ZetaRHBounds` and `LindelofBounds` (items 5-6) was argued from the standard statement of Theorem 14.2 and the Borel-Carathéodory/three-circles argument as the paper's proofs (1093-1098, 944-952) describe them, not re-verified against the text of §14.2.
* No `lake build` from scratch was run; the existing build was confirmed up to date with `lake build --no-build`.
