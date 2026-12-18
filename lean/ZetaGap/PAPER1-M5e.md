Status: 2026-12-12 (session start 09:52 CET), by Claude (Opus subagent, with twelve Opus helper subagents) for Fredrik. Milestone M5e of the Lean formalization of paper 1, the continuation of M5d (PAPER1-M5d.md, "What is left"). Worked in the git worktree `wt-m5a` (branch `lean-m5a` at 5fb26ed), in parallel with the M6e prover in the main tree. Not committed; not yet reviewed by anyone. No statement of an existing file was changed; no S4 file, not `ZetaRH.lean` and not `S4Lindelof.lean` was touched. The new definitions and theorem statements are candidates until a separate hostile statement review. (Update 17 December 2026: committed in 3ca33fc; reviewed in the statement reviews of group E, no FAIL; see the last section.)

# Paper 1 in Lean 4, milestone M5e: the end of Section 5 (lem:trivial in full, lem:Ssum(a), lem:Mstar, thm:cont)

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition); line numbers refer to it and were checked in this session with `grep -n` and `sed -n` (Section 5: lines 1448-1866; lem:Ssum 1563-1632, thm:twisted 1649-1730, 𝓜* and (eq:Mstar0) 1732-1750, lem:Mstar 1752-1790, lem:trivial 1792-1814, thm:cont 1816-1866; the consumer thm:moments 2070-2113). Previous records: `PAPER1-M1.md` ... `PAPER1-M5d.md`. Code: twenty-two new files under `lean/ZetaGap/ZetaGap/Paper1/` (7,357 lines) and the umbrella `ZetaGap/Paper1.lean` (twenty-two import lines and an M5e header paragraph after the M5d one, before the M6c paragraph).

| File | Lines | Theorems | Definitions | Content | Author |
| --- | --- | --- | --- | --- | --- |
| `S5LPartial.lean` | 448 | 17 | 2 | L(s,χ) = head + tail integral on Re s > 0 (Abel summation, identity theorem); ‖L(1/2+it,χ)‖, ‖L'(1/2+it,χ)‖ ≪ (q(1+\|t\|))^{1/2}(log)^j | main prover |
| `S5TrivialFull.lean` | 259 | 5 | 0 | lem:trivial for \|t\| > q; boundedness for fixed q; **Lemma lem:trivial** in full | main prover |
| `S5SsumADefs.lean` | 98 | 0 | 10 | H (d-series), Aloc, Afun (Euler product A), AOpen/AClosed, `AProps`, ζ_reg, the main term, the double-integral kernel | main prover |
| `S5SsumDouble.lean` | 329 | 17 | 3 | S(ξ,η) as a double Mellin integral on Re z = Re w = 1 | helper (`_sdi`) |
| `S5SsumEuler.lean` | 541 | 33 | 2 | H = ζ(1+z+w)·A (Euler products); `AProps Afun` | helper (`_sea`) |
| `S5SsumAKit.lean` | 362 | 14 | 1 | bounds for P̂, 1/ζ(1+s) = s + O(s²), ζ_reg, the residue ∮e^{zs}P̂(z)(ξ+z), the x-integral identity | helper (`_sak`) |
| `S5SsumAKitB.lean` | 291 | 4 | 0 | ∫_{(1)} P̂(w)G(w)/(z+w)dw = 0; Fubini in (x,z,w) | helper (`_sak`) |
| `S5SsumShiftB.lean` | 615 | 26 | 10 | single line shift with circle residue, parametrised contour integrals, Fubini | helper (`_sds`) |
| `S5SsumShift.lean` | 249 | 4 | 0 | the double line shift Re z = Re w = 1 → −1/8 with double circle residue | helper (`_sds`) |
| `S5SsumAP1.lean` | 782 | 34 | 1 | the 1/(z+w) part: main term + O((log y)^{−2}) | helper (`_sp1`) |
| `S5SsumAP2.lean` | 313 | 8 | 0 | the ζ_reg part: O((log y)^{−2}) | helper (`_sp2`) |
| `S5SsumAPrep.lean` | 438 | 19 | 1 | additivity of double line integrals, the split of the kernel, small log y, holomorphy of the error, assembly from the parts | main prover |
| `S5SsumA.lean` | 41 | 1 | 0 | **Lemma lem:Ssum(a)** | main prover |
| `S5MstarDefs.lean` | 41 | 0 | 5 | f(a,b), φ, I₂, J, 𝓜* | main prover |
| `S5Mstar.lean` | 209 | 15 | 1 | 𝓜* entire, = the paper's quotient, (eq:Mstar0) | helper (`_smd`) |
| `S5XAsymp.lean` | 362 | 11 | 3 | 𝒳_κ(α,β,t) = e^{−(α+β)L} + O((\|α\|+\|β\|)(log(\|t\|+2)+1)) | helper (`_sxa`) |
| `S5MstarAux.lean` | 80 | 6 | 0 | log y = θL, the scaled main term = f/(θL), bounds for f and ζ_reg | main prover |
| `S5MstarCauchy.lean` | 89 | 2 | 0 | maximum principle and torus Cauchy steps | main prover |
| `S5MstarMain.lean` | 349 | 3 | 0 | the region \|a+b\| ≥ 1/4; **Lemma lem:Mstar** | main prover |
| `S5ContPoint.lean` | 483 | 14 | 0 | the pointwise core of thm:cont: Σ_χ ℓ³\|LM\|², Σ_χ ℓ\|L'M\|² at height t | helper (`_scp`) |
| `S5ContB.lean` | 568 | 13 | 0 | the sums for all t, integrability, the complement \|t\| > T+1, the region 𝒯, the choice of q₀ | helper (`_sct`) |
| `S5Cont.lean` | 410 | 11 | 0 | **Theorem thm:cont** (`thm_cont_of_pointwise_sct`, `thm_cont`) | helper (`_sct`) |
| total | 7,357 | 257 | 39 | | |

(Theorem counts as `theorem` lines; 258 `#print axioms` lines including `theorem11_of_moments`.) The helpers worked on fixed statements written by the main prover (in `S5SsumADefs.lean`, `S5MstarDefs.lean` and the task texts); their files were read, compiled, integrated and checked by the main prover.

Of the task list: (1) Lemma lem:trivial is complete in the paper's full form; (2) Lemma lem:Ssum(a) is complete; (3) Lemma lem:Mstar is complete; (4) Theorem thm:cont is complete. Section 5 of the paper is formalised in full (with M5a-M5d), under `ZetaRHBounds` only.

## Summary: paper results and their Lean statements

"Exact" means the Lean statement is the paper's statement under the paper's standing assumptions (q prime, 0 < θ < 1/2, P(0) = 0, P(1) = 1, κ ∈ {0,1}); "stronger"/"weaker" as explained in the row.

| Paper (lines) | Lean | Relation |
| --- | --- | --- |
| **Lemma lem:trivial** (1792-1798) | **`lemTrivial hZ hθ hθ2 hP0 hε`**: ∃ K, ∀ q prime, ∀ t: (\|t\| ≤ q → Σ_{χ≠χ₀}‖LM(1/2+it)‖², Σ‖L'M‖² ≤ K(qL⁸ + (y q^{1/2+ε}(1+\|t\|)^{1/2+ε} + q^{3/4+ε})L²)) ∧ (q < \|t\| → both ≤ K q²(1+\|t\|)y²(log q\|t\|)²) | exact (all primes q; M5d's L ≥ 24 restriction removed) |
| lem:trivial, \|t\| > q (1808-1813) | **`lemTrivial_large_t hθ P`** | exact, unconditional, no P(0) = 0 |
| "L^{(j)}(1/2+it,χ) ≪ (q(1+\|t\|))^{1/2}(log q(1+\|t\|))^j, j ≤ 1" (1810-1812) | **`norm_LFunction_half_le_lp`**: ‖L(1/2+it,χ)‖ ≤ 50(q(1+\|t\|))^{1/2}; **`norm_deriv_LFunction_half_le_lp`**: ‖L'(1/2+it,χ)‖ ≤ 50(q(1+\|t\|))^{1/2}(4 + log 2q(1+\|t\|)) | exact (explicit constants), every χ ≠ 1, every q ≥ 1, every t |
| "for the finitely many q with L < 24 the sums are bounded on \|t\| ≤ q by continuity" (1802) | `lemTrivial_bounded_q_trf` (for each q, a bound on \|t\| ≤ q), used for the primes q < 3^24 | exact |
| **Lemma lem:Ssum(a)** (1564-1571) | **`lemSsum_a hZ hθ hP0 C₁`**: ∃ K, ∀ q ≥ 2, ‖ξ‖, ‖η‖ ≤ C₁/log y → ‖S(ξ,η) − SsumMain(ξ,η)‖ ≤ K/(log y)² | exact, stronger: any real C₁ (paper: C₁ ≥ 1), all q ≥ 2 |
| "the error term is holomorphic in (ξ,η)" (1570-1571) | `differentiable_Ssum_sub_SsumMain_fst_ssa`, `_snd_ssa`: entire in ξ for fixed η and in η for fixed ξ | weaker in form (separately holomorphic, on all of ℂ); see Deviation 4 |
| main term (1566) | `SsumMain θ P q ξ η = SmainLy P (log y) ξ η` = (log y)^{−1}∫_0^1 (ξ log y P(x) + P'(x))(η log y P(x) + P'(x)) dx | exact (definition) |
| S = (2πi)^{−2}∫∫ y^{z+w}F(z,w)P̂(z)P̂(w) (1577-1581) | **`Ssum_eq_lineInt_lineInt`**: S = L_z L_w SsumKer, SsumKer = y^z y^w P̂P̂ ζ(1+ξ+z)^{−1}ζ(1+η+w)^{−1} H(ξ,η,z,w) | exact, unconditional (F written through M5c's decomposition over common divisors) |
| F = ζ(1+z+w)A/(ζ(1+ξ+z)ζ(1+η+w)), A = ∏_p(1−X−Y+W)(1−W)/((1−X)(1−Y)) (1581-1588) | **`Hser_eq_zeta_mul_Afun`** (Re z, Re w ≥ 1), `Afun` = ∏'_p `Aloc p` | exact; the local factor (1 + p^{−s}λ_p)(1 − p^{−s}) equals the paper's (algebra: p^{−s}p^{−c} = XY) |
| "A is holomorphic and bounded where the three real parts are ≥ 1/2+δ, and A(0,0,0,0) = 1" (1586-1588) | **`aprops_Afun : AProps Afun`** (holomorphic in z and in w on Re(ξ+z), Re(η+w), Re(z+w) > −7/16, jointly continuous, bounded on ≥ −3/8, A − 1 = O(\|ξ\|+\|η\|+\|z\|+\|w\|) on norms ≤ 1/16) | exact for δ = 1/16 (open) / 1/8 (closed) |
| the shifts, the residues and the main term (1594-1632) | `double_shift_sds`, `lineInt_div_sub_main_sp1`, `lineInt_zetaReg_le_sp2`, `lemSsum_a_of_parts_ssa` | different route, same result (Deviation 1) |
| 𝓜*(a,b), f(a,b) (1732-1737) | `Mstar θ P a b` (closed form), `fMstar`; **`Mstar_eq_div_smd`**: 𝓜* = (f(a,b) − e^{−(a+b)}f(−a,−b))/(θ(a+b)) for a+b ≠ 0, θ ≠ 0, P admissible; `differentiable_Mstar_smd` (entire in (a,b)) | exact (Deviation 5) |
| (eq:Mstar0) (1747-1750) | **`Mstar_zero_smd`**: 𝓜*(0,0) = 1 + J/θ; **`deriv_deriv_Mstar_zero_smd`**: ∂_a∂_b𝓜*(0,0) = θI₂ + 1/2 + J/(3θ) | exact |
| 𝒳_κ(a/L,b/L,t) = e^{−(a+b)}(1 + O(log(\|t\|+2)/L)) (1765-1780) | **`XK_sub_exp_le_sxa C`**: ‖𝒳_κ(α,β,t) − e^{−(α+β)L}‖ ≤ K(‖α‖+‖β‖)(log(\|t\|+2)+1) for q ≥ 3, L ≥ 8C, \|t\| ≤ q, ‖α‖,‖β‖ ≤ C/L | exact (in additive form), unconditional |
| **Lemma lem:Mstar** (1752-1760) | **`lemMstar hZ hθ hP hC`**: ∃ K, ∀ q ≥ 3 with L ≥ 8(2C+1), κ ≤ 1, \|t\| ≤ q, ‖a‖,‖b‖ ≤ C: ‖𝓜_κ^ext(a/L,b/L,t) − 𝓜*(a,b)‖ ≤ K log(\|t\|+2)/L and ‖∂_a∂_b(𝓜_κ^ext(a/L,b/L,t) − 𝓜*(a,b))‖ ≤ K log(\|t\|+2)/L | exact (q need not be prime); "∂_a∂_b of both sides" as ∂_a∂_b of the difference (Deviation 6) |
| the region \|a+b\| ≥ 1/2 (1765-1785) | `norm_MkExt_sub_Mstar_far_smm` (region ‖a+b‖ ≥ 1/4, ‖a‖,‖b‖ ≤ 2C+1, bound K(log(\|t\|+2)+1)/L), `core_bound_smm` (the algebra) | stronger (1/4 for 1/2) |
| "Cauchy's formula in a on \|a'−a\| = 1 ... the derivatives by Cauchy's formula on unit circles" (1786-1789) | `norm_le_of_sum_ge_smc`, `norm_deriv_deriv_le_smc` (radius r, threshold δ, 2δ ≤ r), used with r = 1/2, δ = 1/4 | Deviation 7 |
| Σ_κ ℓ_κ³Φ_κ(0,0,t) = (q−1)L³[𝓜*(0,0) + O(log(\|t\|+2)/L)] + O(E_tL³), and the same for ℓ_κ∂_α∂_βΦ_κ (1845-1856) | **`cont_pointwise_scp hZ hθ hθ2 hP hε`**: ∃ K, ∀ q prime with L ≥ 24, \|t\| ≤ q: \|Σ_{χ≠χ₀}ℓ_{κ(χ)}³‖LM‖² − (q−1)L³(1+J/θ)\| and \|Σ_{χ≠χ₀}ℓ_{κ(χ)}‖L'M‖² − (q−1)L³(θI₂+1/2+J/(3θ))\| ≤ K((q−1)L² log(\|t\|+2) + E_tL³) | exact (with (eq:Mstar0) inserted); Deviation 11 |
| **Theorem thm:cont** (1816-1828) | **`thm_cont hZ hθ hθ2 hP hA hT₀ hε`**: ∃ K Q₀, ∀ q prime ≥ Q₀, ∀ T with T₀ ≤ T ≤ (log q)^A: \|Σ_{χ≠χ₀}M₁(χ) + (q−1)𝔪(w)L³(1+J/θ)\| ≤ K(q−1)𝔪(w)L³ log(T+2)/L + K q^{1−δ} and \|Σ M₂(χ) − 3(q−1)𝔪(w)L³(1/2+θI₂+J/(3θ))\| ≤ the same, δ = min(1/2−θ,1/4) − 3ε, σ = `sigma q` | exact ("as q → ∞, uniformly in T" as ∃ Q₀ and T in the window of Theorem 1.1); M₁, M₂ are M3a's `M1`, `M2` (ContourStatement.lean) |

## Hypotheses carried, theorem by theorem

* `ZetaRHBounds` (Lemma lem:zetaRH, M5b): **`thm_cont`**, `cont_pointwise_scp` (through thm_twisted, lemMstar, lemTrivial), `thm_cont_of_pointwise_sct` (thm:cont with the pointwise statement as hypothesis; it carries `ZetaRHBounds` only through lemTrivial; moved here from the list of unconditional results on 17 December 2026), **`lemTrivial`** (through M5d's `lemTrivial_small_t`), **`lemSsum_a`**, `lineInt_div_sub_main_sp1`, `lineInt_zetaReg_le_sp2`, `exists_norm_zetaRegS5_le`, `exists_norm_zetaInv_one_add_le`, `norm_MkExt_sub_Mstar_far_smm`, **`lemMstar`**. In lem:Ssum(a) it enters through the holomorphy and the bound (\|Im\|+3)^{1/16} of 1/ζ(1+ξ+z) on Re z ≥ −3/16 (fields `zeta_pm`, `inv_bounded_low`) and the bound of ζ(1+s) on Re s ≥ −3/8 (`zeta_pm`); in lem:Mstar through lem:Ssum(a) and M5c/M5d's `MkExt_eq_Mk`.
* No other hypothesis. No new hypothesis structure; no literature input is assumed. Unconditional: everything in `S5LPartial.lean`, `lemTrivial_large_t`, `lemTrivial_bounded_q_trf`, `Ssum_eq_lineInt_lineInt`, `Hser_eq_zeta_mul_Afun`, `aprops_Afun`, `double_shift_sds` (abstract in Q, R, N), `exists_zetaInv_one_add_sak`, `resCirc_exp_Phat_sak`, the 𝓜* facts, `XK_sub_exp_le_sxa`, the Cauchy steps, `differentiable_Ssum_sub_SsumMain_fst/_snd_ssa`.
* `AProps A` is a structure of analytic properties of an abstract A (S5SsumADefs.lean), used as an interface between the Euler-product file and the contour files; it is discharged by `aprops_Afun` and is not a hypothesis of any final theorem.

## Verbatim: the main statements

```lean
theorem lemTrivial (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) [NeZero q], q.Prime → ∀ t : ℝ,
      (|t| ≤ q →
        (∑ χ ∈ nonprincipal q, ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
          K * (q * Lq q ^ 8 + (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
            (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 2)) ∧
        (∑ χ ∈ nonprincipal q,
            ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
          K * (q * Lq q ^ 8 + (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
            (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 2))) ∧
      ((q : ℝ) < |t| →
        (∑ χ ∈ nonprincipal q, ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
          K * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * Real.log (q * |t|) ^ 2)) ∧
        (∑ χ ∈ nonprincipal q,
            ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
          K * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * Real.log (q * |t|) ^ 2)))

theorem norm_deriv_LFunction_half_le_lp (hχ : χ ≠ 1) (t : ℝ) :
    ‖deriv (LFunction χ) (1 / 2 + t * I)‖ ≤
      50 * Real.sqrt ((q : ℝ) * (1 + |t|)) * (4 + Real.log (2 * ((q : ℝ) * (1 + |t|))))

noncomputable def SmainLy (P : Polynomial ℝ) (Ly : ℝ) (ξ η : ℂ) : ℂ :=
  (1 / (Ly : ℂ)) * ∫ x in (0 : ℝ)..1,
    (ξ * Ly * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ)) *
      (η * Ly * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ))

noncomputable def SsumMain (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (ξ η : ℂ) : ℂ :=
  SmainLy P (Real.log (ylen θ q)) ξ η

theorem lemSsum_a (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (C₁ : ℝ) :
    ∃ K : ℝ, ∀ q : ℕ, 2 ≤ q → ∀ ξ η : ℂ,
      ‖ξ‖ ≤ C₁ / Real.log (ylen θ q) → ‖η‖ ≤ C₁ / Real.log (ylen θ q) →
        ‖Ssum θ P q ξ η - SsumMain θ P q ξ η‖ ≤ K / Real.log (ylen θ q) ^ 2

noncomputable def Aloc (p : ℕ) (ξ η z w : ℂ) : ℂ :=
  (1 + (p : ℂ) ^ (-(1 + z + w)) *
      ((1 - (p : ℂ) ^ (-(1 + ξ + η))) /
        ((1 - (p : ℂ) ^ (-(1 + ξ + z))) * (1 - (p : ℂ) ^ (-(1 + η + w)))))) *
    (1 - (p : ℂ) ^ (-(1 + z + w)))

noncomputable def Afun (ξ η z w : ℂ) : ℂ := ∏' p : Nat.Primes, Aloc p ξ η z w

noncomputable def Mstar (θ : ℝ) (P : Polynomial ℝ) (a b : ℂ) : ℂ :=
  a * b * θ * I2Mstar P * phiMstar (a + b) + (1 + cexp (-(a + b))) / 2 +
    JMstar P / θ * phiMstar (a + b)
-- phiMstar ς = ∫_0^1 e^{−ςx} dx, I2Mstar P = ∫_0^1 P², JMstar P = ∫_0^1 P'²

theorem Mstar_eq_div_smd {θ : ℝ} (hθ : θ ≠ 0) {P : Polynomial ℝ} (hP : AdmissibleP P) {a b : ℂ}
    (hab : a + b ≠ 0) :
    Mstar θ P a b = (fMstar θ P a b - cexp (-(a + b)) * fMstar θ P (-a) (-b)) / (θ * (a + b))

theorem lemMstar (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP : AdmissibleP P) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : ℝ, ∀ q : ℕ, 3 ≤ q → 8 * (2 * C + 1) ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 → ∀ t : ℝ, |t| ≤ q →
      ∀ a b : ℂ, ‖a‖ ≤ C → ‖b‖ ≤ C →
        ‖MkExt θ P q κ (a / Lq q) (b / Lq q) t - Mstar θ P a b‖ ≤
            K * Real.log (|t| + 2) / Lq q ∧
          ‖deriv (fun a' => deriv (fun b' =>
              MkExt θ P q κ (a' / Lq q) (b' / Lq q) t - Mstar θ P a' b') b) a‖ ≤
            K * Real.log (|t| + 2) / Lq q
```

```lean
theorem thm_cont (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2) {P : Polynomial ℝ}
    (hP : AdmissibleP P) {A T₀ : ℝ} (hA : 1 ≤ A) (hT₀ : 0 < T₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∃ Q₀ : ℕ, ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ∀ T : ℝ, InWindow A T₀ q T →
      |(∑ χ ∈ nonprincipal q, M1 θ P q χ (sigma q) T) +
          ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (1 + JMstar P / θ)| ≤
        K * (((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (Real.log (T + 2) / Lq q)) +
          K * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε)) ∧
      |(∑ χ ∈ nonprincipal q, M2 θ P q χ (sigma q) T) -
          3 * ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 *
            (1 / 2 + θ * I2Mstar P + JMstar P / (3 * θ))| ≤
        K * (((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (Real.log (T + 2) / Lq q)) +
          K * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε))
```

`cont_pointwise_scp`, `Mstar_zero_smd`, `deriv_deriv_Mstar_zero_smd`, `XK_sub_exp_le_sxa`, `Hser_eq_zeta_mul_Afun`, `Ssum_eq_lineInt_lineInt`, `double_shift_sds` are as in the summary table (verbatim in their files).

## Proofs in brief

* **L on Re s > 0** (`LFunction_eq_head_add_tail_lp`): for the tail coefficients χ(n)1_{n>N}, Mathlib's `LSeries_eq_mul_integral'` (Abel summation) on Re s > 1 gives L(s,χ) = Σ_{n≤N}χ(n)n^{−s} + s∫_1^∞A_N(t)t^{−s−1}dt; the right side is holomorphic on Re s > 0 (the integral is a Mellin transform of a bounded kernel vanishing near 0, `mellin_differentiableAt_of_isBigO_rpow`), so the identity theorem extends it (the pattern of the vendored `Zeta23.ThmE.LGrowth`). With \|A_N\| ≤ 2q and A_N = 0 on t < N+1: ‖L(s,χ)‖ ≤ N^{1−σ}/(1−σ) + 2q‖s‖N^{−σ}/σ (Σ_{n≤N}n^{−σ} ≤ N^{1−σ}/(1−σ) by Bernoulli's inequality). N = ⌈q(1+\|t\|)⌉ gives the bound for L; L' by Cauchy's estimate on the circle of radius 1/(4 + log N), on which N^{±r} ≤ e.
* **lem:trivial, \|t\| > q**: \|M\| ≤ Σ_{n≤y}\|b(n)\| ≤ Pabs·y (M3c's `norm_M_le`), at most q − 2 characters, 4 + log 2q(1+\|t\|) ≤ 5 log q\|t\| and log q\|t\| ≥ 1 for \|t\| > q ≥ 2.
* **lem:trivial, full**: q prime with L ≥ 24: M5d; q prime with L < 24: q < 3^24, and for each such q the two sums are continuous in t (LFunction and its derivative entire for χ ≠ 1, M a finite sum), hence bounded on [−q, q]; the bound is absorbed into K·qL⁸ (qL⁸ ≥ 2(log 2)^8 > 1/300).
* **lem:Ssum(a)** (Deviation 1). (i) S = L_zL_w[y^zy^wP̂(z)P̂(w)ζ(1+ξ+z)^{−1}ζ(1+η+w)^{−1}H] on Re z = Re w = 1, from M5c's S = Σ_d J_c(d)U_d(ξ)U_d(η) and U_d = (2πi)^{−1}∫_{(1)}Ψ_d, interchanging Σ_d with both integrals (terms ≪ τ(d)^5 d^{−3}). (ii) For squarefree d, J_c(d)d^{−a}d^{−b}E_d(a)^{−1}E_d(b)^{−1} = d^{−s}∏_{p\|d}λ_p; Euler products give H = ∏_p(1+p^{−s}λ_p) = ζ(s)∏_p Aloc p on Re z, Re w ≥ 1. A is a locally uniformly convergent product (\|Aloc p − 1\| ≤ 96p^{−9/8} on AOpen), hence holomorphic, continuous, bounded by exp(Σ96p^{−9/8}); A(0,0,0,0) = 1 and the Lipschitz bound by the Schwarz lemma for t ↦ A(tξ,tη,tz,tw). (iii) ζ(1+z+w) = 1/(z+w) + ζ_reg(z+w) with ζ_reg entire. (iv) The ζ_reg part: the double line shift (`double_shift_sds`: Re z, Re w from 1 to −1/8, residues at z = 0 and w = 0 as circle integrals of radius 1/Ly, error ≪ e^{−κ/8}/Ly²) with κ = Ly; the double circle integral is ≪ Ly^{−2} because \|P̂\| ≪ Ly and \|ζ(1+ξ+z)^{−1}\| ≤ 2\|ξ+z\| ≪ 1/Ly on the circles. (v) The 1/(z+w) part: e^{Ly s}/s = Ly∫_0^1e^{(1−x)Ly s}dx + 1/s; the 1/s term integrates to 0 (shift the w-line to Re w → +∞, no pole to the right); Fubini in x; the double line shift with κ = (1−x)Ly for each x; on the circles replace ζ(1+ξ+z)^{−1} by ξ+z (error O(Ly^{−2})) and A by 1 (error O(1/Ly)); then the circle integral (2πi)^{−1}∮e^{zuLy}P̂(z)(ξ+z)dz = ξP(u) + P'(u)/Ly (Cauchy's formula for derivatives) and the substitution x ↦ 1−x give the main term. (vi) For log y below the level of (iv)-(v), the trivial bounds \|S\| ≤ y^{2+2R}Pabs² with R = \|C₁\|/log y (so y^{2R} = e^{2\|C₁\|}) and \|main\| ≪ 1/log y.
* **𝓜***: φ(ς) = ∫_0^1e^{−ςx}dx, derivatives under the integral, φ(0) = 1, φ''(0) = 1/3; f(±a,±b) = abθ²I₂ ± (a+b)θ/2 + J with ∫PP' = 1/2 (P(0) = 0, P(1) = 1).
* **𝒳_κ**: 𝒳_κ = e^{−(α+β)L}·H(1) with H(σ) = π^{σ(α+β)}·(Gamma quotient at (σα,σβ)), H(0) = 1, H' = H·Λ with Λ a combination of digamma values (Mathlib `digamma = logDeriv Gamma`), \|H\| bounded by M5a's `exists_norm_XK_le`, \|ψ(w)\| ≤ M + log(1+\|w\|) on 1/8 ≤ Re w ≤ 1; mean value inequality on [0,1].
* **lem:Mstar**: for ‖a‖,‖b‖ ≤ 2C+1, ‖a+b‖ ≥ 1/4: `MkExt_eq_Mk` (C₀ = 2C+1), ζ(1±(α+β)) = ±L/(a+b) + ζ_reg(±(α+β)), S(β,α) = f(a,b)/(θL) + O(L^{−2}) by lem:Ssum(a) with C₁ = θC₀, S(−α,−β) = f(−a,−b)/(θL) + O(L^{−2}), 𝒳_κ = e^{−(a+b)} + O((log(\|t\|+2)+1)/L), `Mstar_eq_div_smd`; the difference is an explicit sum of four error terms (`core_bound_smm`, a `linear_combination` identity). Then the maximum principle in a on circles of radius 1/2 extends the bound to ‖a‖,‖b‖ ≤ C+1/2, and the torus Cauchy estimate with radius 1/2 (M5d's `norm_deriv_deriv_le_of_torus_twc`) bounds the mixed derivative on ‖a‖,‖b‖ ≤ C; log(\|t\|+2)+1 ≤ 3 log(\|t\|+2).
* **thm:cont**: pointwise (`cont_pointwise_scp`): parity split Σ_{χ≠χ₀} = Σ_κ Σ_{χ(−1)=(−1)^κ} with `kappa`; Φ_κ(0,0,t) and ∂_α∂_βΦ_κ(0,0,t) are the parity sums (M5d); thm_twisted (C₀ = 3) and the torus Cauchy estimate for the remainder; lemMstar (C = 1) at a = b = 0 with ∂_α∂_β = L²∂_a∂_b (`deriv_deriv_scale_scp`) and (eq:Mstar0); |ℓ_κ − L| ≤ log(|t|+2) + 6. Integrated (`thm_cont_of_pointwise_sct`): Σ_χ M_ν = ±(2π)^{−1}∫Σ_χ(…)w (each integrand integrable: continuity, polynomial growth, `integrable_moment`), split at |t| = T+1, the pointwise result on 𝒯, Deviation 12 on the complement, 𝔪(w) ≥ T/(2π) for admissible σ.

## Deviations

1. **Proof of lem:Ssum(a)** (lines 1594-1632). The statement is the paper's. The proof does not form the paper's 𝓑 = 𝒵(z+w)A/(𝒵(ξ+z)𝒵(η+w)), the "double residue at (0,0)" and Res_{w=0}Res_{z=−w}. Instead ζ(1+z+w) = 1/(z+w) + ζ_reg(z+w) on the original lines; the ζ_reg part has no polar divisor z+w = 0 and is shifted directly; in the 1/(z+w) part the paper's identity 1/(z+w) = log y∫_0^1y^{−(z+w)x}dx + y^{−(z+w)}/(z+w) (line 1624) is used on the lines, before any shift, so that only poles at z = 0 and w = 0 are ever crossed. The lines are moved to Re = −1/8 (the paper: −1/4+ε); any fixed negative line suffices for O((log y)^{−2}). The RH input is the same (1/ζ ≪ (\|Im\|+3)^ε, ζ ≪ (\|Im\|+3)^ε to the right of 1/2).
2. **F through the d-decomposition**: the paper's F(z,w) = Σ_{h,k}μ(h)μ(k)(h,k)^{1+ξ+η}h^{−1−ξ−z}k^{−1−η−w} is not formed; S is written through M5c's S = Σ_d J_c(d)U_d(ξ)U_d(η) and the Mellin integrals of U_d, which gives F = ζ(1+ξ+z)^{−1}ζ(1+η+w)^{−1}H with the d-series H (`Hser`). The Euler product of H times ζ(1+z+w)^{−1} has the paper's local factor.
3. **lem:Ssum(a) for every C₁ and q ≥ 2**: the paper's C₁ ≥ 1 and q prime are not needed; for log y below a level depending on C₁ (and P) the bound is trivial (y^{2C₁/log y}-type factors stay bounded).
4. **"The error term is holomorphic in (ξ,η)"** is stated as holomorphy in each variable separately on all of ℂ (S is a finite sum of exponentials in (ξ,η), the main term a polynomial); joint holomorphy is not stated (Osgood's lemma is not in Mathlib). lem:Mstar's consumer needs only the separate form.
5. **𝓜*** is defined by the paper's closed form (lines 1743-1744) with φ(ς) := ∫_0^1e^{−ςx}dx; the paper's defining quotient (line 1734) is `Mstar_eq_div_smd` for a+b ≠ 0, θ ≠ 0, P admissible. (eq:Mstar0) is proved from the closed form (it does not need P(1) = 1). Added 17 December 2026: `Mstar` is the paper's 𝓜* only for admissible P; `Mstar_eq_div_smd` (the paper's defining quotient) and `lemMstar` assume `AdmissibleP P`. For other P the closed form and the paper's quotient differ (Opus computes that the quotient gives 𝓜*(0,0) = P(1)² − P(0)² + J/θ), so "does not need P(1) = 1" is a statement about the Lean closed form only.
6. **"the same holds for ∂_a∂_b of both sides"** (line 1759) is stated as the bound for ∂_a∂_b of the difference 𝓜_κ^ext(a/L,b/L,t) − 𝓜*(a,b); 𝓜_κ is M5d's extension `MkExt` (= the paper's formula for α+β ≠ 0 by `MkExt_eq_Mk`).
7. **Radii in lem:Mstar**: the threshold \|a+b\| ≥ 1/4 (paper 1/2) and circles of radius 1/2 (paper 1) for the maximum principle and the torus Cauchy estimate, so that every circle stays in the open polydisc ‖α‖,‖β‖ < 1/8 on which `MkExt` is proved holomorphic (M5d's `differentiableOn_MkExt`), also at L = 8(2C+1) with C = 1 (with the paper's radii the circles reach ‖a'‖ = C+2 = 2C+1, i.e. ‖α'‖ = 1/8). The derivative bound costs the factor 1/r² = 4.
8. **lem:trivial**: the bounds obtained are qL⁴ (\|LM\|²) and qL⁶ (\|L'M\|²) for \|t\| ≤ q (M5d), stated as qL⁸ as in the paper; for \|t\| > q the factor (log q\|t\|)² is not needed for \|LM\|² but is kept (the paper's form).
9. **`[NeZero q]` binders** in `lemTrivial` and `lemTrivial_large_t` as in M5d (Prop-valued, any instance).
10. **Names**: M5c/M5d had no ζ_reg; S4Dnu.lean (M6d) already defines `ZetaGap.Paper1.zetaReg` (= Z(s), a different function), so the Section 5 function is `zetaRegS5`. Generic helper names carry the suffixes `_lp`, `_trf`, `_sdi`, `_sea`, `_sak`, `_sds`, `_sp1`, `_sp2`, `_ssa`, `_smd`, `_sxa`, `_smx`, `_smc`, `_smm`, `_scp`, `_sct`.
11. **thm:cont, pointwise core**: the mixed derivative of the remainder Φ_κ − (q−1)/2·𝓜_κ is bounded by the torus Cauchy estimate with radius 2/L inside the polydisc 3/L of thm:twisted (the paper: circles of radius 1/L); only the constant changes. |ℓ³ − L³| ≤ 130L² log(|t|+2) is used for all |t| ≤ q (no "q ≥ q₀ with |ℓ − L| ≤ L/2").
12. **thm:cont, the complement** |t| > T+1: a cruder but sufficient route: the two χ-sums are ≤ Kq L⁸(1+|t|)⁷ for all t (lemTrivial in both ranges; for |t| > q the powers of q are absorbed by |t|, so the Gaussian factor e^{−(|t|−T)²/σ²} of the paper is not needed there), |ℓ| ≤ (L+7)(1+|t|), the tail moment of the weight with j = 10 (`tail_moment_le`), and e^{−1/(2σ²)} ≤ e^{−L^{1/2}/98}; the result O(qL²) is absorbed into K(q−1)𝔪(w)L³ log(T+2)/L since 𝔪(w) ≥ T₀/(2π). On 𝒯 the integral of w over 𝒯 is bounded by the integral over ℝ for the error terms, and (2π)^{−1}∫_𝒯 w = 𝔪(w) − (tail). Q₀ collects explicit eventual conditions (L ≥ 24, σ small for `Admissible`, the tail factors, L^A ≤ q/2, L^{A+(A+1)(1/2+ε)+3} ≤ q^{2ε}); ε > 0 is arbitrary (no smallness needed).

## Junk-value audit

* `riemannZeta 1`: never at s = 1. ζ(1+z+w) is used only on Re z = Re w = 1 (and through `zetaRegS5`, which is built from `Zfun`, Z(1) = 1); ζ(1±(α+β)) in lem:Mstar only for α+β ≠ 0 (‖a+b‖ ≥ 1/4); 1/ζ is M5c's `zetaInv` (value 0 at s = 1, proved holomorphic there), and `exists_zetaInv_one_add_sak` proves zetaInv(1+s) = s + O(s²) including s = 0.
* tsum/tprod: `summable_Hser_norm` before every use of `Hser`; `Afun` is shown multipliable (`multipliable_one_add_of_summable`, \|Aloc p − 1\| ≤ 96p^{−9/8}) and the Euler products are used through `HasProd` (unique limits); the interchange Σ_d/∫∫ by `integral_tsum_of_summable_integral_norm` with proved summability.
* Integrals: every line and circle integral that is split, shifted or swapped has integrability (continuity plus a product majorant) or continuity on the circle proved (`integrable_inner_ssa`, `integrable_outer_ssa`, `pair_integrable_sds`, the kit's Fubini lemmas, `intervalIntegrable_lineInt_lineInt_sak` for the x-integral); the shift lemma of M6d (`lineInt_sub_eq_resCirc_of_bound`) requires and receives integrable majorants tending to 0.
* cpow at 0: bases are positive naturals, y > 1, q/π; `Phat` at z = 0 never occurs on lines or circles (\|z\| ≥ 1/Ly); y^z is converted to exp(z log y) (y > 0).
* Division by 0: 1/(z+w) only where Re(z+w) ≥ 2 or on z+w ≠ 0 explicitly; 1/s in `exp_div_eq_sak` for s ≠ 0; L/(a+b) for a+b ≠ 0; θ ≠ 0, L ≠ 0 assumed or derived.
* `deriv`: the mixed derivative in lem:Mstar is of a function proved separately holomorphic and jointly continuous on the polydisc; L' in S5LPartial is the derivative of an entire function (Cauchy's estimate with `DiffContOnCl`).
* Parenthesisation checked with `set_option pp.parens true` on `lemTrivial`, `lemTrivial_large_t`, `lemSsum_a`, `lemMstar`, `SmainLy`, `Mstar`, `Aloc`, `Hser`, `SsumKer` (scratch file `m5e/main/Parens.lean` in the session scratchpad): the error terms are (K·((q·L⁸) + ((((y·q^{1/2+ε})·(1+\|t\|)^{1/2+ε}) + q^{3/4+ε})·L²))) and (K·(((q²·(1+\|t\|))·y²)·(log(q·\|t\|))²)); in `lemMstar` the bound is ((K·log(\|t\|+2))/L); `SmainLy` is ((1/Ly)·∫((ξ·Ly)·P + P')·((η·Ly)·P + P')); `Aloc` is ((1 + (p^{−((1+z)+w)}·((1 − p^{−((1+ξ)+η)})/((1 − p^{−((1+ξ)+z)})·(1 − p^{−((1+η)+w)}))))·(1 − p^{−((1+z)+w)})).

## Verification output

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged):

```
Build completed successfully (8956 jobs).
```

Warnings in the new files: style lints only (long lines, flexible `simp`, an unused `hP0` in `lineInt_Phat_div_eq_zero_sak` and in `double_shift_sds`, whose statements were fixed in advance), besides the pre-existing lints of other files.

Greps: `grep -nE "sorry|admit|native_decide|^axiom"` over the twenty-two files — no output. No `maxHeartbeats` option; one `set_option linter.unusedVariables false in` (S5SsumShift.lean).

Axioms: `#print axioms` on each of the 257 theorems of the twenty-two files and on `theorem11_of_moments` (scratch file importing `ZetaGap.Paper1`, names by `perl -ne 'print … if /^(@\[[^\]]*\]\s*)?(?:protected\s+|private\s+)?(?:theorem|lemma)\s+([^\s(`:{\[]+)/'`, run with `lake env lean`), summarised with `sort | uniq -c`:

```
 258  depends on axioms: [propext, Classical.choice, Quot.sound]
```

Among them, verbatim:

```
'ZetaGap.Paper1.norm_deriv_LFunction_half_le_lp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemTrivial_large_t' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemTrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemSsum_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemMstar' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.cont_pointwise_scp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.thm_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Name clashes: the 296 declaration names of the twenty-two files (theorems, lemmas, definitions, structures) were grepped as `theorem|lemma|def|abbrev|structure <name>` over `ZetaGap/` of this worktree and, read-only, over the main tree's `lean/ZetaGap/ZetaGap/` at 11:01 CET: no match outside the twenty-two files (after the renaming `zetaReg` → `zetaRegS5`, Deviation 10). The M6e prover is still writing S4 files in the main tree; a fresh check is needed at merge time.

Files changed outside the new files: `ZetaGap/Paper1.lean` only. Not changed: toolchain, Mathlib pin, lakefile, manifest, every other `Paper1/*.lean` file (in particular no S4 file, not `ZetaRH.lean`, not `S4Lindelof.lean`), the vendored `Upstream/`.

## Findings about the paper

No error found in the statements formalised (lem:trivial, lem:Ssum(a), 𝓜* and (eq:Mstar0), lem:Mstar, thm:cont).

1. Remark (not an error), lines 1785-1789: with C = 1 and L = 8(2C+1) the paper's unit circles reach \|a'\| = C+2 = 2C+1, i.e. \|α'\| = 1/8, the boundary of the region \|α\|,\|β\| ≤ 1/8 on which 𝓜_κ is introduced; the argument needs holomorphy on a neighbourhood of the closed polydisc (true, the formula extends). Radii 1/2 and threshold 1/4 avoid the boundary (Deviation 7).
2. Remark (not an error), line 1780: "Lemma lem:Ssum(a) with C₁ := (2C+1)/θ": C₁ = θ(2C+1) already suffices (\|β\| ≤ (2C+1)/L = θ(2C+1)/log y); (2C+1)/θ is larger for θ < 1, so the paper's choice is valid.
3. Remark (not an error), lines 1594-1600: in the "residue term" the w-shift crosses only w = 0 because the residue at z = 0, as a function of w, is meromorphic with its only pole at w = 0; its representation as the integral over \|z\| = 1/8 is valid only for \|w\| > 1/8 (as the paper says). A reader checking the shift with the circle representation inside the strip would see a second pole at w = −z on \|w\| = 1/8. The formalisation avoids the point (Deviation 1).
4. Remark (not an error), lemma lem:trivial: the argument gives qL⁴ and qL⁶ for \|t\| ≤ q (M5d) and (log q\|t\|)^0 for \|LM\|² when \|t\| > q; the paper's qL⁸ and (log q\|t\|)² are generous.
5. Remark (not an error), lemma lem:Ssum(a): the hypothesis C₁ ≥ 1 is not needed.

## Points for the hostile statement review

1. `lemTrivial`: both ranges, both sums over all χ ≠ χ₀; the bound for \|t\| > q is K q²(1+\|t\|)y²(log q\|t\|)² with `Real.log (q * |t|)`; hP0 is carried (from M5d) although the range \|t\| > q does not need it.
2. `norm_LFunction_half_le_lp`, `norm_deriv_LFunction_half_le_lp`: χ ≠ 1, `[NeZero q]`, explicit constant 50, log(2q(1+\|t\|)).
3. `SsumMain`/`SmainLy`: the main term of line 1566 with log y = Real.log (ylen θ q); P' = `P.derivative`; the integral is an interval integral over [0,1] of complexified reals.
4. `lemSsum_a`: quantifiers (K before q), ‖ξ‖, ‖η‖ ≤ C₁/log y (norms, the paper's \|ξ\|), q ≥ 2, any real C₁; the error ≤ K/(log y)².
5. `Aloc`/`Afun`/`Hser`: check the local factor against the paper's (1−X−Y+W)(1−W)/((1−X)(1−Y)) (X = p^{−1−ξ−z}, Y = p^{−1−η−w}, W = p^{−1−z−w}; the identity uses p^{−s}p^{−c} = XY); `Afun` is a `tprod` over `Nat.Primes` (multipliability proved, not assumed).
6. `AProps`: the regions AOpen (> −7/16) and AClosed (≥ −3/8) in the three real parts, norms of ξ, η ≤ 1/8; `lip` on norms ≤ 1/16.
7. `Mstar`: the closed form (lines 1743-1744) with φ as an integral; `Mstar_eq_div_smd` ties it to line 1734; (eq:Mstar0) values θI₂ + 1/2 + J/(3θ) and 1 + J/θ.
8. `XK_sub_exp_le_sxa`: e^{−(α+β)L} with L = log q (= (q)^{−α−β}); the bound (‖α‖+‖β‖)(log(\|t\|+2)+1).
9. `lemMstar`: 𝓜_κ is `MkExt` at (a/L, b/L); q ≥ 3 (implied by L ≥ 24); the derivative statement is for the difference (Deviation 6); K depends on θ, P, C.
10. `double_shift_sds` (abstract): the circle radius 1/Ly, the line −1/8, the order res_z(res_w ·); its hypotheses (holomorphy on Re > −7/32, bounds on Re ≥ −3/16 and on the circles).
11. `thm_cont`: the window T₀ ≤ T ≤ (log q)^A with A ≥ 1, T₀ > 0 (as in Theorem 1.1 / `MomentsInput`), σ = `sigma q`, the signs (Σ M₁ + (q−1)…, Σ M₂ − 3(q−1)…), the relative error written additively as K(q−1)𝔪(w)L³·log(T+2)/L, δ = min(1/2−θ,1/4) − 3ε for arbitrary ε > 0; the consumer thm:moments (lines 2070-2113) uses (q−1) = (q−2)(1+O(1/q)) and inserts (eq:Mstar0), which is already done here.
12. `cont_pointwise_scp`: the sums over all χ ≠ χ₀ with ℓ at κ(χ) (`kappa χ`), q prime with L ≥ 24, |t| ≤ q.

## What is left

Section 5 is complete. For the Section 7 assembly (M7): thm:moments (lines 2070-2113) consumes `thm_cont` together with Lemma lem:R1 and Theorem thm:principal (M6e, in progress in the main tree); the statement of `thm_cont` was chosen in the form of `MomentsInput` (prime q ≥ Q₀, T in the window, σ = `sigma q`). Lemma lem:stirling(c) "real and even" is not needed by the formalised chain.

## Where the time went

Main prover: the definitions file for lem:Ssum(a) (fixed interface `AProps`, so that the Euler product and the contour work could run in parallel), lem:trivial (S5LPartial compiled almost at once by reusing the vendored LGrowth pattern; S5TrivialFull three rounds: decidability instance of `nonprincipal`, a `3^24` literal that made `Finset.range` recurse, nlinarith side goals), the assembly of lem:Ssum(a) (two files), lem:Mstar (the far region was first one long proof that timed out; split into the algebraic `core_bound_smm` and a thin wrapper; explicit `comp` arguments against `isDefEq` timeouts on `MkExt`). Helpers in parallel: double integral (about 6 minutes), Euler product (11), kit (14), double shift (22), main-term part (16), ζ_reg part (9), 𝓜* (5), 𝒳_κ asymptotics (8), thm:cont pointwise core (11), thm:cont integration (20). Session 09:52-11:05 CET.

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group E (`PAPER1-E-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-E-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) found no FAIL. Changes (documentation only; no Lean statement changed):

* `thm_cont_of_pointwise_sct` was listed under "Unconditional" although its signature takes `hZ : ZetaRHBounds` (S5Cont.lean:273) (Opus); moved to the `ZetaRHBounds` bullet.
* Deviation 5: `Mstar` is the paper's 𝓜* only for admissible P, and `lemMstar` assumes `AdmissibleP` (Opus).
* S5SsumADefs.lean header, the `Aloc` bullet: it now states the identity with the paper's local factor, (1 − X)(1 − Y) + W(1 − p^{−c}) = 1 − X − Y + W because XY = Wp^{−c} (Opus; both reviews checked the identity, Fable in Lean).
* Optional docstring notes applied (Fable): `thm_cont` gives a non-trivial error only for ε < min(1/2−θ, 1/4)/3; `XK_sub_exp_le_sxa`'s additive form is the paper's multiplicative one because |e^{−(a+b)}| ≥ e^{−2C}.
* Not applied (optional): `lemTrivial` carries `hP0` though the range \|t\| > q does not need it (Fable; `lemTrivial_large_t` is the form without it); joint holomorphy of the lem:Ssum(a) error term (both reviews; immediate, unused); the step RH ⇒ `ZetaRHBounds`, not formalised at the reviewed commit, is proved in M8.
