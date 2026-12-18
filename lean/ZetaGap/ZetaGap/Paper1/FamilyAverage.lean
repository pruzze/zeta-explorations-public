/-
  ZetaGap/Paper1/FamilyAverage.lean -- the family average of the explicit
  formula (Proposition 6.2, lines 1903-1959) in the form used by Corollary
  6.3, from `ExplicitFormulaInputs`:

    Σ_{χ≠χ₀} Σ_ρ w̃(ρ) = Σ_{χ≠χ₀} (2π)^{-1} ∫ ℓ_{κ(χ)}(1/2+it) w(t) dt + E(w),
    |E(w)| ≤ β_w (3200 e^{1/(4σ₂²)} σ₂^{-4} + 4),

  for w satisfying (H), (H') with h = 0 and σ₂² L ≥ 9, when every zero is on
  the line (w̃(ρ) = w(γ)). The paper's E(w) bound (lines 1911-1912) is
  β_w (q^{1/2−σ₂²L/4} L + e^{1/(4σ₂²)} σ₂^{-3}); the bound here is weaker by
  a factor σ₂^{-1} in the second term (LambdaSums.lean) and replaces the
  first term by the constant 4.

  Also the main-term comparison of the proof of Corollary 6.3 (lines
  1996-2001): writing ℓ_κ(1/2+it) = L + e_κ(t) with |e_κ(t)| ≤ log(|t|+2) + 6
  (Lemma 5.2(c)), (2π)^{-1} ∫ ℓ_κ w differs from L 𝔪(w) by at most
  (2π)^{-1} ∫ (log(|t|+2) + 6) w(t) dt. (The paper's split (q−3)/2, (q−1)/2
  and the term (π/2)𝔪(w) are not needed: the same bound for e_0 and e_1
  is used for every character.)

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.
-/
import ZetaGap.Paper1.ExplicitFormula
import ZetaGap.Paper1.EllBound
import ZetaGap.Paper1.LambdaSums
import ZetaGap.Paper1.Statement

open DirichletCharacter Complex MeasureTheory Finset

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## Character sums -/

/-- Σ_χ χ(n) = (q−1)·1_{n≡1 (q)} for q prime (orthogonality). -/
theorem sum_char_nat (hq : q.Prime) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, χ n = if (n : ZMod q) = 1 then ((q : ℂ) - 1) else 0 := by
  have := Fact.mk hq
  rw [DirichletCharacter.sum_characters_eq ℂ (n : ZMod q), Nat.totient_prime hq,
    Nat.cast_pred hq.pos]

/-- The sum over the non-principal characters is the full sum minus the principal term. -/
theorem sum_nonprincipal_eq (f : DirichletCharacter ℂ q → ℂ) :
    ∑ χ ∈ nonprincipal q, f χ = (∑ χ : DirichletCharacter ℂ q, f χ) - f 1 := by
  classical
  have hset : nonprincipal q = Finset.univ.erase 1 := by
    ext χ; simp [nonprincipal]
  rw [hset, Finset.sum_erase_eq_sub (mem_univ 1)]

/-- "Σ_{χ≠χ₀}(χ(n)+χ̄(n)) is 2(q−1)1_{n≡1(q)} − 2 for (n,q) = 1 and 0 for q | n"
    (lines 1919-1922), as the bound |Σ_{χ≠χ₀}(χ(n)+χ̄(n))| ≤ 2 + 2(q−1)1_{n≡1(q)}. -/
theorem norm_sum_char_pair_le (hq : q.Prime) (n : ℕ) :
    ‖∑ χ ∈ nonprincipal q, (χ n + (starRingEnd ℂ) (χ n))‖
      ≤ 2 + 2 * ((q : ℝ) - 1) * (if (n : ZMod q) = 1 then 1 else 0) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  have hS : ‖∑ χ ∈ nonprincipal q, χ n‖
      ≤ 1 + ((q : ℝ) - 1) * (if (n : ZMod q) = 1 then 1 else 0) := by
    rw [sum_nonprincipal_eq (fun χ => χ (n : ZMod q)), sum_char_nat hq n]
    have h1 : ‖(1 : DirichletCharacter ℂ q) n‖ ≤ 1 := by
      by_cases hu : IsUnit (n : ZMod q)
      · rw [MulChar.one_apply hu]; simp
      · rw [MulChar.map_nonunit _ hu]; simp
    refine (norm_sub_le _ _).trans ?_
    split_ifs with h
    · rw [show ((q : ℂ) - 1) = (((q : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    · rw [norm_zero]; linarith
  rw [Finset.sum_add_distrib]
  refine (norm_add_le _ _).trans ?_
  rw [← map_sum (starRingEnd ℂ), Complex.norm_conj]
  linarith

/-! ## Zeros on the line: w̃(ρ) = w(γ) -/

theorem div_I_eq_im {ρ : ℂ} (h : ρ.re = 1 / 2) : (ρ - 1 / 2) / I = (ρ.im : ℂ) := by
  rw [div_eq_iff I_ne_zero]
  apply Complex.ext <;> simp [h]

/-- Under `ZerosOnLineMod q`, Σ_ρ m_ρ F((ρ−1/2)/i) is the real sum Σ_ρ m_ρ w(γ). -/
theorem zeroSum_of_onLine (hon : ZerosOnLineMod q) (χ : DirichletCharacter ℂ q)
    {F : ℂ → ℂ} {w : ℝ → ℝ} (hw : ∀ t : ℝ, F t = w t) :
    (fun ρ : zerosStrip χ => (mult χ ρ : ℂ) * F ((ρ.1 - 1 / 2) / I))
      = fun ρ : zerosStrip χ => (((mult χ ρ : ℝ) * w ρ.1.im : ℝ) : ℂ) := by
  funext ρ
  have hρ := ρ.2
  have hre : ρ.1.re = 1 / 2 := hon χ ρ.1 hρ.2.1 hρ.2.2 hρ.1
  rw [div_I_eq_im hre, hw]
  push_cast
  ring

/-! ## The family sum -/

/-- The family average of the explicit formula under `ZerosOnLineMod q`, for a weight
    F with (H), real restriction w, and the Fourier bound (H') with h = 0, constant β
    and width s, s² L ≥ 9: every zero sum converges, and the family sum differs from
    the sum of the archimedean terms by at most β(3200 e^{1/(4s²)} s^{-4} + 4). -/
theorem family_explicit_formula (HEF : ExplicitFormulaInputs) (hq : q.Prime)
    (hon : ZerosOnLineMod q) {F : ℂ → ℂ} (hF : EntireEvenReal F) (hH : CondH F)
    {w : ℝ → ℝ} (hw : ∀ t : ℝ, F t = w t) {β s : ℝ} (hβ : 0 ≤ β) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hsL : 9 ≤ s ^ 2 * Lq q)
    (hfour : ∀ u : ℝ, ‖fourierHat F u‖ ≤ β * Real.exp (-(s ^ 2 * u ^ 2 / 4))) :
    (∀ χ ∈ nonprincipal q, Summable (fun ρ : zerosStrip χ => (mult χ ρ : ℝ) * w ρ.1.im)) ∧
    |(∑ χ ∈ nonprincipal q, zeroSum χ w)
        - ∑ χ ∈ nonprincipal q, (2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf (kappa χ) q t * w t|
      ≤ β * (3200 * Real.exp (1 / (4 * s ^ 2)) / s ^ 4 + 4) := by
  have hq2 : 2 ≤ q := hq.two_le
  -- the explicit formula for each non-principal character
  have hEF : ∀ χ ∈ nonprincipal q,
      Summable (fun ρ : zerosStrip χ => (mult χ ρ : ℝ) * w ρ.1.im) ∧
      Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) / Real.sqrt n *
          (χ n + (starRingEnd ℂ) (χ n)) * fourierHat F (Real.log n)) ∧
      ((zeroSum χ w : ℝ) : ℂ)
        = (((2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf (kappa χ) q t * w t : ℝ) : ℂ)
          - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / Real.sqrt n *
              (χ n + (starRingEnd ℂ) (χ n)) * fourierHat F (Real.log n) := by
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa [nonprincipal] using hχ
    obtain ⟨h1, h2, h3⟩ := HEF.explicit_formula q hq χ hχ1 F hF hH
    rw [zeroSum_of_onLine hon χ hw] at h1 h3
    refine ⟨Complex.summable_ofReal.mp h1, h2, ?_⟩
    have hint : ∫ t : ℝ, (ellHalf (kappa χ) q t : ℂ) * F t
        = ((∫ t : ℝ, ellHalf (kappa χ) q t * w t : ℝ) : ℂ) := by
      have hfun : (fun t : ℝ => (ellHalf (kappa χ) q t : ℂ) * F t)
          = fun t : ℝ => ((ellHalf (kappa χ) q t * w t : ℝ) : ℂ) := by
        funext t; rw [hw]; push_cast; ring
      rw [hfun]
      exact integral_ofReal
    unfold zeroSum
    rw [Complex.ofReal_tsum]
    push_cast at h3 ⊢
    rw [h3]
    congr 2
  refine ⟨fun χ hχ => (hEF χ hχ).1, ?_⟩
  -- the error term E
  set E : ℂ := ∑ χ ∈ nonprincipal q, ∑' n : ℕ,
      (ArithmeticFunction.vonMangoldt n : ℂ) / Real.sqrt n *
        (χ n + (starRingEnd ℂ) (χ n)) * fourierHat F (Real.log n) with hE
  have hdiff : (((∑ χ ∈ nonprincipal q, zeroSum χ w)
      - ∑ χ ∈ nonprincipal q, (2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf (kappa χ) q t * w t : ℝ) : ℂ)
        = -E := by
    push_cast
    rw [hE, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro χ hχ
    have := (hEF χ hχ).2.2
    push_cast at this
    linear_combination this
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_neg, hE]
  -- swap the finite sum and the series
  rw [← Summable.tsum_finsetSum (fun χ hχ => (hEF χ hχ).2.1)]
  -- the termwise bound
  set g : ℕ → ℝ := fun n => β * (2 * gTerm s n + 2 * ((q : ℝ) - 1) *
      (if (n : ZMod q) = 1 then gTerm s n else 0)) with hg
  have hterm : ∀ n : ℕ, ‖∑ χ ∈ nonprincipal q,
      (ArithmeticFunction.vonMangoldt n : ℂ) / Real.sqrt n *
        (χ n + (starRingEnd ℂ) (χ n)) * fourierHat F (Real.log n)‖ ≤ g n := by
    intro n
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hfac : ∑ χ ∈ nonprincipal q, (ArithmeticFunction.vonMangoldt n : ℂ) / Real.sqrt n *
        (χ n + (starRingEnd ℂ) (χ n)) * fourierHat F (Real.log n)
        = ((ArithmeticFunction.vonMangoldt n : ℂ) / Real.sqrt n * fourierHat F (Real.log n)) *
          ∑ χ ∈ nonprincipal q, (χ n + (starRingEnd ℂ) (χ n)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _; ring
    rw [hfac, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hΛ, abs_of_nonneg hsq]
    have hC := norm_sum_char_pair_le hq n
    have hF' := hfour (Real.log n)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    have hgT : ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        Real.exp (-(s ^ 2 * Real.log n ^ 2 / 4)) = gTerm s n := rfl
    have h0 : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n := by positivity
    calc ArithmeticFunction.vonMangoldt n / Real.sqrt n * ‖fourierHat F (Real.log n)‖ *
          ‖∑ χ ∈ nonprincipal q, (χ n + (starRingEnd ℂ) (χ n))‖
        ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n *
            (β * Real.exp (-(s ^ 2 * Real.log n ^ 2 / 4))) *
            (2 + 2 * ((q : ℝ) - 1) * (if (n : ZMod q) = 1 then 1 else 0)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hF' h0) hC (norm_nonneg _)
          positivity
      _ = g n := by
          rw [hg]
          simp only
          rw [← hgT]
          split_ifs <;> ring
  have hgsum : Summable g := by
    rw [hg]
    apply Summable.mul_left
    apply Summable.add
    · exact (summable_gTerm hs0 hs1).mul_left 2
    · apply Summable.mul_left
      apply Summable.of_nonneg_of_le
        (fun n => by split_ifs <;> [exact gTerm_nonneg s n; exact le_rfl])
        (fun n => by split_ifs <;> [exact le_rfl; exact gTerm_nonneg s n]) (summable_gTerm hs0 hs1)
  have hnormsum : Summable (fun n : ℕ => ‖∑ χ ∈ nonprincipal q,
      (ArithmeticFunction.vonMangoldt n : ℂ) / Real.sqrt n *
        (χ n + (starRingEnd ℂ) (χ n)) * fourierHat F (Real.log n)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hgsum
  refine (norm_tsum_le_tsum_norm hnormsum).trans ?_
  refine (hnormsum.tsum_le_tsum hterm hgsum).trans ?_
  -- evaluate Σ g
  have hsplit : ∑' n : ℕ, g n = β * (2 * ∑' n : ℕ, gTerm s n +
      2 * ((q : ℝ) - 1) * ∑' n : ℕ, (if (n : ZMod q) = 1 then gTerm s n else 0)) := by
    rw [hg]
    rw [tsum_mul_left, Summable.tsum_add ((summable_gTerm hs0 hs1).mul_left 2), tsum_mul_left,
      tsum_mul_left]
    apply Summable.mul_left
    apply Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> [exact gTerm_nonneg s n; exact le_rfl])
      (fun n => by split_ifs <;> [exact le_rfl; exact gTerm_nonneg s n]) (summable_gTerm hs0 hs1)
  rw [hsplit]
  have h1 := tsum_gTerm_le hs0 hs1
  have hLq : Lq q = Real.log q := rfl
  have h2 := tsum_gTerm_mod_le (s := s) hq2 (by rw [← hLq]; exact hsL)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  have h3 : 2 * ((q : ℝ) - 1) * (2 / (q : ℝ)) ≤ 4 := by
    rw [show 2 * ((q : ℝ) - 1) * (2 / (q : ℝ)) = 4 * (((q : ℝ) - 1) / q) by ring]
    have : ((q : ℝ) - 1) / q ≤ 1 := by rw [div_le_one hq0]; linarith
    linarith
  apply mul_le_mul_of_nonneg_left _ hβ
  have h4 : 2 * ((q : ℝ) - 1) * ∑' n : ℕ, (if (n : ZMod q) = 1 then gTerm s n else 0)
      ≤ 2 * ((q : ℝ) - 1) * (2 / (q : ℝ)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h5 : 2 * ∑' n : ℕ, gTerm s n ≤ 3200 * Real.exp (1 / (4 * s ^ 2)) / s ^ 4 := by
    calc 2 * ∑' n : ℕ, gTerm s n ≤ 2 * (1600 * Real.exp (1 / (4 * s ^ 2)) / s ^ 4) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 3200 * Real.exp (1 / (4 * s ^ 2)) / s ^ 4 := by ring
  refine (add_le_add h5 h4).trans ?_
  exact add_le_add_right h3 _

/-! ## The main term: (2π)^{-1} ∫ ℓ_κ w versus L 𝔪(w) (lines 1996-2001) -/

/-- ℓ_κ(1/2+it) is continuous in t (digamma is analytic on Re > 0). -/
theorem continuous_ellHalf (κ q : ℕ) : Continuous (ellHalf κ q) := by
  unfold ellHalf
  apply Continuous.add continuous_const
  apply Complex.continuous_re.comp
  rw [continuous_iff_continuousAt]
  intro t
  have hre : (0 : ℝ) < (1 / 4 + (κ : ℂ) / 2 + I * t / 2).re := by
    simp only [add_re, div_ofNat_re, natCast_re, mul_re, I_re, ofReal_re, zero_mul, I_im,
      ofReal_im, mul_zero, sub_self, zero_div, add_zero, one_div, inv_re, re_ofNat, normSq_ofNat,
      div_self_mul_self']
    positivity
  have hd := (Zeta23.ThmE.GammaChi.analyticAt_digamma' hre).continuousAt
  have hf : Continuous (fun t : ℝ => (1 / 4 + (κ : ℂ) / 2 + I * t / 2)) := by fun_prop
  exact ContinuousAt.comp (g := Complex.digamma)
    (f := fun t : ℝ => (1 / 4 + (κ : ℂ) / 2 + I * t / 2)) (x := t) hd hf.continuousAt

omit [NeZero q] in
/-- For a non-negative integrable w with ∫ log(|t|+2) w(t) dt finite:
    |(2π)^{-1}∫ ℓ_κ w − L (2π)^{-1}∫ w| ≤ (2π)^{-1} ∫ (log(|t|+2) + 6) w. -/
theorem main_term_bound (hq : 1 ≤ q) {κ : ℕ} (hκ : κ ≤ 1) {w : ℝ → ℝ} (hw0 : ∀ t, 0 ≤ w t)
    (hint : Integrable w) (hint2 : Integrable (fun t => Real.log (|t| + 2) * w t)) :
    |(2 * Real.pi)⁻¹ * (∫ t : ℝ, ellHalf κ q t * w t) - Lq q * ((2 * Real.pi)⁻¹ * ∫ t : ℝ, w t)|
      ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, (Real.log (|t| + 2) + 6) * w t := by
  have hπ : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hbound : ∀ t, ‖(ellHalf κ q t - Lq q) * w t‖ ≤ (Real.log (|t| + 2) + 6) * w t := by
    intro t
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw0 t)]
    exact mul_le_mul_of_nonneg_right (ellHalf_sub_Lq_le hκ hq t) (hw0 t)
  have hg : Integrable (fun t => (Real.log (|t| + 2) + 6) * w t) := by
    have : (fun t => (Real.log (|t| + 2) + 6) * w t)
        = fun t => Real.log (|t| + 2) * w t + 6 * w t := by
      funext t; ring
    rw [this]
    exact hint2.add (hint.const_mul 6)
  have hmeas : AEStronglyMeasurable (fun t => (ellHalf κ q t - Lq q) * w t) volume := by
    apply AEStronglyMeasurable.mul _ hint.aestronglyMeasurable
    exact ((continuous_ellHalf κ q).sub continuous_const).aestronglyMeasurable
  have hint3 : Integrable (fun t => (ellHalf κ q t - Lq q) * w t) :=
    Integrable.mono' hg hmeas (Filter.Eventually.of_forall hbound)
  have hint4 : Integrable (fun t => ellHalf κ q t * w t) := by
    have : (fun t => ellHalf κ q t * w t) = fun t => (ellHalf κ q t - Lq q) * w t + Lq q * w t := by
      funext t; ring
    rw [this]
    exact hint3.add (hint.const_mul _)
  have heq : (2 * Real.pi)⁻¹ * (∫ t : ℝ, ellHalf κ q t * w t)
      - Lq q * ((2 * Real.pi)⁻¹ * ∫ t : ℝ, w t)
      = (2 * Real.pi)⁻¹ * ∫ t : ℝ, (ellHalf κ q t - Lq q) * w t := by
    have : ∫ t : ℝ, (ellHalf κ q t - Lq q) * w t
        = (∫ t : ℝ, ellHalf κ q t * w t) - Lq q * ∫ t : ℝ, w t := by
      rw [← integral_const_mul, ← integral_sub hint4 (hint.const_mul _)]
      congr 1; funext t; ring
    rw [this]; ring
  rw [heq, abs_mul, abs_of_pos hπ]
  apply mul_le_mul_of_nonneg_left _ hπ.le
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall hbound)

end ZetaGap.Paper1
