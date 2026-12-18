/-
  ZetaGap/Paper1/EFSeries.lean -- the Dirichlet-series side of Appendix B
  (lines 2537-2544): on Re s = 3/2, (L'/L)(s,χ) + (L'/L)(s,χ̄) = −Σ_n Λ(n)(χ(n)+χ̄(n))n^{-s},
  its absolute bound, and the identity
    (2π)^{-1} ∫ w̃(3/2+iy) n^{-(3/2+iy)} dy = n^{-1/2} ŵ(log n)
  ("for each n the line moves to Re s = 1/2, where
  (2πi)^{-1}∫_{(1/2)} n^{-s} w̃(s) ds = n^{-1/2} ŵ(log n)"), obtained here by the
  Fourier line shift of `LineShift.lean` from Im τ = −1 to Im τ = 0.
-/
import ZetaGap.Paper1.EFSetup

open DirichletCharacter Complex Set MeasureTheory Filter Topology ArithmeticFunction
open scoped LSeries.notation

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## L'/L as a Dirichlet series on Re s > 1 -/

/-- L'/L(s,χ) = −Σ_n χ(n)Λ(n) n^{-s} for Re s > 1 (Mathlib's `LSeries_twist_vonMangoldt_eq`). -/
theorem logDeriv_LFunction_eq_neg_LSeries (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (LFunction χ) s = -LSeries (↗χ * ↗Λ) s := by
  rw [LSeries_twist_vonMangoldt_eq χ hs, logDeriv_apply, LFunction_eq_LSeries χ hs,
    deriv_LFunction_eq_deriv_LSeries χ hs]
  ring

omit [NeZero q] in
theorem twist_zero (χ : DirichletCharacter ℂ q) : (↗χ * ↗Λ) 0 = 0 := by
  simp

omit [NeZero q] in
/-- The n-th term of −(L'/L)(s,χ): χ(n)Λ(n) n^{-s} (0 for n = 0). -/
theorem term_twist (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    LSeries.term (↗χ * ↗Λ) s n = χ n * (Λ n : ℂ) * (n : ℂ) ^ (-s) := by
  rw [LSeries.term_def₀ (twist_zero χ)]
  simp only [Pi.mul_apply]

omit [NeZero q] in
theorem summable_term_twist (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Summable (LSeries.term (↗χ * ↗Λ) s) :=
  LSeriesSummable_twist_vonMangoldt χ hs

omit [NeZero q] in
/-- χ̄(n) = χ⁻¹(n) (Mathlib's `MulChar.star_apply'`). -/
theorem conj_apply_eq_inv (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (starRingEnd ℂ) (χ n) = χ⁻¹ n := by
  rw [starRingEnd_apply, MulChar.star_apply']

/-- The combined Dirichlet term of −[(L'/L)(s,χ) + (L'/L)(s,χ̄)]. -/
noncomputable def dterm (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) : ℂ :=
  (χ n + (starRingEnd ℂ) (χ n)) * (Λ n : ℂ) * (n : ℂ) ^ (-s)

omit [NeZero q] in
theorem dterm_eq (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    dterm χ s n = LSeries.term (↗χ * ↗Λ) s n + LSeries.term (↗χ⁻¹ * ↗Λ) s n := by
  rw [dterm, term_twist, term_twist, ← conj_apply_eq_inv]
  ring

theorem summable_dterm (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Summable (dterm χ s) := by
  have := (summable_term_twist χ hs).add (summable_term_twist χ⁻¹ hs)
  exact this.congr fun n => (dterm_eq χ s n).symm

/-- (L'/L)(s,χ) + (L'/L)(s,χ̄) = −Σ_n (χ(n)+χ̄(n))Λ(n) n^{-s} for Re s > 1 (line 2538). -/
theorem logDeriv_add_logDeriv_inv (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (LFunction χ) s + logDeriv (LFunction χ⁻¹) s = -∑' n : ℕ, dterm χ s n := by
  rw [logDeriv_LFunction_eq_neg_LSeries χ hs, logDeriv_LFunction_eq_neg_LSeries χ⁻¹ hs]
  unfold LSeries
  rw [← neg_add, ← (summable_term_twist χ hs).tsum_add (summable_term_twist χ⁻¹ hs)]
  congr 1
  exact tsum_congr fun n => (dterm_eq χ s n).symm

/-! ## The absolute bound on Re s = 3/2 -/

/-- The real majorant series Σ_n Λ(n) n^{-3/2}, as the norms of the terms at s = 3/2. -/
noncomputable def lamTerm (n : ℕ) : ℝ := ‖LSeries.term (↗Λ) (3 / 2 : ℂ) n‖

theorem summable_lamTerm : Summable lamTerm := by
  have h : LSeriesSummable (↗Λ) (3 / 2 : ℂ) := LSeriesSummable_vonMangoldt (by norm_num)
  exact h.norm

/-- The sum of the majorant series. -/
noncomputable def lamBd : ℝ := ∑' n : ℕ, lamTerm n

theorem lamTerm_nonneg (n : ℕ) : 0 ≤ lamTerm n := norm_nonneg _

theorem lamBd_nonneg : 0 ≤ lamBd := tsum_nonneg lamTerm_nonneg

omit [NeZero q] in
/-- ‖χ(n)Λ(n) n^{-s}‖ ≤ Λ(n) n^{-3/2} on Re s = 3/2. -/
theorem norm_term_twist_le (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 3 / 2) (n : ℕ) :
    ‖LSeries.term (↗χ * ↗Λ) s n‖ ≤ lamTerm n := by
  unfold lamTerm
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · exact le_rfl
  · rw [hs]
    have hre : ((3 / 2 : ℂ)).re = 3 / 2 := by norm_num
    rw [hre]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [Pi.mul_apply, norm_mul]
    have := DirichletCharacter.norm_le_one χ (n : ZMod q)
    calc ‖χ (n : ZMod q)‖ * ‖(Λ n : ℂ)‖ ≤ 1 * ‖(Λ n : ℂ)‖ := by gcongr
      _ = ‖(Λ n : ℂ)‖ := one_mul _

theorem norm_dterm_le (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 3 / 2) (n : ℕ) :
    ‖dterm χ s n‖ ≤ 2 * lamTerm n := by
  rw [dterm_eq]
  calc ‖LSeries.term (↗χ * ↗Λ) s n + LSeries.term (↗χ⁻¹ * ↗Λ) s n‖
      ≤ ‖LSeries.term (↗χ * ↗Λ) s n‖ + ‖LSeries.term (↗χ⁻¹ * ↗Λ) s n‖ := norm_add_le _ _
    _ ≤ lamTerm n + lamTerm n := add_le_add (norm_term_twist_le χ hs n) (norm_term_twist_le χ⁻¹ hs n)
    _ = 2 * lamTerm n := by ring

/-- ‖(L'/L)(s,χ)‖ ≤ Σ_n Λ(n) n^{-3/2} on Re s = 3/2. -/
theorem norm_logDeriv_LFunction_le (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 3 / 2) :
    ‖logDeriv (LFunction χ) s‖ ≤ lamBd := by
  rw [logDeriv_LFunction_eq_neg_LSeries χ (by rw [hs]; norm_num), norm_neg]
  unfold LSeries lamBd
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · exact summable_lamTerm.of_nonneg_of_le (fun n => norm_nonneg _) (norm_term_twist_le χ hs)
  · exact Summable.tsum_le_tsum (norm_term_twist_le χ hs)
      (summable_lamTerm.of_nonneg_of_le (fun n => norm_nonneg _) (norm_term_twist_le χ hs))
      summable_lamTerm

/-! ## The Fourier identity for one term -/

/-- n^{-(3/2+iy)} = n^{-3/2} e^{-iy log n} for n ≥ 1. -/
theorem natCast_cpow_neg_three_half {n : ℕ} (hn : 0 < n) (y : ℝ) :
    (n : ℂ) ^ (-((3 / 2 : ℂ) + y * I)) =
      (((n : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * exp (-(I * y * Real.log n)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.natCast_log, Real.rpow_def_of_pos hnr,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The one-term identity (lines 2540-2541): for n ≥ 1,
      (2π)^{-1} ∫ w̃(3/2+iy) n^{-(3/2+iy)} dy = n^{-1/2} ŵ(log n). -/
theorem integral_Ft_cpow_eq {F : ℂ → ℂ} (hF : Differentiable ℂ F) {h c X σ₁ : ℝ}
    (hh : 0 ≤ h) (hc : 0 < c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    {n : ℕ} (hn : 0 < n) :
    (2 * Real.pi)⁻¹ * ∫ y : ℝ, Ft F (3 / 2 + y * I) * (n : ℂ) ^ (-((3 / 2 : ℂ) + y * I)) =
      (1 / Real.sqrt n : ℝ) * fourierHat F (Real.log n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℝ := Real.log n with hu
  -- rewrite the integrand
  have hint : ∀ y : ℝ, Ft F (3 / 2 + y * I) * (n : ℂ) ^ (-((3 / 2 : ℂ) + y * I)) =
      (((n : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (Real.exp u : ℂ) *
        (F (y + ((-1 : ℝ) : ℂ) * I) * exp (-(I * (y + ((-1 : ℝ) : ℂ) * I) * u))) := by
    intro y
    rw [natCast_cpow_neg_three_half hn, Ft_three_half, ← hu]
    have h2 : exp (-(I * (y + ((-1 : ℝ) : ℂ) * I) * u)) = exp (-(I * y * u)) * exp (-(u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      apply Complex.ext <;> simp
    rw [h2, Complex.ofReal_exp]
    have h3 : exp (u : ℂ) * exp (-(u : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination (-((((n : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * F (y + ((-1 : ℝ) : ℂ) * I) *
      exp (-(I * y * u)))) * h3
  simp_rw [hint]
  rw [integral_const_mul, fourier_shift hF hh hc hX hσ hH u (y := -1) (by norm_num)]
  unfold fourierHat
  have hsqrt : (1 / Real.sqrt n : ℝ) = (n : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp u := by
    rw [hu, Real.exp_log hnr, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hnr.le,
      ← Real.rpow_add_one hnr.ne']
    norm_num
  rw [hsqrt]
  push_cast
  ring

/-- The one-term integrand is integrable, with ∫‖·‖ ≤ Λ-majorant × ∫ hmaj. -/
theorem integrable_Ft_cpow {F : ℂ → ℂ} (hF : Differentiable ℂ F) {h c X σ₁ : ℝ}
    (hh : 0 ≤ h) (hc : 0 < c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    Integrable (fun y : ℝ => Ft F (3 / 2 + y * I) * dterm χ (3 / 2 + y * I) n) ∧
    ∫ y : ℝ, ‖Ft F (3 / 2 + y * I) * dterm χ (3 / 2 + y * I) n‖ ≤
      2 * lamTerm n * ∫ y : ℝ, hmaj h c X σ₁ y := by
  have hre : ∀ y : ℝ, ((3 / 2 : ℂ) + y * I).re = 3 / 2 := by intro y; simp
  have hbound : ∀ y : ℝ, ‖Ft F (3 / 2 + y * I) * dterm χ (3 / 2 + y * I) n‖ ≤
      hmaj h c X σ₁ y * (2 * lamTerm n) := by
    intro y
    rw [norm_mul]
    exact mul_le_mul (norm_Ft_three_half_le hH y) (norm_dterm_le χ (hre y) n)
      (norm_nonneg _) (hmaj_nonneg hc.le y)
  have hmajint : Integrable (hmaj h c X σ₁) := by
    refine ((integrable_gauss4 hσ).const_mul
      (c * Real.exp ((h + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2))).mono' ?_ (Eventually.of_forall fun y => ?_)
    · have : Continuous (hmaj h c X σ₁) := by unfold hmaj; fun_prop (disch := positivity)
      exact this.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hmaj_nonneg hc.le y)]
      exact hmaj_le hh hc.le hX hσ y
  have hcont : Continuous (fun y : ℝ => Ft F (3 / 2 + y * I) * dterm χ (3 / 2 + y * I) n) := by
    have h1 : Continuous (fun y : ℝ => Ft F (3 / 2 + y * I)) :=
      (differentiable_Ft hF).continuous.comp (by fun_prop)
    have h2 : Continuous (fun y : ℝ => (n : ℂ) ^ (-((3 / 2 : ℂ) + y * I))) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have : ∀ y : ℝ, ((0 : ℕ) : ℂ) ^ (-((3 / 2 : ℂ) + y * I)) = 0 := by
          intro y
          rw [Nat.cast_zero, Complex.zero_cpow]
          intro h0
          have := congrArg Complex.re h0
          simp at this
        simp_rw [this]
        exact continuous_const
      · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        exact (by fun_prop : Continuous fun y : ℝ => -((3 / 2 : ℂ) + y * I)).const_cpow (Or.inl hn0)
    have h3 : Continuous (fun y : ℝ => dterm χ (3 / 2 + y * I) n) := by
      unfold dterm
      exact continuous_const.mul h2
    exact h1.mul h3
  have hint : Integrable (fun y : ℝ => Ft F (3 / 2 + y * I) * dterm χ (3 / 2 + y * I) n) :=
    (hmajint.mul_const (2 * lamTerm n)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  calc ∫ y : ℝ, ‖Ft F (3 / 2 + y * I) * dterm χ (3 / 2 + y * I) n‖
      ≤ ∫ y : ℝ, hmaj h c X σ₁ y * (2 * lamTerm n) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
          (hmajint.mul_const _) (Eventually.of_forall hbound)
    _ = 2 * lamTerm n * ∫ y : ℝ, hmaj h c X σ₁ y := by rw [integral_mul_const]; ring

end ZetaGap.Paper1
