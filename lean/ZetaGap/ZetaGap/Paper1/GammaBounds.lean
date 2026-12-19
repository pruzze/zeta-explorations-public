/-
  ZetaGap/Paper1/GammaBounds.lean -- crude bounds for Γ and Γ_ℝ in vertical
  strips (milestone M3c), the "|Γ| in strips" input in its cheapest form:

    ‖Γ(s)‖ ≤ Γ(Re s)                                  (Re s > 0, the integral)
    ‖sin z‖ ≤ e^{|Im z|}
    ‖Γ(w)⁻¹‖ ≤ Γ(1 − Re w) e^{π|Im w|} / π              (Re w < 1, reflection formula)
    ‖Γ_ℝ(s)‖ ≤ Γ(Re s / 2)                             (Re s > 0)
    ‖Γ_ℝ(s)⁻¹‖ ≤ Γ(1 − Re s/2) e^{π|Im s|/2}             (Re s < 2)

  together with an (existential) bound for Γ on [2/5, 6/5]. The exponential
  growth e^{π|t|/2} is far from the truth (Stirling gives |t|^{Re s − 1/2})
  but is all the summability of the zero sums needs: the Gaussian weight
  absorbs any exponential (`hmaj_mul_poly_exp_le`, WeightStrip.lean).
-/
import Mathlib
import ZetaGap.Prelude.RealIrreducible

open Complex

namespace ZetaGap.Paper1

/-- ‖Γ(s)‖ ≤ Γ(Re s) for Re s > 0: the integral representation. -/
theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]

/-- ‖sin z‖ ≤ e^{|Im z|}. -/
theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  unfold Complex.sin
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h1 : ‖exp (-z * I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; congr 1; simp
  have h2 : ‖exp (z * I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; congr 1; simp
  have h3 := norm_sub_le (exp (-z * I)) (exp (z * I))
  rw [h1, h2] at h3
  have e1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have e2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  calc ‖exp (-z * I) - exp (z * I)‖ / 2 ≤ (Real.exp z.im + Real.exp (-z.im)) / 2 := by
        gcongr
    _ ≤ Real.exp |z.im| := by linarith

/-- ‖Γ(w)⁻¹‖ ≤ Γ(1 − Re w) e^{π|Im w|}/π for Re w < 1 (the reflection formula
    Γ(w)Γ(1−w) = π/sin(πw); at the zeros of Γ the left side is 0). -/
theorem norm_inv_Gamma_le {w : ℂ} (hw : w.re < 1) :
    ‖(Complex.Gamma w)⁻¹‖ ≤ Real.Gamma (1 - w.re) * Real.exp (Real.pi * |w.im|) / Real.pi := by
  have hG0 : 0 ≤ Real.Gamma (1 - w.re) := Real.Gamma_nonneg_of_nonneg (by linarith)
  by_cases h0 : Complex.Gamma w = 0
  · rw [h0, inv_zero, norm_zero]
    positivity
  · have hrefl := Complex.Gamma_mul_Gamma_one_sub w
    have h1 : Complex.Gamma (1 - w) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.sub_re, Complex.one_re]; linarith)
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin : Complex.sin (Real.pi * w) ≠ 0 := by
      intro hs
      rw [hs, div_zero] at hrefl
      exact mul_ne_zero h0 h1 hrefl
    have hprod : Complex.Gamma w * Complex.Gamma (1 - w) * Complex.sin (Real.pi * w) =
        Real.pi := by
      rw [hrefl]; field_simp
    have hinv : (Complex.Gamma w)⁻¹ =
        Complex.Gamma (1 - w) * Complex.sin (Real.pi * w) / Real.pi := by
      symm
      apply eq_inv_of_mul_eq_one_right
      rw [mul_div_assoc', ← mul_assoc, hprod, div_self hπ]
    rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hΓ : ‖Complex.Gamma (1 - w)‖ ≤ Real.Gamma (1 - w.re) := by
      have := norm_Gamma_le_Gamma_re (s := 1 - w) (by rw [Complex.sub_re, Complex.one_re]; linarith)
      rwa [Complex.sub_re, Complex.one_re] at this
    have hs : ‖Complex.sin (Real.pi * w)‖ ≤ Real.exp (Real.pi * |w.im|) := by
      have := norm_sin_le_exp_abs_im (Real.pi * w)
      rwa [Complex.im_ofReal_mul, abs_mul, abs_of_pos Real.pi_pos] at this
    gcongr

/-- Γ is bounded on [2/5, 6/5]. -/
theorem exists_Gamma_bound : ∃ G : ℝ, 0 ≤ G ∧
    ∀ x : ℝ, 2 / 5 ≤ x → x ≤ 6 / 5 → Real.Gamma x ≤ G := by
  have hc : ContinuousOn Real.Gamma (Set.Icc (2 / 5) (6 / 5)) := by
    intro x hx
    have hx0 : (2 / 5 : ℝ) ≤ x := hx.1
    refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt.continuousWithinAt
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    intro h
    linarith
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max G 0, le_max_right _ _, fun x h1 h2 => ?_⟩
  have := hG x ⟨h1, h2⟩
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-- ‖Γ_ℝ(s)‖ ≤ Γ(Re s / 2) for Re s > 0 (π^{−s/2} has norm ≤ 1). -/
theorem norm_Gammaℝ_le {s : ℂ} (hs : 0 < s.re) : ‖Gammaℝ s‖ ≤ Real.Gamma (s.re / 2) := by
  rw [Gammaℝ_def, norm_mul]
  have h1 : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    rw [Complex.div_ofNat_re, Complex.neg_re]
    linarith
  have h2 : ‖Complex.Gamma (s / 2)‖ ≤ Real.Gamma (s.re / 2) := by
    have := norm_Gamma_le_Gamma_re (s := s / 2) (by rw [Complex.div_ofNat_re]; linarith)
    rwa [Complex.div_ofNat_re] at this
  calc ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ ≤ 1 * Real.Gamma (s.re / 2) :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = Real.Gamma (s.re / 2) := one_mul _

/-- ‖Γ_ℝ(s)⁻¹‖ ≤ Γ(1 − Re s/2) e^{π|Im s|/2} for Re s < 2. -/
theorem norm_inv_Gammaℝ_le {s : ℂ} (hs : s.re < 2) :
    ‖(Gammaℝ s)⁻¹‖ ≤ Real.Gamma (1 - s.re / 2) * Real.exp (Real.pi * |s.im| / 2) := by
  rw [Gammaℝ_def, mul_inv, norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hre : (-s / 2).re = -(s.re / 2) := by rw [Complex.div_ofNat_re, Complex.neg_re]; ring
  rw [hre, Real.rpow_neg Real.pi_pos.le, inv_inv]
  have hπ : Real.pi ^ (s.re / 2) ≤ Real.pi := by
    calc Real.pi ^ (s.re / 2) ≤ Real.pi ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
      _ = Real.pi := Real.rpow_one _
  have hG := norm_inv_Gamma_le (w := s / 2) (by rw [Complex.div_ofNat_re]; linarith)
  have him : |(s / 2).im| = |s.im| / 2 := by
    rw [Complex.div_ofNat_im, abs_div, Nat.abs_ofNat]
  rw [him, Complex.div_ofNat_re] at hG
  calc Real.pi ^ (s.re / 2) * ‖(Complex.Gamma (s / 2))⁻¹‖
      ≤ Real.pi * (Real.Gamma (1 - s.re / 2) * Real.exp (Real.pi * (|s.im| / 2)) / Real.pi) :=
        mul_le_mul hπ hG (norm_nonneg _) Real.pi_pos.le
    _ = Real.Gamma (1 - s.re / 2) * Real.exp (Real.pi * |s.im| / 2) := by
        field_simp

end ZetaGap.Paper1
