/-
  ZetaGap/Paper1/WeightVertical.lean -- Lemma 2.3(a), second and third clauses
  (milestone M4b): the size of w off the real axis in terms of w on the axis,

      |w(x+iy)| ≤ (1+2|y|)^4 e^{y²/σ²} w(x),
      |w̃(x'+it)| ≤ (1+2|x'−1/2|)^4 e^{(x'−1/2)²/σ²} w(t)   (= (2max(x',1−x'))^4 …),

  for σ > 0 and T ≥ 0 (lines 256-258; proof lines 282-288). These are the
  bounds Section 3 uses on every vertical line Re s = c' > 0 (lines 537-541,
  596-598, 630-631); M3c's `norm_w_strip_le` covers only |y| ≤ 3/2 and is not
  in terms of w(x).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition).
-/
import ZetaGap.Paper1.WeightStrip
import ZetaGap.Paper1.WeightEntire

open Complex MeasureTheory

namespace ZetaGap.Paper1

/-- G_σ is continuous on ℂ. -/
theorem continuous_Gauss (σ : ℝ) : Continuous (Gauss σ) := by
  unfold Gauss; fun_prop

/-- |1/4 + z²| ≤ (1/4 + x²)(1+2|y|)² for z = x+iy (line 285-287). -/
theorem norm_quarter_add_sq_le (x y : ℝ) :
    ‖(1 / 4 + ((x : ℂ) + (y : ℂ) * I) ^ 2)‖ ≤ (1 / 4 + x ^ 2) * (1 + 2 * |y|) ^ 2 := by
  have hz : ‖((x : ℂ) + (y : ℂ) * I)‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    ring
  calc ‖(1 / 4 + ((x : ℂ) + (y : ℂ) * I) ^ 2)‖
      ≤ ‖(1 / 4 : ℂ)‖ + ‖((x : ℂ) + (y : ℂ) * I) ^ 2‖ := norm_add_le _ _
    _ = 1 / 4 + (x ^ 2 + y ^ 2) := by rw [norm_pow, hz]; norm_num
    _ ≤ (1 / 4 + x ^ 2) * (1 + 2 * |y|) ^ 2 := by
        have hy : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        nlinarith [abs_nonneg y, sq_nonneg x, sq_nonneg |y|, mul_nonneg (abs_nonneg y) (sq_nonneg x),
          mul_nonneg (sq_nonneg y) (sq_nonneg x)]

/-- **Lemma 2.3(a), second clause** (line 257): |w(x+iy)| ≤ (1+2|y|)^4 e^{y²/σ²} w(x)
    for σ > 0, T ≥ 0 and real x, y. -/
theorem norm_w_le_wR {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) (x y : ℝ) :
    ‖w σ T ((x : ℂ) + (y : ℂ) * I)‖ ≤
      (1 + 2 * |y|) ^ 4 * Real.exp (y ^ 2 / σ ^ 2) * wR σ T x := by
  rw [wR_eq]
  unfold w
  rw [norm_mul, norm_pow]
  -- the integral
  have hint : ‖∫ u in (-T)..T, Gauss σ (((x : ℂ) + (y : ℂ) * I) - (u : ℂ)) *
      ((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹‖ ≤
      Real.exp (y ^ 2 / σ ^ 2) * ∫ u in (-T)..T, wIntegrand σ x u := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    apply intervalIntegral.integral_mono_on (by linarith)
    · have hc : Continuous fun u : ℝ => Gauss σ (((x : ℂ) + (y : ℂ) * I) - (u : ℂ)) *
          ((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹ := by
        apply Continuous.mul
        · exact (continuous_Gauss σ).comp (by fun_prop)
        · exact (by fun_prop : Continuous fun u : ℝ => (1 / 4 + (u : ℂ) ^ 2) ^ 2).inv₀
            fun u => quarter_sq_ne_zero u
      exact (hc.intervalIntegrable _ _).norm
    · exact ((continuous_wIntegrand σ x).const_mul _).intervalIntegrable _ _
    intro u _
    rw [norm_mul]
    have hG : Gauss σ (((x : ℂ) + (y : ℂ) * I) - (u : ℂ)) = Gauss σ (((x - u : ℝ) : ℂ) + (y : ℂ) * I) := by
      congr 1; push_cast; ring
    rw [hG, norm_Gauss hσ]
    have hq : ‖((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹‖ = ((1 / 4 + u ^ 2) ^ 2)⁻¹ := by
      rw [show (1 / 4 + (u : ℂ) ^ 2) ^ 2 = (((1 / 4 + u ^ 2) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hq]
    unfold wIntegrand
    apply le_of_eq; ring
  have hpoly : ‖(1 / 4 + ((x : ℂ) + (y : ℂ) * I) ^ 2)‖ ^ 2 ≤
      ((1 / 4 + x ^ 2) * (1 + 2 * |y|) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_quarter_add_sq_le x y) 2
  calc ‖(1 / 4 + ((x : ℂ) + (y : ℂ) * I) ^ 2)‖ ^ 2 *
        ‖∫ u in (-T)..T, Gauss σ (((x : ℂ) + (y : ℂ) * I) - (u : ℂ)) *
          ((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹‖
      ≤ ((1 / 4 + x ^ 2) * (1 + 2 * |y|) ^ 2) ^ 2 *
          (Real.exp (y ^ 2 / σ ^ 2) * ∫ u in (-T)..T, wIntegrand σ x u) :=
        mul_le_mul hpoly hint (norm_nonneg _) (by positivity)
    _ = (1 + 2 * |y|) ^ 4 * Real.exp (y ^ 2 / σ ^ 2) *
          ((1 / 4 + x ^ 2) ^ 2 * ∫ u in (-T)..T, wIntegrand σ x u) := by ring

/-- (x'+it − 1/2)/i = t + (1/2 − x') i. -/
theorem shift_div_I (x' t : ℝ) :
    (((x' : ℂ) + (t : ℂ) * I) - 1 / 2) / I = (t : ℂ) + ((1 / 2 - x' : ℝ) : ℂ) * I := by
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Lemma 2.3(a), third clause** (line 258): for σ > 0, T ≥ 0,
    |w̃(x'+it)| ≤ (1+2|x'−1/2|)^4 e^{(x'−1/2)²/σ²} w(t); here 1+2|x'−1/2| = 2max(x',1−x'). -/
theorem norm_wtilde_le_wR {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) (x' t : ℝ) :
    ‖wtilde σ T ((x' : ℂ) + (t : ℂ) * I)‖ ≤
      (1 + 2 * |x' - 1 / 2|) ^ 4 * Real.exp ((x' - 1 / 2) ^ 2 / σ ^ 2) * wR σ T t := by
  unfold wtilde
  rw [shift_div_I]
  have h := norm_w_le_wR hσ hT t (1 / 2 - x')
  rw [show |1 / 2 - x'| = |x' - 1 / 2| by rw [← abs_neg]; ring_nf,
    show (1 / 2 - x') ^ 2 = (x' - 1 / 2) ^ 2 by ring] at h
  exact h

/-- 1 + 2|x' − 1/2| = 2 max(x', 1 − x'). -/
theorem one_add_two_abs_eq_max (x' : ℝ) : 1 + 2 * |x' - 1 / 2| = 2 * max x' (1 - x') := by
  rcases le_or_gt (1 / 2) x' with h | h
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
  · rw [abs_of_neg (by linarith), max_eq_right (by linarith)]; ring

/-- The third clause with the paper's constant (2max(x',1−x'))^4. -/
theorem norm_wtilde_le_wR' {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) (x' t : ℝ) :
    ‖wtilde σ T ((x' : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * max x' (1 - x')) ^ 4 * Real.exp ((x' - 1 / 2) ^ 2 / σ ^ 2) * wR σ T t := by
  rw [← one_add_two_abs_eq_max]; exact norm_wtilde_le_wR hσ hT x' t

end ZetaGap.Paper1
