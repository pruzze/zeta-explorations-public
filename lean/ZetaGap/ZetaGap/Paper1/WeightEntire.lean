/-
  ZetaGap/Paper1/WeightEntire.lean -- the weight w of Definition 2.2 as an entire
  function, and the facts about w̃ used by the contour identity (milestone M3a).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  Lemma 2.3(a), line 256-257 and proof line 280-281: "w is entire, even";
  lines 244-247: "Since 1/4 + ((s−1/2)/i)² = s(1−s), the function w̃ is
  (s(1−s))² times an entire function, so it vanishes to order at least 2 at
  s = 0 and at s = 1; moreover w̃(1/2+it) = w(t) and w̃(1−s) = w̃(s)."

  Here `hw σ T z := ∫_{-T}^{T} G_σ(z−u) (1/4+u²)^{-2} du` is the entire factor,
  so that w(z) = (1/4+z²)² hw(z) and w̃(s) = (s(1−s))² hw((s−1/2)/i).
-/
import ZetaGap.Paper1.Smoothed

open Complex MeasureTheory

namespace ZetaGap.Paper1

/-- The entire factor of w: hw(z) := ∫_{-T}^{T} G_σ(z−u)(1/4+u²)^{-2} du. -/
noncomputable def hw (σ T : ℝ) (z : ℂ) : ℂ :=
  ∫ u in (-T)..T, Gauss σ (z - (u : ℂ)) * ((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹

theorem w_eq_hw (σ T : ℝ) (z : ℂ) : w σ T z = (1 / 4 + z ^ 2) ^ 2 * hw σ T z := rfl

/-- The weight (1/4+u²)^{-2} is bounded by 16 in modulus for real u. -/
theorem norm_quarter_inv_le (u : ℝ) : ‖((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹‖ ≤ 16 := by
  have h : (1 / 4 + (u : ℂ) ^ 2) ^ 2 = (((1 / 4 + u ^ 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hu : (1 / 4 : ℝ) ≤ 1 / 4 + u ^ 2 := by nlinarith [sq_nonneg u]
  have hpos : (0 : ℝ) < (1 / 4 + u ^ 2) ^ 2 := by positivity
  rw [inv_le_comm₀ hpos (by norm_num)]
  nlinarith [sq_nonneg u]

theorem quarter_sq_ne_zero (u : ℝ) : (1 / 4 + (u : ℂ) ^ 2) ^ 2 ≠ 0 := by
  have h : (1 / 4 + (u : ℂ) ^ 2) ^ 2 = (((1 / 4 + u ^ 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.ofReal_ne_zero]
  positivity

/-- hw is entire (differentiation under the integral sign, as `differentiable_smoothC`). -/
theorem differentiable_hw {σ : ℝ} (hσ : 0 < σ) (T : ℝ) : Differentiable ℂ (hw σ T) := by
  intro z₀
  set R : ℝ := ‖z₀‖ + 1 + |T| with hR
  have hR0 : 0 ≤ R := by positivity
  set B : ℝ := 2 * R / σ ^ 2 * ((σ * Real.sqrt Real.pi)⁻¹ * Real.exp (R ^ 2 / σ ^ 2)) * 16 with hB
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -T) (b := T) (𝕜 := ℂ)
    (F := fun z (u : ℝ) => Gauss σ (z - u) * ((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹)
    (F' := fun z (u : ℝ) => -2 * (z - u) / (σ : ℂ) ^ 2 * Gauss σ (z - u) *
      ((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹)
    (x₀ := z₀) (s := Metric.ball z₀ 1) (bound := fun _ => B)
    (Metric.ball_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  · apply Filter.Eventually.of_forall
    intro z
    apply Continuous.aestronglyMeasurable
    unfold Gauss; fun_prop (disch := intro u; exact quarter_sq_ne_zero u)
  · apply Continuous.intervalIntegrable
    unfold Gauss; fun_prop (disch := intro u; exact quarter_sq_ne_zero u)
  · apply Continuous.aestronglyMeasurable
    unfold Gauss; fun_prop (disch := intro u; exact quarter_sq_ne_zero u)
  · apply Filter.Eventually.of_forall
    intro u hu z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hu' : |u| ≤ |T| := by
      rcases Set.mem_uIoc.mp hu with h | h
      · rw [abs_le]; constructor <;> linarith [le_abs_self T, neg_abs_le T]
      · rw [abs_le]; constructor <;> linarith [le_abs_self T, neg_abs_le T]
    have hzu : ‖z - (u : ℂ)‖ ≤ R := by
      calc ‖z - (u : ℂ)‖ = ‖(z - z₀) + z₀ - (u : ℂ)‖ := by congr 1; ring
        _ ≤ ‖z - z₀‖ + ‖z₀‖ + ‖(u : ℂ)‖ := by
            refine (norm_sub_le _ _).trans ?_
            gcongr
            exact norm_add_le _ _
        _ ≤ 1 + ‖z₀‖ + |T| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            linarith
        _ = R := by rw [hR]; ring
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_neg, h2, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hσ]
    rw [hB]
    have hG := norm_Gauss_le hσ (z - u)
    have hexp : Real.exp (‖z - (u : ℂ)‖ ^ 2 / σ ^ 2) ≤ Real.exp (R ^ 2 / σ ^ 2) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (norm_nonneg _) hzu 2
    have hs2 : 0 < σ ^ 2 := by positivity
    have hinv : 0 ≤ (σ * Real.sqrt Real.pi)⁻¹ := by positivity
    have hG' : ‖Gauss σ (z - u)‖ ≤ (σ * Real.sqrt Real.pi)⁻¹ * Real.exp (R ^ 2 / σ ^ 2) :=
      hG.trans (mul_le_mul_of_nonneg_left hexp hinv)
    have hdiv : 2 * ‖z - (u : ℂ)‖ / σ ^ 2 ≤ 2 * R / σ ^ 2 := by
      apply div_le_div_of_nonneg_right _ hs2.le; linarith
    have h16 := norm_quarter_inv_le u
    have hprod : 2 * ‖z - (u : ℂ)‖ / σ ^ 2 * ‖Gauss σ (z - u)‖ ≤
        2 * R / σ ^ 2 * ((σ * Real.sqrt Real.pi)⁻¹ * Real.exp (R ^ 2 / σ ^ 2)) :=
      mul_le_mul hdiv hG' (norm_nonneg _) (by positivity)
    exact mul_le_mul hprod h16 (norm_nonneg _) (by positivity)
  · exact intervalIntegrable_const
  · apply Filter.Eventually.of_forall
    intro u _ z _
    exact (hasDerivAt_Gauss_sub hσ u z).mul_const _

/-- Lemma 2.3(a), "w is entire" (line 256, proof line 280-281). -/
theorem differentiable_w {σ : ℝ} (hσ : 0 < σ) (T : ℝ) : Differentiable ℂ (w σ T) := by
  have h : w σ T = fun z => (1 / 4 + z ^ 2) ^ 2 * hw σ T z := rfl
  rw [h]
  exact (((differentiable_const _).add (differentiable_id.pow 2)).pow 2).mul
    (differentiable_hw hσ T)

/-- hw is even. -/
theorem hw_neg (σ T : ℝ) (z : ℂ) : hw σ T (-z) = hw σ T z := by
  unfold hw
  have h := intervalIntegral.integral_comp_neg (a := -T) (b := T)
    (fun u : ℝ => Gauss σ (-z - u) * ((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹)
  rw [neg_neg] at h
  rw [← h]
  congr 1
  funext u
  simp only [Complex.ofReal_neg, neg_sq]
  rw [show -z - -(u : ℂ) = -(z - u) by ring, Gauss_neg]

/-- Lemma 2.3(a), "w is even" (line 256), on ℂ. -/
theorem w_neg (σ T : ℝ) (z : ℂ) : w σ T (-z) = w σ T z := by
  rw [w_eq_hw, w_eq_hw, neg_sq, hw_neg]

/-! ## w̃ -/

/-- 1/4 + ((s−1/2)/i)² = s(1−s) (line 244). -/
theorem quarter_add_sq_div_I (s : ℂ) : 1 / 4 + ((s - 1 / 2) / I) ^ 2 = s * (1 - s) := by
  rw [div_pow, I_sq]
  ring

/-- w̃(s) = (s(1−s))² hw((s−1/2)/i) (lines 244-246). -/
theorem wtilde_eq (σ T : ℝ) (s : ℂ) :
    wtilde σ T s = (s * (1 - s)) ^ 2 * hw σ T ((s - 1 / 2) / I) := by
  unfold wtilde
  rw [w_eq_hw, quarter_add_sq_div_I]

theorem wtilde_zero (σ T : ℝ) : wtilde σ T 0 = 0 := by rw [wtilde_eq]; ring

theorem wtilde_one (σ T : ℝ) : wtilde σ T 1 = 0 := by rw [wtilde_eq]; ring

/-- w̃ is entire. -/
theorem differentiable_wtilde {σ : ℝ} (hσ : 0 < σ) (T : ℝ) : Differentiable ℂ (wtilde σ T) := by
  have h : wtilde σ T = fun s => w σ T ((s - 1 / 2) / I) := rfl
  rw [h]
  exact (differentiable_w hσ T).comp ((differentiable_id.sub_const _).div_const _)

/-- w̃(1/2 + it) = w(t) (line 246). -/
theorem wtilde_half (σ T : ℝ) (t : ℝ) : wtilde σ T (1 / 2 + t * I) = w σ T t := by
  unfold wtilde
  congr 1
  rw [add_sub_cancel_left, mul_div_assoc, div_self I_ne_zero, mul_one]

/-- w̃(1−s) = w̃(s) (line 247). -/
theorem wtilde_one_sub (σ T : ℝ) (s : ℂ) : wtilde σ T (1 - s) = wtilde σ T s := by
  unfold wtilde
  rw [← w_neg σ T ((s - 1 / 2) / I)]
  congr 1
  ring

end ZetaGap.Paper1
