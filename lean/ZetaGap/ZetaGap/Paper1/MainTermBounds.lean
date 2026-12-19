/-
  ZetaGap/Paper1/MainTermBounds.lean -- the archimedean main term of
  Corollary 6.3 for W_in and W_out: the estimates of lines 1998-2005 and
  2017-2024,

    (2π)^{-1} ∫ W_in(t) (log(|t|+2) + 6) dt ≤ C(T₀) 𝔪(W_in) log(T+2),
    (2π)^{-1} ∫ W_out(t) (log(|t|+2) + 6) dt ≤ 𝔪(W_out) (log(T+3) + 8)   (σ ≤ 1/4),

  together with the integrability of log(|t|+2)·W needed to write them.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file. The paper's range split is
  |t| ≤ T+2 / |t| > T+2 for W_in (lines 2001-2004) and |t| ≤ T+σ+1 /
  |t| > T+σ+1 for W_out (lines 2019-2023); here both split at |t| = b+1
  with b the edge of the smoothed interval (b = T+δ_σ, resp. T+σ), and the
  tail is bounded by ∫_{v>1} (A+v) e^{−v²/s²} dv ≤ (A+1)(s²/2) e^{−1/s²}.
  For W_out the paper's "for q ≥ q₀" is the explicit condition σ ≤ 1/4.
-/
import ZetaGap.Paper1.Smoothed
import ZetaGap.Paper1.Section6Compare
import ZetaGap.Paper1.Section6Asymptotics

open MeasureTheory Set Filter Topology

namespace ZetaGap.Paper1

/-! ## Integrability of (|t|+2)·smooth and of log(|t|+2)·smooth -/

/-- |v| G_s(v) ≤ s√2 G_{s√2}(v) (from x ≤ e^{x²/2}). -/
theorem abs_mul_gaussR_le {s : ℝ} (hs : 0 < s) (v : ℝ) :
    |v| * gaussR s v ≤ s * Real.sqrt 2 * gaussR (s * Real.sqrt 2) v := by
  unfold gaussR
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- x ≤ e^{x²/2} with x = |v|/s
  set x : ℝ := |v| / s with hx
  have hx0 : 0 ≤ x := by positivity
  have hxe : x ≤ Real.exp (x ^ 2 / 2) := by
    have := Real.add_one_le_exp (x ^ 2 / 2)
    nlinarith [sq_nonneg (x - 1)]
  have hv : |v| = s * x := by rw [hx]; field_simp
  have hexp : Real.exp (-(v ^ 2) / s ^ 2) = Real.exp (-(v ^ 2) / (s * Real.sqrt 2) ^ 2) *
      Real.exp (-(x ^ 2 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    rw [hx, div_pow, sq_abs, mul_pow, hsq2]
    field_simp
    ring
  rw [hexp, hv]
  have hA : 0 < (s * Real.sqrt Real.pi)⁻¹ := by positivity
  have hB : (s * Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ = (s * Real.sqrt Real.pi)⁻¹ / Real.sqrt 2 := by
    field_simp
  rw [hB]
  have hxe' : x * Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
    rw [mul_inv_le_iff₀ hpos, one_mul]
    exact hxe
  have hE := Real.exp_pos (-(v ^ 2) / (s * Real.sqrt 2) ^ 2)
  calc s * x * ((s * Real.sqrt Real.pi)⁻¹ *
        (Real.exp (-(v ^ 2) / (s * Real.sqrt 2) ^ 2) * Real.exp (-(x ^ 2 / 2))))
      = s * (s * Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / (s * Real.sqrt 2) ^ 2) *
          (x * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ s * (s * Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / (s * Real.sqrt 2) ^ 2) * 1 := by
        apply mul_le_mul_of_nonneg_left hxe' (by positivity)
    _ = s * Real.sqrt 2 * ((s * Real.sqrt Real.pi)⁻¹ / Real.sqrt 2 *
          Real.exp (-(v ^ 2) / (s * Real.sqrt 2) ^ 2)) := by
        field_simp

theorem integrable_abs_mul_gaussR {s : ℝ} (hs : 0 < s) :
    Integrable (fun v => |v| * gaussR s v) := by
  have h2 : 0 < s * Real.sqrt 2 := by positivity
  refine Integrable.mono' ((integrable_gaussR h2).const_mul (s * Real.sqrt 2)) ?_ ?_
  · exact (continuous_abs.mul (continuous_gaussR s)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro v
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg v) (gaussR_nonneg hs.le v))]
    exact abs_mul_gaussR_le hs v

/-- (|t|+2) smooth s a b t ≤ ∫_a^b |t−u| G_s(t−u) du + (max(|a|,|b|) + 2) smooth s a b t. -/
theorem abs_mul_smooth_le {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    (|t| + 2) * smooth s a b t
      ≤ (∫ u in a..b, |t - u| * gaussR s (t - u)) + (max |a| |b| + 2) * smooth s a b t := by
  unfold smooth
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_mono_on hab
    · exact (((continuous_gaussR s).comp (continuous_sub_left t)).const_mul _).intervalIntegrable
        _ _
    · apply Continuous.intervalIntegrable
      have : Continuous (fun u => |t - u| * gaussR s (t - u)) :=
        (continuous_abs.comp (continuous_sub_left t)).mul
          ((continuous_gaussR s).comp (continuous_sub_left t))
      exact this.add (((continuous_gaussR s).comp (continuous_sub_left t)).const_mul _)
    · intro u hu
      have hG := gaussR_nonneg hs.le (t - u)
      have hu' : |u| ≤ max |a| |b| := by
        rw [abs_le]; constructor
        · linarith [(abs_le.mp (le_max_left |a| |b|)).1, hu.1]
        · linarith [(abs_le.mp (le_max_right |a| |b|)).2, hu.2]
      have htri : |t| ≤ |t - u| + |u| := by
        calc |t| = |(t - u) + u| := by ring_nf
          _ ≤ |t - u| + |u| := abs_add_le _ _
      nlinarith
  · have : Continuous (fun u => |t - u| * gaussR s (t - u)) :=
      (continuous_abs.comp (continuous_sub_left t)).mul
        ((continuous_gaussR s).comp (continuous_sub_left t))
    exact this.intervalIntegrable _ _
  · exact (((continuous_gaussR s).comp (continuous_sub_left t)).const_mul _).intervalIntegrable _ _

theorem integrable_abs_mul_smooth {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun t => (|t| + 2) * smooth s a b t) := by
  have h1 : Integrable (fun t => ∫ u in a..b, |t - u| * gaussR s (t - u)) :=
    integrable_intervalConv (integrable_abs_mul_gaussR hs) hab
  have h2 : Integrable (smooth s a b) := integrable_intervalConv (integrable_gaussR hs) hab
  refine Integrable.mono' (h1.add (h2.const_mul (max |a| |b| + 2))) ?_ ?_
  · exact ((continuous_abs.add continuous_const).mul
      (continuous_smooth hs a b)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := smooth_nonneg hs.le hab t; positivity)]
    exact abs_mul_smooth_le hs hab t

theorem log_abs_add_two_nonneg (t : ℝ) : 0 ≤ Real.log (|t| + 2) :=
  Real.log_nonneg (by linarith [abs_nonneg t])

theorem log_abs_add_two_le (t : ℝ) : Real.log (|t| + 2) ≤ |t| + 2 := by
  have := Real.log_le_sub_one_of_pos (show 0 < |t| + 2 by linarith [abs_nonneg t])
  linarith

theorem continuous_log_abs_add_two : Continuous (fun t : ℝ => Real.log (|t| + 2)) := by
  apply Real.continuousOn_log.comp_continuous (continuous_abs.add continuous_const)
  intro t
  change |t| + 2 ∈ ({0}ᶜ : Set ℝ)
  simp only [mem_compl_iff, mem_singleton_iff]
  linarith [abs_nonneg t]

theorem integrable_log_mul_smooth {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun t => Real.log (|t| + 2) * smooth s a b t) := by
  refine Integrable.mono' (integrable_abs_mul_smooth hs hab) ?_ ?_
  · exact ((continuous_log_abs_add_two).mul (continuous_smooth hs a b)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    have h0 := smooth_nonneg hs.le hab t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (log_abs_add_two_nonneg t) h0)]
    exact mul_le_mul_of_nonneg_right (log_abs_add_two_le t) h0


theorem integrable_id_mul_smooth {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun t => t * smooth s a b t) := by
  refine Integrable.mono' (integrable_abs_mul_smooth hs hab) ?_ ?_
  · exact (continuous_id.mul (continuous_smooth hs a b)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    have h0 := smooth_nonneg hs.le hab t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    nlinarith [abs_nonneg t]

/-! ## ∫_{v>1} v e^{−v²/s²} dv = (s²/2) e^{−1/s²} -/

theorem hasDerivAt_negexp {s : ℝ} (hs : 0 < s) (v : ℝ) :
    HasDerivAt (fun v => -(s ^ 2 / 2) * Real.exp (-(v ^ 2) / s ^ 2))
      (v * Real.exp (-(v ^ 2) / s ^ 2)) v := by
  have hs2 : s ^ 2 ≠ 0 := by positivity
  have h1 := ((hasDerivAt_pow 2 v).neg).div_const (s ^ 2)
  have h2 := (h1.exp).const_mul (-(s ^ 2 / 2))
  refine h2.congr_deriv ?_
  simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

theorem tendsto_negexp {s : ℝ} (hs : 0 < s) :
    Tendsto (fun v => -(s ^ 2 / 2) * Real.exp (-(v ^ 2) / s ^ 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => -(v ^ 2) / s ^ 2) atTop atBot := by
    have h1 : Tendsto (fun v : ℝ => v ^ 2 / s ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    have h2 := tendsto_neg_atTop_atBot.comp h1
    refine h2.congr ?_
    intro v; simp [neg_div]
  have := (Real.tendsto_exp_atBot.comp h).const_mul (-(s ^ 2 / 2))
  simpa using this

theorem integrableOn_mul_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun v => v * Real.exp (-(v ^ 2) / s ^ 2)) (Ioi 1) := by
  apply integrableOn_Ioi_deriv_of_nonneg (hasDerivAt_negexp hs 1).continuousAt.continuousWithinAt
    (fun v _ => hasDerivAt_negexp hs v) _ (tendsto_negexp hs)
  intro v hv
  rw [mem_Ioi] at hv
  positivity

theorem integral_Ioi_one_mul_exp {s : ℝ} (hs : 0 < s) :
    ∫ v in Ioi 1, v * Real.exp (-(v ^ 2) / s ^ 2) = s ^ 2 / 2 * Real.exp (-1 / s ^ 2) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => hasDerivAt_negexp hs v)
    (integrableOn_mul_exp hs) (tendsto_negexp hs)]
  simp only [one_pow]
  ring

/-! ## Shifts and the split of ℝ -/

theorem indicator_Ioi_shift (f : ℝ → ℝ) (c d : ℝ) :
    (Ioi (d + c)).indicator (fun t => f (t - d)) = fun t => (Ioi c).indicator f (t - d) := by
  funext t
  by_cases ht : t ∈ Ioi (d + c)
  · have ht' : t - d ∈ Ioi c := by simp only [mem_Ioi] at ht ⊢; linarith
    rw [indicator_of_mem ht, indicator_of_mem ht']
  · have ht' : t - d ∉ Ioi c := by simp only [mem_Ioi] at ht ⊢; linarith
    rw [indicator_of_notMem ht, indicator_of_notMem ht']

theorem setIntegral_Ioi_shift (f : ℝ → ℝ) (c d : ℝ) :
    ∫ t in Ioi (d + c), f (t - d) = ∫ v in Ioi c, f v := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    indicator_Ioi_shift f c d, integral_sub_right_eq_self]

theorem integrableOn_Ioi_shift {f : ℝ → ℝ} {c : ℝ} (hf : IntegrableOn f (Ioi c)) (d : ℝ) :
    IntegrableOn (fun t => f (t - d)) (Ioi (d + c)) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, indicator_Ioi_shift f c d]
  rw [← integrable_indicator_iff measurableSet_Ioi] at hf
  exact hf.comp_sub_right d

theorem setIntegral_Iio_neg_eq {g : ℝ → ℝ} (heven : ∀ t, g (-t) = g t) (c : ℝ) :
    ∫ t in Iio (-c), g t = ∫ t in Ioi c, g t := by
  rw [← integral_Iic_eq_integral_Iio]
  have h := integral_comp_neg_Iic (-c) g
  rw [neg_neg] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Iic
  intro t _
  simp only [heven]

theorem integral_split {f : ℝ → ℝ} (hf : Integrable f) {c : ℝ} (hc : 0 ≤ c) :
    ∫ t, f t = (∫ t in Icc (-c) c, f t) + ((∫ t in Iio (-c), f t) + ∫ t in Ioi c, f t) := by
  rw [← integral_add_compl (measurableSet_Icc (a := -c) (b := c)) hf]
  have hcompl : (Icc (-c) c)ᶜ = Iio (-c) ∪ Ioi c := by
    ext t
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hdisj : Disjoint (Iio (-c)) (Ioi c) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    simp only [mem_Iio, mem_Ioi] at ht ht'
    linarith
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn]

/-! ## The tail integral -/

/-- For W ≥ 0 with W(t) ≤ e^{−(t−b)²/s²} for t ≥ b and A ≥ 0:
    ∫_{t > b+1} (A + (t−b)) W(t) dt ≤ (A+1)(s²/2) e^{−1/s²}. -/
theorem tail_integral_le {s b A : ℝ} (hs : 0 < s) (hA : 0 ≤ A) {W : ℝ → ℝ}
    (hdecay : ∀ t, b ≤ t → W t ≤ Real.exp (-((t - b) ^ 2) / s ^ 2))
    (hint : IntegrableOn (fun t => (A + (t - b)) * W t) (Ioi (b + 1))) :
    ∫ t in Ioi (b + 1), (A + (t - b)) * W t ≤ (A + 1) * (s ^ 2 / 2 * Real.exp (-1 / s ^ 2)) := by
  have hg : IntegrableOn (fun t => (A + 1) * ((t - b) * Real.exp (-((t - b) ^ 2) / s ^ 2)))
      (Ioi (b + 1)) :=
    (integrableOn_Ioi_shift (integrableOn_mul_exp hs) b).const_mul (A + 1)
  calc ∫ t in Ioi (b + 1), (A + (t - b)) * W t
      ≤ ∫ t in Ioi (b + 1), (A + 1) * ((t - b) * Real.exp (-((t - b) ^ 2) / s ^ 2)) := by
        apply setIntegral_mono_on hint hg measurableSet_Ioi
        intro t ht
        rw [mem_Ioi] at ht
        have hv : 1 ≤ t - b := by linarith
        have hW := hdecay t (by linarith)
        have hE := Real.exp_pos (-((t - b) ^ 2) / s ^ 2)
        calc (A + (t - b)) * W t ≤ (A + (t - b)) * Real.exp (-((t - b) ^ 2) / s ^ 2) :=
              mul_le_mul_of_nonneg_left hW (by linarith)
          _ ≤ (A + 1) * ((t - b) * Real.exp (-((t - b) ^ 2) / s ^ 2)) := by
              nlinarith [mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hv)) hE.le]
    _ = (A + 1) * ∫ t in Ioi (b + 1), (t - b) * Real.exp (-((t - b) ^ 2) / s ^ 2) :=
        integral_const_mul _ _
    _ = (A + 1) * (s ^ 2 / 2 * Real.exp (-1 / s ^ 2)) := by
        rw [setIntegral_Ioi_shift (fun v => v * Real.exp (-(v ^ 2) / s ^ 2)) 1 b,
          integral_Ioi_one_mul_exp hs]

/-- log(t+2) ≤ log(b+3) + (t − b) for t ≥ b + 1 ≥ 1. -/
theorem log_add_two_le {b t : ℝ} (hb : 0 ≤ b) (ht : b + 1 ≤ t) :
    Real.log (t + 2) ≤ Real.log (b + 3) + (t - b) := by
  have h1 : Real.log (t + 2) - Real.log (b + 3) = Real.log ((t + 2) / (b + 3)) := by
    rw [Real.log_div (by linarith) (by linarith)]
  have h2 : Real.log ((t + 2) / (b + 3)) ≤ (t + 2) / (b + 3) - 1 :=
    Real.log_le_sub_one_of_pos (by apply div_pos <;> linarith)
  have h3 : (t + 2) / (b + 3) - 1 = (t - b - 1) / (b + 3) := by field_simp; ring
  have h4 : (t - b - 1) / (b + 3) ≤ t - b - 1 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-! ## W_in: ∫ (log(|t|+2) + 6) W_in ≤ 14 log(T+2) ∫ W_in + 4 log(T+2) (lines 2001-2005) -/

theorem deltaSigma_le_one {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1) : deltaSigma σ ≤ 1 := by
  unfold deltaSigma
  have hlog : Real.log (1 / σ) ≤ 1 / σ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / σ by positivity); linarith
  have hsq : Real.sqrt (Real.log (1 / σ)) ≤ Real.sqrt (1 / σ) := Real.sqrt_le_sqrt hlog
  have h2 : σ * Real.sqrt (1 / σ) ≤ 1 := by
    have hs0 : 0 < Real.sqrt σ := Real.sqrt_pos.mpr h0
    have hs : Real.sqrt σ ≤ 1 := by
      have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_one] at this
    have hinv : Real.sqrt (1 / σ) = (Real.sqrt σ)⁻¹ := by
      rw [one_div, Real.sqrt_inv]
    rw [hinv, mul_inv_le_iff₀ hs0, one_mul]
    calc σ = Real.sqrt σ * Real.sqrt σ := (Real.mul_self_sqrt h0.le).symm
      _ ≤ Real.sqrt σ * 1 := by gcongr
      _ = Real.sqrt σ := mul_one _
  calc σ * Real.sqrt (Real.log (1 / σ)) ≤ σ * Real.sqrt (1 / σ) :=
        mul_le_mul_of_nonneg_left hsq h0.le
    _ ≤ 1 := h2

theorem deltaSigma_pos {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : 0 < deltaSigma σ := by
  unfold deltaSigma
  apply mul_pos h0
  apply Real.sqrt_pos.mpr
  apply Real.log_pos
  rw [lt_div_iff₀ h0]; linarith

theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

theorem log_add_two_ge_half {T : ℝ} (hT : 0 ≤ T) : (1 / 2 : ℝ) ≤ Real.log (T + 2) :=
  log_two_ge_half.trans (Real.log_le_log (by norm_num) (by linarith))

theorem log_add_four_le {T : ℝ} (hT : 0 ≤ T) : Real.log (T + 4) ≤ 2 * Real.log (T + 2) := by
  rw [show 2 * Real.log (T + 2) = Real.log ((T + 2) ^ 2) by rw [Real.log_pow]; norm_num]
  apply Real.log_le_log (by linarith)
  nlinarith

theorem Win_even (σ T δ t : ℝ) : Win σ T δ (-t) = Win σ T δ t := by
  rw [Win_eq_smooth, Win_eq_smooth]
  congr 1
  have := smooth_neg σ (-(T + δ)) (T + δ) t
  rwa [neg_neg] at this

/-- The pointwise decay of W_in: for t ≥ T + δ_σ, W_in(t) ≤ e^{−(t−T−δ_σ)²/σ²} (σ ≤ 1/2). -/
theorem Win_decay {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hT : 0 < T) {t : ℝ}
    (ht : T + deltaSigma σ ≤ t) :
    Win σ T (deltaSigma σ) t ≤ Real.exp (-((t - (T + deltaSigma σ)) ^ 2) / σ ^ 2) := by
  set δ := deltaSigma σ with hδ
  have hδ0 : 0 < δ := deltaSigma_pos hσ0 (by linarith)
  have hmass : 1 / 2 ≤ gaussMass σ δ := by
    have h1 := one_sub_gaussMass_le hσ0 hδ0.le
    rw [hδ, exp_neg_deltaSigma_sq hσ0 (by linarith)] at h1
    linarith
  rw [Win_eq_smooth, div_le_iff₀ (by linarith)]
  have h2 := smooth_le_tail_right hσ0 (a := -(T + δ)) (b := T + δ) (by linarith) ht
  have hE := Real.exp_pos (-((t - (T + δ)) ^ 2) / σ ^ 2)
  nlinarith

theorem Win_main_bound {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hT : 0 < T) :
    ∫ t, (Real.log (|t| + 2) + 6) * Win σ T (deltaSigma σ) t
      ≤ 14 * Real.log (T + 2) * (∫ t, Win σ T (deltaSigma σ) t) + 4 * Real.log (T + 2) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = deltaSigma σ := ⟨_, rfl⟩
  rw [← hδ]
  have hδ0 : 0 < δ := by rw [hδ]; exact deltaSigma_pos hσ0 (by linarith)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact deltaSigma_le_one hσ0 (by linarith)
  obtain ⟨b, hb⟩ : ∃ b, b = T + δ := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  set W := Win σ T δ with hW
  have hW0 : ∀ t, 0 ≤ W t := fun t => Win_nonneg hσ0 hT.le hδ0.le t
  have hWeven : ∀ t, W (-t) = W t := fun t => Win_even σ T δ t
  have hmass : 1 / 2 ≤ gaussMass σ δ := by
    have h1 := one_sub_gaussMass_le hσ0 hδ0.le
    rw [hδ, exp_neg_deltaSigma_sq hσ0 (by linarith), ← hδ] at h1
    linarith
  -- integrability
  have hsm : Integrable (smooth σ (-b) b) :=
    integrable_intervalConv (integrable_gaussR hσ0) (by linarith)
  have hWeq : W = fun t => (gaussMass σ δ)⁻¹ * smooth σ (-b) b t := by
    funext t; rw [hW, Win_eq_smooth, div_eq_inv_mul, hb]
  have hWint : Integrable W := by rw [hWeq]; exact hsm.const_mul _
  have hlogW : Integrable (fun t => Real.log (|t| + 2) * W t) := by
    have := (integrable_log_mul_smooth hσ0 (a := -b) (b := b) (by linarith)).const_mul
      (gaussMass σ δ)⁻¹
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only; rw [hWeq]; ring
  have hidW : Integrable (fun t => t * W t) := by
    have := (integrable_id_mul_smooth hσ0 (a := -b) (b := b) (by linarith)).const_mul
      (gaussMass σ δ)⁻¹
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only; rw [hWeq]; ring
  set f : ℝ → ℝ := fun t => (Real.log (|t| + 2) + 6) * W t with hf
  have hfint : Integrable f := by
    have : f = fun t => Real.log (|t| + 2) * W t + 6 * W t := by funext t; rw [hf]; ring
    rw [this]; exact hlogW.add (hWint.const_mul 6)
  have hfeven : ∀ t, f (-t) = f t := by intro t; rw [hf]; simp only [abs_neg, hWeven]
  have hf0 : ∀ t, 0 ≤ f t := fun t => mul_nonneg (by linarith [log_abs_add_two_nonneg t]) (hW0 t)
  obtain ⟨c, hc⟩ : ∃ c, c = b + 1 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  rw [integral_split hfint hc0, setIntegral_Iio_neg_eq hfeven c]
  -- the central part
  have hcent : ∫ t in Icc (-c) c, f t ≤ (Real.log (T + 4) + 6) * ∫ t, W t := by
    calc ∫ t in Icc (-c) c, f t ≤ ∫ t in Icc (-c) c, (Real.log (T + 4) + 6) * W t := by
          apply setIntegral_mono_on hfint.integrableOn (hWint.const_mul _).integrableOn
            measurableSet_Icc
          intro t ht
          rw [mem_Icc] at ht
          rw [hf]
          apply mul_le_mul_of_nonneg_right _ (hW0 t)
          have habs : |t| ≤ c := abs_le.mpr ⟨ht.1, ht.2⟩
          have : Real.log (|t| + 2) ≤ Real.log (T + 4) := by
            apply Real.log_le_log (by linarith [abs_nonneg t])
            linarith
          linarith
      _ = (Real.log (T + 4) + 6) * ∫ t in Icc (-c) c, W t := integral_const_mul _ _
      _ ≤ (Real.log (T + 4) + 6) * ∫ t, W t := by
          apply mul_le_mul_of_nonneg_left _
            (by linarith [Real.log_nonneg (show (1:ℝ) ≤ T + 4 by linarith)])
          exact setIntegral_le_integral hWint (Filter.Eventually.of_forall hW0)
  -- the tail
  set A := Real.log (b + 3) + 6 with hA
  have hA0 : 0 ≤ A := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ b + 3 by linarith); linarith
  have htail : ∫ t in Ioi c, f t ≤ (A + 1) * (σ ^ 2 / 2 * Real.exp (-1 / σ ^ 2)) := by
    have hint : IntegrableOn (fun t => (A + (t - b)) * W t) (Ioi c) := by
      have : (fun t => (A + (t - b)) * W t) = fun t => (A - b) * W t + t * W t := by
        funext t; ring
      rw [this]
      exact ((hWint.const_mul _).add hidW).integrableOn
    calc ∫ t in Ioi c, f t ≤ ∫ t in Ioi c, (A + (t - b)) * W t := by
          apply setIntegral_mono_on hfint.integrableOn hint measurableSet_Ioi
          intro t ht
          rw [mem_Ioi] at ht
          rw [hf]
          apply mul_le_mul_of_nonneg_right _ (hW0 t)
          have ht0 : 0 ≤ t := by linarith
          rw [abs_of_nonneg ht0]
          have := log_add_two_le hb0 (show b + 1 ≤ t by linarith)
          rw [hA]; linarith
      _ ≤ (A + 1) * (σ ^ 2 / 2 * Real.exp (-1 / σ ^ 2)) := by
          rw [hc]
          apply tail_integral_le hσ0 hA0 _ (hc ▸ hint)
          intro t ht
          rw [hW, hb]
          rw [hb] at ht
          rw [hδ] at ht ⊢
          exact Win_decay hσ0 hσ1 hT ht
  -- assemble
  have hlam := log_add_two_ge_half hT.le
  have hlog4 := log_add_four_le hT.le
  have hlogb : Real.log (b + 3) ≤ Real.log (T + 4) :=
    Real.log_le_log (by linarith) (by rw [hb]; linarith)
  have hσ2 : σ ^ 2 ≤ 1 / 4 := by nlinarith
  have hexp1 : Real.exp (-1 / σ ^ 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [div_le_iff₀ (by positivity)]; linarith
  have hE0 := Real.exp_pos (-1 / σ ^ 2)
  have hW0int : 0 ≤ ∫ t, W t := integral_nonneg hW0
  have htail' : (A + 1) * (σ ^ 2 / 2 * Real.exp (-1 / σ ^ 2)) ≤ (A + 1) / 8 := by
    have : σ ^ 2 / 2 * Real.exp (-1 / σ ^ 2) ≤ 1 / 8 := by nlinarith
    calc (A + 1) * (σ ^ 2 / 2 * Real.exp (-1 / σ ^ 2)) ≤ (A + 1) * (1 / 8) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = (A + 1) / 8 := by ring
  have h14 : (Real.log (T + 4) + 6) * ∫ t, W t ≤ 14 * Real.log (T + 2) * ∫ t, W t := by
    apply mul_le_mul_of_nonneg_right _ hW0int
    linarith
  have h4 : 2 * ((A + 1) / 8) ≤ 4 * Real.log (T + 2) := by
    rw [hA]; linarith
  linarith

/-! ## W_out: ∫ (log(|t|+2) + 6) W_out ≤ (log(T+3) + 8) ∫ W_out for σ ≤ 1/4 (lines 2017-2024) -/

/-- The pointwise decay of W_out: for t ≥ T + σ, W_out(t) ≤ e^{−(t−T−σ)²/(2σ)²}. -/
theorem Wout_decay {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) {t : ℝ} (ht : T + σ ≤ t) :
    Wout σ T t ≤ Real.exp (-((t - (T + σ)) ^ 2) / (2 * σ) ^ 2) := by
  rw [Wout_eq_smooth]
  have hs : 0 < 2 * σ := by positivity
  have h1 := smooth_le_tail_right hs (a := T) (b := T + σ) (by linarith) ht
  have h2 := smooth_le_tail_right hs (a := -(T + σ)) (b := -T) (by linarith) (t := t) (by linarith)
  have h3 : Real.exp (-((t - -T) ^ 2) / (2 * σ) ^ 2)
      ≤ Real.exp (-((t - (T + σ)) ^ 2) / (2 * σ) ^ 2) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  linarith

/-- W_out ≥ 1/(6√π) on [T, T+σ] (from `Wout_ge_window`, `window_ge_near`). -/
theorem Wout_ge_on_window {σ T t : ℝ} (hσ : 0 < σ) (ht : t ∈ Icc T (T + σ)) :
    (6 * Real.sqrt Real.pi)⁻¹ ≤ Wout σ T t := by
  obtain ⟨ht1, ht2⟩ : T ≤ t ∧ t ≤ T + σ := ht
  have h1 := Wout_ge_window (σ := σ) (T := T) (t := t) hσ
  have h2 := window_ge_near hσ (d := t - T) (by linarith) (by linarith)
  linarith

theorem Wout_main_bound {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 4) (hT : 0 < T) :
    ∫ t, (Real.log (|t| + 2) + 6) * Wout σ T t ≤ (Real.log (T + 3) + 8) * ∫ t, Wout σ T t := by
  set W := Wout σ T with hW
  have hW0 : ∀ t, 0 ≤ W t := fun t => Wout_nonneg hσ0.le t
  have hWeven : ∀ t, W (-t) = W t := fun t => Wout_even σ T t
  obtain ⟨b, hb⟩ : ∃ b, b = T + σ := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  have hs : 0 < 2 * σ := by positivity
  -- integrability
  have hWeq : W = fun t => smooth (2 * σ) T (T + σ) t + smooth (2 * σ) (-(T + σ)) (-T) t := by
    funext t; rw [hW, Wout_eq_smooth]
  have hWint : Integrable W := by
    rw [hWeq]
    exact (integrable_intervalConv (integrable_gaussR hs) (by linarith)).add
      (integrable_intervalConv (integrable_gaussR hs) (by linarith))
  have hlogW : Integrable (fun t => Real.log (|t| + 2) * W t) := by
    have := (integrable_log_mul_smooth hs (a := T) (b := T + σ) (by linarith)).add
      (integrable_log_mul_smooth hs (a := -(T + σ)) (b := -T) (by linarith))
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, hWeq]; ring
  have hidW : Integrable (fun t => t * W t) := by
    have := (integrable_id_mul_smooth hs (a := T) (b := T + σ) (by linarith)).add
      (integrable_id_mul_smooth hs (a := -(T + σ)) (b := -T) (by linarith))
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, hWeq]; ring
  set K := Real.log (T + 3) + 2 with hK
  set f : ℝ → ℝ := fun t => (Real.log (|t| + 2) - K) * W t with hf
  have hfint : Integrable f := by
    have : f = fun t => Real.log (|t| + 2) * W t - K * W t := by funext t; rw [hf]; ring
    rw [this]; exact hlogW.sub (hWint.const_mul K)
  have hfeven : ∀ t, f (-t) = f t := by intro t; rw [hf]; simp only [abs_neg, hWeven]
  -- the main claim: ∫ f ≤ 0
  obtain ⟨c, hc⟩ : ∃ c, c = b + 1 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hmain : ∫ t, f t ≤ 0 := by
    rw [integral_split hfint hc0, setIntegral_Iio_neg_eq hfeven c]
    -- central part: f ≤ −(3/2) W on [−c, c]
    have hcent : ∫ t in Icc (-c) c, f t ≤ -(3 / 2) * (σ * (6 * Real.sqrt Real.pi)⁻¹) := by
      have hlogσ : Real.log (T + σ + 3) ≤ Real.log (T + 3) + 1 / 2 := by
        have h1 : Real.log (T + σ + 3) - Real.log (T + 3) = Real.log ((T + σ + 3) / (T + 3)) := by
          rw [Real.log_div (by linarith) (by linarith)]
        have h2 : Real.log ((T + σ + 3) / (T + 3)) ≤ (T + σ + 3) / (T + 3) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h3 : (T + σ + 3) / (T + 3) - 1 = σ / (T + 3) := by field_simp; ring
        have h4 : σ / (T + 3) ≤ σ := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        linarith
      calc ∫ t in Icc (-c) c, f t ≤ ∫ t in Icc (-c) c, -(3 / 2) * W t := by
            apply setIntegral_mono_on hfint.integrableOn (hWint.const_mul _).integrableOn
              measurableSet_Icc
            intro t ht
            rw [mem_Icc] at ht
            rw [hf]
            apply mul_le_mul_of_nonneg_right _ (hW0 t)
            have habs : |t| ≤ c := abs_le.mpr ⟨ht.1, ht.2⟩
            have : Real.log (|t| + 2) ≤ Real.log (T + σ + 3) := by
              apply Real.log_le_log (by linarith [abs_nonneg t])
              rw [hc, hb] at habs; linarith
            rw [hK]; linarith
        _ = -(3 / 2) * ∫ t in Icc (-c) c, W t := integral_const_mul _ _
        _ ≤ -(3 / 2) * (σ * (6 * Real.sqrt Real.pi)⁻¹) := by
            apply mul_le_mul_of_nonpos_left _ (by norm_num)
            calc σ * (6 * Real.sqrt Real.pi)⁻¹
                = ∫ t in Icc T (T + σ), (6 * Real.sqrt Real.pi)⁻¹ := by
                  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
                    ENNReal.toReal_ofReal (by linarith)]
                  ring
              _ ≤ ∫ t in Icc T (T + σ), W t := by
                  apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
                    hWint.integrableOn measurableSet_Icc
                  intro t ht
                  exact Wout_ge_on_window hσ0 ht
              _ ≤ ∫ t in Icc (-c) c, W t := by
                  apply setIntegral_mono_set hWint.integrableOn (Filter.Eventually.of_forall hW0)
                  apply Filter.Eventually.of_forall
                  intro t ht
                  obtain ⟨ht1, ht2⟩ : T ≤ t ∧ t ≤ T + σ := ht
                  change -c ≤ t ∧ t ≤ c
                  rw [hc, hb]
                  constructor <;> linarith
    -- tail
    have htail : ∫ t in Ioi c, f t ≤ (0 + 1) * ((2 * σ) ^ 2 / 2 * Real.exp (-1 / (2 * σ) ^ 2)) := by
      have hint : IntegrableOn (fun t => (0 + (t - b)) * W t) (Ioi c) := by
        have : (fun t => (0 + (t - b)) * W t) = fun t => (-b) * W t + t * W t := by
          funext t; ring
        rw [this]
        exact ((hWint.const_mul _).add hidW).integrableOn
      calc ∫ t in Ioi c, f t ≤ ∫ t in Ioi c, (0 + (t - b)) * W t := by
            apply setIntegral_mono_on hfint.integrableOn hint measurableSet_Ioi
            intro t ht
            rw [mem_Ioi] at ht
            rw [hf]
            apply mul_le_mul_of_nonneg_right _ (hW0 t)
            have ht0 : 0 ≤ t := by linarith
            rw [abs_of_nonneg ht0]
            have h1 : Real.log (t + 2) - Real.log (T + 3) = Real.log ((t + 2) / (T + 3)) := by
              rw [Real.log_div (by linarith) (by linarith)]
            have h2 : Real.log ((t + 2) / (T + 3)) ≤ (t + 2) / (T + 3) - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
            have h3 : (t + 2) / (T + 3) - 1 = (t - T - 1) / (T + 3) := by field_simp; ring
            have h4 : (t - T - 1) / (T + 3) ≤ t - T - 1 := by
              rw [div_le_iff₀ (by linarith)]; nlinarith
            rw [hK, hc, hb] at *; linarith
        _ ≤ (0 + 1) * ((2 * σ) ^ 2 / 2 * Real.exp (-1 / (2 * σ) ^ 2)) := by
            rw [hc]
            apply tail_integral_le hs le_rfl _ (hc ▸ hint)
            intro t ht
            rw [hW, hb]
            rw [hb] at ht
            exact Wout_decay hσ0 hT ht
    -- numerics: 4σ² e^{−1/(4σ²)} ≤ σ/(4√π) for σ ≤ 1/4
    have hπ4 : Real.sqrt Real.pi ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_d2])
    have hπ0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hexp : Real.exp (-1 / (2 * σ) ^ 2) ≤ 1 / 16 := by
      have h1 : -1 / (2 * σ) ^ 2 ≤ -4 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h2 : Real.exp (-4) ≤ 1 / 16 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        norm_num
        have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h4]
        have := Real.exp_one_gt_d9
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith
        have h16 : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
        norm_num at h16
        linarith
      exact (Real.exp_le_exp.mpr h1).trans h2
    have hnum : 2 * ((0 + 1) * ((2 * σ) ^ 2 / 2 * Real.exp (-1 / (2 * σ) ^ 2)))
        ≤ 3 / 2 * (σ * (6 * Real.sqrt Real.pi)⁻¹) := by
      have hinv : (6 * Real.sqrt Real.pi)⁻¹ ≥ 1 / 12 := by
        rw [ge_iff_le, one_div, inv_le_inv₀ (by norm_num) (by positivity)]
        linarith
      have hE0 := Real.exp_pos (-1 / (2 * σ) ^ 2)
      have hσ2 : σ ^ 2 ≤ σ / 4 := by nlinarith
      have hprod : σ ^ 2 * Real.exp (-1 / (2 * σ) ^ 2) ≤ (σ / 4) * (1 / 16) :=
        mul_le_mul hσ2 hexp hE0.le (by positivity)
      have hR : σ * (1 / 12) ≤ σ * (6 * Real.sqrt Real.pi)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hσ0.le
      have e1 : 2 * ((0 + 1) * ((2 * σ) ^ 2 / 2 * Real.exp (-1 / (2 * σ) ^ 2)))
          = 4 * (σ ^ 2 * Real.exp (-1 / (2 * σ) ^ 2)) := by ring
      rw [e1]
      linarith
    linarith
  -- conclude
  have hsplit : ∫ t, (Real.log (|t| + 2) + 6) * W t
      = (∫ t, f t) + (Real.log (T + 3) + 8) * ∫ t, W t := by
    rw [← integral_const_mul, ← integral_add hfint (hWint.const_mul _)]
    congr 1; funext t; rw [hf, hK]; ring
  rw [hsplit]
  linarith

/-! ## Exported integrability facts -/

theorem integrable_Win {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 0 < T) :
    Integrable (Win σ T (deltaSigma σ)) := by
  have hδ0 : 0 < deltaSigma σ := deltaSigma_pos hσ0 hσ1
  have hWeq : Win σ T (deltaSigma σ) = fun t =>
      (gaussMass σ (deltaSigma σ))⁻¹ * smooth σ (-(T + deltaSigma σ)) (T + deltaSigma σ) t := by
    funext t; rw [Win_eq_smooth, div_eq_inv_mul]
  rw [hWeq]
  exact (integrable_intervalConv (integrable_gaussR hσ0) (by linarith)).const_mul _

theorem integrable_log_mul_Win {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 0 < T) :
    Integrable (fun t => Real.log (|t| + 2) * Win σ T (deltaSigma σ) t) := by
  have hδ0 : 0 < deltaSigma σ := deltaSigma_pos hσ0 hσ1
  have := (integrable_log_mul_smooth hσ0 (a := -(T + deltaSigma σ)) (b := T + deltaSigma σ)
    (by linarith)).const_mul (gaussMass σ (deltaSigma σ))⁻¹
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Win_eq_smooth]; ring

theorem integrable_Wout {σ T : ℝ} (hσ0 : 0 < σ) : Integrable (Wout σ T) := by
  have hs : 0 < 2 * σ := by positivity
  have hWeq : Wout σ T
      = fun t => smooth (2 * σ) T (T + σ) t + smooth (2 * σ) (-(T + σ)) (-T) t := by
    funext t; rw [Wout_eq_smooth]
  rw [hWeq]
  exact (integrable_intervalConv (integrable_gaussR hs) (by linarith)).add
    (integrable_intervalConv (integrable_gaussR hs) (by linarith))

theorem integrable_log_mul_Wout {σ T : ℝ} (hσ0 : 0 < σ) :
    Integrable (fun t => Real.log (|t| + 2) * Wout σ T t) := by
  have hs : 0 < 2 * σ := by positivity
  have := (integrable_log_mul_smooth hs (a := T) (b := T + σ) (by linarith)).add
    (integrable_log_mul_smooth hs (a := -(T + σ)) (b := -T) (by linarith))
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply, Wout_eq_smooth]; ring

end ZetaGap.Paper1
