/-
  ZetaGap/Paper1/S5Stirling.lean -- Stirling's formula for |Γ(a+iy)| in the
  two-sided form Section 5 needs (milestone M5a; the input "Stirling's formula
  in the forms log Γ(z) = (z−1/2)log z − z + ½log 2π + O(1/|z|)" of lines
  1512-1515, here derived from the vendored digamma asymptotics):

    c (1+|y|)^{a−1/2} e^{−π|y|/2} ≤ |Γ(a+iy)| ≤ C (1+|y|)^{a−1/2} e^{−π|y|/2}

  uniformly for a in a compact interval [a₀, a₁] ⊂ (0, ∞) and all real y
  (`exists_Gamma_two_sided`). In the Stirling range |y| ≥ 1 the constants are
  explicit (`norm_Gamma_stirling`): Γ(a+iy) = Γ(1/2+iy) exp ∫₀¹ (a−1/2) ψ(w(v)) dv
  along the horizontal segment w(v) = 1/2 + v(a−1/2) + iy (M4c's
  `Gamma_add_eq_exp_integral`), |Γ(1/2+iy)|² = π/cosh πy (M4b), and
  |ψ(w) − log w| ≤ 7/(2|Im w|) (Lemma 3.6(a), M4b) with log|w| − log|y| ≤
  (Re w)²/(2y²) give Re ∫ = (a−1/2) log|y| + O(|a−1/2|). For |y| ≤ 1 the bounds
  are the compactness of [a₀,a₁] × [−1,1] (constants existential).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.
-/
import ZetaGap.Paper1.KernelRatioBound
import ZetaGap.Paper1.S5Defs

open Complex MeasureTheory Set

namespace ZetaGap.Paper1

/-! ## Elementary rpow comparisons -/

/-- r^e ≤ M^{e₀} when r, r⁻¹ ≤ M (M ≥ 1) and |e| ≤ e₀. -/
theorem rpow_le_of_le_of_inv_le {r M e e₀ : ℝ} (hr : 0 < r) (hM : 1 ≤ M) (h1 : r ≤ M)
    (h2 : r⁻¹ ≤ M) (he : |e| ≤ e₀) : r ^ e ≤ M ^ e₀ := by
  have he' := abs_le.mp he
  rcases le_or_gt 0 e with h | h
  · calc r ^ e ≤ M ^ e := Real.rpow_le_rpow hr.le h1 h
      _ ≤ M ^ e₀ := Real.rpow_le_rpow_of_exponent_le hM (by rw [abs_of_nonneg h] at he; exact he)
  · have : r ^ e = r⁻¹ ^ (-e) := by
      rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg]
    rw [this]
    calc r⁻¹ ^ (-e) ≤ M ^ (-e) := Real.rpow_le_rpow (inv_pos.mpr hr).le h2 (by linarith)
      _ ≤ M ^ e₀ := Real.rpow_le_rpow_of_exponent_le hM (by linarith)

/-- For r ≥ 1: 2^{−|e|} (1+r)^e ≤ r^e ≤ 2^{|e|} (1+r)^e. -/
theorem rpow_one_add_comm {r : ℝ} (hr : 1 ≤ r) (e : ℝ) :
    (2 : ℝ) ^ (-|e|) * (1 + r) ^ e ≤ r ^ e ∧ r ^ e ≤ (2 : ℝ) ^ |e| * (1 + r) ^ e := by
  have hr0 : 0 < r := by linarith
  have h1r : 0 < 1 + r := by linarith
  have hq : 0 < r / (1 + r) := by positivity
  have hq1 : r / (1 + r) ≤ 2 := by
    rw [div_le_iff₀ h1r]; linarith
  have hq2 : (r / (1 + r))⁻¹ ≤ 2 := by
    rw [inv_div, div_le_iff₀ hr0]; linarith
  have hsplit : r ^ e = (1 + r) ^ e * (r / (1 + r)) ^ e := by
    rw [← Real.mul_rpow h1r.le hq.le]; congr 1; field_simp
  have hsplit' : (1 + r) ^ e = r ^ e * ((1 + r) / r) ^ e := by
    rw [← Real.mul_rpow hr0.le (by positivity)]; congr 1; field_simp
  have hp2 : (0 : ℝ) < 2 ^ |e| := by positivity
  constructor
  · -- (1+r)^e ≤ 2^{|e|} r^e
    have hb : ((1 + r) / r) ^ e ≤ (2 : ℝ) ^ |e| := by
      refine rpow_le_of_le_of_inv_le (by positivity) (by norm_num) ?_ ?_ le_rfl
      · rw [div_le_iff₀ hr0]; linarith
      · rw [inv_div]; exact hq1
    have : (1 + r) ^ e ≤ (2 : ℝ) ^ |e| * r ^ e := by
      rw [hsplit']
      calc r ^ e * ((1 + r) / r) ^ e ≤ r ^ e * 2 ^ |e| :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := mul_comm _ _
    rw [Real.rpow_neg (by norm_num)]
    rw [inv_mul_le_iff₀ hp2]
    exact this
  · rw [hsplit]
    have hb : (r / (1 + r)) ^ e ≤ (2 : ℝ) ^ |e| :=
      rpow_le_of_le_of_inv_le hq (by norm_num) hq1 hq2 le_rfl
    calc (1 + r) ^ e * (r / (1 + r)) ^ e ≤ (1 + r) ^ e * 2 ^ |e| :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := mul_comm _ _

/-- For 0 ≤ r ≤ 1: 2^{−|e|} ≤ (1+r)^e ≤ 2^{|e|}. -/
theorem rpow_one_add_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (e : ℝ) :
    (2 : ℝ) ^ (-|e|) ≤ (1 + r) ^ e ∧ (1 + r) ^ e ≤ (2 : ℝ) ^ |e| := by
  have h1 : (1 : ℝ) ≤ 1 + r := by linarith
  have h2 : 1 + r ≤ 2 := by linarith
  have hinv : (1 + r)⁻¹ ≤ 2 := by
    calc (1 + r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      _ ≤ 2 := by norm_num
  constructor
  · have := rpow_le_of_le_of_inv_le (r := 1 + r) (M := 2) (e := -e) (e₀ := |e|) (by linarith)
      (by norm_num) h2 hinv (by rw [abs_neg])
    rw [Real.rpow_neg (by norm_num)]
    rw [Real.rpow_neg (by linarith)] at this
    have hp : (0 : ℝ) < (1 + r) ^ e := by positivity
    have hp2 : (0 : ℝ) < 2 ^ |e| := by positivity
    rw [inv_le_comm₀ hp hp2] at this
    exact this
  · exact rpow_le_of_le_of_inv_le (by linarith) (by norm_num) h2 hinv le_rfl

/-! ## |Γ(1/2 + iy)| -/

/-- e^{|x|}/2 ≤ cosh x ≤ e^{|x|}. -/
theorem cosh_bounds (x : ℝ) :
    Real.exp |x| / 2 ≤ Real.cosh x ∧ Real.cosh x ≤ Real.exp |x| := by
  constructor
  · have := exp_abs_le_two_mul_cosh x; linarith
  · rw [Real.cosh_eq]
    have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
    linarith

/-- √π e^{−π|y|/2} ≤ |Γ(1/2+iy)| ≤ √(2π) e^{−π|y|/2}. -/
theorem norm_Gamma_half_bounds (y : ℝ) :
    Real.sqrt Real.pi * Real.exp (-(Real.pi * |y|) / 2) ≤
        ‖Complex.Gamma (1 / 2 + (y : ℂ) * I)‖ ∧
      ‖Complex.Gamma (1 / 2 + (y : ℂ) * I)‖ ≤
        Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |y|) / 2) := by
  have hsq := norm_Gamma_half_sq y
  have hπ := Real.pi_pos
  obtain ⟨hc1, hc2⟩ := cosh_bounds (Real.pi * y)
  rw [abs_mul, abs_of_pos hπ] at hc1 hc2
  have hcosh := Real.cosh_pos (Real.pi * y)
  have hexp : Real.exp (-(Real.pi * |y|) / 2) ^ 2 = Real.exp (-(Real.pi * |y|)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hE : Real.exp (-(Real.pi * |y|)) = (Real.exp (Real.pi * |y|))⁻¹ := Real.exp_neg _
  constructor
  · rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, hsq, mul_pow,
      Real.sq_sqrt hπ.le, hexp, hE]
    rw [le_div_iff₀ hcosh]
    calc Real.pi * (Real.exp (Real.pi * |y|))⁻¹ * Real.cosh (Real.pi * y)
        ≤ Real.pi * (Real.exp (Real.pi * |y|))⁻¹ * Real.exp (Real.pi * |y|) := by gcongr
      _ = Real.pi := by field_simp
  · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, hsq, mul_pow,
      Real.sq_sqrt (by positivity), hexp, hE]
    rw [div_le_iff₀ hcosh]
    calc Real.pi = 2 * Real.pi * (Real.exp (Real.pi * |y|))⁻¹ * (Real.exp (Real.pi * |y|) / 2) := by
          field_simp
      _ ≤ 2 * Real.pi * (Real.exp (Real.pi * |y|))⁻¹ * Real.cosh (Real.pi * y) := by gcongr

/-! ## The horizontal digamma integral -/

/-- The constant of the Stirling range: K₁(a₁) = 7/2 + (a₁+1/2)²/2 + π. -/
noncomputable def stirlingK (a₁ : ℝ) : ℝ := 7 / 2 + (a₁ + 1 / 2) ^ 2 / 2 + Real.pi

theorem stirlingK_pos (a₁ : ℝ) : 0 < stirlingK a₁ := by
  unfold stirlingK; positivity

/-- The pointwise bound on the segment: for w = 1/2 + v(a−1/2) + iy with 0 ≤ v ≤ 1, 0 < a ≤ a₁,
    |y| ≥ 1: ‖ψ(w) − log|y|‖ ≤ K₁(a₁). -/
theorem norm_digamma_sub_log_abs_le {a a₁ : ℝ} (ha : 0 < a) (ha₁ : a ≤ a₁) {y : ℝ} (hy : 1 ≤ |y|)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ‖Complex.digamma ((1 / 2 + (y : ℂ) * I) + (v : ℂ) * ((a - 1 / 2 : ℝ) : ℂ)) -
        (Real.log |y| : ℂ)‖ ≤ stirlingK a₁ := by
  set w : ℂ := (1 / 2 + (y : ℂ) * I) + (v : ℂ) * ((a - 1 / 2 : ℝ) : ℂ) with hw
  have hwre : w.re = 1 / 2 + v * (a - 1 / 2) := by simp [hw]
  have hwim : w.im = y := by simp [hw]
  have hre_pos : 0 < w.re := by
    rw [hwre]
    nlinarith [mul_nonneg hv0 ha.le, mul_nonneg (sub_nonneg.mpr hv1) (by norm_num : (0:ℝ) ≤ 1/2)]
  have hre_le : w.re ≤ a₁ + 1 / 2 := by
    rw [hwre]
    have : v * (a - 1 / 2) ≤ a₁ := by
      rcases le_or_gt (1 / 2) a with h | h
      · calc v * (a - 1 / 2) ≤ 1 * (a - 1 / 2) := by gcongr
          _ ≤ a₁ := by linarith
      · calc v * (a - 1 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv0 (by linarith)
          _ ≤ a₁ := by linarith
    linarith
  have hy0 : 0 < |y| := by linarith
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hwim; simp at hwim; rw [← hwim] at hy; simp at hy; linarith
  -- ψ(w) − log|y| = (ψ(w) − log w) + (log w − log|y|)
  have h1 : ‖Complex.digamma w - Complex.log w‖ ≤ 7 / (2 * |y|) := by
    have := norm_digamma_sub_log_le hre_pos (by rw [hwim]; exact hy)
    rwa [hwim] at this
  have h1' : 7 / (2 * |y|) ≤ 7 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- ‖log w − log|y|‖ ≤ |log‖w‖ − log|y|| + |arg w|
  have hnw : |y| ≤ ‖w‖ := by rw [← hwim]; exact abs_im_le_norm w
  have hnw_pos : 0 < ‖w‖ := lt_of_lt_of_le hy0 hnw
  have hlog_nonneg : 0 ≤ Real.log ‖w‖ - Real.log |y| := by
    rw [sub_nonneg]; exact Real.log_le_log hy0 hnw
  have hlog_le : Real.log ‖w‖ - Real.log |y| ≤ (a₁ + 1 / 2) ^ 2 / 2 := by
    -- log‖w‖ − log|y| = (1/2) log(‖w‖²/y²) ≤ (1/2)(‖w‖²/y² − 1) = (Re w)²/(2y²)
    have hsq : ‖w‖ ^ 2 = w.re ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hwim]; ring
    have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
    have hdiv : Real.log ‖w‖ - Real.log |y| = Real.log (‖w‖ ^ 2 / |y| ^ 2) / 2 := by
      rw [Real.log_div (pow_ne_zero 2 hnw_pos.ne') (pow_ne_zero 2 hy0.ne'), Real.log_pow,
        Real.log_pow]
      push_cast; ring
    rw [hdiv]
    have hq : 0 < ‖w‖ ^ 2 / |y| ^ 2 := by positivity
    have := Real.log_le_sub_one_of_pos hq
    have hbound : ‖w‖ ^ 2 / |y| ^ 2 - 1 ≤ (a₁ + 1 / 2) ^ 2 := by
      have hy2pos : 0 < y ^ 2 := by rw [← hy2]; positivity
      rw [hsq, hy2, div_sub_one hy2pos.ne', div_le_iff₀ hy2pos]
      have h1y : 1 ≤ y ^ 2 := by rw [← hy2]; nlinarith
      have hre2 : w.re ^ 2 ≤ (a₁ + 1 / 2) ^ 2 := by
        exact pow_le_pow_left₀ hre_pos.le hre_le 2
      nlinarith [sq_nonneg (a₁ + 1 / 2)]
    linarith
  have h2 : ‖Complex.log w - (Real.log |y| : ℂ)‖ ≤ (a₁ + 1 / 2) ^ 2 / 2 + Real.pi := by
    have hre : (Complex.log w - (Real.log |y| : ℂ)).re = Real.log ‖w‖ - Real.log |y| := by
      simp [Complex.log_re]
    have him : (Complex.log w - (Real.log |y| : ℂ)).im = Complex.arg w := by
      simp [Complex.log_im]
    calc ‖Complex.log w - (Real.log |y| : ℂ)‖
        ≤ |(Complex.log w - (Real.log |y| : ℂ)).re| + |(Complex.log w - (Real.log |y| : ℂ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = abs (Real.log ‖w‖ - Real.log |y|) + |Complex.arg w| := by rw [hre, him]
      _ ≤ (a₁ + 1 / 2) ^ 2 / 2 + Real.pi := by
          rw [abs_of_nonneg hlog_nonneg]
          linarith [Complex.abs_arg_le_pi w]
  calc ‖Complex.digamma w - (Real.log |y| : ℂ)‖
      = ‖(Complex.digamma w - Complex.log w) + (Complex.log w - (Real.log |y| : ℂ))‖ := by
        congr 1; ring
    _ ≤ ‖Complex.digamma w - Complex.log w‖ + ‖Complex.log w - (Real.log |y| : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ 7 / 2 + ((a₁ + 1 / 2) ^ 2 / 2 + Real.pi) := by linarith
    _ = stirlingK a₁ := by unfold stirlingK; ring

/-- Γ(a+iy) = Γ(1/2+iy) exp ∫₀¹ (a−1/2) ψ(1/2+iy + v(a−1/2)) dv, for a > 0. -/
theorem Gamma_eq_Gamma_half_mul_exp {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Complex.Gamma ((a : ℂ) + (y : ℂ) * I) = Complex.Gamma (1 / 2 + (y : ℂ) * I) *
      Complex.exp (∫ v in (0 : ℝ)..1, ((a - 1 / 2 : ℝ) : ℂ) *
        Complex.digamma ((1 / 2 + (y : ℂ) * I) + (v : ℂ) * ((a - 1 / 2 : ℝ) : ℂ))) := by
  have h := Gamma_add_eq_exp_integral (1 / 2 + (y : ℂ) * I) ((a - 1 / 2 : ℝ) : ℂ) (by
    intro v hv
    show 0 < ((1 / 2 + (y : ℂ) * I) + (v : ℂ) * ((a - 1 / 2 : ℝ) : ℂ)).re
    simp only [add_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero]
    nlinarith [mul_nonneg hv.1 ha.le, mul_nonneg (sub_nonneg.mpr hv.2) (by norm_num : (0:ℝ) ≤ 1/2)])
  rw [show (1 / 2 + (y : ℂ) * I) + ((a - 1 / 2 : ℝ) : ℂ) = (a : ℂ) + (y : ℂ) * I by
    push_cast; ring] at h
  exact h

/-- **Stirling's bound in the range |y| ≥ 1**: for 0 < a ≤ a₁ and |y| ≥ 1,
    √π e^{−|a−1/2|K₁} |y|^{a−1/2} e^{−π|y|/2} ≤ |Γ(a+iy)| ≤ √(2π) e^{|a−1/2|K₁} |y|^{a−1/2} e^{−π|y|/2},
    K₁ = K₁(a₁). -/
theorem norm_Gamma_stirling {a a₁ : ℝ} (ha : 0 < a) (ha₁ : a ≤ a₁) {y : ℝ} (hy : 1 ≤ |y|) :
    Real.sqrt Real.pi * Real.exp (-(|a - 1 / 2| * stirlingK a₁)) * |y| ^ (a - 1 / 2) *
        Real.exp (-(Real.pi * |y|) / 2) ≤ ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * I)‖ ∧
      ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * I)‖ ≤
        Real.sqrt (2 * Real.pi) * Real.exp (|a - 1 / 2| * stirlingK a₁) * |y| ^ (a - 1 / 2) *
          Real.exp (-(Real.pi * |y|) / 2) := by
  have hy0 : 0 < |y| := by linarith
  set δ : ℂ := ((a - 1 / 2 : ℝ) : ℂ) with hδ
  set w : ℝ → ℂ := fun v => (1 / 2 + (y : ℂ) * I) + (v : ℂ) * δ with hw
  set J : ℂ := ∫ v in (0 : ℝ)..1, δ * Complex.digamma (w v) with hJ
  have hΓ : Complex.Gamma ((a : ℂ) + (y : ℂ) * I) = Complex.Gamma (1 / 2 + (y : ℂ) * I) *
      Complex.exp J := Gamma_eq_Gamma_half_mul_exp ha y
  -- J = (a−1/2) log|y| + ∫ δ (ψ(w v) − log|y|)
  have hcont : ContinuousOn (fun v : ℝ => δ * Complex.digamma (w v)) (Set.uIcc (0 : ℝ) 1) := by
    refine (continuousOn_segDigamma (1 / 2 + (y : ℂ) * I) δ).mono ?_
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    show 0 < ((1 / 2 + (y : ℂ) * I) + (v : ℂ) * δ).re
    simp only [hδ, add_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_self, add_zero]
    nlinarith [mul_nonneg hv.1 ha.le, mul_nonneg (sub_nonneg.mpr hv.2) (by norm_num : (0:ℝ) ≤ 1/2)]
  have hJsplit : J = δ * (Real.log |y| : ℂ) +
      ∫ v in (0 : ℝ)..1, δ * (Complex.digamma (w v) - (Real.log |y| : ℂ)) := by
    have hint1 : IntervalIntegrable (fun v : ℝ => δ * Complex.digamma (w v)) volume 0 1 :=
      hcont.intervalIntegrable
    have hint2 : IntervalIntegrable (fun _ : ℝ => δ * (Real.log |y| : ℂ)) volume 0 1 :=
      intervalIntegrable_const
    have : (fun v : ℝ => δ * (Complex.digamma (w v) - (Real.log |y| : ℂ))) =
        fun v => δ * Complex.digamma (w v) - δ * (Real.log |y| : ℂ) := by
      funext v; ring
    rw [this, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const]
    simp [hJ]
  have hErr : ‖∫ v in (0 : ℝ)..1, δ * (Complex.digamma (w v) - (Real.log |y| : ℂ))‖ ≤
      |a - 1 / 2| * stirlingK a₁ := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun v : ℝ => δ * (Complex.digamma (w v) - (Real.log |y| : ℂ)))
      (C := |a - 1 / 2| * stirlingK a₁) (fun v hv => by
        rw [Set.uIoc_of_le zero_le_one] at hv
        rw [norm_mul, hδ, norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (norm_digamma_sub_log_abs_le ha ha₁ hy hv.1.le hv.2) (abs_nonneg _))
    simpa using this
  have hReJ : abs (J.re - (a - 1 / 2) * Real.log |y|) ≤ |a - 1 / 2| * stirlingK a₁ := by
    have hre : J.re = (a - 1 / 2) * Real.log |y| +
        (∫ v in (0 : ℝ)..1, δ * (Complex.digamma (w v) - (Real.log |y| : ℂ))).re := by
      rw [hJsplit, add_re, hδ, ← ofReal_mul, ofReal_re]
    rw [hre, add_sub_cancel_left]
    exact (abs_re_le_norm _).trans hErr
  obtain ⟨hR1, hR2⟩ := abs_le.mp hReJ
  -- |Γ(a+iy)| = |Γ(1/2+iy)| exp(Re J)
  rw [hΓ, norm_mul, norm_exp]
  obtain ⟨hH1, hH2⟩ := norm_Gamma_half_bounds y
  have hrpow : |y| ^ (a - 1 / 2) = Real.exp ((a - 1 / 2) * Real.log |y|) := by
    rw [Real.rpow_def_of_pos hy0]; congr 1; ring
  rw [hrpow]
  have hE1 : Real.exp (-(|a - 1 / 2| * stirlingK a₁)) * Real.exp ((a - 1 / 2) * Real.log |y|) ≤
      Real.exp J.re := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hE2 : Real.exp J.re ≤
      Real.exp (|a - 1 / 2| * stirlingK a₁) * Real.exp ((a - 1 / 2) * Real.log |y|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  constructor
  · calc Real.sqrt Real.pi * Real.exp (-(|a - 1 / 2| * stirlingK a₁)) *
          Real.exp ((a - 1 / 2) * Real.log |y|) * Real.exp (-(Real.pi * |y|) / 2)
        = (Real.sqrt Real.pi * Real.exp (-(Real.pi * |y|) / 2)) *
          (Real.exp (-(|a - 1 / 2| * stirlingK a₁)) * Real.exp ((a - 1 / 2) * Real.log |y|)) := by
          ring
      _ ≤ ‖Complex.Gamma (1 / 2 + (y : ℂ) * I)‖ * Real.exp J.re :=
          mul_le_mul hH1 hE1 (by positivity) (norm_nonneg _)
  · calc ‖Complex.Gamma (1 / 2 + (y : ℂ) * I)‖ * Real.exp J.re
        ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |y|) / 2)) *
          (Real.exp (|a - 1 / 2| * stirlingK a₁) * Real.exp ((a - 1 / 2) * Real.log |y|)) :=
          mul_le_mul hH2 hE2 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring

/-! ## The compact range |y| ≤ 1 -/

/-- Γ is bounded below in modulus on [a₀,a₁] × [−1,1], a₀ > 0. -/
theorem exists_Gamma_lower_compact {a₀ a₁ : ℝ} (h0 : 0 < a₀) :
    ∃ m : ℝ, 0 < m ∧ ∀ a y : ℝ, a₀ ≤ a → a ≤ a₁ → |y| ≤ 1 →
      m ≤ ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * I)‖ := by
  have hcont : ContinuousOn (fun z : ℂ => (Complex.Gamma z)⁻¹)
      ((Set.Icc a₀ a₁) ×ℂ (Set.Icc (-1 : ℝ) 1)) := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have hre : 0 < z.re := lt_of_lt_of_le h0 hz.1.1
    refine ContinuousAt.continuousWithinAt ?_
    exact (Complex.continuousAt_Gamma z (ne_neg_nat_of_re_pos' hre)).inv₀
      (Complex.Gamma_ne_zero_of_re_pos hre)
  obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨(max M 1)⁻¹, by positivity, fun a y ha1 ha2 hy => ?_⟩
  have hmem : ((a : ℂ) + (y : ℂ) * I) ∈ (Set.Icc a₀ a₁) ×ℂ (Set.Icc (-1 : ℝ) 1) := by
    rw [Complex.mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, zero_mul, mem_Icc]
    exact ⟨⟨ha1, ha2⟩, abs_le.mp hy⟩
  have h := hM _ hmem
  have hΓ : Complex.Gamma ((a : ℂ) + (y : ℂ) * I) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [norm_inv] at h
  have hpos : 0 < ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * I)‖ := norm_pos_iff.mpr hΓ
  have hM1 : 0 < max M 1 := by positivity
  rw [inv_le_comm₀ hM1 hpos]
  exact h.trans (le_max_left _ _)

/-! ## The two-sided bound -/

/-- **Two-sided Stirling for |Γ(a+iy)| on compact a-ranges**: for 0 < a₀ ≤ a₁ there are
    c, C > 0 with
      c (1+|y|)^{a−1/2} e^{−π|y|/2} ≤ |Γ(a+iy)| ≤ C (1+|y|)^{a−1/2} e^{−π|y|/2}
    for all a₀ ≤ a ≤ a₁ and real y. -/
theorem exists_Gamma_two_sided {a₀ a₁ : ℝ} (h0 : 0 < a₀) (h01 : a₀ ≤ a₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a y : ℝ, a₀ ≤ a → a ≤ a₁ →
      c * (1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) ≤
          ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * I)‖ ∧
        ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * I)‖ ≤
          C * (1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by
  obtain ⟨G, hG0, hG⟩ := exists_Gamma_bound_Icc (a₁ := a₁) h0
  obtain ⟨m, hm0, hm⟩ := exists_Gamma_lower_compact (a₁ := a₁) h0
  set e₀ : ℝ := a₁ + 1 / 2 with he₀
  have he₀0 : 0 < e₀ := by rw [he₀]; linarith
  have hK := stirlingK_pos a₁
  have hπ := Real.pi_pos
  -- constants
  set C₁ : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (e₀ * stirlingK a₁) * 2 ^ e₀ with hC₁
  set C₂ : ℝ := G * 2 ^ e₀ * Real.exp (Real.pi / 2) with hC₂
  set c₁ : ℝ := Real.sqrt Real.pi * Real.exp (-(e₀ * stirlingK a₁)) * 2 ^ (-e₀) with hc₁
  set c₂ : ℝ := m * 2 ^ (-e₀) with hc₂
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  refine ⟨min c₁ c₂, C₁ + C₂, lt_min hc₁0 hc₂0, by positivity, fun a y ha1 ha2 => ?_⟩
  have ha : 0 < a := lt_of_lt_of_le h0 ha1
  have hae : |a - 1 / 2| ≤ e₀ := by
    rw [abs_le, he₀]; constructor <;> linarith
  have hP : 0 < (1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by positivity
  have hP' : 0 < (1 + |y|) ^ (a - 1 / 2) := by positivity
  have h2e : (1 : ℝ) ≤ 2 ^ e₀ := Real.one_le_rpow (by norm_num) he₀0.le
  have h2e' : (2 : ℝ) ^ (-|a - 1 / 2|) ≥ 2 ^ (-e₀) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2e'' : (2 : ℝ) ^ |a - 1 / 2| ≤ 2 ^ e₀ :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hae
  rcases le_or_gt 1 |y| with hy | hy
  · -- Stirling range
    obtain ⟨hS1, hS2⟩ := norm_Gamma_stirling ha ha2 hy
    obtain ⟨hc1, hc2⟩ := rpow_one_add_comm hy (a - 1 / 2)
    have hexpK1 : Real.exp (-(e₀ * stirlingK a₁)) ≤ Real.exp (-(|a - 1 / 2| * stirlingK a₁)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexpK2 : Real.exp (|a - 1 / 2| * stirlingK a₁) ≤ Real.exp (e₀ * stirlingK a₁) :=
      Real.exp_le_exp.mpr (by nlinarith)
    constructor
    · calc min c₁ c₂ * (1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2)
          ≤ c₁ * (1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by
            gcongr; exact min_le_left _ _
        _ = Real.sqrt Real.pi * Real.exp (-(e₀ * stirlingK a₁)) *
            ((2 : ℝ) ^ (-e₀) * (1 + |y|) ^ (a - 1 / 2)) * Real.exp (-(Real.pi * |y|) / 2) := by
            rw [hc₁]; ring
        _ ≤ Real.sqrt Real.pi * Real.exp (-(|a - 1 / 2| * stirlingK a₁)) *
            |y| ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by
            gcongr
            calc (2 : ℝ) ^ (-e₀) * (1 + |y|) ^ (a - 1 / 2)
                ≤ (2 : ℝ) ^ (-|a - 1 / 2|) * (1 + |y|) ^ (a - 1 / 2) := by gcongr
              _ ≤ |y| ^ (a - 1 / 2) := hc1
        _ ≤ _ := hS1
    · calc ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * I)‖
          ≤ Real.sqrt (2 * Real.pi) * Real.exp (|a - 1 / 2| * stirlingK a₁) * |y| ^ (a - 1 / 2) *
            Real.exp (-(Real.pi * |y|) / 2) := hS2
        _ ≤ Real.sqrt (2 * Real.pi) * Real.exp (e₀ * stirlingK a₁) *
            ((2 : ℝ) ^ e₀ * (1 + |y|) ^ (a - 1 / 2)) * Real.exp (-(Real.pi * |y|) / 2) := by
            gcongr
            calc |y| ^ (a - 1 / 2) ≤ (2 : ℝ) ^ |a - 1 / 2| * (1 + |y|) ^ (a - 1 / 2) := hc2
              _ ≤ (2 : ℝ) ^ e₀ * (1 + |y|) ^ (a - 1 / 2) := by gcongr
        _ = C₁ * (1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by rw [hC₁]; ring
        _ ≤ (C₁ + C₂) * (1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by
            gcongr; linarith
  · -- compact range
    have hy' : |y| ≤ 1 := hy.le
    obtain ⟨hb1, hb2⟩ := rpow_one_add_bounds (abs_nonneg y) hy' (a - 1 / 2)
    have hexp1 : Real.exp (-(Real.pi / 2)) ≤ Real.exp (-(Real.pi * |y|) / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp2 : Real.exp (-(Real.pi * |y|) / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [abs_nonneg y]
    constructor
    · calc min c₁ c₂ * (1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2)
          ≤ c₂ * (1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by
            gcongr; exact min_le_right _ _
        _ ≤ c₂ * (2 : ℝ) ^ |a - 1 / 2| * 1 := by gcongr
        _ ≤ c₂ * (2 : ℝ) ^ e₀ * 1 := by gcongr
        _ = m := by rw [hc₂, mul_one, mul_assoc, Real.rpow_neg (by norm_num),
            inv_mul_cancel₀ (by positivity), mul_one]
        _ ≤ _ := hm a y ha1 ha2 hy'
    · have hΓ := norm_Gamma_le ha y
      have hGa := hG a ha1 ha2
      calc ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * I)‖ ≤ Real.Gamma a := hΓ
        _ ≤ G := hGa
        _ = G * (2 : ℝ) ^ e₀ * Real.exp (Real.pi / 2) *
            ((2 : ℝ) ^ (-e₀) * Real.exp (-(Real.pi / 2))) := by
            rw [Real.rpow_neg (by norm_num), Real.exp_neg]
            field_simp
        _ ≤ C₂ * ((1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2)) := by
            rw [hC₂]
            gcongr
            exact le_trans h2e' hb1
        _ = C₂ * (1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by ring
        _ ≤ (C₁ + C₂) * (1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by
            gcongr; linarith

end ZetaGap.Paper1
