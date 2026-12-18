/-
  ZetaGap/Paper1/KernelAnalytic.lean -- the analytic continuation of (eq:ibp) to 0 < Re z < 4
  (milestone M4d; paper lines 663-678):

      I_±^{(3)}(z) are analytic on Re z < 4 ("Both converge absolutely and are analytic
      there", line 665-667), and

      (1−z)(2−z)(3−z) Ŵ_+(z) = Γ(z)(2π)^{−z} [−e^{iπz/2} I_+^{(3)}(z) + e^{−iπz/2} I_−^{(3)}(z)]

  on 0 < Re z < 4 ("Starting from Proposition 3.4(b) and continuing analytically from
  0 < Re z < 1", lines 672-678; the paper states it for z ∉ {1, 2, 3} after dividing).

  The analyticity is differentiation under the integral sign (Mathlib's
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`) with the dominators
  |φ| a^{Re w₀ − 2δ}/δ on (0,∞) (from |log a| ≤ a^{−δ}/δ for 0 < a < 1) and
  |φ|((a⁻)^{Re w₀−2δ} + 2(a⁻)^{Re w₀} + (a⁻)^{Re w₀+2δ})/δ on (−∞,0) (from
  |log b| ≤ (b^{−δ} + b^{δ})/δ), δ = (Re w₀ + 1)/4, both integrable by KernelPhi.lean.
  The continuation is the identity theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`)
  on the convex strip {0 < Re z < 4}, both sides being analytic there and equal on
  {0 < Re z < 1} (KernelIBP.lean's `ibp_small`).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.KernelIBP
import ZetaGap.Paper1.KernelRatioBound

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Logarithm bounds -/

/-- −log a ≤ a^{−ε}/ε for 0 < a ≤ 1, ε > 0. -/
theorem neg_log_le_rpow_div {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hε : 0 < ε) :
    -Real.log a ≤ a ^ (-ε) / ε := by
  have h1 : Real.log (a ^ (-ε)) = -ε * Real.log a := Real.log_rpow ha (-ε)
  have h2 : Real.log (a ^ (-ε)) ≤ a ^ (-ε) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha _)
  have h3 : 0 ≤ a ^ (-ε) := (Real.rpow_pos_of_pos ha _).le
  have _ := ha1
  rw [le_div_iff₀ hε]
  nlinarith

/-- log b ≤ b^{ε}/ε for b ≥ 1, ε > 0. -/
theorem log_le_rpow_div {b ε : ℝ} (hb : 1 ≤ b) (hε : 0 < ε) : Real.log b ≤ b ^ ε / ε := by
  have hb0 : 0 < b := by linarith
  have h1 : Real.log (b ^ ε) = ε * Real.log b := Real.log_rpow hb0 ε
  have h2 : Real.log (b ^ ε) ≤ b ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hb0 _)
  have h3 : 0 ≤ b ^ ε := (Real.rpow_pos_of_pos hb0 _).le
  rw [le_div_iff₀ hε]
  nlinarith

/-- |log b| ≤ (b^{−ε} + b^{ε})/ε for b > 0, ε > 0. -/
theorem abs_log_le_rpow_add {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    |Real.log b| ≤ (b ^ (-ε) + b ^ ε) / ε := by
  have h3 : 0 ≤ b ^ (-ε) := (Real.rpow_pos_of_pos hb _).le
  have h4 : 0 ≤ b ^ ε := (Real.rpow_pos_of_pos hb _).le
  rcases le_or_gt b 1 with hb1 | hb1
  · have hl : Real.log b ≤ 0 := Real.log_nonpos hb.le hb1
    rw [abs_of_nonpos hl]
    calc -Real.log b ≤ b ^ (-ε) / ε := neg_log_le_rpow_div hb hb1 hε
      _ ≤ (b ^ (-ε) + b ^ ε) / ε := by gcongr; linarith
  · have hl : 0 ≤ Real.log b := Real.log_nonneg hb1.le
    rw [abs_of_nonneg hl]
    calc Real.log b ≤ b ^ ε / ε := log_le_rpow_div hb1.le hε
      _ ≤ (b ^ (-ε) + b ^ ε) / ε := by gcongr; linarith

/-- The real part of a point of the ball |w − w₀| < δ lies in (Re w₀ − δ, Re w₀ + δ). -/
theorem re_mem_of_mem_ball {w w₀ : ℂ} {δ : ℝ} (hw : w ∈ Metric.ball w₀ δ) :
    w₀.re - δ ≤ w.re ∧ w.re ≤ w₀.re + δ := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have := Complex.abs_re_le_norm (w - w₀)
  rw [Complex.sub_re] at this
  constructor <;> linarith [(abs_le.mp (this.trans hw.le)).1, (abs_le.mp (this.trans hw.le)).2]

/-! ## Analyticity of w ↦ ∫_0^∞ φ a^w and w ↦ ∫_{−∞}^0 φ (a⁻)^w on Re w > −1 (line 665-667) -/

theorem hasDerivAt_cpow_param {a : ℝ} (ha : 0 < a) (c : ℂ) (w : ℂ) :
    HasDerivAt (fun w : ℂ => c * ((a : ℝ) : ℂ) ^ w) (c * (((a : ℝ) : ℂ) ^ w * Complex.log a)) w := by
  have h := (hasDerivAt_id' w).const_cpow (c := ((a : ℝ) : ℂ))
    (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))
  rw [mul_one] at h
  exact h.const_mul c

/-- **Differentiability of I_+ in the exponent**: for continuous φ with |φ(u)| ≤ K e^{ku} D_σ(u)
    and Re w₀ > −1, w ↦ ∫_0^∞ φ(u) a(u)^w du is differentiable at w₀. -/
theorem hasDerivAt_Ip {σ : ℝ} (hσ0 : 0 < σ) {φ : ℝ → ℂ} (hφc : Continuous φ) {K k : ℝ} (hK : 0 ≤ K)
    (hφ : ∀ u, ‖φ u‖ ≤ K * (Real.exp (k * u) * Dsigma σ u)) {w₀ : ℂ} (hw : -1 < w₀.re) :
    HasDerivAt (fun w : ℂ => ∫ u in Ioi 0, φ u * ((aFun u : ℝ) : ℂ) ^ w)
      (∫ u in Ioi 0, φ u * (((aFun u : ℝ) : ℂ) ^ w₀ * Complex.log (aFun u))) w₀ := by
  set δ : ℝ := (w₀.re + 1) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set s₀ : ℝ := (w₀.re - 1) / 2 with hs₀def
  have hs₀ : -1 < s₀ := by rw [hs₀def]; linarith
  have hdom : Integrable (fun u => (1 / δ) * ‖φ u * ((aFun u : ℝ) : ℂ) ^ (s₀ : ℂ)‖)
      (volume.restrict (Ioi 0)) :=
    (integrableOn_Ioi_mul_aFun_cpow hσ0 hφc hK hφ (s := (s₀ : ℂ))
      (by rw [Complex.ofReal_re]; exact hs₀)).norm.const_mul (1 / δ)
  have hmeas_a := Complex.measurable_ofReal.comp continuous_aFun.measurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (x₀ := w₀) (s := Metric.ball w₀ δ)
    (F := fun (w : ℂ) (u : ℝ) => φ u * ((aFun u : ℝ) : ℂ) ^ w)
    (F' := fun (w : ℂ) (u : ℝ) => φ u * (((aFun u : ℝ) : ℂ) ^ w * Complex.log (aFun u)))
    (bound := fun u => (1 / δ) * ‖φ u * ((aFun u : ℝ) : ℂ) ^ (s₀ : ℂ)‖)
    (Metric.ball_mem_nhds w₀ hδ0)
    (Filter.Eventually.of_forall fun w =>
      (hφc.measurable.mul (measurable_aFun_cpow w)).aestronglyMeasurable)
    (integrableOn_Ioi_mul_aFun_cpow hσ0 hφc hK hφ hw)
    (hφc.measurable.mul ((measurable_aFun_cpow w₀).mul
      (Complex.measurable_log.comp hmeas_a))).aestronglyMeasurable
    ?_ hdom ?_
  · exact h.2
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun u hu w hw' => ?_
    have hu : 0 < u := hu
    have ha := aFun_pos_of_pos hu
    have ha1 := (aFun_lt_one u).le
    obtain ⟨hre1, _⟩ := re_mem_of_mem_ball hw'
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha,
      Complex.norm_cpow_eq_rpow_re_of_pos ha, ← Complex.ofReal_log ha.le, Complex.norm_real,
      Real.norm_eq_abs, Complex.ofReal_re]
    have hlog : |Real.log (aFun u)| ≤ aFun u ^ (-δ) / δ := by
      rw [abs_of_nonpos (Real.log_nonpos ha.le ha1)]
      exact neg_log_le_rpow_div ha ha1 hδ0
    have hpow : aFun u ^ w.re ≤ aFun u ^ (w₀.re - δ) :=
      Real.rpow_le_rpow_of_exponent_ge ha ha1 hre1
    have hprod : aFun u ^ (w₀.re - δ) * aFun u ^ (-δ) = aFun u ^ s₀ := by
      rw [← Real.rpow_add ha, hs₀def, hδ]; ring_nf
    have hφ0 := norm_nonneg (φ u)
    have hp0 : 0 ≤ aFun u ^ (w₀.re - δ) := (Real.rpow_pos_of_pos ha _).le
    calc ‖φ u‖ * (aFun u ^ w.re * |Real.log (aFun u)|)
        ≤ ‖φ u‖ * (aFun u ^ (w₀.re - δ) * (aFun u ^ (-δ) / δ)) := by gcongr
      _ = 1 / δ * (‖φ u‖ * aFun u ^ s₀) := by rw [← hprod]; field_simp
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun u hu w _ => ?_
    have hu : 0 < u := hu
    exact hasDerivAt_cpow_param (aFun_pos_of_pos hu) (φ u) w

/-- **Differentiability of I_− in the exponent**: for continuous φ with |φ(u)| ≤ K e^{ku} D_σ(u)
    and Re w₀ > −1, w ↦ ∫_{−∞}^0 φ(u) (−a(u))^w du is differentiable at w₀. -/
theorem hasDerivAt_Im {σ : ℝ} (hσ0 : 0 < σ) {φ : ℝ → ℂ} (hφc : Continuous φ) {K k : ℝ} (hK : 0 ≤ K)
    (hφ : ∀ u, ‖φ u‖ ≤ K * (Real.exp (k * u) * Dsigma σ u)) {w₀ : ℂ} (hw : -1 < w₀.re) :
    HasDerivAt (fun w : ℂ => ∫ u in Iic 0, φ u * ((-aFun u : ℝ) : ℂ) ^ w)
      (∫ u in Iic 0, φ u * (((-aFun u : ℝ) : ℂ) ^ w₀ * Complex.log ((-aFun u : ℝ) : ℂ))) w₀ := by
  set δ : ℝ := (w₀.re + 1) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set s₀ : ℝ := (w₀.re - 1) / 2 with hs₀def
  have hs₀ : -1 < s₀ := by rw [hs₀def]; linarith
  set s₂ : ℝ := w₀.re + 2 * δ with hs₂def
  have hs₂ : -1 < s₂ := by rw [hs₂def]; linarith
  have hI0 := (integrableOn_Iic_mul_neg_aFun_cpow hσ0 hφc hK hφ (s := (s₀ : ℂ))
    (by rw [Complex.ofReal_re]; exact hs₀)).norm
  have hI1 := (integrableOn_Iic_mul_neg_aFun_cpow hσ0 hφc hK hφ (s := (w₀.re : ℂ))
    (by rw [Complex.ofReal_re]; exact hw)).norm
  have hI2 := (integrableOn_Iic_mul_neg_aFun_cpow hσ0 hφc hK hφ (s := (s₂ : ℂ))
    (by rw [Complex.ofReal_re]; exact hs₂)).norm
  have hdom : Integrable (fun u => (1 / δ) * (‖φ u * ((-aFun u : ℝ) : ℂ) ^ (s₀ : ℂ)‖ +
      2 * ‖φ u * ((-aFun u : ℝ) : ℂ) ^ (w₀.re : ℂ)‖ +
      ‖φ u * ((-aFun u : ℝ) : ℂ) ^ (s₂ : ℂ)‖)) (volume.restrict (Iic 0)) :=
    ((hI0.add (hI1.const_mul 2)).add hI2).const_mul (1 / δ)
  have hmeas_a := Complex.measurable_ofReal.comp continuous_aFun.measurable.neg
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Iic 0))
    (x₀ := w₀) (s := Metric.ball w₀ δ)
    (F := fun (w : ℂ) (u : ℝ) => φ u * ((-aFun u : ℝ) : ℂ) ^ w)
    (F' := fun (w : ℂ) (u : ℝ) => φ u * (((-aFun u : ℝ) : ℂ) ^ w * Complex.log ((-aFun u : ℝ) : ℂ)))
    (bound := fun u => (1 / δ) * (‖φ u * ((-aFun u : ℝ) : ℂ) ^ (s₀ : ℂ)‖ +
      2 * ‖φ u * ((-aFun u : ℝ) : ℂ) ^ (w₀.re : ℂ)‖ +
      ‖φ u * ((-aFun u : ℝ) : ℂ) ^ (s₂ : ℂ)‖))
    (Metric.ball_mem_nhds w₀ hδ0)
    (Filter.Eventually.of_forall fun w =>
      (hφc.measurable.mul (measurable_neg_aFun_cpow w)).aestronglyMeasurable)
    (integrableOn_Iic_mul_neg_aFun_cpow hσ0 hφc hK hφ hw)
    (hφc.measurable.mul ((measurable_neg_aFun_cpow w₀).mul
      (Complex.measurable_log.comp hmeas_a))).aestronglyMeasurable
    ?_ hdom ?_
  · exact h.2
  · -- the bound holds for u < 0; u = 0 is a null set
    have hae : ∀ᵐ u ∂(volume.restrict (Iic (0 : ℝ))), u ≠ 0 :=
      ae_restrict_of_ae ae_ne_zero
    filter_upwards [hae, ae_restrict_mem measurableSet_Iic] with u hu0 hu w hw'
    have hu : u < 0 := lt_of_le_of_ne hu hu0
    have hb : 0 < -aFun u := by linarith [aFun_neg_of_neg hu]
    obtain ⟨hre1, hre2⟩ := re_mem_of_mem_ball hw'
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hb,
      Complex.norm_cpow_eq_rpow_re_of_pos hb, Complex.norm_cpow_eq_rpow_re_of_pos hb,
      Complex.norm_cpow_eq_rpow_re_of_pos hb, ← Complex.ofReal_log hb.le, Complex.norm_real,
      Real.norm_eq_abs, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
    have hlog := abs_log_le_rpow_add hb hδ0
    have hφ0 := norm_nonneg (φ u)
    have hp0 : 0 ≤ (-aFun u) ^ w.re := (Real.rpow_pos_of_pos hb _).le
    -- b^{Re w − δ} ≤ b^{s₀} + b^{Re w₀}, b^{Re w + δ} ≤ b^{Re w₀} + b^{s₂}
    have h1 : (-aFun u) ^ (w.re - δ) ≤ (-aFun u) ^ s₀ + (-aFun u) ^ w₀.re := by
      have := rpow_neg_le_add hb (a := -w₀.re) (b := -s₀) (x := -(w.re - δ))
        (by linarith) (by rw [hs₀def, hδ]; linarith)
      rwa [neg_neg, neg_neg, neg_neg, add_comm] at this
    have h2 : (-aFun u) ^ (w.re + δ) ≤ (-aFun u) ^ s₂ + (-aFun u) ^ w₀.re := by
      have := rpow_neg_le_add hb (a := -s₂) (b := -w₀.re) (x := -(w.re + δ))
        (by rw [hs₂def]; linarith) (by linarith)
      rwa [neg_neg, neg_neg, neg_neg] at this
    have hsplit : (-aFun u) ^ w.re * (((-aFun u) ^ (-δ) + (-aFun u) ^ δ) / δ) =
        1 / δ * ((-aFun u) ^ (w.re - δ) + (-aFun u) ^ (w.re + δ)) := by
      rw [show w.re - δ = w.re + (-δ) by ring, Real.rpow_add hb, Real.rpow_add hb]
      field_simp
    calc ‖φ u‖ * ((-aFun u) ^ w.re * |Real.log (-aFun u)|)
        ≤ ‖φ u‖ * ((-aFun u) ^ w.re * (((-aFun u) ^ (-δ) + (-aFun u) ^ δ) / δ)) := by gcongr
      _ = 1 / δ * (‖φ u‖ * ((-aFun u) ^ (w.re - δ) + (-aFun u) ^ (w.re + δ))) := by
          rw [hsplit]; ring
      _ ≤ 1 / δ * (‖φ u‖ * (((-aFun u) ^ s₀ + (-aFun u) ^ w₀.re) +
          ((-aFun u) ^ s₂ + (-aFun u) ^ w₀.re))) := by gcongr
      _ = 1 / δ * (‖φ u‖ * (-aFun u) ^ s₀ + 2 * (‖φ u‖ * (-aFun u) ^ w₀.re) +
          ‖φ u‖ * (-aFun u) ^ s₂) := by ring
  · have hae : ∀ᵐ u ∂(volume.restrict (Iic (0 : ℝ))), u ≠ 0 :=
      ae_restrict_of_ae ae_ne_zero
    filter_upwards [hae, ae_restrict_mem measurableSet_Iic] with u hu0 hu w _
    have hu : u < 0 := lt_of_le_of_ne hu hu0
    have hb : 0 < -aFun u := by linarith [aFun_neg_of_neg hu]
    exact hasDerivAt_cpow_param hb (φ u) w

/-! ## I_±^{(3)} are analytic on Re z < 4 -/

theorem differentiableAt_Ip3 {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (hz : z.re < 4) : DifferentiableAt ℂ (Ip3 σ T) z := by
  have hK := whatC_mul_nonneg T
  have h := (hasDerivAt_Ip hσ0 (continuous_phi3 hσ0 hσ1 hT) (by linarith) (norm_phi3_le hσ0 hσ1 hT)
    (w₀ := 3 - z) (by simp only [Complex.sub_re, Complex.re_ofNat]; linarith)).differentiableAt
  exact h.comp z ((differentiableAt_const _).sub differentiableAt_id)

theorem differentiableAt_Im3 {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (hz : z.re < 4) : DifferentiableAt ℂ (Im3 σ T) z := by
  have hK := whatC_mul_nonneg T
  have h := (hasDerivAt_Im hσ0 (continuous_phi3 hσ0 hσ1 hT) (by linarith) (norm_phi3_le hσ0 hσ1 hT)
    (w₀ := 3 - z) (by simp only [Complex.sub_re, Complex.re_ofNat]; linarith)).differentiableAt
  exact h.comp z ((differentiableAt_const _).sub differentiableAt_id)

theorem differentiableAt_Fibp {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (h0 : 0 < z.re) (h4 : z.re < 4) : DifferentiableAt ℂ (Fibp σ T) z := by
  have hΓ : DifferentiableAt ℂ Complex.Gamma z :=
    Complex.differentiableAt_Gamma z (Gamma_ne_neg_nat_of_re_pos h0)
  have h1 := differentiableAt_Ip3 hσ0 hσ1 hT h4
  have h2 := differentiableAt_Im3 hσ0 hσ1 hT h4
  unfold Fibp
  fun_prop

/-! ## The continuation: (eq:ibp) on 0 < Re z < 4 (lines 672-678) -/

/-- **(eq:ibp) on 0 < Re z < 4** (lines 672-678): for 0 < Re z < 4,
    (1−z)(2−z)(3−z) Ŵ_+(z) = Γ(z)(2π)^{−z}[−e^{iπz/2} I_+^{(3)}(z) + e^{−iπz/2} I_−^{(3)}(z)].
    The paper's form, with the division by (1−z)(2−z)(3−z), needs z ∉ {1, 2, 3}. -/
theorem ibp_identity {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ} (h0 : 0 < z.re)
    (h4 : z.re < 4) :
    (1 - z) * (2 - z) * (3 - z) * What σ T 1 z = Fibp σ T z := by
  set U : Set ℂ := {z | 0 < z.re ∧ z.re < 4} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 4)).isPreconnected
  have hG : DifferentiableOn ℂ (fun z => (1 - z) * (2 - z) * (3 - z) * What σ T 1 z) U := by
    intro z hz
    have hW := differentiableAt_What hσ0 hσ1 hT (ε := 1) (by simp) hz.1
    exact (DifferentiableAt.mul (by fun_prop) hW).differentiableWithinAt
  have hF : DifferentiableOn ℂ (Fibp σ T) U := fun z hz =>
    (differentiableAt_Fibp hσ0 hσ1 hT hz.1 hz.2).differentiableWithinAt
  have hV : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hmem : ((1 / 2 : ℝ) : ℂ) ∈ {z : ℂ | 0 < z.re ∧ z.re < 1} := by
    simp only [mem_ofPred_eq, Complex.ofReal_re]; norm_num
  have hfg : (fun z => (1 - z) * (2 - z) * (3 - z) * What σ T 1 z) =ᶠ[𝓝 ((1 / 2 : ℝ) : ℂ)]
      Fibp σ T :=
    Filter.eventuallyEq_of_mem (hV.mem_nhds hmem) fun z hz => ibp_small hσ0 hσ1 hT hz.1 hz.2
  have hmemU : ((1 / 2 : ℝ) : ℂ) ∈ U := by
    simp only [hU, mem_ofPred_eq, Complex.ofReal_re]; norm_num
  have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hUo)
    (hF.analyticOnNhd hUo) hUc hmemU hfg
  exact this ⟨h0, h4⟩

end ZetaGap.Paper1
