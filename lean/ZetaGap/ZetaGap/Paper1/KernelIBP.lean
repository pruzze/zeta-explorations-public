/-
  ZetaGap/Paper1/KernelIBP.lean -- the three integrations by parts of Theorem 3.5(ii), |t| ≥ 1
  (milestone M4d; paper lines 663-677):

      I_+^{(j)}(z) := ∫_0^∞ a^{j−z} φ_j du,   I_−^{(j)}(z) := ∫_{−∞}^0 (a⁻)^{j−z} φ_j du,
      I_+^{(j)} = −(j+1−z)^{−1} I_+^{(j+1)},   I_−^{(j)} = (j+1−z)^{−1} I_−^{(j+1)}

  ("the boundary terms vanish at u = 0 because Re(j+1−z) > 0 and at ±∞ by the Gaussian
  factor", lines 668-671), for j = 0, 1, 2 and 0 < Re z < 1, and the resulting identity
  (eq:ibp) on 0 < Re z < 1:

      (1−z)(2−z)(3−z) Ŵ_+(z) = Γ(z)(2π)^{−z} [−e^{iπz/2} I_+^{(3)}(z) + e^{−iπz/2} I_−^{(3)}(z)].

  The continuation to 0 < Re z < 4 is KernelAnalytic.lean. The two generic lemmas
  `ibp_Ioi`, `ibp_Iic` are Mathlib's integration by parts on half-lines
  (`integral_Ioi_mul_deriv_eq_deriv_mul`, `integral_Iic_mul_deriv_eq_deriv_mul`) with
  u = e^v φ(v), v = a(v)^w (resp. (a⁻(v))^w), for any φ, ψ = (e^u φ)' with Gaussian bounds.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.KernelPhi

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Derivatives of a(u)^w and (−a(u))^w (line 668: a' = e^{−u}, (a⁻)' = −e^{−u}) -/

theorem hasDerivAt_aFun (u : ℝ) : HasDerivAt aFun (Real.exp (-u)) u := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * -1) u :=
    (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg (x := u))
  have : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (0 - Real.exp (-u) * -1) u :=
    (hasDerivAt_const u (1 : ℝ)).sub h
  exact this.congr_deriv (by ring)

theorem ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) : w ≠ 0 := by
  intro h; rw [h] at hw; simp at hw

theorem hasDerivAt_aFun_cpow {u : ℝ} (hu : 0 < u) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun v : ℝ => ((aFun v : ℝ) : ℂ) ^ w)
      (w * ((aFun u : ℝ) : ℂ) ^ (w - 1) * ((Real.exp (-u) : ℝ) : ℂ)) u := by
  have h1 := hasDerivAt_ofReal_cpow_const (aFun_pos_of_pos hu).ne' hw
  have h2 := h1.scomp u (hasDerivAt_aFun u)
  refine h2.congr_deriv ?_
  rw [Complex.real_smul]; ring

theorem hasDerivAt_neg_aFun_cpow {u : ℝ} (hu : u < 0) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun v : ℝ => ((-aFun v : ℝ) : ℂ) ^ w)
      (w * ((-aFun u : ℝ) : ℂ) ^ (w - 1) * ((-Real.exp (-u) : ℝ) : ℂ)) u := by
  have ha : 0 < -aFun u := by linarith [aFun_neg_of_neg hu]
  have h1 := hasDerivAt_ofReal_cpow_const ha.ne' hw
  have h2 := h1.scomp u (hasDerivAt_aFun u).neg
  refine h2.congr_deriv ?_
  rw [Complex.real_smul]; push_cast; ring

/-! ## The boundary terms (lines 670-671) -/

/-- a(v)^w → 0 as v → 0⁺ for Re w > 0. -/
theorem tendsto_aFun_cpow_zero {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun v : ℝ => ((aFun v : ℝ) : ℂ) ^ w) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun v : ℝ => aFun v ^ w.re) (𝓝[>] 0) (𝓝 0) := by
    have ha0 : aFun 0 = 0 := by simp [aFun]
    have hc : ContinuousAt (fun x : ℝ => x ^ w.re) (aFun 0) := by
      rw [ha0]; exact Real.continuousAt_rpow_const 0 w.re (Or.inr hw.le)
    have h2 : Tendsto aFun (𝓝[>] 0) (𝓝 (aFun 0)) :=
      (continuous_aFun.tendsto 0).mono_left nhdsWithin_le_nhds
    have := hc.tendsto.comp h2
    rw [ha0, Real.zero_rpow hw.ne'] at this
    exact this
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (Complex.norm_cpow_eq_rpow_re_of_pos (aFun_pos_of_pos hv) w).symm

/-- (−a(v))^w → 0 as v → 0⁻ for Re w > 0. -/
theorem tendsto_neg_aFun_cpow_zero {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun v : ℝ => ((-aFun v : ℝ) : ℂ) ^ w) (𝓝[<] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun v : ℝ => (-aFun v) ^ w.re) (𝓝[<] 0) (𝓝 0) := by
    have ha0 : -aFun 0 = 0 := by simp [aFun]
    have hc : ContinuousAt (fun x : ℝ => x ^ w.re) (-aFun 0) := by
      rw [ha0]; exact Real.continuousAt_rpow_const 0 w.re (Or.inr hw.le)
    have h2 : Tendsto (fun v => -aFun v) (𝓝[<] 0) (𝓝 (-aFun 0)) :=
      (continuous_aFun.neg.tendsto 0).mono_left nhdsWithin_le_nhds
    have := hc.tendsto.comp h2
    rw [ha0, Real.zero_rpow hw.ne'] at this
    exact this
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have ha : 0 < -aFun v := by linarith [aFun_neg_of_neg hv]
  exact (Complex.norm_cpow_eq_rpow_re_of_pos ha w).symm

/-- a(v)^w → 1 as v → ∞. -/
theorem tendsto_aFun_cpow_atTop (w : ℂ) :
    Tendsto (fun v : ℝ => ((aFun v : ℝ) : ℂ) ^ w) atTop (𝓝 1) := by
  have h1 : Tendsto aFun atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  rw [sub_zero] at h1
  have h2 : Tendsto (fun v : ℝ => ((aFun v : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp h1
  rw [Complex.ofReal_one] at h2
  have hc : ContinuousAt (fun x : ℂ => x ^ w) 1 :=
    continuousAt_cpow_const (by simp [Complex.mem_slitPlane_iff])
  have h3 : Tendsto (fun v : ℝ => ((aFun v : ℝ) : ℂ) ^ w) atTop (𝓝 ((1 : ℂ) ^ w)) :=
    hc.tendsto.comp h2
  rw [Complex.one_cpow] at h3
  exact h3

/-- e^v φ(v) → 0 as v → ∞ for |φ(v)| ≤ K e^{kv} D_σ(v) (the Gaussian factor). -/
theorem tendsto_expR_mul_atTop {σ : ℝ} (hσ0 : 0 < σ) {φ : ℝ → ℂ} {K k : ℝ} (hK : 0 ≤ K)
    (hφ : ∀ u, ‖φ u‖ ≤ K * (Real.exp (k * u) * Dsigma σ u)) :
    Tendsto (fun v : ℝ => expR 1 v * φ v) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hm : 0 ≤ max (1 + k) 0 := le_max_right _ _
  have hlim := (tendsto_exp_mul_abs_mul_Dsigma hσ0 hm tendsto_abs_atTop_atTop).const_mul K
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun v => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with v hv
  rw [norm_mul, norm_expR, one_mul]
  have hD := Dsigma_nonneg σ v
  calc Real.exp v * ‖φ v‖ ≤ Real.exp v * (K * (Real.exp (k * v) * Dsigma σ v)) :=
        mul_le_mul_of_nonneg_left (hφ v) (Real.exp_pos _).le
    _ = K * (Real.exp ((1 + k) * v) * Dsigma σ v) := by
        rw [show (1 + k) * v = v + k * v by ring, Real.exp_add]; ring
    _ ≤ K * (Real.exp (max (1 + k) 0 * |v|) * Dsigma σ v) := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply mul_le_mul_of_nonneg_right _ hD
        apply Real.exp_le_exp.mpr
        rw [abs_of_nonneg hv]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hv

/-- e^v φ(v) (−a(v))^w → 0 as v → −∞ for |φ(v)| ≤ K e^{kv} D_σ(v) and Re w ≥ 0. -/
theorem tendsto_expR_mul_neg_aFun_cpow_atBot {σ : ℝ} (hσ0 : 0 < σ) {φ : ℝ → ℂ} {K k : ℝ}
    (hK : 0 ≤ K) (hφ : ∀ u, ‖φ u‖ ≤ K * (Real.exp (k * u) * Dsigma σ u)) {w : ℂ}
    (hw : 0 ≤ w.re) :
    Tendsto (fun v : ℝ => expR 1 v * φ v * ((-aFun v : ℝ) : ℂ) ^ w) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hm : 0 ≤ |1 + k| + w.re := by positivity
  have hlim := (tendsto_exp_mul_abs_mul_Dsigma hσ0 hm tendsto_abs_atBot_atTop).const_mul K
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun v => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_lt_atBot 0] with v hv
  have ha : 0 < -aFun v := by linarith [aFun_neg_of_neg hv]
  rw [norm_mul, norm_mul, norm_expR, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha]
  have hD := Dsigma_nonneg σ v
  have h1 : (-aFun v) ^ w.re ≤ Real.exp (w.re * |v|) := by
    calc (-aFun v) ^ w.re ≤ (Real.exp |v|) ^ w.re :=
          Real.rpow_le_rpow ha.le (neg_aFun_le_exp hv) hw
      _ = Real.exp (|v| * w.re) := (Real.exp_mul _ _).symm
      _ = Real.exp (w.re * |v|) := by rw [mul_comm]
  have h2 : Real.exp v * Real.exp (k * v) ≤ Real.exp (|1 + k| * |v|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc v + k * v = (1 + k) * v := by ring
      _ ≤ |(1 + k) * v| := le_abs_self _
      _ = |1 + k| * |v| := abs_mul _ _
  calc Real.exp v * ‖φ v‖ * (-aFun v) ^ w.re
      ≤ Real.exp v * (K * (Real.exp (k * v) * Dsigma σ v)) * Real.exp (w.re * |v|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hφ v) (Real.exp_pos _).le) h1
          (Real.rpow_nonneg ha.le _) (by positivity)
    _ = K * ((Real.exp v * Real.exp (k * v)) * Real.exp (w.re * |v|) * Dsigma σ v) := by ring
    _ ≤ K * (Real.exp (|1 + k| * |v|) * Real.exp (w.re * |v|) * Dsigma σ v) := by gcongr
    _ = K * (Real.exp ((|1 + k| + w.re) * |v|) * Dsigma σ v) := by
        rw [← Real.exp_add, add_mul]

/-! ## Integration by parts on (0, ∞) and (−∞, 0] (lines 668-671) -/

/-- **Integration by parts on (0,∞)**: for Re w > 0 and ψ = (e^u φ)' with Gaussian bounds,
    w ∫_0^∞ φ a^{w−1} = −∫_0^∞ ψ a^w. -/
theorem ibp_Ioi {σ : ℝ} (hσ0 : 0 < σ) {φ ψ : ℝ → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    {K k K' k' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (hφ : ∀ u, ‖φ u‖ ≤ K * (Real.exp (k * u) * Dsigma σ u))
    (hψ : ∀ u, ‖ψ u‖ ≤ K' * (Real.exp (k' * u) * Dsigma σ u))
    (hd : ∀ u, HasDerivAt (fun v => expR 1 v * φ v) (ψ u) u)
    {w : ℂ} (hw : 0 < w.re) :
    w * ∫ u in Ioi 0, φ u * ((aFun u : ℝ) : ℂ) ^ (w - 1) =
      -∫ u in Ioi 0, ψ u * ((aFun u : ℝ) : ℂ) ^ w := by
  have hI1 : IntegrableOn (fun u => φ u * ((aFun u : ℝ) : ℂ) ^ (w - 1)) (Ioi 0) :=
    integrableOn_Ioi_mul_aFun_cpow hσ0 hφc hK hφ (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have hI2 : IntegrableOn (fun u => ψ u * ((aFun u : ℝ) : ℂ) ^ w) (Ioi 0) :=
    integrableOn_Ioi_mul_aFun_cpow hσ0 hψc hK' hψ (by linarith)
  have hU : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun v => expR 1 v * φ v) (ψ x) x := fun x _ => hd x
  have hV : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun v : ℝ => ((aFun v : ℝ) : ℂ) ^ w)
      (w * ((aFun x : ℝ) : ℂ) ^ (w - 1) * ((Real.exp (-x) : ℝ) : ℂ)) x :=
    fun x hx => hasDerivAt_aFun_cpow hx (ne_zero_of_re_pos hw)
  have hprod : ∀ x : ℝ, expR 1 x * ((Real.exp (-x) : ℝ) : ℂ) = 1 := by
    intro x
    unfold expR
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have huv' : IntegrableOn ((fun v => expR 1 v * φ v) *
      fun x => w * ((aFun x : ℝ) : ℂ) ^ (w - 1) * ((Real.exp (-x) : ℝ) : ℂ)) (Ioi 0) := by
    have h' : IntegrableOn (fun x => w * (φ x * ((aFun x : ℝ) : ℂ) ^ (w - 1))) (Ioi 0) :=
      hI1.const_mul w
    refine h'.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    linear_combination (-(φ x * ((aFun x : ℝ) : ℂ) ^ (w - 1) * w)) * hprod x
  have hu'v : IntegrableOn (ψ * fun x => ((aFun x : ℝ) : ℂ) ^ w) (Ioi 0) := hI2
  have h_zero : Tendsto ((fun v => expR 1 v * φ v) * fun x => ((aFun x : ℝ) : ℂ) ^ w) (𝓝[>] 0)
      (𝓝 (expR 1 0 * φ 0 * 0)) := by
    have h1 : Tendsto (fun v => expR 1 v * φ v) (𝓝[>] 0) (𝓝 (expR 1 0 * φ 0)) :=
      (((continuous_expR 1).mul hφc).tendsto 0).mono_left nhdsWithin_le_nhds
    exact h1.mul (tendsto_aFun_cpow_zero hw)
  have h_infty : Tendsto ((fun v => expR 1 v * φ v) * fun x => ((aFun x : ℝ) : ℂ) ^ w) atTop
      (𝓝 (0 * 1)) :=
    (tendsto_expR_mul_atTop hσ0 hK hφ).mul (tendsto_aFun_cpow_atTop w)
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hU hV huv' hu'v h_zero h_infty
  have hleft : ∫ x in Ioi (0 : ℝ), (expR 1 x * φ x) *
      (w * ((aFun x : ℝ) : ℂ) ^ (w - 1) * ((Real.exp (-x) : ℝ) : ℂ)) =
      ∫ x in Ioi (0 : ℝ), w * (φ x * ((aFun x : ℝ) : ℂ) ^ (w - 1)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp only
    linear_combination (φ x * ((aFun x : ℝ) : ℂ) ^ (w - 1) * w) * hprod x
  rw [hleft, integral_const_mul] at key
  rw [key]
  simp

/-- **Integration by parts on (−∞,0]**: for Re w > 0 and ψ = (e^u φ)' with Gaussian bounds,
    w ∫_{−∞}^0 φ (a⁻)^{w−1} = ∫_{−∞}^0 ψ (a⁻)^w. -/
theorem ibp_Iic {σ : ℝ} (hσ0 : 0 < σ) {φ ψ : ℝ → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    {K k K' k' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (hφ : ∀ u, ‖φ u‖ ≤ K * (Real.exp (k * u) * Dsigma σ u))
    (hψ : ∀ u, ‖ψ u‖ ≤ K' * (Real.exp (k' * u) * Dsigma σ u))
    (hd : ∀ u, HasDerivAt (fun v => expR 1 v * φ v) (ψ u) u)
    {w : ℂ} (hw : 0 < w.re) :
    w * ∫ u in Iic 0, φ u * ((-aFun u : ℝ) : ℂ) ^ (w - 1) =
      ∫ u in Iic 0, ψ u * ((-aFun u : ℝ) : ℂ) ^ w := by
  have hI1 : IntegrableOn (fun u => φ u * ((-aFun u : ℝ) : ℂ) ^ (w - 1)) (Iic 0) :=
    integrableOn_Iic_mul_neg_aFun_cpow hσ0 hφc hK hφ
      (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have hI2 : IntegrableOn (fun u => ψ u * ((-aFun u : ℝ) : ℂ) ^ w) (Iic 0) :=
    integrableOn_Iic_mul_neg_aFun_cpow hσ0 hψc hK' hψ (by linarith)
  have hU : ∀ x ∈ Iio (0 : ℝ), HasDerivAt (fun v => expR 1 v * φ v) (ψ x) x := fun x _ => hd x
  have hV : ∀ x ∈ Iio (0 : ℝ), HasDerivAt (fun v : ℝ => ((-aFun v : ℝ) : ℂ) ^ w)
      (w * ((-aFun x : ℝ) : ℂ) ^ (w - 1) * ((-Real.exp (-x) : ℝ) : ℂ)) x :=
    fun x hx => hasDerivAt_neg_aFun_cpow hx (ne_zero_of_re_pos hw)
  have hprod : ∀ x : ℝ, expR 1 x * ((Real.exp (-x) : ℝ) : ℂ) = 1 := by
    intro x
    unfold expR
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have huv' : IntegrableOn ((fun v => expR 1 v * φ v) *
      fun x => w * ((-aFun x : ℝ) : ℂ) ^ (w - 1) * ((-Real.exp (-x) : ℝ) : ℂ)) (Iic 0) := by
    have h' : IntegrableOn (fun x => (-w) * (φ x * ((-aFun x : ℝ) : ℂ) ^ (w - 1))) (Iic 0) :=
      hI1.const_mul (-w)
    refine h'.congr_fun (fun x _ => ?_) measurableSet_Iic
    simp only [Pi.mul_apply]
    rw [Complex.ofReal_neg (Real.exp (-x))]
    linear_combination (φ x * ((-aFun x : ℝ) : ℂ) ^ (w - 1) * w) * hprod x
  have hu'v : IntegrableOn (ψ * fun x => ((-aFun x : ℝ) : ℂ) ^ w) (Iic 0) := hI2
  have h_zero : Tendsto ((fun v => expR 1 v * φ v) * fun x => ((-aFun x : ℝ) : ℂ) ^ w) (𝓝[<] 0)
      (𝓝 (expR 1 0 * φ 0 * 0)) := by
    have h1 : Tendsto (fun v => expR 1 v * φ v) (𝓝[<] 0) (𝓝 (expR 1 0 * φ 0)) :=
      (((continuous_expR 1).mul hφc).tendsto 0).mono_left nhdsWithin_le_nhds
    exact h1.mul (tendsto_neg_aFun_cpow_zero hw)
  have h_infty : Tendsto ((fun v => expR 1 v * φ v) * fun x => ((-aFun x : ℝ) : ℂ) ^ w) atBot
      (𝓝 0) :=
    tendsto_expR_mul_neg_aFun_cpow_atBot hσ0 hK hφ hw.le
  have key := integral_Iic_mul_deriv_eq_deriv_mul hU hV huv' hu'v h_zero h_infty
  have hleft : ∫ x in Iic (0 : ℝ), (expR 1 x * φ x) *
      (w * ((-aFun x : ℝ) : ℂ) ^ (w - 1) * ((-Real.exp (-x) : ℝ) : ℂ)) =
      ∫ x in Iic (0 : ℝ), (-w) * (φ x * ((-aFun x : ℝ) : ℂ) ^ (w - 1)) := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro x _
    simp only
    rw [Complex.ofReal_neg (Real.exp (-x))]
    linear_combination (-(φ x * ((-aFun x : ℝ) : ℂ) ^ (w - 1) * w)) * hprod x
  rw [hleft, integral_const_mul] at key
  simp only [mul_zero, sub_zero, zero_sub, neg_mul] at key
  linear_combination -key

/-! ## I_±^{(3)} and the identity (eq:ibp) on 0 < Re z < 1 (lines 664-677) -/

/-- I_+^{(3)}(z) := ∫_0^∞ a^{3−z} φ_3 du (line 664). -/
noncomputable def Ip3 (σ T : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi 0, phi3 σ T u * ((aFun u : ℝ) : ℂ) ^ (3 - z)

/-- I_−^{(3)}(z) := ∫_{−∞}^0 (a⁻)^{3−z} φ_3 du (line 665). -/
noncomputable def Im3 (σ T : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Iic 0, phi3 σ T u * ((-aFun u : ℝ) : ℂ) ^ (3 - z)

theorem whatC_mul_nonneg (T : ℝ) : 0 ≤ whatC * (1 + T) ^ 4 :=
  mul_nonneg whatC_pos.le (by positivity)

/-- (1−z)(2−z)(3−z) I_+(z) = −I_+^{(3)}(z) for 0 < Re z < 1 (three integrations by parts). -/
theorem Iplus_three {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ} (h0 : 0 < z.re)
    (h1 : z.re < 1) :
    (1 - z) * (2 - z) * (3 - z) * Iplus σ T z = -Ip3 σ T z := by
  have hK := whatC_mul_nonneg T
  have e1 := ibp_Ioi hσ0 (continuous_Hker hσ0 hσ1 hT) (continuous_phi1 hσ0 hσ1 hT)
    (by linarith) (by linarith) (norm_Hker_le' hσ0 hσ1 hT) (norm_phi1_le hσ0 hσ1 hT)
    (hasDerivAt_exp_mul_Hker hσ0 hσ1 hT) (w := 1 - z)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have e2 := ibp_Ioi hσ0 (continuous_phi1 hσ0 hσ1 hT) (continuous_phi2 hσ0 hσ1 hT)
    (by linarith) (by linarith) (norm_phi1_le hσ0 hσ1 hT) (norm_phi2_le hσ0 hσ1 hT)
    (hasDerivAt_exp_mul_phi1 hσ0 hσ1 hT) (w := 2 - z)
    (by simp only [Complex.sub_re, Complex.re_ofNat]; linarith)
  have e3 := ibp_Ioi hσ0 (continuous_phi2 hσ0 hσ1 hT) (continuous_phi3 hσ0 hσ1 hT)
    (by linarith) (by linarith) (norm_phi2_le hσ0 hσ1 hT) (norm_phi3_le hσ0 hσ1 hT)
    (hasDerivAt_exp_mul_phi2 hσ0 hσ1 hT) (w := 3 - z)
    (by simp only [Complex.sub_re, Complex.re_ofNat]; linarith)
  have r1 : (1 : ℂ) - z - 1 = -z := by ring
  have r2 : (2 : ℂ) - z - 1 = 1 - z := by ring
  have r3 : (3 : ℂ) - z - 1 = 2 - z := by ring
  rw [r1] at e1
  rw [r2] at e2
  rw [r3] at e3
  unfold Iplus Ip3
  linear_combination (2 - z) * (3 - z) * e1 - (3 - z) * e2 + e3

theorem Iminus_eq_Iic (σ T : ℝ) (z : ℂ) :
    Iminus σ T z = ∫ u in Iic 0, Hker σ T u * ((-aFun u : ℝ) : ℂ) ^ (-z) := by
  unfold Iminus
  exact setIntegral_congr_set Iio_ae_eq_Iic

/-- (1−z)(2−z)(3−z) I_−(z) = I_−^{(3)}(z) for 0 < Re z < 1 (three integrations by parts). -/
theorem Iminus_three {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ} (h0 : 0 < z.re)
    (h1 : z.re < 1) :
    (1 - z) * (2 - z) * (3 - z) * Iminus σ T z = Im3 σ T z := by
  have hK := whatC_mul_nonneg T
  have e1 := ibp_Iic hσ0 (continuous_Hker hσ0 hσ1 hT) (continuous_phi1 hσ0 hσ1 hT)
    (by linarith) (by linarith) (norm_Hker_le' hσ0 hσ1 hT) (norm_phi1_le hσ0 hσ1 hT)
    (hasDerivAt_exp_mul_Hker hσ0 hσ1 hT) (w := 1 - z)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have e2 := ibp_Iic hσ0 (continuous_phi1 hσ0 hσ1 hT) (continuous_phi2 hσ0 hσ1 hT)
    (by linarith) (by linarith) (norm_phi1_le hσ0 hσ1 hT) (norm_phi2_le hσ0 hσ1 hT)
    (hasDerivAt_exp_mul_phi1 hσ0 hσ1 hT) (w := 2 - z)
    (by simp only [Complex.sub_re, Complex.re_ofNat]; linarith)
  have e3 := ibp_Iic hσ0 (continuous_phi2 hσ0 hσ1 hT) (continuous_phi3 hσ0 hσ1 hT)
    (by linarith) (by linarith) (norm_phi2_le hσ0 hσ1 hT) (norm_phi3_le hσ0 hσ1 hT)
    (hasDerivAt_exp_mul_phi2 hσ0 hσ1 hT) (w := 3 - z)
    (by simp only [Complex.sub_re, Complex.re_ofNat]; linarith)
  have r1 : (1 : ℂ) - z - 1 = -z := by ring
  have r2 : (2 : ℂ) - z - 1 = 1 - z := by ring
  have r3 : (3 : ℂ) - z - 1 = 2 - z := by ring
  rw [r1] at e1
  rw [r2] at e2
  rw [r3] at e3
  rw [Iminus_eq_Iic]
  unfold Im3
  linear_combination (2 - z) * (3 - z) * e1 + (3 - z) * e2 + e3

/-- The right side of (eq:ibp) (lines 675-676):
    Γ(z)(2π)^{−z}[−e^{iπz/2} I_+^{(3)}(z) + e^{−iπz/2} I_−^{(3)}(z)]. -/
noncomputable def Fibp (σ T : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma z * Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) *
    (-(Complex.exp ((Real.pi : ℂ) * I * z / 2)) * Ip3 σ T z +
      Complex.exp (-((Real.pi : ℂ) * I * z / 2)) * Im3 σ T z)

/-- **(eq:ibp) on 0 < Re z < 1** (lines 672-677, before the continuation):
    (1−z)(2−z)(3−z) Ŵ_+(z) = Γ(z)(2π)^{−z}[−e^{iπz/2} I_+^{(3)}(z) + e^{−iπz/2} I_−^{(3)}(z)]. -/
theorem ibp_small {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ} (h0 : 0 < z.re)
    (h1 : z.re < 1) :
    (1 - z) * (2 - z) * (3 - z) * What σ T 1 z = Fibp σ T z := by
  rw [What_pos_eq_Iplus_Iminus hσ0 hσ1 hT h0 h1]
  have e1 := Iplus_three hσ0 hσ1 hT h0 h1
  have e2 := Iminus_three hσ0 hσ1 hT h0 h1
  unfold Fibp
  linear_combination (Complex.Gamma z * Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp ((Real.pi : ℂ) * I * z / 2)) * e1 +
    (Complex.Gamma z * Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp (-((Real.pi : ℂ) * I * z / 2))) * e2

end ZetaGap.Paper1
