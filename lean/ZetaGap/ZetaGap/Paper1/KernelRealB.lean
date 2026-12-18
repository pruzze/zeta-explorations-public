/-
  ZetaGap/Paper1/KernelRealB.lean -- Proposition 3.4(b) of paper 1 (milestone M4c;
  lines 597-603, proof lines 618-625): for 0 < Re z < 1,

      Ŵ_+(z) = Γ(z)(2π)^{−z} [e^{iπz/2} I_+(z) + e^{−iπz/2} I_−(z)],
      I_+(z) = ∫_0^∞ H(u) a(u)^{−z} du,   I_−(z) = ∫_{−∞}^0 H(u) (−a(u))^{−z} du,

  both integrals converging absolutely.

  Route (the paper's): Ŵ_+(z) = lim_{η→0+} ∫_0^∞ e^{−ηr} r^{z−1} W_+(r) dr (M4b's
  `tendsto_Mreg`); inserting Proposition 3.4(a) (`W_pos_eq_integral`), Fubini and the
  complex Euler integral give ∫ H(u) Γ(z)(η − 2πi a(u))^{−z} du for η > 0; the limit
  η → 0+ is dominated convergence with |(η−2πia(u))^{−z}| ≤ (2π|a(u)|)^{−x} e^{π|t|/2}
  and |a(u)| ≥ min(|u|,1)/2, so the dominator is ≪ (|u|^{−x} + 1)|H(u)|, integrable
  for x < 1 (|u|^{−x} on [−1,1] by Mathlib's `intervalIntegrable_rpow'`); finally
  (−2πia)^{−z} = (2πa)^{−z} e^{iπz/2} for a > 0 and (2π|a|)^{−z} e^{−iπz/2} for a < 0
  (principal branch: log(−i) = −iπ/2, log i = iπ/2).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.KernelReal

open Complex MeasureTheory Set Filter Topology

namespace ZetaGap.Paper1

/-! ## a(u) = 1 − e^{−u}: sign and the lower bound |a(u)| ≥ min(|u|,1)/2 (line 623) -/

theorem continuous_aFun : Continuous aFun := by unfold aFun; fun_prop

theorem aFun_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < aFun u := by
  unfold aFun
  have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

theorem aFun_neg_of_neg {u : ℝ} (hu : u < 0) : aFun u < 0 := by
  unfold aFun
  have : 1 < Real.exp (-u) := Real.one_lt_exp_iff.mpr (by linarith)
  linarith

theorem exp_neg_le_inv_one_add {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ 1 / (1 + u) := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (by linarith)]
  linarith [Real.add_one_le_exp u]

/-- |a(u)| ≥ min(|u|,1)/2 (line 623). -/
theorem abs_aFun_ge (u : ℝ) : min |u| 1 / 2 ≤ |aFun u| := by
  unfold aFun
  rcases le_or_gt 0 u with hu | hu
  · have h1 := exp_neg_le_inv_one_add hu
    have ha : 0 ≤ 1 - Real.exp (-u) := by
      have := Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0); linarith
    rw [abs_of_nonneg ha, abs_of_nonneg hu]
    have h2 : u / (1 + u) ≤ 1 - Real.exp (-u) := by
      have : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp; ring
      linarith
    rcases le_or_gt u 1 with h | h
    · rw [min_eq_left h]
      have : u / 2 ≤ u / (1 + u) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
      linarith
    · rw [min_eq_right h.le]
      have : (1 : ℝ) / 2 ≤ u / (1 + u) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      linarith
  · have h1 := Real.add_one_le_exp (-u)
    have ha : 1 - Real.exp (-u) < 0 := by linarith
    rw [abs_of_neg ha, abs_of_neg hu]
    have : min (-u) 1 ≤ -u := min_le_left _ _
    linarith

theorem aFun_ne_zero {u : ℝ} (hu : u ≠ 0) : aFun u ≠ 0 := by
  intro h
  have := abs_aFun_ge u
  rw [h, abs_zero] at this
  have : 0 < min |u| 1 := lt_min (abs_pos.mpr hu) one_pos
  linarith

/-! ## c(η, u) := η − 2πi a(u) -/

/-- c(η,u) := η − 2πi a(u) (line 621). -/
noncomputable def cEta (η u : ℝ) : ℂ := (η : ℂ) - 2 * Real.pi * I * (aFun u : ℂ)

theorem cEta_re (η u : ℝ) : (cEta η u).re = η := by simp [cEta]

theorem cEta_im (η u : ℝ) : (cEta η u).im = -(2 * Real.pi * aFun u) := by simp [cEta]

theorem continuous_cEta_u (η : ℝ) : Continuous (cEta η) := by
  unfold cEta; have := continuous_aFun; fun_prop

theorem continuous_cEta_η (u : ℝ) : Continuous fun η : ℝ => cEta η u := by
  unfold cEta; fun_prop

theorem norm_cEta_ge (η u : ℝ) : 2 * Real.pi * |aFun u| ≤ ‖cEta η u‖ := by
  have := Complex.abs_im_le_norm (cEta η u)
  rwa [cEta_im, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at this

theorem cEta_ne_zero {η u : ℝ} (hu : u ≠ 0) : cEta η u ≠ 0 := by
  intro h
  have := norm_cEta_ge η u
  rw [h, norm_zero] at this
  have : 0 < 2 * Real.pi * |aFun u| := by
    have := abs_pos.mpr (aFun_ne_zero hu); positivity
  linarith

theorem cEta_mem_slitPlane {η u : ℝ} (hu : u ≠ 0) : cEta η u ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  rw [cEta_im]
  have ha := aFun_ne_zero hu
  intro h
  have h2 : 2 * Real.pi * aFun u = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h1 | h1
  · linarith [Real.pi_pos]
  · exact ha h1

/-! ## Fubini for η > 0 (lines 619-621) -/

/-- The double integrand (r, u) ↦ r^{z−1} e^{−ηr} e(r a(u)) H(u) on (0,∞) × ℝ. -/
noncomputable def Gre (σ T η : ℝ) (z : ℂ) (r u : ℝ) : ℂ :=
  Complex.exp ((z - 1) * (Real.log r : ℂ)) * Complex.exp (-(η : ℂ) * r) *
    (Complex.exp (2 * Real.pi * I * ((r : ℂ) * (aFun u : ℂ))) * Hker σ T u)

theorem integrable_Gre {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ} (hz : 0 < z.re)
    {η : ℝ} (hη : 0 < η) :
    Integrable (Function.uncurry (Gre σ T η z)) ((volume.restrict (Ioi 0)).prod volume) := by
  have hμ : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) =
      (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hf : IntegrableOn (fun r : ℝ => r ^ (z.re - 1) * Real.exp (-(η * r))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi' hz hη
  have hg : Integrable fun u : ℝ => ‖Hker σ T u‖ := (integrable_Hker hσ0 hσ1 hT).norm
  have hfg : Integrable (fun p : ℝ × ℝ => (p.1 ^ (z.re - 1) * Real.exp (-(η * p.1))) *
      ‖Hker σ T p.2‖) ((volume.restrict (Ioi 0)).prod volume) := Integrable.mul_prod hf hg
  have hH := continuous_Hker hσ0 hσ1 hT
  have hmeas : AEStronglyMeasurable (Function.uncurry (Gre σ T η z))
      ((volume.restrict (Ioi 0)).prod volume) := by
    apply Measurable.aestronglyMeasurable
    unfold Gre Function.uncurry
    have hH' : Measurable fun p : ℝ × ℝ => Hker σ T p.2 := (hH.comp continuous_snd).measurable
    have ha' : Measurable fun p : ℝ × ℝ => aFun p.2 := (continuous_aFun.comp continuous_snd).measurable
    fun_prop
  refine hfg.mono' hmeas ?_
  rw [hμ, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
  refine Filter.Eventually.of_forall fun p hp => le_of_eq ?_
  have hr : 0 < p.1 := hp.1
  unfold Gre Function.uncurry
  rw [norm_mul, norm_mul, norm_mul, norm_exp_mul_log hr, Complex.norm_exp, Complex.norm_exp]
  have h1 : (-(η : ℂ) * (p.1 : ℂ)).re = -(η * p.1) := by simp
  have h2 : (2 * Real.pi * I * ((p.1 : ℂ) * (aFun p.2 : ℂ))).re = 0 := by simp
  have h3 : (z - 1).re = z.re - 1 := by simp
  rw [h1, h2, h3, Real.exp_zero, one_mul]

/-- The inner integral in r: ∫_0^∞ Gre(r, u) dr = H(u) Γ(z) (η − 2πi a(u))^{−z} (line 620-621). -/
theorem integral_Gre_r (σ T : ℝ) {z : ℂ} (hz : 0 < z.re) {η : ℝ} (hη : 0 < η) (u : ℝ) :
    ∫ r in Ioi (0 : ℝ), Gre σ T η z r u = Hker σ T u * (Complex.Gamma z * (cEta η u) ^ (-z)) := by
  have hc : 0 < (cEta η u).re := by rw [cEta_re]; exact hη
  rw [← integral_cpow_mul_exp_neg_mul_Ioi_complex hz hc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr : 0 < r := hr
  simp only
  unfold Gre
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ← Complex.ofReal_log hr.le]
  have e2 : Complex.exp (-(cEta η u * r)) =
      Complex.exp (-(η : ℂ) * r) * Complex.exp (2 * Real.pi * I * ((r : ℂ) * (aFun u : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; unfold cEta; ring
  rw [e2, mul_comm ((Real.log r : ℝ) : ℂ)]
  ring

/-- For η > 0: ∫_0^∞ e^{−ηr} r^{z−1} W_+(r) dr = ∫ H(u) Γ(z) (η − 2πi a(u))^{−z} du. -/
theorem Mreg_eq_integral_Hker {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (hz : 0 < z.re) {η : ℝ} (hη : 0 < η) :
    Mreg σ T 1 η z = ∫ u : ℝ, Hker σ T u * (Complex.Gamma z * (cEta η u) ^ (-z)) := by
  unfold Mreg
  have h1 : ∀ r ∈ Ioi (0 : ℝ), Complex.exp ((z - 1) * (Real.log r : ℂ)) *
      Complex.exp (-(η : ℂ) * r) * W σ T 1 r = ∫ u : ℝ, Gre σ T η z r u := by
    intro r hr
    rw [W_pos_eq_integral hσ0 hσ1 hT hr, ← integral_const_mul]
    rfl
  rw [setIntegral_congr_fun measurableSet_Ioi h1,
    integral_integral_swap (integrable_Gre hσ0 hσ1 hT hz hη)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => integral_Gre_r σ T hz hη u

/-! ## The dominator for η → 0+ (lines 621-623) -/

/-- |(η − 2πi a(u))^{−z}| ≤ π^{−x} (|u|^{−x} + 1) e^{π|t|/2} for η ≥ 0, u ≠ 0, x = Re z > 0. -/
theorem norm_cEta_cpow_le {z : ℂ} (hx : 0 < z.re) {η : ℝ} (hη : 0 ≤ η) {u : ℝ} (hu : u ≠ 0) :
    ‖(cEta η u) ^ (-z)‖ ≤
      Real.pi ^ (-z.re) * (|u| ^ (-z.re) + 1) * Real.exp (Real.pi * |z.im| / 2) := by
  rw [Complex.norm_cpow_of_ne_zero (cEta_ne_zero hu)]
  have hre : (-z).re = -z.re := by simp
  have him : (-z).im = -z.im := by simp
  rw [hre, him]
  have hapos : 0 < |aFun u| := abs_pos.mpr (aFun_ne_zero hu)
  have hpos : 0 < 2 * Real.pi * |aFun u| := by positivity
  have hmin : 0 < min |u| 1 := lt_min (abs_pos.mpr hu) one_pos
  have h1 : ‖cEta η u‖ ^ (-z.re) ≤ (2 * Real.pi * |aFun u|) ^ (-z.re) :=
    Real.rpow_le_rpow_of_nonpos hpos (norm_cEta_ge η u) (by linarith)
  have h2 : (2 * Real.pi * |aFun u|) ^ (-z.re) ≤ (Real.pi * min |u| 1) ^ (-z.re) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have := abs_aFun_ge u
    nlinarith [Real.pi_pos]
  have h3 : (Real.pi * min |u| 1) ^ (-z.re) = Real.pi ^ (-z.re) * (min |u| 1) ^ (-z.re) :=
    Real.mul_rpow Real.pi_pos.le hmin.le
  have h4 : (min |u| 1) ^ (-z.re) ≤ |u| ^ (-z.re) + 1 := by
    rcases le_or_gt |u| 1 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h.le, Real.one_rpow]; linarith [Real.rpow_nonneg (abs_nonneg u) (-z.re)]
  have hexp : 1 / Real.exp (Complex.arg (cEta η u) * -z.im) ≤ Real.exp (Real.pi * |z.im| / 2) := by
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have harg : |Complex.arg (cEta η u)| ≤ Real.pi / 2 :=
      Complex.abs_arg_le_pi_div_two_iff.mpr (by rw [cEta_re]; exact hη)
    have : |Complex.arg (cEta η u) * z.im| ≤ Real.pi / 2 * |z.im| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right harg (abs_nonneg _)
    have := (abs_le.mp this).2
    linarith
  have hπ0 : 0 ≤ Real.pi ^ (-z.re) := Real.rpow_nonneg Real.pi_pos.le _
  have hc0 : 0 ≤ ‖cEta η u‖ ^ (-z.re) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖cEta η u‖ ^ (-z.re) / Real.exp (Complex.arg (cEta η u) * -z.im)
      = ‖cEta η u‖ ^ (-z.re) * (1 / Real.exp (Complex.arg (cEta η u) * -z.im)) := by ring
    _ ≤ (Real.pi ^ (-z.re) * (|u| ^ (-z.re) + 1)) * Real.exp (Real.pi * |z.im| / 2) := by
        apply mul_le_mul _ hexp (by positivity) (by positivity)
        calc ‖cEta η u‖ ^ (-z.re) ≤ (Real.pi * min |u| 1) ^ (-z.re) := h1.trans h2
          _ = Real.pi ^ (-z.re) * (min |u| 1) ^ (-z.re) := h3
          _ ≤ Real.pi ^ (-z.re) * (|u| ^ (-z.re) + 1) := mul_le_mul_of_nonneg_left h4 hπ0

/-- |H(u)| ≤ whatC (1+T)^4 e^{1/2} for |u| ≤ 1. -/
theorem norm_Hker_le_const {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {u : ℝ}
    (hu : |u| ≤ 1) : ‖Hker σ T u‖ ≤ whatC * (1 + T) ^ 4 * Real.exp (1 / 2) := by
  have h := norm_Hker_le hσ0 hσ1 hT u
  have hD : Dsigma σ u ≤ 1 := by
    unfold Dsigma
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ σ ^ 2 * (max (|u| - 1 / σ) 0) ^ 2 := by positivity
    have e : -(σ ^ 2 * (max (|u| - 1 / σ) 0) ^ 2) / 4 = -((σ ^ 2 * (max (|u| - 1 / σ) 0) ^ 2) / 4) := by
      ring
    rw [e]
    linarith [div_nonneg this (by norm_num : (0 : ℝ) ≤ 4)]
  have hD0 : 0 ≤ Dsigma σ u := by unfold Dsigma; positivity
  have he : Real.exp (|u| / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
  have hC : 0 ≤ whatC * (1 + T) ^ 4 := mul_nonneg whatC_pos.le (by positivity)
  calc ‖Hker σ T u‖ ≤ whatC * (1 + T) ^ 4 * (Real.exp (|u| / 2) * Dsigma σ u) := h
    _ ≤ whatC * (1 + T) ^ 4 * (Real.exp (1 / 2) * 1) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact mul_le_mul he hD hD0 (Real.exp_pos _).le
    _ = whatC * (1 + T) ^ 4 * Real.exp (1 / 2) := by ring

/-- |u|^{−x} is integrable on [−1, 1] for x < 1. -/
theorem integrableOn_abs_rpow_Icc {x : ℝ} (hx : x < 1) :
    IntegrableOn (fun u : ℝ => |u| ^ (-x)) (Icc (-1) 1) := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-x)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun u : ℝ => (-u) ^ (-x)) volume (-0) (-1) :=
    (IntervalIntegrable.iff_comp_neg).mp h1
  rw [neg_zero] at h2
  have h1' : IntegrableOn (fun u : ℝ => u ^ (-x)) (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp h1
  have h2' : IntegrableOn (fun u : ℝ => (-u) ^ (-x)) (Icc (-1) 0) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp h2.symm
  have e1 : IntegrableOn (fun u : ℝ => |u| ^ (-x)) (Icc 0 1) := by
    refine h1'.congr_fun (fun u hu => ?_) measurableSet_Icc
    simp only
    rw [abs_of_nonneg hu.1]
  have e2 : IntegrableOn (fun u : ℝ => |u| ^ (-x)) (Icc (-1) 0) := by
    refine h2'.congr_fun (fun u hu => ?_) measurableSet_Icc
    simp only
    rw [abs_of_nonpos hu.2]
  have := e2.union e1
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this

/-- |u|^{−x} |H(u)| is integrable on ℝ for x < 1 (bounded H near 0, |u|^{−x} ≤ 1 for |u| ≥ 1). -/
theorem integrable_abs_rpow_mul_norm_Hker {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T)
    {x : ℝ} (hx0 : 0 < x) (hx : x < 1) : Integrable fun u : ℝ => |u| ^ (-x) * ‖Hker σ T u‖ := by
  have hH := continuous_Hker hσ0 hσ1 hT
  have hmeas : AEStronglyMeasurable (fun u : ℝ => |u| ^ (-x) * ‖Hker σ T u‖) volume := by
    apply Measurable.aestronglyMeasurable
    exact (measurable_id.abs.pow_const _).mul hH.measurable.norm
  have hIcc : IntegrableOn (fun u : ℝ => |u| ^ (-x) * ‖Hker σ T u‖) (Icc (-1) 1) := by
    refine ((integrableOn_abs_rpow_Icc hx).mul_const
      (whatC * (1 + T) ^ 4 * Real.exp (1 / 2))).mono' hmeas.restrict ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_Hker_le_const hσ0 hσ1 hT (abs_le.mpr hu))
      (Real.rpow_nonneg (abs_nonneg u) _)
  have hcompl : IntegrableOn (fun u : ℝ => |u| ^ (-x) * ‖Hker σ T u‖) (Icc (-1) 1)ᶜ := by
    refine (integrable_Hker hσ0 hσ1 hT).norm.integrableOn.mono' hmeas.restrict ?_
    rw [ae_restrict_iff' measurableSet_Icc.compl]
    refine Filter.Eventually.of_forall fun u hu => ?_
    have h1 : 1 ≤ |u| := by
      by_contra hcon
      push Not at hcon
      exact hu ⟨(abs_le.mp hcon.le).1, (abs_le.mp hcon.le).2⟩
    have h2 : |u| ^ (-x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc |u| ^ (-x) * ‖Hker σ T u‖ ≤ 1 * ‖Hker σ T u‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖Hker σ T u‖ := one_mul _
  have := hIcc.union hcompl
  rwa [union_compl_self, integrableOn_univ] at this

/-- The dominator K (|u|^{−x} + 1) |H(u)| is integrable for x < 1. -/
theorem integrable_dominator {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {x : ℝ}
    (hx0 : 0 < x) (hx : x < 1) (K : ℝ) :
    Integrable fun u : ℝ => K * ((|u| ^ (-x) + 1) * ‖Hker σ T u‖) := by
  have := ((integrable_abs_rpow_mul_norm_Hker hσ0 hσ1 hT hx0 hx).add
    (integrable_Hker hσ0 hσ1 hT).norm).const_mul K
  refine this.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply]
  ring

theorem ae_ne_zero : ∀ᵐ u : ℝ, u ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  exact measure_singleton 0

theorem aestronglyMeasurable_Hker_cpow {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (z : ℂ)
    (η : ℝ) : AEStronglyMeasurable (fun u : ℝ => Hker σ T u * (Complex.Gamma z * (cEta η u) ^ (-z)))
      volume := by
  apply Measurable.aestronglyMeasurable
  exact (continuous_Hker hσ0 hσ1 hT).measurable.mul
    (measurable_const.mul ((continuous_cEta_u η).measurable.pow_const _))

/-- The pointwise bound by the dominator, for η ≥ 0 and u ≠ 0. -/
theorem norm_Hker_cpow_le {σ T : ℝ} {z : ℂ} (hx : 0 < z.re) {η : ℝ} (hη : 0 ≤ η) {u : ℝ}
    (hu : u ≠ 0) :
    ‖Hker σ T u * (Complex.Gamma z * (cEta η u) ^ (-z))‖ ≤
      (‖Complex.Gamma z‖ * Real.exp (Real.pi * |z.im| / 2) * Real.pi ^ (-z.re)) *
        ((|u| ^ (-z.re) + 1) * ‖Hker σ T u‖) := by
  rw [norm_mul, norm_mul]
  have h := norm_cEta_cpow_le hx hη hu
  have hΓ := norm_nonneg (Complex.Gamma z)
  have hH := norm_nonneg (Hker σ T u)
  calc ‖Hker σ T u‖ * (‖Complex.Gamma z‖ * ‖(cEta η u) ^ (-z)‖)
      ≤ ‖Hker σ T u‖ * (‖Complex.Gamma z‖ *
        (Real.pi ^ (-z.re) * (|u| ^ (-z.re) + 1) * Real.exp (Real.pi * |z.im| / 2))) := by
        gcongr
    _ = _ := by ring

/-- The integrand at η is integrable for every η ≥ 0 (in particular at η = 0). -/
theorem integrable_Hker_cpow {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (hx0 : 0 < z.re) (hx1 : z.re < 1) {η : ℝ} (hη : 0 ≤ η) :
    Integrable fun u : ℝ => Hker σ T u * (Complex.Gamma z * (cEta η u) ^ (-z)) := by
  refine (integrable_dominator hσ0 hσ1 hT hx0 hx1
    (‖Complex.Gamma z‖ * Real.exp (Real.pi * |z.im| / 2) * Real.pi ^ (-z.re))).mono'
    (aestronglyMeasurable_Hker_cpow hσ0 hσ1 hT z η) ?_
  filter_upwards [ae_ne_zero] with u hu
  exact norm_Hker_cpow_le hx0 hη hu

/-- The limit η → 0+ (line 621-623, dominated convergence for x < 1). -/
theorem tendsto_integral_Hker_cpow {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (hx0 : 0 < z.re) (hx1 : z.re < 1) :
    Tendsto (fun η : ℝ => ∫ u : ℝ, Hker σ T u * (Complex.Gamma z * (cEta η u) ^ (-z))) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ, Hker σ T u * (Complex.Gamma z * (cEta 0 u) ^ (-z)))) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrable_dominator hσ0 hσ1 hT hx0 hx1
      (‖Complex.Gamma z‖ * Real.exp (Real.pi * |z.im| / 2) * Real.pi ^ (-z.re))) ?_
  · exact Eventually.of_forall fun η => aestronglyMeasurable_Hker_cpow hσ0 hσ1 hT z η
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : 0 < η := hη
    filter_upwards [ae_ne_zero] with u hu
    exact norm_Hker_cpow_le hx0 hη.le hu
  · filter_upwards [ae_ne_zero] with u hu
    apply Tendsto.const_mul
    apply Tendsto.const_mul
    have hbase : Tendsto (fun η : ℝ => cEta η u) (𝓝[>] 0) (𝓝 (cEta 0 u)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_cEta_η u).tendsto 0)
    exact ((continuousAt_cpow_const (cEta_mem_slitPlane hu)).tendsto).comp hbase

/-- Ŵ_+(z) = ∫ H(u) Γ(z) (−2πi a(u))^{−z} du for 0 < Re z < 1. -/
theorem What_pos_eq_integral_cpow {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (hx0 : 0 < z.re) (hx1 : z.re < 1) :
    What σ T 1 z = ∫ u : ℝ, Hker σ T u * (Complex.Gamma z * (cEta 0 u) ^ (-z)) := by
  have h1 := tendsto_Mreg hσ0 hσ1 hT (ε := 1) (by simp) hx0
  have h2 := tendsto_integral_Hker_cpow hσ0 hσ1 hT hx0 hx1
  have h3 : Tendsto (fun η : ℝ => Mreg σ T 1 η z) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ, Hker σ T u * (Complex.Gamma z * (cEta 0 u) ^ (-z)))) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : 0 < η := hη
    exact (Mreg_eq_integral_Hker hσ0 hσ1 hT hx0 hη).symm
  exact tendsto_nhds_unique h1 h3

/-! ## The branch of (−2πi a)^{−z} (lines 624-625) -/

theorem cEta_zero (u : ℝ) : cEta 0 u = -(2 * Real.pi * I * (aFun u : ℂ)) := by
  simp [cEta]

/-- For a(u) > 0: (−2πi a)^{−z} = (2π)^{−z} e^{iπz/2} a^{−z}. -/
theorem cEta_zero_cpow_pos (z : ℂ) {u : ℝ} (hu : 0 < u) :
    (cEta 0 u) ^ (-z) = Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp ((Real.pi : ℂ) * I * z / 2) * ((aFun u : ℝ) : ℂ) ^ (-z) := by
  have ha : 0 < aFun u := aFun_pos_of_pos hu
  have h2πa : 0 < 2 * Real.pi * aFun u := by positivity
  have hc : cEta 0 u = ((2 * Real.pi * aFun u : ℝ) : ℂ) * (-I) := by
    rw [cEta_zero]; push_cast; ring
  have hne : ((2 * Real.pi * aFun u : ℝ) : ℂ) * (-I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast h2πa.ne') (neg_ne_zero.mpr I_ne_zero)
  rw [hc, Complex.cpow_def_of_ne_zero hne, Complex.log_ofReal_mul h2πa (neg_ne_zero.mpr I_ne_zero),
    Complex.log_neg_I, Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'),
    ← Complex.ofReal_log ha.le, Real.log_mul (by positivity) ha.ne', ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For a(u) < 0: (−2πi a)^{−z} = (2π)^{−z} e^{−iπz/2} (−a)^{−z}. -/
theorem cEta_zero_cpow_neg (z : ℂ) {u : ℝ} (hu : u < 0) :
    (cEta 0 u) ^ (-z) = Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp (-((Real.pi : ℂ) * I * z / 2)) * ((-aFun u : ℝ) : ℂ) ^ (-z) := by
  have ha : 0 < -aFun u := by linarith [aFun_neg_of_neg hu]
  have h2πa : 0 < 2 * Real.pi * -aFun u := by positivity
  have hc : cEta 0 u = ((2 * Real.pi * -aFun u : ℝ) : ℂ) * I := by
    rw [cEta_zero]; push_cast; ring
  have hne : ((2 * Real.pi * -aFun u : ℝ) : ℂ) * I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast h2πa.ne') I_ne_zero
  rw [hc, Complex.cpow_def_of_ne_zero hne, Complex.log_ofReal_mul h2πa I_ne_zero,
    Complex.log_I, Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'),
    ← Complex.ofReal_log ha.le, Real.log_mul (by positivity) ha.ne', ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## Proposition 3.4(b) (lines 597-603) -/

/-- I_+(z) := ∫_0^∞ H(u) a(u)^{−z} du (line 600). -/
noncomputable def Iplus (σ T : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), Hker σ T u * ((aFun u : ℝ) : ℂ) ^ (-z)

/-- I_−(z) := ∫_{−∞}^0 H(u) (−a(u))^{−z} du (line 601). -/
noncomputable def Iminus (σ T : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Iio (0 : ℝ), Hker σ T u * ((-aFun u : ℝ) : ℂ) ^ (-z)

/-- The constant Γ(z)(2π)^{−z} e^{iπz/2} is nonzero. -/
theorem Gamma_mul_phase_ne_zero {z : ℂ} (hz : 0 < z.re) (c : ℂ) :
    Complex.Gamma z * Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) * Complex.exp c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hz) (Complex.exp_ne_zero _))
    (Complex.exp_ne_zero _)

/-- **Proposition 3.4(b), absolute convergence of I_+** (line 603). -/
theorem integrableOn_Iplus_integrand {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (hx0 : 0 < z.re) (hx1 : z.re < 1) :
    IntegrableOn (fun u : ℝ => Hker σ T u * ((aFun u : ℝ) : ℂ) ^ (-z)) (Ioi 0) := by
  have h := (integrable_Hker_cpow hσ0 hσ1 hT hx0 hx1 le_rfl).integrableOn (s := Ioi 0)
  have hne := Gamma_mul_phase_ne_zero hx0 ((Real.pi : ℂ) * I * z / 2)
  have h' : IntegrableOn (fun u : ℝ => (Complex.Gamma z *
      Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) * Complex.exp ((Real.pi : ℂ) * I * z / 2))⁻¹ *
      (Hker σ T u * (Complex.Gamma z * (cEta 0 u) ^ (-z)))) (Ioi 0) := h.const_mul _
  refine h'.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu : 0 < u := hu
  have hΓ : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hx0
  simp only
  rw [cEta_zero_cpow_pos z hu]
  field_simp

/-- **Proposition 3.4(b), absolute convergence of I_−** (line 603). -/
theorem integrableOn_Iminus_integrand {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (hx0 : 0 < z.re) (hx1 : z.re < 1) :
    IntegrableOn (fun u : ℝ => Hker σ T u * ((-aFun u : ℝ) : ℂ) ^ (-z)) (Iio 0) := by
  have h := (integrable_Hker_cpow hσ0 hσ1 hT hx0 hx1 le_rfl).integrableOn (s := Iio 0)
  have hne := Gamma_mul_phase_ne_zero hx0 (-((Real.pi : ℂ) * I * z / 2))
  have h' : IntegrableOn (fun u : ℝ => (Complex.Gamma z *
      Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) * Complex.exp (-((Real.pi : ℂ) * I * z / 2)))⁻¹ *
      (Hker σ T u * (Complex.Gamma z * (cEta 0 u) ^ (-z)))) (Iio 0) := h.const_mul _
  refine h'.congr_fun (fun u hu => ?_) measurableSet_Iio
  have hu : u < 0 := hu
  have hΓ : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hx0
  simp only
  rw [cEta_zero_cpow_neg z hu]
  field_simp

/-- **Proposition 3.4(b)** (lines 597-602): for 0 < Re z < 1,
    Ŵ_+(z) = Γ(z)(2π)^{−z}[e^{iπz/2} I_+(z) + e^{−iπz/2} I_−(z)], with (2π)^{−z} = exp(−z log 2π). -/
theorem What_pos_eq_Iplus_Iminus {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (hx0 : 0 < z.re) (hx1 : z.re < 1) :
    What σ T 1 z = Complex.Gamma z * Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) *
      (Complex.exp ((Real.pi : ℂ) * I * z / 2) * Iplus σ T z +
        Complex.exp (-((Real.pi : ℂ) * I * z / 2)) * Iminus σ T z) := by
  rw [What_pos_eq_integral_cpow hσ0 hσ1 hT hx0 hx1]
  have hint := integrable_Hker_cpow hσ0 hσ1 hT hx0 hx1 (η := 0) le_rfl
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn,
    setIntegral_congr_set (Iio_ae_eq_Iic (a := (0 : ℝ))).symm]
  have hpos : ∫ u in Ioi (0 : ℝ), Hker σ T u * (Complex.Gamma z * (cEta 0 u) ^ (-z)) =
      Complex.Gamma z * Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * I * z / 2) * Iplus σ T z := by
    unfold Iplus
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu : 0 < u := hu
    simp only
    rw [cEta_zero_cpow_pos z hu]
    ring
  have hneg : ∫ u in Iio (0 : ℝ), Hker σ T u * (Complex.Gamma z * (cEta 0 u) ^ (-z)) =
      Complex.Gamma z * Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) *
        Complex.exp (-((Real.pi : ℂ) * I * z / 2)) * Iminus σ T z := by
    unfold Iminus
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Iio
    intro u hu
    have hu : u < 0 := hu
    simp only
    rw [cEta_zero_cpow_neg z hu]
    ring
  rw [hpos, hneg]
  ring

end ZetaGap.Paper1
