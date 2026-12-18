/-
  ZetaGap/Paper1/Section6Mass.lean -- the masses 𝔪(W_out) and 𝔪(W_in) of
  Corollary 6.3 (lines 1975, 1979) by Fubini, and the Gaussian tail bound
  erfc(x) ≤ e^{-x²} (line 298: "erfc(v) ≤ e^{-v²} for v ≥ 0").

  Both weights are convolutions of the Gaussian G_σ with the indicator of
  an interval, so ∫_ℝ W = |interval| · ∫_ℝ G_σ = |interval| (Mathlib's
  `integral_convolution`). This discharges the fields `wout_mass` and
  `win_mass` of `Section6Inputs`.
-/
import ZetaGap.Paper1.Section6Defs
import ZetaGap.Paper1.Section6Asymptotics

open MeasureTheory Set

namespace ZetaGap.Paper1

/-! ## ∫_ℝ G_σ = 1 -/

theorem gaussR_eq (σ : ℝ) (v : ℝ) :
    gaussR σ v = (σ * Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 / σ ^ 2) * v ^ 2) := by
  unfold gaussR
  congr 2
  ring

theorem integrable_gaussR {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussR σ) := by
  have h : gaussR σ = fun v => (σ * Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 / σ ^ 2) * v ^ 2) := by
    funext v; exact gaussR_eq σ v
  rw [h]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

/-- ∫_ℝ G_σ = 1 (line 231: G_σ is the normalised Gaussian). -/
theorem integral_gaussR {σ : ℝ} (hσ : 0 < σ) : ∫ v, gaussR σ v = 1 := by
  have h : (fun v => gaussR σ v) = fun v => (σ * Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 / σ ^ 2) * v ^ 2) := by
    funext v; exact gaussR_eq σ v
  rw [h, MeasureTheory.integral_const_mul, integral_gaussian]
  have hπ := Real.pi_pos
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hπ
  have h1 : Real.pi / (1 / σ ^ 2) = Real.pi * σ ^ 2 := by field_simp
  rw [h1, Real.sqrt_mul hπ.le, Real.sqrt_sq hσ.le]
  field_simp

/-! ## The interval convolution -/

/-- ∫_a^b g(t − u) du as the convolution 1_{(a,b]} ⋆ g. -/
theorem intervalConv_eq (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (fun t => ∫ u in a..b, g (t - u)) =
      convolution ((Ioc a b).indicator fun _ => (1 : ℝ)) g (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext t
  rw [convolution_def, intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1
  funext u
  by_cases hu : u ∈ Ioc a b <;> simp [hu]

theorem integrable_indicator_Ioc_one (a b : ℝ) :
    Integrable ((Ioc a b).indicator fun _ => (1 : ℝ)) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const measure_Ioc_lt_top.ne (by simp)

theorem integral_indicator_Ioc_one {a b : ℝ} (hab : a ≤ b) :
    ∫ u, (Ioc a b).indicator (fun _ => (1 : ℝ)) u = b - a := by
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_one, Real.volume_real_Ioc]
  rw [max_eq_left (by linarith)]

/-- The interval convolution of an integrable g is integrable. -/
theorem integrable_intervalConv {g : ℝ → ℝ} (hg : Integrable g) {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun t => ∫ u in a..b, g (t - u)) := by
  rw [intervalConv_eq g hab]
  exact (integrable_indicator_Ioc_one a b).integrable_convolution _ hg

/-- Fubini: ∫_ℝ ∫_a^b g(t − u) du dt = (b − a) ∫_ℝ g. -/
theorem integral_intervalConv {g : ℝ → ℝ} (hg : Integrable g) {a b : ℝ} (hab : a ≤ b) :
    ∫ t, ∫ u in a..b, g (t - u) = (b - a) * ∫ v, g v := by
  have h := intervalConv_eq g hab
  calc ∫ t, ∫ u in a..b, g (t - u)
      = ∫ t, convolution ((Ioc a b).indicator fun _ => (1 : ℝ)) g (ContinuousLinearMap.lsmul ℝ ℝ)
          volume t := by rw [← h]
    _ = (b - a) * ∫ v, g v := by
        rw [integral_convolution _ (integrable_indicator_Ioc_one a b) hg,
          integral_indicator_Ioc_one hab]
        simp
        ring

/-! ## 𝔪(W_out) = σ/π (line 1979, with b' = 1) -/

/-- **Corollary 6.3(b), second clause** (line 1979), with b' = 1:
    𝔪(W_out) = σ/π. -/
theorem mWout_eq {σ T : ℝ} (hσ : 0 < σ) : mWout σ T = σ / Real.pi := by
  have hg := integrable_gaussR (σ := 2 * σ) (by positivity)
  have h1 := integrable_intervalConv hg (a := T) (b := T + σ) (by linarith)
  have h2 := integrable_intervalConv hg (a := -(T + σ)) (b := -T) (by linarith)
  have hW : (fun t => Wout σ T t) = fun t =>
      (∫ u in T..(T + σ), gaussR (2 * σ) (t - u)) +
        ∫ u in (-(T + σ))..(-T), gaussR (2 * σ) (t - u) := rfl
  unfold mWout
  rw [hW, integral_add h1 h2, integral_intervalConv hg (by linarith),
    integral_intervalConv hg (by linarith), integral_gaussR (by positivity)]
  have hπ := Real.pi_pos
  field_simp
  ring

/-- The field `Section6Inputs.wout_mass` as a theorem. -/
theorem wout_mass_holds : ∀ σ T : ℝ, 0 < σ → 0 < T → mWout σ T = σ / Real.pi :=
  fun _σ _T hσ _ => mWout_eq hσ

/-! ## 𝔪(W_in) = (T + δ)/(π · mass) -/

/-- ∫_ℝ W_in = 2(T+δ)/(1 − erfc(δ/σ)) (line 2006-2007). -/
theorem integral_Win {σ T δ : ℝ} (hσ : 0 < σ) (hTδ : 0 ≤ T + δ) :
    ∫ t, Win σ T δ t = 2 * (T + δ) / gaussMass σ δ := by
  have hg := integrable_gaussR hσ
  have hW : (fun t => Win σ T δ t) = fun t =>
      (∫ u in (-(T + δ))..(T + δ), gaussR σ (t - u)) * (gaussMass σ δ)⁻¹ := by
    funext t; unfold Win; rw [div_eq_mul_inv]
  rw [hW, MeasureTheory.integral_mul_const, integral_intervalConv hg (by linarith), integral_gaussR hσ]
  ring

theorem mWin_eq {σ T δ : ℝ} (hσ : 0 < σ) (hTδ : 0 ≤ T + δ) :
    mWin σ T δ = (T + δ) / (Real.pi * gaussMass σ δ) := by
  unfold mWin
  rw [integral_Win hσ hTδ]
  have hπ := Real.pi_pos
  field_simp

/-! ## The Gaussian tail: erfc(δ/σ) ≤ e^{-δ²/σ²} (line 298) -/

/-- For v ≥ δ ≥ 0: G_σ(v) ≤ e^{-δ²/σ²} G_σ(v − δ), from v² ≥ δ² + (v−δ)². -/
theorem gaussR_le_shift {σ δ v : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) (hv : δ ≤ v) :
    gaussR σ v ≤ Real.exp (-(δ ^ 2) / σ ^ 2) * gaussR σ (v - δ) := by
  unfold gaussR
  have hc : 0 ≤ (σ * Real.sqrt Real.pi)⁻¹ := by positivity
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [← Real.exp_add, Real.exp_le_exp]
  have hσ2 : 0 < σ ^ 2 := by positivity
  rw [← add_div, div_le_div_iff_of_pos_right hσ2]
  nlinarith

/-- ∫_{Ioi δ} f(v − δ) dv = ∫_{Ioi 0} f, by translation. -/
theorem setIntegral_Ioi_sub (f : ℝ → ℝ) (δ : ℝ) :
    ∫ v in Ioi δ, f (v - δ) = ∫ v in Ioi 0, f v := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have h : (Ioi δ).indicator (fun v => f (v - δ)) = fun v => (Ioi 0).indicator f (v - δ) := by
    funext v
    by_cases hv : v ∈ Ioi δ
    · have hv' : v - δ ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi] at hv ⊢; linarith
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv']
    · have hv' : v - δ ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi] at hv ⊢; linarith
      rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv']
  rw [h, MeasureTheory.integral_sub_right_eq_self]

/-- ∫_{Ioi 0} G_σ = 1/2. -/
theorem integral_gaussR_Ioi {σ : ℝ} (hσ : 0 < σ) : ∫ v in Ioi 0, gaussR σ v = 1 / 2 := by
  have h : (fun v => gaussR σ v) = fun v => (σ * Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 / σ ^ 2) * v ^ 2) := by
    funext v; exact gaussR_eq σ v
  rw [h, MeasureTheory.integral_const_mul, integral_gaussian_Ioi]
  have hπ := Real.pi_pos
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hπ
  have h1 : Real.pi / (1 / σ ^ 2) = Real.pi * σ ^ 2 := by field_simp
  rw [h1, Real.sqrt_mul hπ.le, Real.sqrt_sq hσ.le]
  field_simp

/-- The one-sided tail: ∫_{Ioi δ} G_σ ≤ (1/2) e^{-δ²/σ²} for δ ≥ 0. -/
theorem gaussR_tail_le {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) :
    ∫ v in Ioi δ, gaussR σ v ≤ 1 / 2 * Real.exp (-(δ ^ 2) / σ ^ 2) := by
  have hg := integrable_gaussR hσ
  have hshift : Integrable (fun v => gaussR σ (v - δ)) := hg.comp_sub_right δ
  calc ∫ v in Ioi δ, gaussR σ v
      ≤ ∫ v in Ioi δ, Real.exp (-(δ ^ 2) / σ ^ 2) * gaussR σ (v - δ) := by
        apply setIntegral_mono_on hg.integrableOn (hshift.const_mul _).integrableOn measurableSet_Ioi
        intro v hv
        exact gaussR_le_shift hσ hδ (le_of_lt hv)
    _ = Real.exp (-(δ ^ 2) / σ ^ 2) * ∫ v in Ioi δ, gaussR σ (v - δ) :=
        MeasureTheory.integral_const_mul _ _
    _ = Real.exp (-(δ ^ 2) / σ ^ 2) * (1 / 2) := by
        rw [setIntegral_Ioi_sub (gaussR σ) δ, integral_gaussR_Ioi hσ]
    _ = 1 / 2 * Real.exp (-(δ ^ 2) / σ ^ 2) := by ring

/-- 1 − erfc(δ/σ) = 1 − 2∫_{Ioi δ} G_σ: the mass of [−δ,δ] against the two tails. -/
theorem gaussMass_eq {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) :
    gaussMass σ δ = 1 - 2 * ∫ v in Ioi δ, gaussR σ v := by
  have hg := integrable_gaussR hσ
  have h1 := MeasureTheory.integral_add_compl (μ := volume) (f := gaussR σ)
    (measurableSet_Ioc (a := -δ) (b := δ)) hg
  rw [integral_gaussR hσ, Set.compl_Ioc] at h1
  rw [MeasureTheory.setIntegral_union (Iic_disjoint_Ioi (by linarith)) measurableSet_Ioi
    hg.integrableOn hg.integrableOn] at h1
  have heven : ∫ v in Iic (-δ), gaussR σ v = ∫ v in Ioi δ, gaussR σ v := by
    have h2 := integral_comp_neg_Iic (-δ) (gaussR σ)
    rw [neg_neg] at h2
    rw [← h2]
    congr 1
    funext v
    unfold gaussR
    rw [neg_sq]
  unfold gaussMass
  rw [intervalIntegral.integral_of_le (by linarith)]
  linarith

/-- "erfc(δ_σ/σ) ≤ e^{-log(1/σ)} = σ" (lines 1986-1987): 1 − G-mass of [−δ,δ] ≤ e^{-δ²/σ²}. -/
theorem one_sub_gaussMass_le {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) :
    1 - gaussMass σ δ ≤ Real.exp (-(δ ^ 2) / σ ^ 2) := by
  rw [gaussMass_eq hσ hδ]
  have := gaussR_tail_le hσ hδ
  linarith

theorem gaussMass_le_one {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) : gaussMass σ δ ≤ 1 := by
  rw [gaussMass_eq hσ hδ]
  have : 0 ≤ ∫ v in Ioi δ, gaussR σ v :=
    setIntegral_nonneg measurableSet_Ioi fun v _ => (gaussR_pos hσ v).le
  linarith

/-- At δ = δ_σ with 0 < σ < 1: e^{-δ_σ²/σ²} = σ. -/
theorem exp_neg_deltaSigma_sq {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    Real.exp (-(deltaSigma σ ^ 2) / σ ^ 2) = σ := by
  unfold deltaSigma
  have hlog : 0 ≤ Real.log (1 / σ) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  rw [mul_pow, Real.sq_sqrt hlog]
  have hσ2 : σ ^ 2 ≠ 0 := by positivity
  rw [show -(σ ^ 2 * Real.log (1 / σ)) / σ ^ 2 = -Real.log (1 / σ) by field_simp,
    Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-! ## 𝔪(W_in) = (T/π)(1 + O(δ_σ/T + σ)) (line 1975) -/

/-- **Corollary 6.3(a), second clause** (line 1975): for 0 < σ ≤ 1/2 and
    T > 0, |𝔪(W_in) − T/π| ≤ 2 (T/π)(δ_σ/T + σ), from 2π𝔪(W_in) =
    2(T+δ_σ)/(1 − erfc(δ_σ/σ)) and 1 − erfc(δ_σ/σ) ≥ 1 − σ ≥ 1/2. -/
theorem mWin_sub_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hT : 0 < T) :
    |mWin σ T (deltaSigma σ) - T / Real.pi|
      ≤ 2 * (T / Real.pi) * (deltaSigma σ / T + σ) := by
  have hπ := Real.pi_pos
  set δ := deltaSigma σ with hδdef
  have hδ0 : 0 ≤ δ := deltaSigma_nonneg hσ0.le
  have hmass_lo : 1 - σ ≤ gaussMass σ δ := by
    have := one_sub_gaussMass_le hσ0 hδ0
    rw [hδdef, exp_neg_deltaSigma_sq hσ0 (by linarith)] at this
    linarith
  have hmass_hi := gaussMass_le_one hσ0 hδ0
  have hmass_pos : 0 < gaussMass σ δ := by linarith
  have hm := mWin_eq (σ := σ) (T := T) (δ := δ) hσ0 (by linarith)
  rw [hm]
  -- m − T/π = (T + δ − T·mass)/(π·mass)
  have hdiff : (T + δ) / (Real.pi * gaussMass σ δ) - T / Real.pi
      = (T + δ - T * gaussMass σ δ) / (Real.pi * gaussMass σ δ) := by
    field_simp
  rw [hdiff, abs_of_nonneg]
  · rw [div_le_iff₀ (by positivity)]
    -- T + δ − T·mass ≤ 2(T/π)(δ/T + σ)·π·mass, using mass ≥ 1 − σ ≥ 1/2 and mass ≤ 1
    have hTδ : T + δ - T * gaussMass σ δ ≤ δ + T * σ := by nlinarith
    have hrhs : 2 * (T / Real.pi) * (δ / T + σ) * (Real.pi * gaussMass σ δ)
        = 2 * (δ + T * σ) * gaussMass σ δ := by
      field_simp
    rw [hrhs]
    have h2 : 1 ≤ 2 * gaussMass σ δ := by linarith
    have hpos : 0 ≤ δ + T * σ := by positivity
    nlinarith
  · apply div_nonneg _ (by positivity)
    nlinarith

/-- The field `Section6Inputs.win_mass` as a theorem (C = 2, Q₀ from σ(q) ≤ 1/2). -/
theorem win_mass_holds : ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∃ C : ℝ, 0 ≤ C ∧ ∃ Q₀ : ℕ,
    ∀ q : ℕ, q.Prime → Q₀ ≤ q → ∀ T : ℝ, InWindow A T₀ q T →
      |mWin (sigma q) T (deltaSigma (sigma q)) - T / Real.pi|
        ≤ C * (T / Real.pi) * (deltaSigma (sigma q) / T + sigma q) := by
  intro A T₀ _ hT₀
  obtain ⟨Q₁, hQ₁⟩ := sigma_eventually_le (δ := 1 / 2) (by norm_num)
  refine ⟨2, by norm_num, max Q₁ 2, fun q _ hQ T hT => ?_⟩
  have hσ0 : 0 < sigma q := sigma_pos ((le_max_right _ _).trans hQ)
  have hσ1 : sigma q ≤ 1 / 2 := hQ₁ q ((le_max_left _ _).trans hQ)
  exact mWin_sub_le hσ0 hσ1 (lt_of_lt_of_le hT₀ hT.1)

end ZetaGap.Paper1
