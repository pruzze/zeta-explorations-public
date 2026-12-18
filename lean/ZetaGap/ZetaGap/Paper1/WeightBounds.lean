/-
  ZetaGap/Paper1/WeightBounds.lean -- Lemma 2.3(c) and the asymptotic part of
  Lemma 2.3(d) (milestone M3a): the two fields `weight_le` and `mw_asymp` of
  `Paper1InputsRest` as theorems.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  The paper (lines 262-265, proofs lines 306-320):

    (c) w ≤ 1 + c₂σ on ℝ, from (eq:ratio) and
        c₂ := sup_{0<σ'≤1} σ'^{-1} ∫ G_{σ'}(v)[(1+2|v|+4v²)² − 1] dv (line 238-240);
    (d) ∫|w − 1_S| ≤ 2c₂Tσ + 2σ/√π, hence 𝔪(w) = (T/π)(1 + O(σ + σ/T)).

  Here c₂ is made explicit: with a := |v|/σ and σ ≤ 1,
    (1+2|v|+4v²)² − 1 = 4σa + 12σ²a² + 16σ³a³ + 16σ⁴a⁴ ≤ 48σ(1+a²)² ≤ 384σ e^{a²/2},
  so G_σ(v)[(1+2|v|+4v²)² − 1] ≤ 384 π^{-1/2} e^{-v²/(2σ²)} and the integral is
  at most 384√2 σ ≤ 600σ. For (d) only the asymptotic clause is needed (the
  field `mw_asymp`): by Fubini, ∫_ℝ w − 2T = ∫_S ∫_ℝ G_σ(t−u)[r(t,u)² − 1] dt du
  with |r² − 1| ≤ (1+2|t−u|+4|t−u|²)² − 1 (lines 311-314), so
  |∫ w − 2T| ≤ 2T · c₂σ; the second term 2σ/√π of the paper's L¹ bound does
  not appear in the integral (its two parts cancel exactly).
-/
import ZetaGap.Paper1.Section6Compare
import ZetaGap.Paper1.Standing

open MeasureTheory Set

namespace ZetaGap.Paper1

/-! ## The excess (1+2a+4a²)² − 1 -/

/-- The explicit constant c₂ of Lemma 2.3(c),(d) used here (the paper's c₂ is
    the supremum at line 238-240; 600 ≥ 384√2 bounds it). -/
def cTwo : ℝ := 600

theorem cTwo_nonneg : 0 ≤ cTwo := by unfold cTwo; norm_num

theorem Pbd_expand (a : ℝ) : Pbd a = 1 + 4 * a + 12 * a ^ 2 + 16 * a ^ 3 + 16 * a ^ 4 := by
  unfold Pbd; ring

/-- 4a + 12a² + 16a³ + 16a⁴ ≤ 48(1+a²)² for a ≥ 0. -/
theorem poly_le_sq {a : ℝ} (_ha : 0 ≤ a) :
    4 * a + 12 * a ^ 2 + 16 * a ^ 3 + 16 * a ^ 4 ≤ 48 * (1 + a ^ 2) ^ 2 := by
  have h1 : 4 * a ≤ 2 + 2 * a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have h2 : 16 * a ^ 3 ≤ 8 * a ^ 2 + 8 * a ^ 4 := by nlinarith [sq_nonneg (a ^ 2 - a), _ha]
  nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]

/-- (1+a²)² ≤ 8 e^{a²/2}. -/
theorem sq_le_exp (a : ℝ) : (1 + a ^ 2) ^ 2 ≤ 8 * Real.exp (a ^ 2 / 2) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := a ^ 2 / 2) (by positivity)
  nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]

/-- For 0 < σ ≤ 1: (1+2|v|+4v²)² − 1 ≤ 384 σ e^{v²/(2σ²)}. -/
theorem Pbd_sub_one_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (v : ℝ) :
    Pbd |v| - 1 ≤ 384 * σ * Real.exp (v ^ 2 / (2 * σ ^ 2)) := by
  set a := |v| / σ with ha_def
  have ha : 0 ≤ a := div_nonneg (abs_nonneg v) hσ0.le
  have hv : |v| = σ * a := by rw [ha_def]; field_simp
  have hσ2 : σ ^ 2 ≤ σ := by nlinarith
  have hσ3 : σ ^ 3 ≤ σ := by nlinarith [sq_nonneg σ, pow_nonneg hσ0.le 3]
  have hσ4 : σ ^ 4 ≤ σ := by nlinarith [sq_nonneg σ, pow_nonneg hσ0.le 4, sq_nonneg (σ ^ 2)]
  have h1 : Pbd |v| - 1 ≤ σ * (4 * a + 12 * a ^ 2 + 16 * a ^ 3 + 16 * a ^ 4) := by
    rw [Pbd_expand, hv]
    have e2 : (σ * a) ^ 2 = σ ^ 2 * a ^ 2 := by ring
    have e3 : (σ * a) ^ 3 = σ ^ 3 * a ^ 3 := by ring
    have e4 : (σ * a) ^ 4 = σ ^ 4 * a ^ 4 := by ring
    rw [e2, e3, e4]
    have ha2 : 0 ≤ a ^ 2 := by positivity
    have ha3 : 0 ≤ a ^ 3 := by positivity
    have ha4 : 0 ≤ a ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hσ2 ha2, mul_le_mul_of_nonneg_right hσ3 ha3,
      mul_le_mul_of_nonneg_right hσ4 ha4]
  have h2 : a ^ 2 / 2 = v ^ 2 / (2 * σ ^ 2) := by
    rw [ha_def, div_pow, sq_abs]; field_simp
  calc Pbd |v| - 1 ≤ σ * (4 * a + 12 * a ^ 2 + 16 * a ^ 3 + 16 * a ^ 4) := h1
    _ ≤ σ * (48 * (1 + a ^ 2) ^ 2) := by gcongr; exact poly_le_sq ha
    _ ≤ σ * (48 * (8 * Real.exp (a ^ 2 / 2))) := by gcongr; exact sq_le_exp a
    _ = 384 * σ * Real.exp (v ^ 2 / (2 * σ ^ 2)) := by rw [h2]; ring

/-- The wide Gaussian e^{-v²/(2σ²)} = σ√2 √π G_{σ√2}(v). -/
theorem exp_eq_gaussR_sqrt_two {σ : ℝ} (hσ0 : 0 < σ) (v : ℝ) :
    Real.exp (-(v ^ 2) / (2 * σ ^ 2)) =
      σ * Real.sqrt 2 * Real.sqrt Real.pi * gaussR (σ * Real.sqrt 2) v := by
  unfold gaussR
  have h2 : (σ * Real.sqrt 2) ^ 2 = 2 * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [h2]
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs2 : 0 < Real.sqrt 2 := by positivity
  field_simp

/-- Pointwise: G_σ(v)[(1+2|v|+4v²)² − 1] ≤ 384 π^{-1/2} e^{-v²/(2σ²)}, for 0 < σ ≤ 1. -/
theorem gaussR_mul_excess_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (v : ℝ) :
    gaussR σ v * (Pbd |v| - 1) ≤
      384 * (Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / (2 * σ ^ 2)) := by
  have hG := gaussR_pos hσ0 v
  have hP := Pbd_sub_one_le hσ0 hσ1 v
  calc gaussR σ v * (Pbd |v| - 1)
      ≤ gaussR σ v * (384 * σ * Real.exp (v ^ 2 / (2 * σ ^ 2))) :=
        mul_le_mul_of_nonneg_left hP hG.le
    _ = 384 * (Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / (2 * σ ^ 2)) := by
        unfold gaussR
        have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        rw [show -(v ^ 2) / (2 * σ ^ 2) = -(v ^ 2) / σ ^ 2 + v ^ 2 / (2 * σ ^ 2) by
          field_simp; ring, Real.exp_add]
        field_simp

theorem excess_nonneg (v : ℝ) : 0 ≤ Pbd |v| - 1 := by
  rw [Pbd_expand]
  have := abs_nonneg v
  nlinarith [pow_nonneg this 2, pow_nonneg this 3, pow_nonneg this 4]

theorem continuous_gaussR_mul_Pbd_abs (σ : ℝ) : Continuous fun v => gaussR σ v * Pbd |v| := by
  unfold Pbd; exact (continuous_gaussR σ).mul (by fun_prop)

/-- G_σ(v)[(1+2|v|+4v²)² − 1] is integrable on ℝ for 0 < σ ≤ 1. -/
theorem integrable_gaussR_mul_excess {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    Integrable fun v => gaussR σ v * (Pbd |v| - 1) := by
  have hg : Integrable fun v =>
      384 * (Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / (2 * σ ^ 2)) := by
    have : (fun v => 384 * (Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / (2 * σ ^ 2))) =
        fun v => 384 * (Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 / (2 * σ ^ 2)) * v ^ 2) := by
      funext v; congr 2; ring
    rw [this]
    exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hcont : Continuous fun v => gaussR σ v * (Pbd |v| - 1) := by
    unfold Pbd; exact (continuous_gaussR σ).mul (by fun_prop)
  refine hg.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussR_pos hσ0 v).le (excess_nonneg v))]
  exact gaussR_mul_excess_le hσ0 hσ1 v

theorem integrable_gaussR_mul_Pbd_abs {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    Integrable fun v => gaussR σ v * Pbd |v| := by
  have h := (integrable_gaussR_mul_excess hσ0 hσ1).add (integrable_gaussR hσ0)
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply]; ring

/-- ∫_ℝ G_σ(v)[(1+2|v|+4v²)² − 1] dv ≤ c₂ σ for 0 < σ ≤ 1 (the definition of
    c₂, line 238-240, with c₂ = 600). -/
theorem integral_gaussR_mul_excess_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ∫ v, gaussR σ v * (Pbd |v| - 1) ≤ cTwo * σ := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hσ' : 0 < σ * Real.sqrt 2 := by positivity
  have hg : Integrable fun v =>
      384 * (Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / (2 * σ ^ 2)) := by
    have : (fun v => 384 * (Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / (2 * σ ^ 2))) =
        fun v => 384 * (Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 / (2 * σ ^ 2)) * v ^ 2) := by
      funext v; congr 2; ring
    rw [this]
    exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  calc ∫ v, gaussR σ v * (Pbd |v| - 1)
      ≤ ∫ v, 384 * (Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / (2 * σ ^ 2)) :=
        integral_mono (integrable_gaussR_mul_excess hσ0 hσ1) hg
          (fun v => gaussR_mul_excess_le hσ0 hσ1 v)
    _ = 384 * (Real.sqrt Real.pi)⁻¹ * (σ * Real.sqrt 2 * Real.sqrt Real.pi) := by
        rw [MeasureTheory.integral_const_mul]
        congr 1
        simp_rw [exp_eq_gaussR_sqrt_two hσ0]
        rw [MeasureTheory.integral_const_mul, integral_gaussR hσ', mul_one]
    _ = 384 * Real.sqrt 2 * σ := by field_simp
    _ ≤ cTwo * σ := by
        unfold cTwo
        have : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith

/-! ## Lemma 2.3(c): w ≤ 1 + c₂σ -/

/-- Lemma 2.3(c), line 262 (proof line 306-307): w(t) ≤ 1 + c₂σ for 0 < σ ≤ 1, T > 0. -/
theorem wR_le_one_add {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (t : ℝ) :
    wR σ T t ≤ 1 + cTwo * σ := by
  have hint := integrable_gaussR_mul_Pbd_abs hσ0 hσ1
  have hnn : ∀ v, 0 ≤ gaussR σ v * Pbd |v| := fun v =>
    mul_nonneg (gaussR_pos hσ0 v).le (Pbd_nonneg _)
  calc wR σ T t ≤ ∫ u in (-T)..T, (fun v => gaussR σ v * Pbd |v|) (t - u) :=
        wR_le_integral_P hσ0 hT t
    _ = ∫ v in (t - T)..(t + T), gaussR σ v * Pbd |v| := by
        rw [intervalIntegral.integral_comp_sub_left (fun v => gaussR σ v * Pbd |v|) t,
          sub_neg_eq_add]
    _ = ∫ v in Ioc (t - T) (t + T), gaussR σ v * Pbd |v| :=
        intervalIntegral.integral_of_le (by linarith)
    _ ≤ ∫ v, gaussR σ v * Pbd |v| :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)
    _ = (∫ v, gaussR σ v) + ∫ v, gaussR σ v * (Pbd |v| - 1) := by
        rw [← integral_add (integrable_gaussR hσ0) (integrable_gaussR_mul_excess hσ0 hσ1)]
        congr 1; funext v; ring
    _ ≤ 1 + cTwo * σ := by
        rw [integral_gaussR hσ0]
        linarith [integral_gaussR_mul_excess_le hσ0 hσ1]

/-- The field `Paper1InputsRest.weight_le` as a theorem, with c₂ = 600. -/
theorem weight_le_holds : ∃ c₂ : ℝ, 0 ≤ c₂ ∧
    ∀ σ T : ℝ, 0 < σ → σ ≤ 1 → 0 < T → ∀ t : ℝ, wR σ T t ≤ 1 + c₂ * σ :=
  ⟨cTwo, cTwo_nonneg, fun _σ _T hσ0 hσ1 hT t => wR_le_one_add hσ0 hσ1 hT t⟩

/-! ## Lemma 2.3(d): ∫ w − 2T -/

/-- The kernel K(t,u) := G_σ(t−u) r(t,u)² with r(t,u) = (1/4+t²)/(1/4+u²), so that
    w(t) = ∫_{-T}^{T} K(t,u) du (line 308-309). -/
noncomputable def wKernel (σ : ℝ) (t u : ℝ) : ℝ :=
  gaussR σ (t - u) * ((1 / 4 + t ^ 2) / (1 / 4 + u ^ 2)) ^ 2

theorem wR_eq_integral_wKernel (σ T t : ℝ) :
    wR σ T t = ∫ u in (-T)..T, wKernel σ t u := by
  rw [wR_eq, ← intervalIntegral.integral_const_mul]
  congr 1; funext u
  unfold wKernel wIntegrand
  have : (1 / 4 + u ^ 2) ≠ 0 := by positivity
  field_simp

theorem continuous_wKernel (σ : ℝ) : Continuous (Function.uncurry (wKernel σ)) := by
  unfold wKernel Function.uncurry
  apply Continuous.mul
  · exact (continuous_gaussR σ).comp (continuous_fst.sub continuous_snd)
  · fun_prop (disch := intro p; positivity)

/-- 1/a ≤ r(t,u) ≤ a with a = 1 + 2|t−u| + 4|t−u|², hence |r² − 1| ≤ a² − 1 (lines 311-314). -/
theorem abs_ratio_sq_sub_one_le (t u : ℝ) :
    |((1 / 4 + t ^ 2) / (1 / 4 + u ^ 2)) ^ 2 - 1| ≤ Pbd |t - u| - 1 := by
  set a := 1 + 2 * |t - u| + 4 * |t - u| ^ 2 with ha_def
  have ha1 : 1 ≤ a := by rw [ha_def]; nlinarith [abs_nonneg (t - u), sq_nonneg |t - u|]
  have hu : 0 < 1 / 4 + u ^ 2 := by positivity
  have ht : 0 < 1 / 4 + t ^ 2 := by positivity
  set r := (1 / 4 + t ^ 2) / (1 / 4 + u ^ 2) with hr_def
  have hr_pos : 0 < r := div_pos ht hu
  have hr_le : r ≤ a := by
    rw [hr_def, div_le_iff₀ hu]
    have := ratio_le t u
    linarith
  have hr_ge : 1 ≤ r * a := by
    have h := ratio_le u t
    rw [abs_sub_comm u t] at h
    rw [hr_def, div_mul_eq_mul_div, le_div_iff₀ hu]
    linarith
  have hP : Pbd |t - u| = a ^ 2 := by unfold Pbd; rw [ha_def]
  rw [hP]
  rw [abs_le]
  constructor
  · -- 1 − r² ≤ a² − 1, from r a ≥ 1: r² a² ≥ 1 and a² + 1/a²-type inequality
    nlinarith [sq_nonneg (a - r), sq_nonneg (a * r - 1), mul_nonneg (sub_nonneg.mpr ha1) hr_pos.le,
      sq_nonneg (a ^ 2 - 1), hr_ge, ha1]
  · nlinarith [hr_le, hr_pos, ha1]

/-- Integrability of K on ℝ × (−T, T] (for the Fubini step). -/
theorem integrable_wKernel_prod {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (_hT : 0 < T) :
    Integrable (Function.uncurry (wKernel σ)) (volume.prod (volume.restrict (Ioc (-T) T))) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry (wKernel σ))
      (volume.prod (volume.restrict (Ioc (-T) T))) :=
    (continuous_wKernel σ).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  have hdom : ∀ t u : ℝ, ‖wKernel σ t u‖ ≤ (fun v => gaussR σ v * Pbd |v|) (t - u) := by
    intro t u
    unfold wKernel Pbd
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussR_pos hσ0 _).le (by positivity))]
    apply mul_le_mul_of_nonneg_left _ (gaussR_pos hσ0 _).le
    have hu : 0 < 1 / 4 + u ^ 2 := by positivity
    have hr := ratio_le t u
    have h0 : 0 ≤ (1 / 4 + t ^ 2) / (1 / 4 + u ^ 2) := by positivity
    have : (1 / 4 + t ^ 2) / (1 / 4 + u ^ 2) ≤ 1 + 2 * |t - u| + 4 * |t - u| ^ 2 := by
      rw [div_le_iff₀ hu]; linarith
    exact pow_le_pow_left₀ h0 this 2
  have hint := integrable_gaussR_mul_Pbd_abs hσ0 hσ1
  constructor
  · refine Filter.Eventually.of_forall fun u => ?_
    have h1 : Integrable fun t => (fun v => gaussR σ v * Pbd |v|) (t - u) :=
      hint.comp_sub_right u
    refine h1.mono' ((continuous_wKernel σ).comp (Continuous.prodMk continuous_id
      continuous_const)).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    exact hdom t u
  · have hbound : ∀ u : ℝ, ∫ t, ‖wKernel σ t u‖ ≤ ∫ v, gaussR σ v * Pbd |v| := by
      intro u
      calc ∫ t, ‖wKernel σ t u‖ ≤ ∫ t, (fun v => gaussR σ v * Pbd |v|) (t - u) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
              (hint.comp_sub_right u) (Filter.Eventually.of_forall fun t => hdom t u)
        _ = ∫ v, gaussR σ v * Pbd |v| :=
            integral_sub_right_eq_self (fun v => gaussR σ v * Pbd |v|) u
    have hc : IntegrableOn (fun _ : ℝ => ∫ v, gaussR σ v * Pbd |v|) (Ioc (-T) T) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine hc.mono' ?_ ?_
    · exact hmeas.norm.prod_swap.integral_prod_right'
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u _ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => norm_nonneg _)]
      exact hbound u

/-- ∫_ℝ G_σ(t−u) dt = 1 for each u. -/
theorem integral_gaussR_sub {σ : ℝ} (hσ0 : 0 < σ) (u : ℝ) : ∫ t, gaussR σ (t - u) = 1 := by
  rw [integral_sub_right_eq_self (gaussR σ) u, integral_gaussR hσ0]

/-- The inner integral: |∫_ℝ K(t,u) dt − 1| ≤ c₂σ for every u (line 311-316). -/
theorem abs_integral_wKernel_sub_one_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (u : ℝ) :
    |(∫ t, wKernel σ t u) - 1| ≤ cTwo * σ := by
  have hint := integrable_gaussR_mul_Pbd_abs hσ0 hσ1
  have hK : Integrable fun t => wKernel σ t u := by
    have h1 : Integrable fun t => (fun v => gaussR σ v * Pbd |v|) (t - u) := hint.comp_sub_right u
    refine h1.mono' ((continuous_wKernel σ).comp (Continuous.prodMk continuous_id
      continuous_const)).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    unfold wKernel Pbd
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussR_pos hσ0 _).le (by positivity))]
    apply mul_le_mul_of_nonneg_left _ (gaussR_pos hσ0 _).le
    have hu : 0 < 1 / 4 + u ^ 2 := by positivity
    have hr := ratio_le t u
    have h0 : 0 ≤ (1 / 4 + t ^ 2) / (1 / 4 + u ^ 2) := by positivity
    have : (1 / 4 + t ^ 2) / (1 / 4 + u ^ 2) ≤ 1 + 2 * |t - u| + 4 * |t - u| ^ 2 := by
      rw [div_le_iff₀ hu]; linarith
    exact pow_le_pow_left₀ h0 this 2
  have hG : Integrable fun t => gaussR σ (t - u) := (integrable_gaussR hσ0).comp_sub_right u
  have hE : Integrable fun t => (fun v => gaussR σ v * (Pbd |v| - 1)) (t - u) :=
    (integrable_gaussR_mul_excess hσ0 hσ1).comp_sub_right u
  rw [← integral_gaussR_sub hσ0 u, ← integral_sub hK hG]
  calc |∫ t, wKernel σ t u - gaussR σ (t - u)|
      ≤ ∫ t, |wKernel σ t u - gaussR σ (t - u)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, (fun v => gaussR σ v * (Pbd |v| - 1)) (t - u) := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => abs_nonneg _) hE
        refine Filter.Eventually.of_forall fun t => ?_
        simp only
        unfold wKernel
        rw [show gaussR σ (t - u) * ((1 / 4 + t ^ 2) / (1 / 4 + u ^ 2)) ^ 2 - gaussR σ (t - u)
            = gaussR σ (t - u) * (((1 / 4 + t ^ 2) / (1 / 4 + u ^ 2)) ^ 2 - 1) by ring,
          abs_mul, abs_of_nonneg (gaussR_pos hσ0 _).le]
        exact mul_le_mul_of_nonneg_left (abs_ratio_sq_sub_one_le t u) (gaussR_pos hσ0 _).le
    _ = ∫ v, gaussR σ v * (Pbd |v| - 1) :=
        integral_sub_right_eq_self (fun v => gaussR σ v * (Pbd |v| - 1)) u
    _ ≤ cTwo * σ := integral_gaussR_mul_excess_le hσ0 hσ1

/-- w is integrable on ℝ (0 < σ ≤ 1, T > 0). -/
theorem integrable_wR {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    Integrable (wR σ T) := by
  have hprod := integrable_wKernel_prod hσ0 hσ1 hT
  have h := hprod.integral_prod_left
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only
  rw [wR_eq_integral_wKernel, intervalIntegral.integral_of_le (by linarith)]
  rfl

/-- Lemma 2.3(d), the integral form (lines 308-316): |∫_ℝ w − 2T| ≤ 2T c₂ σ for
    0 < σ ≤ 1, T > 0. -/
theorem abs_integral_wR_sub_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    |(∫ t, wR σ T t) - 2 * T| ≤ 2 * T * (cTwo * σ) := by
  have hprod := integrable_wKernel_prod hσ0 hσ1 hT
  have hswap : ∫ t, wR σ T t = ∫ u in Ioc (-T) T, ∫ t, wKernel σ t u := by
    have h1 : ∫ t, wR σ T t = ∫ t, ∫ u in Ioc (-T) T, wKernel σ t u := by
      congr 1; funext t
      rw [wR_eq_integral_wKernel, intervalIntegral.integral_of_le (by linarith)]
    rw [h1]
    exact integral_integral_swap hprod
  have hF : IntegrableOn (fun u => ∫ t, wKernel σ t u) (Ioc (-T) T) :=
    hprod.integral_prod_right
  have h2T : ∫ u in Ioc (-T) T, (1 : ℝ) = 2 * T := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc, max_eq_left (by linarith)]
    ring
  have hdiff : (∫ t, wR σ T t) - 2 * T = ∫ u in Ioc (-T) T, ((∫ t, wKernel σ t u) - 1) := by
    rw [hswap, ← h2T, ← integral_sub hF (integrableOn_const measure_Ioc_lt_top.ne)]
  rw [hdiff]
  calc |∫ u in Ioc (-T) T, (∫ t, wKernel σ t u) - 1|
      ≤ ∫ u in Ioc (-T) T, |(∫ t, wKernel σ t u) - 1| := abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioc (-T) T, cTwo * σ := by
        apply setIntegral_mono_on (hF.sub (integrableOn_const measure_Ioc_lt_top.ne)).abs
          (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
        intro u _
        exact abs_integral_wKernel_sub_one_le hσ0 hσ1 u
    _ = 2 * T * (cTwo * σ) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (by linarith)]
        ring

/-- Lemma 2.3(d), asymptotic clause (line 265): |𝔪(w) − T/π| ≤ c₂ σ (T/π)
    for 0 < σ ≤ 1, T > 0 (the paper's O(σ + σ/T) is here the explicit c₂σ). -/
theorem abs_mw_sub_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    |mw σ T - T / Real.pi| ≤ cTwo * σ * (T / Real.pi) := by
  unfold mw
  have hπ := Real.pi_pos
  have h := abs_integral_wR_sub_le hσ0 hσ1 hT
  have e : (2 * Real.pi)⁻¹ * (∫ t, wR σ T t) - T / Real.pi
      = (2 * Real.pi)⁻¹ * ((∫ t, wR σ T t) - 2 * T) := by field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc (2 * Real.pi)⁻¹ * |(∫ t, wR σ T t) - 2 * T|
      ≤ (2 * Real.pi)⁻¹ * (2 * T * (cTwo * σ)) := by gcongr
    _ = cTwo * σ * (T / Real.pi) := by field_simp

/-- The field `Paper1InputsRest.mw_asymp` as a theorem, with C = c₂ = 600 and
    Q₀ the threshold for σ(q) ≤ 1 (and q ≥ 2). -/
theorem mw_asymp_holds : ∃ C : ℝ, 0 ≤ C ∧ ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∃ Q₀ : ℕ,
    ∀ q : ℕ, q.Prime → Q₀ ≤ q → ∀ T : ℝ, InWindow A T₀ q T →
      |mw (sigma q) T - T / Real.pi| ≤ C * (sigma q + sigma q / T) * (T / Real.pi) := by
  refine ⟨cTwo, cTwo_nonneg, fun A T₀ _hA hT₀ => ?_⟩
  obtain ⟨Q₁, hQ₁⟩ := sigma_eventually_le (δ := 1) one_pos
  refine ⟨max Q₁ 2, fun q hq hQ T hTw => ?_⟩
  have hq2 : 2 ≤ q := le_trans (le_max_right _ _) hQ
  have hσ0 : 0 < sigma q := sigma_pos hq2
  have hσ1 : sigma q ≤ 1 := hQ₁ q (le_trans (le_max_left _ _) hQ)
  have hT : 0 < T := lt_of_lt_of_le hT₀ hTw.1
  have h := abs_mw_sub_le hσ0 hσ1 hT
  have hTπ : 0 ≤ T / Real.pi := by positivity
  have hσT : 0 ≤ sigma q / T := by positivity
  calc |mw (sigma q) T - T / Real.pi| ≤ cTwo * sigma q * (T / Real.pi) := h
    _ ≤ cTwo * (sigma q + sigma q / T) * (T / Real.pi) := by
        apply mul_le_mul_of_nonneg_right _ hTπ
        apply mul_le_mul_of_nonneg_left _ cTwo_nonneg
        linarith

end ZetaGap.Paper1
