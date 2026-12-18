/-
  ZetaGap/Paper1/S4ScalingParam.lean -- parameter integrals and Cauchy coefficients for the
  proof of Lemma lem:scaling of paper 1 (milestone M6f; generic complex analysis, written by an
  Opus helper on statements fixed by the M6f prover).

  * holomorphy and continuity in a parameter of circle integrals, of the Cauchy coefficient
    `ccSc`, and of vertical line integrals (dominated, separately measurable integrands;
    one-variable holomorphy from S5TwistHolo's `differentiableOn_integral_twh`);
  * `norm_ccSc_le`, `norm_resCirc_le`, `ccSc_eq_deriv` (Cauchy's formula for f'(0)),
    `ccSc_congr`, `ccSc_sub`, `ccSc_const_mul`, `resCirc_congr_sphere`, `resCirc_translate`,
    `resCirc_sub`.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingDefs
import ZetaGap.Paper1.S5TwistHolo

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Parameter integrals over ℝ -/

/-- Holomorphy of ∫ G(z, v) dv in a one-dimensional parameter, via the two-variable version
    `differentiableOn_integral_twh`. -/
private theorem differentiableOn_integral_scPar {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℝ → ℂ}
    {g : ℝ → ℝ} (hg : Integrable g) (hd : ∀ v, DifferentiableOn ℂ (fun z => G z v) U)
    (hb : ∀ z ∈ U, ∀ v, ‖G z v‖ ≤ g v) (hm : ∀ z ∈ U, AEStronglyMeasurable (G z) volume) :
    DifferentiableOn ℂ (fun z => ∫ v, G z v) U := by
  have h2 := differentiableOn_integral_twh (U := U ×ˢ (univ : Set ℂ)) (hU.prod isOpen_univ)
    (F := fun p v => G p.1 v) hg
    (fun v => (hd v).comp differentiableOn_fst (fun p hp => hp.1))
    (fun p hp v => hb p.1 hp.1 v) (fun p hp => hm p.1 hp.1)
  have hi : DifferentiableOn ℂ (fun z : ℂ => (z, (0 : ℂ))) U :=
    (by fun_prop : Differentiable ℂ fun z : ℂ => (z, (0 : ℂ))).differentiableOn
  exact h2.comp hi (fun z hz => ⟨hz, mem_univ _⟩)

/-- Continuity of ∫ G(z, v) dv in a parameter (dominated convergence). -/
private theorem continuousOn_integral_scPar {S : Set ℂ} {G : ℂ → ℝ → ℂ}
    {g : ℝ → ℝ} (hg : Integrable g) (hc : ∀ v, ContinuousOn (fun z => G z v) S)
    (hb : ∀ z ∈ S, ∀ v, ‖G z v‖ ≤ g v) (hm : ∀ z ∈ S, AEStronglyMeasurable (G z) volume) :
    ContinuousOn (fun z => ∫ v, G z v) S :=
  continuousOn_of_dominated hm (fun z hz => ae_of_all _ (hb z hz)) hg (ae_of_all _ hc)

/-! ## Circle integrals as integrals over ℝ -/

/-- A circle integral as the integral over ℝ of an indicator. -/
private theorem circleIntegral_eq_indicator_scPar (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    (∮ z in C(c, R), f z) = ∫ θ : ℝ, (Ioc 0 (2 * Real.pi)).indicator
      (fun θ => deriv (circleMap c R) θ * f (circleMap c R θ)) θ := by
  rw [circleIntegral, intervalIntegral.integral_of_le (by positivity),
    integral_indicator measurableSet_Ioc]
  rfl

private theorem integrable_majorant_scPar (K : ℝ) :
    Integrable ((Ioc 0 (2 * Real.pi)).indicator (fun _ : ℝ => K)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)

private theorem norm_indicator_le_scPar {R : ℝ} (hR : 0 ≤ R) {c : ℂ} {f : ℂ → ℂ} {B : ℝ}
    (hb : ∀ ζ ∈ Metric.sphere c R, ‖f ζ‖ ≤ B) (θ : ℝ) :
    ‖(Ioc 0 (2 * Real.pi)).indicator
      (fun θ => deriv (circleMap c R) θ * f (circleMap c R θ)) θ‖ ≤
      (Ioc 0 (2 * Real.pi)).indicator (fun _ : ℝ => R * |B|) θ := by
  by_cases h : θ ∈ Ioc 0 (2 * Real.pi)
  · rw [indicator_of_mem h, indicator_of_mem h, norm_mul, deriv_circleMap, norm_mul,
      norm_circleMap_zero, norm_I, mul_one, abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left
      ((hb _ (circleMap_mem_sphere c hR θ)).trans (le_abs_self B)) hR
  · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]

private theorem aesm_indicator_scPar {R : ℝ} (hR : 0 ≤ R) {c : ℂ} {f : ℂ → ℂ}
    (hc : ContinuousOn f (Metric.sphere c R)) :
    AEStronglyMeasurable (fun θ : ℝ => (Ioc 0 (2 * Real.pi)).indicator
      (fun θ => deriv (circleMap c R) θ * f (circleMap c R θ)) θ) volume := by
  refine AEStronglyMeasurable.indicator (Continuous.aestronglyMeasurable ?_) measurableSet_Ioc
  simp_rw [deriv_circleMap]
  exact ((continuous_circleMap 0 R).mul continuous_const).mul
    (hc.comp_continuous (continuous_circleMap c R) (fun θ => circleMap_mem_sphere c hR θ))

/-! ## Circle integrals depending on a parameter -/

/-- Holomorphy of a circle integral in a parameter. -/
theorem differentiableOn_circleIntegral_paramSc {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {R : ℝ}
    (hR : 0 < R) {F : ℂ → ℂ → ℂ} {B : ℝ}
    (hd : ∀ ζ ∈ Metric.sphere c R, DifferentiableOn ℂ (fun z => F z ζ) U)
    (hc : ∀ z ∈ U, ContinuousOn (F z) (Metric.sphere c R))
    (hb : ∀ z ∈ U, ∀ ζ ∈ Metric.sphere c R, ‖F z ζ‖ ≤ B) :
    DifferentiableOn ℂ (fun z => ∮ ζ in C(c, R), F z ζ) U := by
  simp_rw [circleIntegral_eq_indicator_scPar]
  refine differentiableOn_integral_scPar hU (integrable_majorant_scPar (R * |B|)) ?_
    (fun z hz θ => norm_indicator_le_scPar hR.le (hb z hz) θ)
    (fun z hz => aesm_indicator_scPar hR.le (hc z hz))
  intro θ
  by_cases h : θ ∈ Ioc 0 (2 * Real.pi)
  · simp only [indicator_of_mem h]
    exact (hd _ (circleMap_mem_sphere c hR.le θ)).const_mul _
  · simp only [indicator_of_notMem h]
    exact differentiableOn_const 0

/-- Continuity of a circle integral in a parameter (dominated convergence). -/
theorem continuousOn_circleIntegral_paramSc {S : Set ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    {F : ℂ → ℂ → ℂ} {B : ℝ}
    (hcz : ∀ ζ ∈ Metric.sphere c R, ContinuousOn (fun z => F z ζ) S)
    (hc : ∀ z ∈ S, ContinuousOn (F z) (Metric.sphere c R))
    (hb : ∀ z ∈ S, ∀ ζ ∈ Metric.sphere c R, ‖F z ζ‖ ≤ B) :
    ContinuousOn (fun z => ∮ ζ in C(c, R), F z ζ) S := by
  simp_rw [circleIntegral_eq_indicator_scPar]
  refine continuousOn_integral_scPar (integrable_majorant_scPar (R * |B|)) ?_
    (fun z hz θ => norm_indicator_le_scPar hR (hb z hz) θ)
    (fun z hz => aesm_indicator_scPar hR (hc z hz))
  intro θ
  by_cases h : θ ∈ Ioc 0 (2 * Real.pi)
  · simp only [indicator_of_mem h]
    exact continuousOn_const.mul (hcz _ (circleMap_mem_sphere c hR θ))
  · simp only [indicator_of_notMem h]
    exact continuousOn_const

/-! ## Vertical line integrals depending on a parameter -/

/-- Holomorphy of a vertical line integral in a parameter (integrable majorant). -/
theorem differentiableOn_lineInt_paramSc {U : Set ℂ} (hU : IsOpen U) {c : ℝ} {F : ℂ → ℂ → ℂ}
    {g : ℝ → ℝ} (hg : Integrable g)
    (hd : ∀ t : ℝ, DifferentiableOn ℂ (fun z => F z (c + t * I)) U)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (fun t : ℝ => F z (c + t * I)) volume)
    (hb : ∀ z ∈ U, ∀ t : ℝ, ‖F z (c + t * I)‖ ≤ g t) :
    DifferentiableOn ℂ (fun z => lineInt (F z) c) U := by
  unfold lineInt
  exact (differentiableOn_integral_scPar (G := fun z t => F z (c + t * I)) hU hg hd hb
    hm).const_mul _

/-- Continuity of a vertical line integral in a parameter (dominated convergence). -/
theorem continuousOn_lineInt_paramSc {S : Set ℂ} {c : ℝ} {F : ℂ → ℂ → ℂ} {g : ℝ → ℝ}
    (hg : Integrable g)
    (hcz : ∀ t : ℝ, ContinuousOn (fun z => F z (c + t * I)) S)
    (hm : ∀ z ∈ S, AEStronglyMeasurable (fun t : ℝ => F z (c + t * I)) volume)
    (hb : ∀ z ∈ S, ∀ t : ℝ, ‖F z (c + t * I)‖ ≤ g t) :
    ContinuousOn (fun z => lineInt (F z) c) S := by
  unfold lineInt
  exact continuousOn_const.mul
    (continuousOn_integral_scPar (G := fun z t => F z (c + t * I)) hg hcz hb hm)

/-! ## Elementary properties of `resCirc` and `ccSc` -/

/-- resCirc depends only on the values on the circle. -/
theorem resCirc_congr_sphere {F G : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ Metric.sphere c r, F z = G z) : resCirc F c r = resCirc G c r := by
  unfold resCirc
  rw [circleIntegral.integral_congr hr h]

/-- Translation of the centre. -/
theorem resCirc_translate (F : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    resCirc F c r = resCirc (fun x => F (c + x)) 0 r := by
  unfold resCirc circleIntegral
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp [circleMap]

/-- resCirc of a difference (continuous integrands). -/
theorem resCirc_sub {F G : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hF : ContinuousOn F (Metric.sphere c r)) (hG : ContinuousOn G (Metric.sphere c r)) :
    resCirc (fun z => F z - G z) c r = resCirc F c r - resCirc G c r := by
  unfold resCirc
  rw [circleIntegral.integral_sub (hF.circleIntegrable hr) (hG.circleIntegrable hr), mul_sub]

/-- |resCirc F c r| ≤ r B when |F| ≤ B on the circle. -/
theorem norm_resCirc_le {F : ℂ → ℂ} {c : ℂ} {r B : ℝ} (hr : 0 ≤ r)
    (hB : ∀ z ∈ Metric.sphere c r, ‖F z‖ ≤ B) : ‖resCirc F c r‖ ≤ r * B := by
  unfold resCirc
  have h := circleIntegral.norm_integral_le_of_norm_le_const hr hB
  have hn : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg
      Real.pi_pos.le]
    norm_num
  rw [norm_mul, hn]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(c, r), F z‖ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * B) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = r * B := by field_simp

/-- |ccSc ρ f| ≤ B/ρ when |f| ≤ B on the circle. -/
theorem norm_ccSc_le {ρ B : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hB : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖f z‖ ≤ B) : ‖ccSc ρ f‖ ≤ B / ρ := by
  unfold ccSc
  have h := norm_resCirc_le (F := fun z => f z / z ^ 2) (c := 0) (B := B / ρ ^ 2) hρ.le (by
    intro z hz
    have hz' : ‖z‖ = ρ := by simpa using hz
    rw [norm_div, norm_pow, hz']
    exact div_le_div_of_nonneg_right (hB z hz) (by positivity))
  calc _ ≤ ρ * (B / ρ ^ 2) := h
    _ = B / ρ := by field_simp

/-- Cauchy's formula for the derivative: ccSc ρ f = f'(0) for f holomorphic on a disc of
    radius R > ρ. -/
theorem ccSc_eq_deriv {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) : ccSc ρ f = deriv f 0 := by
  have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    Metric.isOpen_ball (Metric.closedBall_subset_ball hρR) hf (Metric.mem_ball_self hρ)
  rw [← h]
  unfold ccSc resCirc
  simp only [sub_zero, smul_eq_mul]
  congr 1
  refine circleIntegral.integral_congr hρ.le fun z _ => ?_
  simp only [div_eq_mul_inv]
  ring

/-- ccSc depends only on the values on the circle. -/
theorem ccSc_congr {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℂ → ℂ}
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, f z = g z) : ccSc ρ f = ccSc ρ g := by
  unfold ccSc
  exact resCirc_congr_sphere hρ fun z hz => by simp only [h z hz]

/-- Linearity of ccSc: differences. -/
theorem ccSc_sub {ρ : ℝ} (hρ : 0 < ρ) {f g : ℂ → ℂ} (hf : ContinuousOn f (Metric.sphere 0 ρ))
    (hg : ContinuousOn g (Metric.sphere 0 ρ)) :
    ccSc ρ (fun z => f z - g z) = ccSc ρ f - ccSc ρ g := by
  unfold ccSc
  have hz : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, z ^ 2 ≠ 0 := by
    intro z hz
    have hz' : ‖z‖ = ρ := by simpa using hz
    exact pow_ne_zero 2 (norm_pos_iff.1 (hz' ▸ hρ))
  have hp : ContinuousOn (fun z : ℂ => z ^ 2) (Metric.sphere 0 ρ) := (continuous_pow 2).continuousOn
  simp_rw [sub_div]
  exact resCirc_sub hρ.le (hf.div hp hz) (hg.div hp hz)

/-- Linearity of ccSc: constant multiples. -/
theorem ccSc_const_mul (ρ : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    ccSc ρ (fun z => a * f z) = a * ccSc ρ f := by
  unfold ccSc resCirc
  simp_rw [mul_div_assoc]
  rw [circleIntegral.integral_const_mul]
  ring

/-! ## Cauchy coefficients depending on a parameter -/

private theorem sphere_ne_zero_scPar {ρ : ℝ} (hρ : 0 < ρ) {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) ρ) : ζ ^ 2 ≠ 0 := by
  have hz' : ‖ζ‖ = ρ := by simpa using hζ
  exact pow_ne_zero 2 (norm_pos_iff.1 (hz' ▸ hρ))

private theorem norm_div_sq_le_scPar {ρ : ℝ} (hρ : 0 < ρ) {ζ w : ℂ} {B : ℝ}
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) ρ) (hw : ‖w‖ ≤ B) : ‖w / ζ ^ 2‖ ≤ B / ρ ^ 2 := by
  have hz' : ‖ζ‖ = ρ := by simpa using hζ
  rw [norm_div, norm_pow, hz']
  exact div_le_div_of_nonneg_right hw (by positivity)

/-- Holomorphy of the Cauchy coefficient `ccSc` (radius ρ > 0) in a parameter. -/
theorem differentiableOn_ccSc_paramSc {U : Set ℂ} (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ)
    {F : ℂ → ℂ → ℂ} {B : ℝ}
    (hd : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun z => F z ζ) U)
    (hc : ∀ z ∈ U, ContinuousOn (F z) (Metric.sphere (0 : ℂ) ρ))
    (hb : ∀ z ∈ U, ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ‖F z ζ‖ ≤ B) :
    DifferentiableOn ℂ (fun z => ccSc ρ (F z)) U := by
  unfold ccSc resCirc
  refine DifferentiableOn.const_mul ?_ _
  refine differentiableOn_circleIntegral_paramSc (F := fun z ζ => F z ζ / ζ ^ 2)
    (B := B / ρ ^ 2) hU hρ (fun ζ hζ => (hd ζ hζ).div_const _) (fun z hz => ?_)
    (fun z hz ζ hζ => norm_div_sq_le_scPar hρ hζ (hb z hz ζ hζ))
  exact (hc z hz).div (continuous_pow 2).continuousOn fun ζ hζ => sphere_ne_zero_scPar hρ hζ

/-- Continuity of the Cauchy coefficient `ccSc` (radius ρ > 0) in a parameter. -/
theorem continuousOn_ccSc_paramSc {S : Set ℂ} {ρ : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ → ℂ} {B : ℝ}
    (hcz : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ContinuousOn (fun z => F z ζ) S)
    (hc : ∀ z ∈ S, ContinuousOn (F z) (Metric.sphere (0 : ℂ) ρ))
    (hb : ∀ z ∈ S, ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ‖F z ζ‖ ≤ B) :
    ContinuousOn (fun z => ccSc ρ (F z)) S := by
  unfold ccSc resCirc
  refine continuousOn_const.mul ?_
  refine continuousOn_circleIntegral_paramSc (F := fun z ζ => F z ζ / ζ ^ 2)
    (B := B / ρ ^ 2) hρ.le (fun ζ hζ => (hcz ζ hζ).div_const _) (fun z hz => ?_)
    (fun z hz ζ hζ => norm_div_sq_le_scPar hρ hζ (hb z hz ζ hζ))
  exact (hc z hz).div (continuous_pow 2).continuousOn fun ζ hζ => sphere_ne_zero_scPar hρ hζ

end ZetaGap.Paper1
