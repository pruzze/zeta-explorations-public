/-
  ZetaGap/Paper1/S4ScalingShift.lean -- shifting a vertical line of integration across a closed disc of
  singularities (milestone M6f, helper for the proof of Lemma lem:scaling of paper 1).

  Contents:
  * `scSh_cauchyTransform_differentiableAt`: s ↦ ∮_{|z−c|=R} (z − s)⁻¹ F(z) dz is complex
    differentiable off the circle (differentiation under the integral sign);
  * `scSh_cauchy_annulus`: Cauchy's formula on an annulus (via `dslope` and the annulus
    theorem of Mathlib);
  * `rectangleIntegral_eq_circleIntegral_annulusSc`: rectangle integral = circle integral for
    F holomorphic on the rectangle outside a closed disc (Laurent split: F = (F − g) + g with
    g the Cauchy transform over an inner circle; F − g extends holomorphically to the whole
    rectangle, and the rectangle integral of g is computed by Fubini);
  * `lineInt_sub_eq_resCirc_annulusSc`: the line shift across such a disc (rectangles
    [a, b] × [−n, n], n → ∞);
  * `lineInt_sub_eq_resCirc_annulus_poleSc`: the same for Ξ(s)/(s − p) with one further
    simple pole p outside the circle (split off Ξ(p) exp((s − p)²)/(s − p)).
  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingDefs
import ZetaGap.Paper1.S5PoleShift

open Complex MeasureTheory Filter Topology Set


namespace ZetaGap.Paper1

/-- Distance from the circle: points s with ‖s − s₀‖ < δ, δ = |‖s₀ − c‖ − R|/2, stay at
    distance ≥ δ from the circle |z − c| = R. -/
private lemma scSh_dist_circle {c s₀ s : ℂ} {R : ℝ} (hR : 0 ≤ R) (θ : ℝ)
    (hs : ‖s - s₀‖ < |‖s₀ - c‖ - R| / 2) :
    |‖s₀ - c‖ - R| / 2 ≤ ‖circleMap c R θ - s‖ := by
  have h1 : ‖circleMap c R θ - c‖ = R := by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hR]
  have h2 : |‖s₀ - c‖ - R| ≤ ‖circleMap c R θ - s₀‖ := by
    have := abs_norm_sub_norm_le (s₀ - c) (circleMap c R θ - c)
    rw [h1] at this
    calc |‖s₀ - c‖ - R| ≤ ‖(s₀ - c) - (circleMap c R θ - c)‖ := this
      _ = ‖circleMap c R θ - s₀‖ := by rw [← norm_neg]; congr 1; ring
  have h3 : ‖circleMap c R θ - s₀‖ ≤ ‖circleMap c R θ - s‖ + ‖s - s₀‖ := by
    calc ‖circleMap c R θ - s₀‖ = ‖(circleMap c R θ - s) + (s - s₀)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  linarith

/-- The Cauchy transform s ↦ ∮_{|z−c|=R} (z − s)⁻¹ F(z) dz is complex differentiable off
    the circle. -/
theorem scSh_cauchyTransform_differentiableAt {F : ℂ → ℂ} {c s₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hF : ContinuousOn F (Metric.sphere c R)) (hs₀ : ‖s₀ - c‖ ≠ R) :
    DifferentiableAt ℂ (fun s => ∮ z in C(c, R), (z - s)⁻¹ * F z) s₀ := by
  set δ : ℝ := |‖s₀ - c‖ - R| / 2 with hδ
  have hδpos : 0 < δ := by
    have : 0 < |‖s₀ - c‖ - R| := abs_pos.mpr (sub_ne_zero.mpr hs₀)
    positivity
  have hFc : Continuous (fun θ : ℝ => F (circleMap c R θ)) :=
    hF.comp_continuous (continuous_circleMap c R) (fun θ => circleMap_mem_sphere c hR.le θ)
  obtain ⟨M, hM⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hF
  have hne : ∀ s ∈ Metric.ball s₀ δ, ∀ θ : ℝ, circleMap c R θ - s ≠ 0 := by
    intro s hs θ h
    have := scSh_dist_circle hR.le θ (show ‖s - s₀‖ < δ from by
      rw [← dist_eq_norm]; exact hs)
    rw [h, norm_zero] at this
    linarith
  set K : ℂ → ℝ → ℂ := fun s θ =>
    deriv (circleMap c R) θ • ((circleMap c R θ - s)⁻¹ * F (circleMap c R θ)) with hK
  set K' : ℂ → ℝ → ℂ := fun s θ =>
    deriv (circleMap c R) θ • (((circleMap c R θ - s) ^ 2)⁻¹ * F (circleMap c R θ)) with hK'
  have hKc : ∀ s ∈ Metric.ball s₀ δ, Continuous (K s) := by
    intro s hs
    simp only [hK, deriv_circleMap, smul_eq_mul]
    refine ((continuous_circleMap 0 R).mul continuous_const).mul
      (Continuous.mul ?_ hFc)
    exact ((continuous_circleMap c R).sub continuous_const).inv₀ (fun θ => hne s hs θ)
  have hK'c : Continuous (K' s₀) := by
    simp only [hK', deriv_circleMap, smul_eq_mul]
    refine ((continuous_circleMap 0 R).mul continuous_const).mul
      (Continuous.mul ?_ hFc)
    exact (((continuous_circleMap c R).sub continuous_const).pow 2).inv₀
      (fun θ => pow_ne_zero 2 (hne s₀ (Metric.mem_ball_self hδpos) θ))
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * Real.pi) (F := K) (F' := K') (x₀ := s₀)
    (bound := fun _ => R * ((δ ^ 2)⁻¹ * M))
    (Metric.ball_mem_nhds s₀ hδpos)
    (by
      filter_upwards [Metric.ball_mem_nhds s₀ hδpos] with s hs
      exact (hKc s hs).aestronglyMeasurable)
    ((hKc s₀ (Metric.mem_ball_self hδpos)).intervalIntegrable _ _)
    hK'c.aestronglyMeasurable
    (by
      refine Eventually.of_forall fun θ _ s hs => ?_
      simp only [hK', deriv_circleMap, smul_eq_mul, norm_mul, norm_inv, norm_pow,
        norm_circleMap_zero, norm_I, mul_one, abs_of_pos hR]
      have hdist := scSh_dist_circle hR.le θ (show ‖s - s₀‖ < δ from by
        rw [← dist_eq_norm]; exact hs)
      have hM' := hM _ (circleMap_mem_sphere c hR.le θ)
      have hMnn : 0 ≤ M := (norm_nonneg _).trans hM'
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hM' (norm_nonneg _) (by positivity))
        hR.le
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hδpos.le hdist 2))
    intervalIntegrable_const
    (by
      refine Eventually.of_forall fun θ _ s hs => ?_
      have hz := hne s hs θ
      have h1 : HasDerivAt (fun s => circleMap c R θ - s) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (circleMap c R θ)
      have h3 := ((h1.inv hz).mul_const (F (circleMap c R θ))).const_mul
        (deriv (circleMap c R) θ)
      refine h3.congr_deriv ?_
      show _ = deriv (circleMap c R) θ • (((circleMap c R θ - s) ^ 2)⁻¹ * F (circleMap c R θ))
      rw [smul_eq_mul]
      ring)
  exact hd.2.differentiableAt

/-- The circle integral of `dslope F s` over a circle not through s. -/
private lemma scSh_circleIntegral_dslope {F : ℂ → ℂ} {c s : ℂ} {R : ℝ} (hR : 0 < R)
    (hF : ContinuousOn F (Metric.sphere c R)) (hs : ‖s - c‖ ≠ R) :
    (∮ z in C(c, R), dslope F s z) =
      (∮ z in C(c, R), (z - s)⁻¹ * F z) - (∮ z in C(c, R), (z - s)⁻¹) * F s := by
  have hne : ∀ z ∈ Metric.sphere c R, z ≠ s := by
    intro z hz h
    rw [mem_sphere_iff_norm] at hz
    exact hs (h ▸ hz)
  have hinv : ContinuousOn (fun z : ℂ => (z - s)⁻¹) (Metric.sphere c R) := fun z hz =>
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr (hne z hz))).continuousWithinAt
  rw [circleIntegral.integral_congr hR.le (g := fun z => (z - s)⁻¹ * F z - (z - s)⁻¹ * F s)
    (fun z hz => by
      simp only [dslope_of_ne _ (hne z hz), slope, vsub_eq_sub, smul_eq_mul]
      ring),
    circleIntegral.integral_sub (f := fun z => (z - s)⁻¹ * F z) (g := fun z => (z - s)⁻¹ * F s)
      ((hinv.mul hF).circleIntegrable hR.le)
      ((hinv.mul continuousOn_const).circleIntegrable hR.le)]
  congr 1
  exact circleIntegral.integral_smul_const (fun z => (z - s)⁻¹) (F s) c R

/-- Cauchy's formula on an annulus: for F holomorphic on the closed annulus r₁ ≤ |z − c| ≤ R₁
    and s inside it, ∮_{R₁} F(z)/(z − s) dz − ∮_{r₁} F(z)/(z − s) dz = 2πi F(s). -/
theorem scSh_cauchy_annulus {F : ℂ → ℂ} {c s : ℂ} {r₁ R₁ : ℝ} (h0 : 0 < r₁)
    (hd : ∀ z : ℂ, r₁ ≤ ‖z - c‖ → ‖z - c‖ ≤ R₁ → DifferentiableAt ℂ F z)
    (hs1 : r₁ < ‖s - c‖) (hs2 : ‖s - c‖ < R₁) :
    (∮ z in C(c, R₁), (z - s)⁻¹ * F z) - (∮ z in C(c, r₁), (z - s)⁻¹ * F z) =
      2 * Real.pi * I * F s := by
  have hR₁ : 0 < R₁ := by linarith
  have hsph : ∀ R : ℝ, r₁ ≤ R → R ≤ R₁ → ContinuousOn F (Metric.sphere c R) := by
    intro R h1 h2 z hz
    rw [mem_sphere_iff_norm] at hz
    exact (hd z (hz ▸ h1) (hz ▸ h2)).continuousAt.continuousWithinAt
  have hφc : ContinuousOn (dslope F s) (Metric.closedBall c R₁ \ Metric.ball c r₁) := by
    intro z ⟨hz1, hz2⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz1
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz2
    by_cases hzs : z = s
    · subst hzs
      exact (continuousAt_dslope_same.mpr (hd z hz2 hz1)).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne hzs).mpr (hd z hz2 hz1).continuousAt).continuousWithinAt
  have hφd : ∀ z ∈ (Metric.ball c R₁ \ Metric.closedBall c r₁) \ {s},
      DifferentiableAt ℂ (dslope F s) z := by
    intro z ⟨⟨hz1, hz2⟩, hz3⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz1
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz2
    exact (differentiableAt_dslope_of_ne hz3).mpr (hd z hz2.le hz1.le)
  have hann := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable h0
    (by linarith : r₁ ≤ R₁) (countable_singleton s) hφc hφd
  rw [scSh_circleIntegral_dslope hR₁ (hsph R₁ (by linarith) le_rfl) hs2.ne,
    scSh_circleIntegral_dslope h0 (hsph r₁ le_rfl (by linarith)) hs1.ne'] at hann
  have h1 : (∮ z in C(c, R₁), (z - s)⁻¹) = 2 * Real.pi * I :=
    circleIntegral.integral_sub_inv_of_mem_ball (by rw [Metric.mem_ball, dist_eq_norm]; exact hs2)
  have h2 : (∮ z in C(c, r₁), (z - s)⁻¹) = 0 := by
    have hne : ∀ z ∈ Metric.closedBall c r₁, z - s ≠ 0 := by
      intro z hz h
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [sub_eq_zero.mp h] at hz
      linarith
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable h0.le
      countable_empty (fun z hz => ?_) (fun z hz => ?_)
    · exact ((continuousAt_id.sub continuousAt_const).inv₀ (hne z hz)).continuousWithinAt
    · exact (differentiableAt_id.sub_const s).inv (hne z (Metric.ball_subset_closedBall hz.1))
  rw [h1, h2] at hann
  linear_combination hann


/-- Fubini for a segment integral against a circle integral, the segment s = P(x) staying
    outside the closed disc. -/
private lemma scSh_seg_swap {c : ℂ} {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.sphere c R)) {P : ℝ → ℂ} (hP : Continuous P)
    (hPR : ∀ x, R < ‖P x - c‖) (a b : ℝ) :
    (∫ x in a..b, ∮ z in C(c, R), (z - P x)⁻¹ * F z) =
        ∮ z in C(c, R), (∫ x in a..b, (z - P x)⁻¹) * F z ∧
      CircleIntegrable (fun z => (∫ x in a..b, (z - P x)⁻¹) * F z) c R := by
  have hne : ∀ x θ, circleMap c R θ - P x ≠ 0 := by
    intro x θ h
    have h1 : ‖circleMap c R θ - c‖ = R := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hR.le]
    rw [sub_eq_zero.mp h] at h1
    linarith [hPR x]
  have hFc : Continuous (fun θ : ℝ => F (circleMap c R θ)) :=
    hF.comp_continuous (continuous_circleMap c R) (fun θ => circleMap_mem_sphere c hR.le θ)
  have hinv : Continuous (Function.uncurry fun (θ : ℝ) (x : ℝ) => (circleMap c R θ - P x)⁻¹) :=
    (((continuous_circleMap c R).comp continuous_fst).sub (hP.comp continuous_snd)).inv₀
      (fun p => hne p.2 p.1)
  set K : ℝ → ℝ → ℂ := fun x θ =>
    deriv (circleMap c R) θ • ((circleMap c R θ - P x)⁻¹ * F (circleMap c R θ)) with hK
  have hKc : Continuous (Function.uncurry K) := by
    simp only [hK, deriv_circleMap, smul_eq_mul]
    refine (((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const).mul
      (Continuous.mul ?_ (hFc.comp continuous_snd))
    exact (((continuous_circleMap c R).comp continuous_snd).sub (hP.comp continuous_fst)).inv₀
      (fun p => hne p.1 p.2)
  refine ⟨?_, ?_⟩
  · simp only [circleIntegral]
    rw [intervalIntegral_intervalIntegral_swap (F := K)
      ((hKc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hK, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const]
  · exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinv a b).mul hFc).intervalIntegrable
      _ _

/-- Fubini for the rectangle integral of the Cauchy transform of F over a circle inside the
    rectangle. -/
private lemma scSh_rect_swap {c : ℂ} {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.sphere c R)) {z w : ℂ}
    (hzc : z.re < c.re - R) (hcw : c.re + R < w.re)
    (hzc' : z.im < c.im - R) (hcw' : c.im + R < w.im) :
    RectangleIntegral (fun s => ∮ ζ in C(c, R), (ζ - s)⁻¹ * F ζ) z w =
      ∮ ζ in C(c, R), RectangleIntegral (fun s => (ζ - s)⁻¹) z w * F ζ := by
  have hre : ∀ x y : ℝ, |x - c.re| ≤ ‖((x : ℂ) + (y : ℂ) * I) - c‖ := fun x y => by
    have := abs_re_sub_le_norm_sub ((x : ℂ) + (y : ℂ) * I) c
    simpa using this
  have him : ∀ x y : ℝ, |y - c.im| ≤ ‖((x : ℂ) + (y : ℂ) * I) - c‖ := fun x y => by
    have := abs_im_sub_le_norm_sub ((x : ℂ) + (y : ℂ) * I) c
    simpa using this
  have h1 := scSh_seg_swap hR hF (P := fun x : ℝ => (x : ℂ) + (z.im : ℂ) * I) (by fun_prop)
    (fun x => by
      have := him x z.im
      rw [abs_of_neg (by linarith)] at this
      linarith) z.re w.re
  have h2 := scSh_seg_swap hR hF (P := fun x : ℝ => (x : ℂ) + (w.im : ℂ) * I) (by fun_prop)
    (fun x => by
      have := him x w.im
      rw [abs_of_pos (by linarith)] at this
      linarith) z.re w.re
  have h3 := scSh_seg_swap hR hF (P := fun y : ℝ => (w.re : ℂ) + (y : ℂ) * I) (by fun_prop)
    (fun y => by
      have := hre w.re y
      rw [abs_of_pos (by linarith)] at this
      linarith) z.im w.im
  have h4 := scSh_seg_swap hR hF (P := fun y : ℝ => (z.re : ℂ) + (y : ℂ) * I) (by fun_prop)
    (fun y => by
      have := hre z.re y
      rw [abs_of_neg (by linarith)] at this
      linarith) z.im w.im
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [h1.1, h2.1, h3.1, h4.1]
  simp only [sub_mul, add_mul, mul_assoc]
  have i3 : CircleIntegrable (fun ζ => I *
      ((∫ (y : ℝ) in z.im..w.im, (ζ - (↑w.re + ↑y * I))⁻¹) * F ζ)) c R := by
    simpa only [smul_eq_mul] using h3.2.const_fun_smul (a := I)
  have i4 : CircleIntegrable (fun ζ => I *
      ((∫ (y : ℝ) in z.im..w.im, (ζ - (↑z.re + ↑y * I))⁻¹) * F ζ)) c R := by
    simpa only [smul_eq_mul] using h4.2.const_fun_smul (a := I)
  rw [circleIntegral.integral_sub ((h1.2.fun_sub h2.2).fun_add i3) i4,
    circleIntegral.integral_add (h1.2.fun_sub h2.2) i3,
    circleIntegral.integral_sub h1.2 h2.2, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul]

/-- Rectangle integral = circle integral for F holomorphic on the rectangle outside a closed
    disc of radius ρ < r. -/
theorem rectangleIntegral_eq_circleIntegral_annulusSc {F : ℂ → ℂ} {z w c : ℂ} {ρ r : ℝ}
    (hρ : 0 ≤ ρ) (hρr : ρ < r) (hzc : z.re < c.re - r) (hcw : c.re + r < w.re)
    (hzc' : z.im < c.im - r) (hcw' : c.im + r < w.im)
    (hF : ∀ s ∈ Rectangle z w, ρ < ‖s - c‖ → DifferentiableAt ℂ F s) :
    RectangleIntegral F z w = ∮ s in C(c, r), F s := by
  have hr : 0 < r := by linarith
  have hzw : z.re ≤ w.re := by linarith
  have hzw' : z.im ≤ w.im := by linarith
  set D : ℝ := min (min (c.re - z.re) (w.re - c.re)) (min (c.im - z.im) (w.im - c.im)) with hD
  have hD1 : D ≤ c.re - z.re := (min_le_left _ _).trans (min_le_left _ _)
  have hD2 : D ≤ w.re - c.re := (min_le_left _ _).trans (min_le_right _ _)
  have hD3 : D ≤ c.im - z.im := (min_le_right _ _).trans (min_le_left _ _)
  have hD4 : D ≤ w.im - c.im := (min_le_right _ _).trans (min_le_right _ _)
  have hDr : r < D := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  -- points within D of c lie in the interior of the rectangle
  have hin : ∀ s : ℂ, ‖s - c‖ < D → Rectangle z w ∈ 𝓝 s := by
    intro s hs
    rw [rectangle_mem_nhds_iff, uIoo_of_le hzw, uIoo_of_le hzw', Complex.mem_reProdIm]
    have h1 := abs_lt.mp ((abs_re_sub_le_norm_sub s c).trans_lt hs)
    have h2 := abs_lt.mp ((abs_im_sub_le_norm_sub s c).trans_lt hs)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hinR : ∀ s : ℂ, ‖s - c‖ < D → s ∈ Rectangle z w := fun s hs => mem_of_mem_nhds (hin s hs)
  -- the border stays at distance ≥ D from c
  have hbord : ∀ s ∈ RectangleBorder z w, D ≤ ‖s - c‖ := by
    intro s hs
    have h1 := abs_re_sub_le_norm_sub s c
    have h2 := abs_im_sub_le_norm_sub s c
    have a1 := le_abs_self (s.re - c.re)
    have a2 := neg_abs_le (s.re - c.re)
    have a3 := le_abs_self (s.im - c.im)
    have a4 := neg_abs_le (s.im - c.im)
    simp only [RectangleBorder, mem_union, Complex.mem_reProdIm, mem_singleton_iff] at hs
    rcases hs with ((⟨-, h⟩ | ⟨h, -⟩) | ⟨-, h⟩) | ⟨h, -⟩ <;> linarith
  set r₁ : ℝ := (ρ + r) / 2 with hr₁def
  set R₂ : ℝ := (r + D) / 2 with hR₂def
  have hr₁ : 0 < r₁ := by linarith
  have hR₂ : 0 < R₂ := by linarith
  have hFat : ∀ s : ℂ, ρ < ‖s - c‖ → ‖s - c‖ < D → DifferentiableAt ℂ F s :=
    fun s h1 h2 => hF s (hinR s h2) h1
  have hsph : ∀ R : ℝ, ρ < R → R < D → ContinuousOn F (Metric.sphere c R) := by
    intro R h1 h2 s hs
    rw [mem_sphere_iff_norm] at hs
    exact (hFat s (hs ▸ h1) (hs ▸ h2)).continuousAt.continuousWithinAt
  have hsph1 := hsph r₁ (by linarith) (by linarith)
  have hsph2 := hsph R₂ (by linarith) (by linarith)
  set Kout : ℂ → ℂ := fun s => ∮ ζ in C(c, r₁), (ζ - s)⁻¹ * F ζ with hKout
  set Kin : ℂ → ℂ := fun s => ∮ ζ in C(c, R₂), (ζ - s)⁻¹ * F ζ with hKin
  have hπ : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hann : ∀ s : ℂ, r₁ < ‖s - c‖ → ‖s - c‖ < R₂ →
      Kin s - Kout s = 2 * Real.pi * I * F s := fun s h1 h2 =>
    scSh_cauchy_annulus hr₁ (fun ζ h1 h2 => hFat ζ (by linarith) (by linarith)) h1 h2
  set G : ℂ → ℂ := fun s => if ‖s - c‖ < R₂ then (2 * Real.pi * I)⁻¹ * Kin s
    else F s + (2 * Real.pi * I)⁻¹ * Kout s with hG
  have hGeq : ∀ s : ℂ, r₁ < ‖s - c‖ → G s = F s + (2 * Real.pi * I)⁻¹ * Kout s := by
    intro s hs
    simp only [hG]
    split_ifs with h
    · have := hann s hs h
      field_simp
      linear_combination this
    · rfl
  have hGd : DifferentiableOn ℂ G (Rectangle z w) := by
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    by_cases h : r₁ < ‖s - c‖
    · have hev : G =ᶠ[𝓝 s] fun t => F t + (2 * Real.pi * I)⁻¹ * Kout t := by
        filter_upwards [(isOpen_lt continuous_const
          (continuous_id.sub continuous_const).norm).mem_nhds h] with t ht
        exact hGeq t ht
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact (hF s hs (by linarith)).add
        ((scSh_cauchyTransform_differentiableAt hr₁ hsph1 h.ne').const_mul _)
    · replace h := not_lt.mp h
      have hev : G =ᶠ[𝓝 s] fun t => (2 * Real.pi * I)⁻¹ * Kin t := by
        filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm
          continuous_const).mem_nhds (show ‖s - c‖ < R₂ by linarith)] with t ht
        simp only [hG, ite_eq_left (show ‖t - c‖ < R₂ from ht)]
      exact ((scSh_cauchyTransform_differentiableAt hR₂ hsph2
        (by linarith : ‖s - c‖ ≠ R₂)).const_mul _).congr_of_eventuallyEq hev
  have hborder : EqOn F (G + fun s => (-(2 * Real.pi * I)⁻¹) • Kout s) (RectangleBorder z w) := by
    intro s hs
    have := hbord s hs
    simp only [Pi.add_apply, smul_eq_mul, hGeq s (by linarith)]
    ring
  have hKint : RectangleBorderIntegrable (fun s => (-(2 * Real.pi * I)⁻¹) • Kout s) z w := by
    refine ContinuousOn.rectangleBorder_integrable fun s hs => ?_
    have := hbord s hs
    exact ((scSh_cauchyTransform_differentiableAt hr₁ hsph1 (by linarith)).const_smul
      (-(2 * Real.pi * I)⁻¹ : ℂ)).continuousAt.continuousWithinAt
  rw [RectangleIntegral_congr hborder, RectangleBorderIntegrable.add
    (HolomorphicOn.rectangleBorderIntegrable hGd) hKint,
    HolomorphicOn.vanishesOnRectangle hGd subset_rfl, zero_add, RectangleIntegral.const_smul,
    hKout, scSh_rect_swap hr₁ hsph1 (by linarith) (by linarith) (by linarith) (by linarith)]
  -- the rectangle integral of (ζ − s)⁻¹ is −2πi for ζ on the circle
  have hinner : EqOn (fun ζ => RectangleIntegral (fun s => (ζ - s)⁻¹) z w * F ζ)
      (fun ζ => -(2 * Real.pi * I) * F ζ) (Metric.sphere c r₁) := by
    intro ζ hζ
    rw [mem_sphere_iff_norm] at hζ
    have h := ResidueTheoremInRectangle (c := -1) hzw hzw' (hin ζ (by linarith))
    have hfun : (fun s : ℂ => -1 / (s - ζ)) = fun s => (ζ - s)⁻¹ := by
      funext s
      rw [div_eq_mul_inv, neg_one_mul, ← inv_neg, neg_sub]
    rw [hfun, RectangleIntegral', smul_eq_mul] at h
    have h' : RectangleIntegral (fun s => (ζ - s)⁻¹) z w = -(2 * Real.pi * I) := by
      have := congrArg (fun x => 2 * Real.pi * I * x) h
      rw [← mul_assoc, mul_one_div_cancel hπ, one_mul] at this
      linear_combination this
    simp only
    rw [h']
  rw [circleIntegral.integral_congr hr₁.le hinner, circleIntegral.integral_const_mul, smul_eq_mul]
  rw [show -(2 * (Real.pi : ℂ) * I)⁻¹ * (-(2 * Real.pi * I) * ∮ ζ in C(c, r₁), F ζ) =
      ∮ ζ in C(c, r₁), F ζ by field_simp]
  -- radius independence
  symm
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr₁
    (by linarith) countable_empty (fun s hs => ?_) (fun s hs => ?_)
  · rw [Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm, Metric.mem_ball, dist_eq_norm,
      not_lt] at hs
    exact (hFat s (by linarith) (by linarith)).continuousAt.continuousWithinAt
  · obtain ⟨⟨hs1, hs2⟩, -⟩ := hs
    rw [Metric.mem_ball, dist_eq_norm] at hs1
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hs2
    exact hFat s (by linarith) (by linarith)


/-- The limit step of the line shift: if the rectangle integrals over [a, b] × [−n, n] are
    eventually 2πi V, the line integrals converge and the horizontal sides tend to 0, then
    lineInt F b − lineInt F a = V. -/
private lemma scSh_lineInt_of_rect {F : ℂ → ℂ} {a b : ℝ} {V : ℂ}
    (hrect : ∀ᶠ n : ℕ in atTop,
      RectangleIntegral F (⟨a, -(n : ℝ)⟩ : ℂ) (⟨b, (n : ℝ)⟩ : ℂ) = 2 * Real.pi * I * V)
    (hia : Integrable (fun y : ℝ => F (a + y * I)))
    (hib : Integrable (fun y : ℝ => F (b + y * I)))
    (htop : Tendsto (fun T : ℝ => ∫ x in a..b, F (x + T * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in a..b, F (x + T * I)) atBot (𝓝 0)) :
    lineInt F b - lineInt F a = V := by
  have hid : ∀ᶠ n : ℕ in atTop, I * ((∫ y in (-(n : ℝ))..(n : ℝ), F (b + y * I)) -
      ∫ y in (-(n : ℝ))..(n : ℝ), F (a + y * I)) =
      2 * Real.pi * I * V + ((∫ x in a..b, F (x + ((n : ℝ) : ℂ) * I)) -
        ∫ x in a..b, F (x + ((-(n : ℝ) : ℝ) : ℂ) * I)) := by
    filter_upwards [hrect] with n h
    unfold RectangleIntegral HIntegral VIntegral at h
    simp only [smul_eq_mul] at h
    linear_combination h
  have hV : ∀ x : ℝ, Integrable (fun y : ℝ => F (x + y * I)) →
      Tendsto (fun n : ℕ => ∫ y in (-(n : ℝ))..(n : ℝ), F (x + y * I)) atTop
        (𝓝 (∫ y : ℝ, F (x + y * I))) := fun x hx =>
    intervalIntegral_tendsto_integral hx
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hlimL := ((hV b hib).sub (hV a hia)).const_mul I
  have hlimR : Tendsto (fun n : ℕ => 2 * Real.pi * I * V +
      ((∫ x in a..b, F (x + ((n : ℝ) : ℂ) * I)) -
        ∫ x in a..b, F (x + ((-(n : ℝ) : ℝ) : ℂ) * I))) atTop
      (𝓝 (2 * Real.pi * I * V + (0 - 0))) :=
    tendsto_const_nhds.add ((htop.comp tendsto_natCast_atTop_atTop).sub
      (hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
  have heq := tendsto_nhds_unique (hlimL.congr' hid) hlimR
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hdiff : (∫ y : ℝ, F (b + y * I)) - ∫ y : ℝ, F (a + y * I) = 2 * Real.pi * V := by
    apply mul_left_cancel₀ hI
    rw [heq]
    ring
  unfold lineInt
  rw [← mul_sub, hdiff]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- Integrability on a vertical line from continuity and an integrable majorant for |y| ≥ Y. -/
private lemma scSh_integrable_of_bound {f : ℝ → ℂ} (hf : Continuous f) {Y : ℝ} {B : ℝ → ℝ}
    (hB : ∀ y : ℝ, Y ≤ |y| → ‖f y‖ ≤ B y) (hBint : Integrable B) : Integrable f := by
  have h1 : IntegrableOn f (Icc (-|Y|) |Y|) := hf.integrableOn_Icc
  have h2 : IntegrableOn f (Icc (-|Y|) |Y|)ᶜ := by
    refine hBint.integrableOn.mono' hf.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Icc.compl).mpr (Eventually.of_forall fun y hy => ?_)
    apply hB y
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hy
    rcases hy with hy | hy
    · linarith [le_abs_self Y, neg_le_abs y]
    · linarith [le_abs_self Y, le_abs_self y]
  have := h1.union h2
  rwa [union_compl_self, integrableOn_univ] at this

/-- The horizontal segments tend to 0 under a majorant B → 0 for |y| ≥ Y. -/
private lemma scSh_horizontal_tendsto {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) {Y : ℝ}
    {B : ℝ → ℝ} (hB : ∀ x y : ℝ, a ≤ x → x ≤ b → Y ≤ |y| → ‖F (x + y * I)‖ ≤ B y)
    (hBtop : Tendsto B atTop (𝓝 0)) (hBbot : Tendsto B atBot (𝓝 0)) :
    Tendsto (fun T : ℝ => ∫ x in a..b, F (x + T * I)) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ => ∫ x in a..b, F (x + T * I)) atBot (𝓝 0) := by
  have hH : ∀ T : ℝ, Y ≤ |T| → ‖∫ x in a..b, F (x + T * I)‖ ≤ B T * |b - a| := by
    intro T hT
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    exact hB x T hx.1.le hx.2 hT
  constructor
  · have hlim : Tendsto (fun T => B T * |b - a|) atTop (𝓝 0) := by
      simpa using hBtop.mul_const |b - a|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop |Y|] with T hT
    exact hH T (by linarith [le_abs_self Y, le_abs_self T])
  · have hlim : Tendsto (fun T => B T * |b - a|) atBot (𝓝 0) := by
      simpa using hBbot.mul_const |b - a|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_le_atBot (-|Y|)] with T hT
    exact hH T (by linarith [le_abs_self Y, neg_le_abs T])

/-- The line shift across a closed disc of singularities: F holomorphic on the closed strip
    a ≤ Re s ≤ b outside the closed disc of radius ρ about c, with a majorant B on the
    horizontal segments far out. -/
theorem lineInt_sub_eq_resCirc_annulusSc {F : ℂ → ℂ} {a b : ℝ} {c : ℂ} {ρ r : ℝ}
    (hρ : 0 ≤ ρ) (hρr : ρ < r) (hra : a < c.re - r) (hrb : c.re + r < b)
    (hF : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ρ < ‖s - c‖ → DifferentiableAt ℂ F s)
    {Y : ℝ} {B : ℝ → ℝ}
    (hB : ∀ x y : ℝ, a ≤ x → x ≤ b → Y ≤ |y| → ‖F (x + y * I)‖ ≤ B y)
    (hBint : Integrable B) (hBtop : Tendsto B atTop (𝓝 0)) (hBbot : Tendsto B atBot (𝓝 0)) :
    lineInt F b - lineInt F a = resCirc F c r := by
  have hr : 0 < r := by linarith
  have hab : a ≤ b := by linarith
  -- continuity and integrability on the two vertical lines (they avoid the disc)
  have hcont : ∀ x : ℝ, a ≤ x → x ≤ b → r < |x - c.re| →
      Continuous (fun y : ℝ => F (x + y * I)) := by
    intro x hx1 hx2 hxc
    rw [continuous_iff_continuousAt]
    intro y
    have hn : r < ‖((x : ℂ) + y * I) - c‖ := by
      have := abs_re_sub_le_norm_sub ((x : ℂ) + y * I) c
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at this
      linarith
    have hd : DifferentiableAt ℂ F (x + y * I) :=
      hF _ (by simpa using hx1) (by simpa using hx2) (by linarith)
    exact ContinuousAt.comp (f := fun y : ℝ => (x : ℂ) + y * I) hd.continuousAt
      (by fun_prop)
  have hint : ∀ x : ℝ, a ≤ x → x ≤ b → r < |x - c.re| →
      Integrable (fun y : ℝ => F (x + y * I)) := fun x hx1 hx2 hxc =>
    scSh_integrable_of_bound (hcont x hx1 hx2 hxc) (fun y hy => hB x y hx1 hx2 hy) hBint
  have hia := hint a le_rfl hab (by rw [abs_of_neg (by linarith)]; linarith)
  have hib := hint b hab le_rfl (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨htop, hbot⟩ := scSh_horizontal_tendsto hab hB hBtop hBbot
  refine scSh_lineInt_of_rect ?_ hia hib htop hbot
  obtain ⟨n0, hn0⟩ := exists_nat_gt (|c.im| + r)
  filter_upwards [eventually_ge_atTop n0] with n hn
  have hn' : |c.im| + r < n := lt_of_lt_of_le hn0 (by exact_mod_cast hn)
  have h1 := neg_abs_le c.im
  have h2 := le_abs_self c.im
  rw [rectangleIntegral_eq_circleIntegral_annulusSc hρ hρr (z := (⟨a, -(n : ℝ)⟩ : ℂ))
    (w := (⟨b, (n : ℝ)⟩ : ℂ)) (by simpa using hra) (by simpa using hrb)
    (by simp only; linarith) (by simp only; linarith)]
  · unfold resCirc
    have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [mul_inv_cancel_left₀ hpi]
  · intro s hs hsc
    have := rectangle_subset_strip hab (n : ℝ) hs
    exact hF s this.1 this.2 hsc


/-- Linearity of `lineInt` for two functions integrable on the line. -/
private lemma scSh_lineInt_add {f g : ℂ → ℂ} {x : ℝ}
    (hf : Integrable (fun t : ℝ => f (x + t * I))) (hg : Integrable (fun t : ℝ => g (x + t * I))) :
    lineInt (fun s => f s + g s) x = lineInt f x + lineInt g x := by
  unfold lineInt
  rw [integral_add hf hg, mul_add]

/-- The shifted Gaussian exp(−(y − m)²) is integrable and tends to 0 at ±∞. -/
private lemma scSh_gauss (m : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-(y - m) ^ 2)) ∧
      Tendsto (fun y : ℝ => Real.exp (-(y - m) ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ => Real.exp (-(y - m) ^ 2)) atBot (𝓝 0) := by
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  have he : ∀ t : ℝ, Real.exp (-t ^ 2 / (4 * (1 / 2) ^ 2)) = Real.exp (-t ^ 2) := by
    intro t; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · have := (integrable_gauss4 hσ).comp_sub_right m
    simpa only [Function.comp_def, he] using this
  · have := (tendsto_gauss4_atTop hσ).comp (tendsto_atTop_add_const_right atTop (-m) tendsto_id)
    refine this.congr fun y => ?_
    simp only [Function.comp_def, id, he, ← sub_eq_add_neg]
  · have := (tendsto_gauss4_atBot hσ).comp (tendsto_atBot_add_const_right atBot (-m) tendsto_id)
    refine this.congr fun y => ?_
    simp only [Function.comp_def, id, he, ← sub_eq_add_neg]

/-- The same with one further simple pole p outside the circle: for Ξ holomorphic on the strip
    outside the closed disc of radius ρ about c, and p in the open strip with |p − c| > r,
    the shift of Ξ(s)/(s − p) picks up the circle integral and the residue Ξ(p). -/
theorem lineInt_sub_eq_resCirc_annulus_poleSc {Ξ : ℂ → ℂ} {a b : ℝ} {c p : ℂ} {ρ r : ℝ}
    (hρ : 0 ≤ ρ) (hρr : ρ < r) (hra : a < c.re - r) (hrb : c.re + r < b)
    (hpa : a < p.re) (hpb : p.re < b) (hpc : r < ‖p - c‖)
    (hΞ : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ρ < ‖s - c‖ → DifferentiableAt ℂ Ξ s)
    {Y : ℝ} {B : ℝ → ℝ}
    (hB : ∀ x y : ℝ, a ≤ x → x ≤ b → Y ≤ |y| → ‖Ξ (x + y * I)‖ ≤ B y)
    (hBint : Integrable B) (hBtop : Tendsto B atTop (𝓝 0)) (hBbot : Tendsto B atBot (𝓝 0)) :
    lineInt (fun s => Ξ s / (s - p)) b - lineInt (fun s => Ξ s / (s - p)) a =
      resCirc (fun s => Ξ s / (s - p)) c r + Ξ p := by
  have hr : 0 < r := by linarith
  have hab : a ≤ b := by linarith
  set E : ℂ → ℂ := fun s => Complex.exp ((s - p) ^ 2) with hE
  have hEp : E p = 1 := by simp [hE]
  have hEd : Differentiable ℂ E := by
    intro s; simp only [hE]; fun_prop
  set g : ℝ → ℝ := fun y => Real.exp ((b - a) ^ 2) * Real.exp (-(y - p.im) ^ 2) with hg
  obtain ⟨hgi0, hgt0, hgb0⟩ := scSh_gauss p.im
  have hgint : Integrable g := hgi0.const_mul _
  have hgtop : Tendsto g atTop (𝓝 0) := by simpa using hgt0.const_mul (Real.exp ((b - a) ^ 2))
  have hgbot : Tendsto g atBot (𝓝 0) := by simpa using hgb0.const_mul (Real.exp ((b - a) ^ 2))
  have hEb : ∀ x y : ℝ, a ≤ x → x ≤ b → ‖E (x + y * I)‖ ≤ g y := by
    intro x y hx1 hx2
    simp only [hE, hg, Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hre : (((x : ℂ) + y * I - p) ^ 2).re = (x - p.re) ^ 2 - (y - p.im) ^ 2 := by
      simp only [sq, mul_re, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
    rw [hre]
    have : (x - p.re) ^ 2 ≤ (b - a) ^ 2 := by
      exact sq_le_sq' (by linarith) (by linarith)
    linarith
  -- the removable part G₁ and the simple-pole part G₂
  set h : ℂ → ℂ := fun s => Ξ s - Ξ p * E s with hh
  set G₁ : ℂ → ℂ := dslope h p with hG₁
  set G₂ : ℂ → ℂ := fun s => Ξ p * E s / (s - p) with hG₂
  have hG₁ne : ∀ s : ℂ, s ≠ p → G₁ s = (Ξ s - Ξ p * E s) / (s - p) := by
    intro s hs
    simp only [hG₁, dslope_of_ne _ hs, slope, vsub_eq_sub, smul_eq_mul, hh, hEp]
    ring
  have hsplit : ∀ s : ℂ, s ≠ p → Ξ s / (s - p) = G₁ s + G₂ s := by
    intro s hs
    rw [hG₁ne s hs]
    simp only [hG₂]
    ring
  have hhd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ρ < ‖s - c‖ → DifferentiableAt ℂ h s :=
    fun s h1 h2 h3 => (hΞ s h1 h2 h3).sub ((hEd s).const_mul _)
  have hG₁d : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ρ < ‖s - c‖ → DifferentiableAt ℂ G₁ s := by
    intro s h1 h2 h3
    by_cases hs : s = p
    · subst hs
      set U : Set ℂ := ({s : ℂ | a < s.re} ∩ {s : ℂ | s.re < b}) ∩ {s : ℂ | ρ < ‖s - c‖}
        with hU
      have hUo : IsOpen U :=
        ((isOpen_lt continuous_const continuous_re).inter
          (isOpen_lt continuous_re continuous_const)).inter
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
      have hUn : U ∈ 𝓝 s := hUo.mem_nhds ⟨⟨hpa, hpb⟩, h3⟩
      have hhU : DifferentiableOn ℂ h U := fun t ht =>
        (hhd t ht.1.1.le ht.1.2.le ht.2).differentiableWithinAt
      exact ((differentiableOn_dslope hUn).mpr hhU).differentiableAt hUn
    · exact (differentiableAt_dslope_of_ne hs).mpr (hhd s h1 h2 h3)
  -- majorants
  set Y' : ℝ := max Y (|p.im| + 1) with hY'
  have hfar : ∀ x y : ℝ, |p.im| + 1 ≤ |y| → 1 ≤ ‖((x : ℂ) + y * I) - p‖ := by
    intro x y hy
    have := abs_im_sub_le_norm_sub ((x : ℂ) + y * I) p
    simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
      zero_add, add_zero] at this
    have := abs_sub_abs_le_abs_sub y p.im
    linarith
  have hnp : ∀ x y : ℝ, |p.im| + 1 ≤ |y| → ((x : ℂ) + y * I) ≠ p := by
    intro x y hy h
    have := hfar x y hy
    rw [h, sub_self, norm_zero] at this
    linarith
  have hgnn : ∀ y, 0 ≤ g y := fun y => by positivity
  set B₁ : ℝ → ℝ := fun y => B y + ‖Ξ p‖ * g y with hB₁
  have hB₁b : ∀ x y : ℝ, a ≤ x → x ≤ b → Y' ≤ |y| → ‖G₁ (x + y * I)‖ ≤ B₁ y := by
    intro x y hx1 hx2 hy
    have hy1 : Y ≤ |y| := (le_max_left _ _).trans hy
    have hy2 : |p.im| + 1 ≤ |y| := (le_max_right _ _).trans hy
    have h1 := hfar x y hy2
    rw [hG₁ne _ (hnp x y hy2), norm_div, div_le_iff₀ (by linarith)]
    calc ‖Ξ (x + y * I) - Ξ p * E (x + y * I)‖
        ≤ ‖Ξ (x + y * I)‖ + ‖Ξ p‖ * ‖E (x + y * I)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ B y + ‖Ξ p‖ * g y :=
          add_le_add (hB x y hx1 hx2 hy1)
            (mul_le_mul_of_nonneg_left (hEb x y hx1 hx2) (norm_nonneg _))
      _ = B₁ y * 1 := by rw [mul_one]
      _ ≤ B₁ y * ‖(x : ℂ) + y * I - p‖ := by
          have : 0 ≤ B₁ y := by
            have := (norm_nonneg _).trans (hB x y hx1 hx2 hy1)
            have := mul_nonneg (norm_nonneg (Ξ p)) (hgnn y)
            simp only [hB₁]; linarith
          exact mul_le_mul_of_nonneg_left h1 this
  have hB₁int : Integrable B₁ := hBint.add (hgint.const_mul _)
  have hB₁top : Tendsto B₁ atTop (𝓝 0) := by simpa using hBtop.add (hgtop.const_mul ‖Ξ p‖)
  have hB₁bot : Tendsto B₁ atBot (𝓝 0) := by simpa using hBbot.add (hgbot.const_mul ‖Ξ p‖)
  -- the shift of G₁ across the disc
  have hshift1 := lineInt_sub_eq_resCirc_annulusSc hρ hρr hra hrb hG₁d hB₁b hB₁int hB₁top hB₁bot
  -- the shift of G₂ across the simple pole
  have hshift2 := lineInt_shift_simple_pole (Φ := fun s => Ξ p * E s) (U := univ) hpa hpb
    ((hEd.const_mul _).differentiableOn) (fun _ _ _ => mem_univ _)
    (B := fun y => ‖Ξ p‖ * g y)
    (fun x y hx1 hx2 => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hEb x y hx1 hx2) (norm_nonneg _))
    (hgint.const_mul _) (by simpa using hgtop.const_mul ‖Ξ p‖)
    (by simpa using hgbot.const_mul ‖Ξ p‖)
  -- integrability on the two lines and the splitting of the line integrals
  have hline : ∀ x : ℝ, (x = a ∨ x = b) →
      lineInt (fun s => Ξ s / (s - p)) x = lineInt G₁ x + lineInt G₂ x := by
    intro x hx
    have hx1 : a ≤ x := by rcases hx with rfl | rfl <;> linarith
    have hx2 : x ≤ b := by rcases hx with rfl | rfl <;> linarith
    have hxc : r < |x - c.re| := by
      rcases hx with rfl | rfl
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hxp : ∀ t : ℝ, ((x : ℂ) + t * I) - p ≠ 0 := by
      intro t h
      have := congrArg Complex.re h
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, zero_re] at this
      rcases hx with rfl | rfl <;> linarith
    have hfarc : ∀ t : ℝ, ρ < ‖((x : ℂ) + t * I) - c‖ := by
      intro t
      have := abs_re_sub_le_norm_sub ((x : ℂ) + t * I) c
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at this
      linarith
    have hc1 : Continuous (fun t : ℝ => G₁ (x + t * I)) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact ContinuousAt.comp (f := fun t : ℝ => (x : ℂ) + t * I)
        (hG₁d _ (by simpa using hx1) (by simpa using hx2) (hfarc t)).continuousAt (by fun_prop)
    have hc2 : Continuous (fun t : ℝ => G₂ (x + t * I)) := by
      simp only [hG₂]
      refine Continuous.div ?_ (by fun_prop) hxp
      exact (hEd.const_mul (Ξ p)).continuous.comp (by fun_prop)
    have hi1 : Integrable (fun t : ℝ => G₁ (x + t * I)) :=
      scSh_integrable_of_bound hc1 (fun y hy => hB₁b x y hx1 hx2 hy) hB₁int
    have hi2 : Integrable (fun t : ℝ => G₂ (x + t * I)) := by
      refine scSh_integrable_of_bound hc2 (Y := |p.im| + 1) (B := fun y => ‖Ξ p‖ * g y)
        (fun y hy => ?_) (hgint.const_mul _)
      have h1 := hfar x y hy
      simp only [hG₂, norm_div, norm_mul]
      rw [div_le_iff₀ (by linarith)]
      calc ‖Ξ p‖ * ‖E (x + y * I)‖ ≤ ‖Ξ p‖ * g y :=
            mul_le_mul_of_nonneg_left (hEb x y hx1 hx2) (norm_nonneg _)
        _ = ‖Ξ p‖ * g y * 1 := (mul_one _).symm
        _ ≤ ‖Ξ p‖ * g y * ‖(x : ℂ) + y * I - p‖ :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (hgnn y))
    rw [← scSh_lineInt_add hi1 hi2]
    unfold lineInt
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    exact hsplit _ (sub_ne_zero.mp (hxp t))
  -- the circle side
  have hsph : ∀ s ∈ Metric.sphere c |r|, s ≠ p ∧ a ≤ s.re ∧ s.re ≤ b ∧ ρ < ‖s - c‖ := by
    intro s hs
    rw [abs_of_pos hr, mem_sphere_iff_norm] at hs
    have h1 := abs_le.mp ((abs_re_sub_le_norm_sub s c).trans hs.le)
    refine ⟨fun h => by rw [h] at hs; linarith, by linarith, by linarith, by linarith⟩
  have hcirc : resCirc (fun s => Ξ s / (s - p)) c r = resCirc G₁ c r + resCirc G₂ c r := by
    rw [← resCirc_add]
    · unfold resCirc
      congr 1
      refine circleIntegral.integral_congr hr.le fun s hs => ?_
      have := hsph s (by rwa [abs_of_pos hr])
      exact hsplit s this.1
    · intro s hs
      obtain ⟨-, h1, h2, h3⟩ := hsph s hs
      exact (hG₁d s h1 h2 h3).continuousAt.continuousWithinAt
    · intro s hs
      obtain ⟨h0, -, -, -⟩ := hsph s hs
      simp only [hG₂]
      exact (((hEd s).const_mul _).div (differentiableAt_id.sub_const p)
        (sub_ne_zero.mpr h0)).continuousAt.continuousWithinAt
  have hG₂0 : resCirc G₂ c r = 0 := by
    refine resCirc_eq_zero hr hpc fun s hs => ?_
    have hsp : s - p ≠ 0 := by
      intro h
      rw [Metric.mem_ball, dist_eq_norm, sub_eq_zero.mp h] at hs
      exact lt_irrefl _ hs
    exact (((hEd s).const_mul _).div (differentiableAt_id.sub_const p) hsp).differentiableWithinAt
  rw [hline b (Or.inr rfl), hline a (Or.inl rfl), hcirc, hG₂0]
  simp only [hEp, mul_one] at hshift2
  linear_combination hshift1 + hshift2

end ZetaGap.Paper1
