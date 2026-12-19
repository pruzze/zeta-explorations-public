/-
  ZetaGap/Paper1/S4Residue.lean -- residues as circle integrals and the shift of a vertical
  line of integration across a pole of finite order (milestone M6d, Section 4 of paper 1:
  "move the line ... the only pole in between is s = c").

  Contents:
  * `resCirc F c r` := (2πi)⁻¹ ∮_{|z−c|=r} F(z) dz, with radius independence
    (`resCirc_eq_of_le`), vanishing for holomorphic F (`resCirc_eq_zero`) and linearity
    (`resCirc_add`, `resCirc_const_mul`, `resCirc_sum`);
  * `exists_taylor_remainder`: f = Σ_{i<n} f^{(i)}(c)/i! (z−c)^i + (z−c)^n R(z) on a ball,
    R holomorphic (iterated `dslope`; the coefficients are identified through the power
    series `AnalyticAt.hasFPowerSeriesAt`);
  * `rectangleIntegral_eq_circleIntegral`: for F with a pole of order ≤ N at an interior
    point c of a rectangle and holomorphic elsewhere on it, the rectangle integral equals the
    circle integral around c (principal part term by term, `rectangleIntegral_sub_zpow`;
    the rest by Cauchy's theorem on the rectangle);
  * `lineInt_sub_eq_resCirc`, `lineInt_sub_eq_resCirc_of_bound`: the line shift
    (1/2πi)∫_{(b)} F − (1/2πi)∫_{(a)} F = res_{s=c} F, by the rectangles [a, b] × [−n, n]
    and n → ∞ as in `lineIntegral_shift` (LineShift.lean).
-/
import ZetaGap.Paper1.LineShift
import ZetaGap.Paper1.ContourStatement

open Complex Set MeasureTheory Filter Topology

namespace ZetaGap.Paper1

/-- (2πi)⁻¹ ∮_{|z−c|=r} F(z) dz; the residue of F at c when F is holomorphic on a punctured
    disc around c of radius > r (radius independence: `resCirc_eq_of_le`). -/
noncomputable def resCirc (F : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ z in C(c, r), F z

theorem resCirc_eq_of_le {F : ℂ → ℂ} {c : ℂ} {r₀ r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ ≤ r₂)
    (h2 : r₂ < r₀) (hF : ∀ z ∈ Metric.ball c r₀, z ≠ c → DifferentiableAt ℂ F z) :
    resCirc F c r₂ = resCirc F c r₁ := by
  unfold resCirc
  congr 1
  have hd : ∀ z ∈ Metric.closedBall c r₂ \ Metric.ball c r₁, DifferentiableAt ℂ F z := by
    intro z ⟨hz1, hz2⟩
    refine hF z (Metric.closedBall_subset_ball h2 hz1) ?_
    rintro rfl
    exact hz2 (Metric.mem_ball_self h1)
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable h1 h12
    countable_empty (fun z hz => (hd z hz).continuousAt.continuousWithinAt) ?_
  intro z ⟨⟨hz1, hz2⟩, _⟩
  exact hd z ⟨Metric.ball_subset_closedBall hz1, fun h => hz2 (Metric.ball_subset_closedBall h)⟩

theorem resCirc_eq_zero {F : ℂ → ℂ} {c : ℂ} {r₀ r : ℝ} (hr : 0 < r) (hr0 : r < r₀)
    (hF : DifferentiableOn ℂ F (Metric.ball c r₀)) : resCirc F c r = 0 := by
  unfold resCirc
  rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
    (hF.continuousOn.mono (Metric.closedBall_subset_ball hr0))
    (fun z hz => hF.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hr0.le hz.1))), mul_zero]

theorem resCirc_add {F G : ℂ → ℂ} {c : ℂ} {r : ℝ} (hF : ContinuousOn F (Metric.sphere c |r|))
    (hG : ContinuousOn G (Metric.sphere c |r|)) :
    resCirc (fun z => F z + G z) c r = resCirc F c r + resCirc G c r := by
  unfold resCirc
  rw [circleIntegral.integral_add hF.circleIntegrable' hG.circleIntegrable', mul_add]

theorem resCirc_const_mul (F : ℂ → ℂ) (c : ℂ) (r : ℝ) (a : ℂ) :
    resCirc (fun z => a * F z) c r = a * resCirc F c r := by
  unfold resCirc
  rw [circleIntegral.integral_const_mul]
  ring

theorem resCirc_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hF : ∀ i ∈ s, ContinuousOn (F i) (Metric.sphere c |r|)) :
    resCirc (fun z => ∑ i ∈ s, F i z) c r = ∑ i ∈ s, resCirc (F i) c r := by
  unfold resCirc
  rw [circleIntegral.integral_fun_sum (fun i hi => (hF i hi).circleIntegrable'), Finset.mul_sum]

/-- Taylor expansion with a holomorphic remainder. -/
theorem exists_taylor_remainder {f : ℂ → ℂ} {c : ℂ} {r₀ : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r₀)) (n : ℕ) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (Metric.ball c r₀) ∧ ∀ z ∈ Metric.ball c r₀,
      f z = ∑ i ∈ Finset.range n, iteratedDeriv i f c / (i.factorial : ℂ) * (z - c) ^ i +
        (z - c) ^ n * R z := by
  rcases le_or_gt r₀ 0 with hr | hr
  · refine ⟨0, by simp [Metric.ball_eq_empty.mpr hr], fun z hz => ?_⟩
    simp [Metric.ball_eq_empty.mpr hr] at hz
  set D : ℕ → ℂ → ℂ := fun k => (Function.swap dslope c)^[k] f with hD
  have hball : Metric.ball c r₀ ∈ 𝓝 c := Metric.ball_mem_nhds c hr
  have hsucc : ∀ k, D (k + 1) = dslope (D k) c := by
    intro k
    simp only [hD, Function.iterate_succ_apply']
  have hDd : ∀ k, DifferentiableOn ℂ (D k) (Metric.ball c r₀) := by
    intro k
    induction k with
    | zero => simpa [hD] using hf
    | succ k ih => rw [hsucc]; exact (differentiableOn_dslope hball).mpr ih
  have hexp : ∀ k z, f z = ∑ i ∈ Finset.range k, D i c * (z - c) ^ i + (z - c) ^ k * D k z := by
    intro k z
    induction k with
    | zero => simp [hD]
    | succ k ih =>
      have h2 := sub_smul_dslope (D k) c z
      rw [smul_eq_mul, ← hsucc] at h2
      rw [Finset.sum_range_succ]
      linear_combination ih - (z - c) ^ k * h2
  have hcoef : ∀ i, D i c = iteratedDeriv i f c / (i.factorial : ℂ) := by
    have hp := (hf.analyticAt hball).hasFPowerSeriesAt
    intro i
    have h := (hp.has_fpower_series_iterate_dslope_fslope i).coeff_zero 1
    rw [← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
      FormalMultilinearSeries.coeff_ofScalars] at h
    exact h.symm
  refine ⟨D n, hDd n, fun z _ => ?_⟩
  simp_rw [← hcoef]
  exact hexp n z

/-! ## Rectangle integrals of powers of s − c -/

/-- A rectangle integral of a derivative vanishes (fundamental theorem of calculus on each
    of the four sides). -/
theorem rectangleIntegral_eq_zero_of_hasDerivAt {f Φ : ℂ → ℂ} {z w : ℂ}
    (hΦ : ∀ s ∈ RectangleBorder z w, HasDerivAt Φ (f s) s)
    (hf : ContinuousOn f (RectangleBorder z w)) : RectangleIntegral f z w = 0 := by
  have hH : ∀ y : ℝ, MapsTo (fun x : ℝ => (x : ℂ) + y * I) (uIcc z.re w.re) (RectangleBorder z w) →
      ∫ x in z.re..w.re, f (x + y * I) = Φ (w.re + y * I) - Φ (z.re + y * I) := by
    intro y hmaps
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Φ (x + y * I))
      (f' := fun x : ℝ => f (x + y * I)) ?_ ?_
    · intro x hx
      have h1 : HasDerivAt (fun u : ℂ => Φ (u + y * I)) (f (x + y * I)) (x : ℂ) :=
        (hΦ _ (hmaps hx)).comp_add_const _ _
      exact h1.comp_ofReal
    · exact (hf.comp (by fun_prop) hmaps).intervalIntegrable
  have hV : ∀ x : ℝ, MapsTo (fun y : ℝ => (x : ℂ) + y * I) (uIcc z.im w.im) (RectangleBorder z w) →
      I * ∫ y in z.im..w.im, f (x + y * I) = Φ (x + w.im * I) - Φ (x + z.im * I) := by
    intro x hmaps
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Φ (x + y * I))
      (f' := fun y : ℝ => I * f (x + y * I)) ?_ ?_
    · intro y hy
      have hlin : HasDerivAt (fun u : ℂ => (x : ℂ) + u * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
      have h1 : HasDerivAt (fun u : ℂ => Φ (x + u * I)) (f (x + y * I) * I) (y : ℂ) :=
        (hΦ _ (hmaps hy)).comp (y : ℂ) hlin
      simpa [mul_comm] using h1.comp_ofReal
    · exact ((hf.comp (by fun_prop) hmaps).intervalIntegrable).const_mul I
  unfold RectangleIntegral HIntegral VIntegral
  simp only [smul_eq_mul]
  rw [hH _ (mapsTo_rectangleBorder_left_im z w), hH _ (mapsTo_rectangleBorder_right_im z w),
    hV _ (mapsTo_rectangleBorder_right_re z w), hV _ (mapsTo_rectangleBorder_left_re z w)]
  ring

/-- For c inside the rectangle, the rectangle integral of (s − c)^m equals the circle
    integral around c (both are 2πi for m = −1 and 0 otherwise). -/
theorem rectangleIntegral_sub_zpow {z w c : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im)
    (hc : Rectangle z w ∈ 𝓝 c) {r : ℝ} (hr : 0 < r) (m : ℤ) :
    RectangleIntegral (fun s => (s - c) ^ m) z w = ∮ s in C(c, r), (s - c) ^ m := by
  have hcB := not_mem_rectangleBorder_of_rectangle_mem_nhds hc
  have hne : ∀ s ∈ RectangleBorder z w, s - c ≠ 0 := fun s hs =>
    sub_ne_zero.mpr (fun h => hcB (h ▸ hs))
  by_cases hm : m = -1
  · subst hm
    simp only [zpow_neg_one]
    rw [circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr)]
    have h := ResidueTheoremInRectangle (c := 1) hzw hzw' hc
    simp only [RectangleIntegral', one_div, smul_eq_mul] at h
    have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    field_simp at h
    rw [show (fun s : ℂ => (s - c)⁻¹) = fun s => 1 / (s - c) from funext fun s => (one_div _).symm]
    linear_combination h
  · rw [circleIntegral.integral_sub_zpow_of_ne hm]
    have hm1 : ((m + 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    apply rectangleIntegral_eq_zero_of_hasDerivAt
      (Φ := fun s => (s - c) ^ (m + 1) / ((m + 1 : ℤ) : ℂ))
    · intro s hs
      have h1 : HasDerivAt (fun s => (s - c) ^ (m + 1) / ((m + 1 : ℤ) : ℂ))
          (((m + 1 : ℤ) : ℂ) * (s - c) ^ (m + 1 - 1) * 1 / ((m + 1 : ℤ) : ℂ)) s :=
        ((hasDerivAt_zpow (m + 1) (s - c) (Or.inl (hne s hs))).comp s
          ((hasDerivAt_id' s).sub_const c)).div_const ((m + 1 : ℤ) : ℂ)
      convert h1 using 1
      rw [add_sub_cancel_right]
      field_simp
    · intro s hs
      exact ((continuousAt_id.sub continuousAt_const).zpow₀ m
        (Or.inl (hne s hs))).continuousWithinAt

/-- Linearity of the rectangle integral over finite sums. -/
theorem rectangleIntegral_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {z w : ℂ}
    (hf : ∀ i ∈ S, RectangleBorderIntegrable (f i) z w) :
    RectangleIntegral (fun s => ∑ i ∈ S, f i s) z w = ∑ i ∈ S, RectangleIntegral (f i) z w := by
  unfold RectangleIntegral HIntegral VIntegral
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).1),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).2.1),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).2.2.1),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).2.2.2)]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-! ## Rectangle versus circle around a pole of finite order -/

/-- F with a pole of order ≤ N at c ((s − c)^N F(s) = h(s) near c, h holomorphic) and
    holomorphic elsewhere on a rectangle containing c in its interior: the rectangle integral
    of F equals the circle integral of F around c. Route: F = P + R near c with P the principal
    part (a finite sum of powers (s − c)^m, m < 0) and R holomorphic; F − P extends
    holomorphically to the rectangle, and P is handled term by term
    (`rectangleIntegral_sub_zpow`). -/
theorem rectangleIntegral_eq_circleIntegral {F : ℂ → ℂ} {z w c : ℂ} (hzw : z.re ≤ w.re)
    (hzw' : z.im ≤ w.im) (hc : Rectangle z w ∈ 𝓝 c)
    (hF : ∀ s ∈ Rectangle z w, s ≠ c → DifferentiableAt ℂ F s)
    {N : ℕ} {r₀ : ℝ} {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball c r₀))
    (hFh : ∀ s ∈ Metric.ball c r₀, s ≠ c → (s - c) ^ N * F s = h s)
    {r : ℝ} (hr : 0 < r) (hr0 : r < r₀) :
    RectangleIntegral F z w = ∮ s in C(c, r), F s := by
  obtain ⟨R, hR, hhR⟩ := exists_taylor_remainder hh N
  set a : ℕ → ℂ := fun i => iteratedDeriv i h c / (i.factorial : ℂ) with ha
  set e : ℕ → ℂ → ℂ := fun i s => a i * (s - c) ^ ((i : ℤ) - N) with he
  set P : ℂ → ℂ := fun s => ∑ i ∈ Finset.range N, e i s with hP
  -- the decomposition F = P + R on the punctured ball
  have hdec : ∀ s ∈ Metric.ball c r₀, s ≠ c → F s = P s + R s := by
    intro s hs hsc
    have hsc' : s - c ≠ 0 := sub_ne_zero.mpr hsc
    have hN : (s - c) ^ N ≠ 0 := pow_ne_zero _ hsc'
    have e1 := hFh s hs hsc
    rw [hhR s hs] at e1
    have e2 : ∀ i : ℕ, (s - c) ^ ((i : ℤ) - N) = (s - c) ^ i / (s - c) ^ N := by
      intro i
      rw [zpow_sub₀ hsc', zpow_natCast, zpow_natCast]
    apply mul_left_cancel₀ hN
    rw [e1, mul_add, hP, he, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ha, e2]
    field_simp
  have hed : ∀ i, ∀ s, s ≠ c → DifferentiableAt ℂ (e i) s := by
    intro i s hsc
    exact (differentiableAt_const _).mul
      ((differentiableAt_id.sub_const c).zpow (Or.inl (sub_ne_zero.mpr hsc)))
  have hPd : ∀ s, s ≠ c → DifferentiableAt ℂ P s := by
    intro s hsc
    rw [hP]
    exact DifferentiableAt.fun_sum fun i _ => hed i s hsc
  have hr0' : 0 < r₀ := hr.trans hr0
  -- circle side
  have hsph : ∀ s ∈ Metric.sphere c r, s ∈ Metric.ball c r₀ ∧ s ≠ c := fun s hs =>
    ⟨Metric.sphere_subset_ball hr0 hs, Metric.ne_of_mem_sphere hs hr.ne'⟩
  have hcircP : CircleIntegrable P c r := by
    refine ContinuousOn.circleIntegrable hr.le fun s hs => ?_
    exact (hPd s (hsph s hs).2).continuousAt.continuousWithinAt
  have hcircR : CircleIntegrable R c r :=
    ContinuousOn.circleIntegrable hr.le
      (hR.continuousOn.mono (Metric.sphere_subset_ball hr0))
  have hcirc : (∮ s in C(c, r), F s) =
      ∑ i ∈ Finset.range N, a i * ∮ s in C(c, r), (s - c) ^ ((i : ℤ) - N) := by
    rw [circleIntegral.integral_congr hr.le (g := fun s => P s + R s)
      (fun s hs => hdec s (hsph s hs).1 (hsph s hs).2),
      circleIntegral.integral_add hcircP hcircR]
    rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      (hR.continuousOn.mono (Metric.closedBall_subset_ball hr0))
      (fun s hs => hR.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hr0.le hs.1))), add_zero]
    rw [hP, circleIntegral.integral_fun_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [he]
      exact circleIntegral.integral_const_mul _ _ _ _
    · intro i _
      refine ContinuousOn.circleIntegrable hr.le fun s hs => ?_
      exact (hed i s (hsph s hs).2).continuousAt.continuousWithinAt
  -- rectangle side
  have hcB := not_mem_rectangleBorder_of_rectangle_mem_nhds hc
  have hneB : ∀ s ∈ RectangleBorder z w, s ≠ c := fun s hs h => hcB (h ▸ hs)
  set G : ℂ → ℂ := fun s => if s = c then R c else F s - P s with hG
  have hGd : DifferentiableOn ℂ G (Rectangle z w) := by
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    by_cases hsc : s = c
    · rw [hsc]
      have hev : G =ᶠ[𝓝 c] R := by
        filter_upwards [Metric.ball_mem_nhds c hr0'] with s' hs'
        by_cases h' : s' = c
        · rw [hG, h']
          simp
        · rw [hG]
          simp only [ite_eq_right h']
          rw [hdec s' hs' h']
          ring
      exact (hR.differentiableAt (Metric.ball_mem_nhds c hr0')).congr_of_eventuallyEq hev
    · have hev : G =ᶠ[𝓝 s] fun s' => F s' - P s' := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hsc] with s' hs'
        rw [hG]
        simp only [ite_eq_right (show s' ≠ c from hs')]
      exact ((hF s hs hsc).sub (hPd s hsc)).congr_of_eventuallyEq hev
  have hborder : EqOn F (G + P) (RectangleBorder z w) := by
    intro s hs
    simp only [Pi.add_apply, hG, ite_eq_right (hneB s hs)]
    ring
  have heB : ∀ i, RectangleBorderIntegrable (e i) z w := fun i =>
    ContinuousOn.rectangleBorder_integrable fun s hs =>
      (hed i s (hneB s hs)).continuousAt.continuousWithinAt
  have hPB : RectangleBorderIntegrable P z w :=
    ContinuousOn.rectangleBorder_integrable fun s hs =>
      (hPd s (hneB s hs)).continuousAt.continuousWithinAt
  rw [RectangleIntegral_congr hborder, RectangleBorderIntegrable.add
    (HolomorphicOn.rectangleBorderIntegrable hGd) hPB,
    HolomorphicOn.vanishesOnRectangle hGd subset_rfl, zero_add, hP,
    rectangleIntegral_finset_sum _ (fun i _ => heB i), hcirc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he]
  simp only
  rw [← rectangleIntegral_sub_zpow hzw hzw' hc hr, ← smul_eq_mul,
    ← RectangleIntegral.const_smul]
  rfl

/-! ## Shifting a vertical line across a pole -/

/-- Shifting a vertical line of integration across a pole of finite order: the paper's
    "move the line ... the only pole in between is s = c". -/
theorem lineInt_sub_eq_resCirc {F : ℂ → ℂ} {a b : ℝ} {c : ℂ} (hac : a < c.re) (hcb : c.re < b)
    (hF : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ≠ c → DifferentiableAt ℂ F s)
    {N : ℕ} {r₀ : ℝ} {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball c r₀))
    (hFh : ∀ s ∈ Metric.ball c r₀, s ≠ c → (s - c) ^ N * F s = h s)
    (hia : Integrable (fun y : ℝ => F (a + y * I)))
    (hib : Integrable (fun y : ℝ => F (b + y * I)))
    (htop : Tendsto (fun T : ℝ => ∫ x in a..b, F (x + T * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in a..b, F (x + T * I)) atBot (𝓝 0))
    {r : ℝ} (hr : 0 < r) (hr0 : r < r₀) (hra : r < c.re - a) (hrb : r < b - c.re) :
    lineInt F b - lineInt F a = resCirc F c r := by
  have hab : a ≤ b := by linarith
  -- the rectangle [a, b] × [−n, n] for n > |Im c|
  have hrect : ∀ n : ℕ, |c.im| < n →
      RectangleIntegral F (⟨a, -(n : ℝ)⟩ : ℂ) (⟨b, (n : ℝ)⟩ : ℂ) =
        2 * Real.pi * I * resCirc F c r := by
    intro n hn
    have hn' := abs_lt.mp hn
    have hcirc := rectangleIntegral_eq_circleIntegral (z := (⟨a, -(n : ℝ)⟩ : ℂ))
      (w := (⟨b, (n : ℝ)⟩ : ℂ)) (c := c) (F := F) (show a ≤ b from hab)
      (show -(n : ℝ) ≤ n by linarith) ?_ ?_ hh hFh hr hr0
    · rw [hcirc]
      unfold resCirc
      have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      rw [mul_inv_cancel_left₀ hpi]
    · rw [rectangle_mem_nhds_iff, uIoo_of_le hab, uIoo_of_le (show -(n : ℝ) ≤ n by linarith)]
      exact ⟨⟨hac, hcb⟩, ⟨hn'.1, hn'.2⟩⟩
    · intro s hs hsc
      rw [Rectangle, Complex.mem_reProdIm] at hs
      obtain ⟨h1, -⟩ := hs
      simp only [uIcc_of_le hab, mem_Icc] at h1
      exact hF s h1.1 h1.2 hsc
  -- the identity on each large rectangle, rearranged
  have hid : ∀ᶠ n : ℕ in atTop, I * ((∫ y in (-(n : ℝ))..(n : ℝ), F (b + y * I)) -
      ∫ y in (-(n : ℝ))..(n : ℝ), F (a + y * I)) =
      2 * Real.pi * I * resCirc F c r + ((∫ x in a..b, F (x + ((n : ℝ) : ℂ) * I)) -
        ∫ x in a..b, F (x + ((-(n : ℝ) : ℝ) : ℂ) * I)) := by
    obtain ⟨n0, hn0⟩ := exists_nat_gt |c.im|
    filter_upwards [eventually_ge_atTop n0] with n hn
    have h := hrect n (lt_of_lt_of_le hn0 (by exact_mod_cast hn))
    unfold RectangleIntegral HIntegral VIntegral at h
    simp only [smul_eq_mul] at h
    linear_combination h
  -- pass to the limit
  have hV : ∀ x : ℝ, Integrable (fun y : ℝ => F (x + y * I)) →
      Tendsto (fun n : ℕ => ∫ y in (-(n : ℝ))..(n : ℝ), F (x + y * I)) atTop
        (𝓝 (∫ y : ℝ, F (x + y * I))) := fun x hx =>
    intervalIntegral_tendsto_integral hx
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hlimL := ((hV b hib).sub (hV a hia)).const_mul I
  have hlimR : Tendsto (fun n : ℕ => 2 * Real.pi * I * resCirc F c r +
      ((∫ x in a..b, F (x + ((n : ℝ) : ℂ) * I)) -
        ∫ x in a..b, F (x + ((-(n : ℝ) : ℝ) : ℂ) * I))) atTop
      (𝓝 (2 * Real.pi * I * resCirc F c r + (0 - 0))) :=
    tendsto_const_nhds.add ((htop.comp tendsto_natCast_atTop_atTop).sub
      (hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
  have heq := tendsto_nhds_unique (hlimL.congr' hid) hlimR
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hdiff : (∫ y : ℝ, F (b + y * I)) - ∫ y : ℝ, F (a + y * I) =
      2 * Real.pi * resCirc F c r := by
    apply mul_left_cancel₀ hI
    rw [heq]
    ring
  unfold lineInt
  rw [← mul_sub, hdiff]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- The same with a majorant on the horizontal segments far from the pole. -/
theorem lineInt_sub_eq_resCirc_of_bound {F : ℂ → ℂ} {a b : ℝ} {c : ℂ} (hac : a < c.re)
    (hcb : c.re < b)
    (hF : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ≠ c → DifferentiableAt ℂ F s)
    {N : ℕ} {r₀ : ℝ} {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball c r₀))
    (hFh : ∀ s ∈ Metric.ball c r₀, s ≠ c → (s - c) ^ N * F s = h s)
    {Y : ℝ} {B : ℝ → ℝ} (hB : ∀ x y : ℝ, a ≤ x → x ≤ b → Y ≤ |y| → ‖F (x + y * I)‖ ≤ B y)
    (hBint : Integrable B) (hBtop : Tendsto B atTop (𝓝 0)) (hBbot : Tendsto B atBot (𝓝 0))
    {r : ℝ} (hr : 0 < r) (hr0 : r < r₀) (hra : r < c.re - a) (hrb : r < b - c.re) :
    lineInt F b - lineInt F a = resCirc F c r := by
  have hab : a ≤ b := by linarith
  -- continuity on the two vertical lines (they avoid the pole)
  have hcont : ∀ x : ℝ, a ≤ x → x ≤ b → x ≠ c.re → Continuous (fun y : ℝ => F (x + y * I)) := by
    intro x hx1 hx2 hxc
    rw [continuous_iff_continuousAt]
    intro y
    have hd : DifferentiableAt ℂ F (x + y * I) :=
      hF _ (by simpa using hx1) (by simpa using hx2) (fun h => hxc (by rw [← h]; simp))
    exact ContinuousAt.comp (f := fun y : ℝ => (x : ℂ) + y * I) hd.continuousAt
      (by fun_prop)
  -- integrability on the two vertical lines
  have hint : ∀ x : ℝ, a ≤ x → x ≤ b → x ≠ c.re → Integrable (fun y : ℝ => F (x + y * I)) := by
    intro x hx1 hx2 hxc
    have hc := hcont x hx1 hx2 hxc
    have h1 : IntegrableOn (fun y : ℝ => F (x + y * I)) (Icc (-|Y|) |Y|) := hc.integrableOn_Icc
    have h2 : IntegrableOn (fun y : ℝ => F (x + y * I)) (Icc (-|Y|) |Y|)ᶜ := by
      refine hBint.integrableOn.mono' hc.aestronglyMeasurable.restrict ?_
      refine (ae_restrict_iff' measurableSet_Icc.compl).mpr (Eventually.of_forall fun y hy => ?_)
      apply hB x y hx1 hx2
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hy
      rcases hy with hy | hy
      · linarith [le_abs_self Y, neg_le_abs y]
      · linarith [le_abs_self Y, le_abs_self y]
    have := h1.union h2
    rwa [union_compl_self, integrableOn_univ] at this
  -- the horizontal segments
  have hH : ∀ T : ℝ, Y ≤ |T| → ‖∫ x in a..b, F (x + T * I)‖ ≤ B T * |b - a| := by
    intro T hT
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    exact hB x T hx.1.le hx.2 hT
  have htop : Tendsto (fun T : ℝ => ∫ x in a..b, F (x + T * I)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T => B T * |b - a|) atTop (𝓝 0) := by
      simpa using hBtop.mul_const |b - a|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop |Y|] with T hT
    exact hH T (by linarith [le_abs_self Y, le_abs_self T])
  have hbot : Tendsto (fun T : ℝ => ∫ x in a..b, F (x + T * I)) atBot (𝓝 0) := by
    have hlim : Tendsto (fun T => B T * |b - a|) atBot (𝓝 0) := by
      simpa using hBbot.mul_const |b - a|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_le_atBot (-|Y|)] with T hT
    exact hH T (by linarith [le_abs_self Y, neg_le_abs T])
  exact lineInt_sub_eq_resCirc hac hcb hF hh hFh (hint a le_rfl hab hac.ne)
    (hint b hab le_rfl hcb.ne') htop hbot hr hr0 hra hrb

end ZetaGap.Paper1
