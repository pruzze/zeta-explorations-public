/-
  ZetaGap/Paper1/S4ScalingShift2.lean -- variant of `lineInt_sub_eq_resCirc_annulus_poleSc`
  (S4ScalingShift.lean) with the majorant assumed for Ξ(s)/(s − p) instead of Ξ
  (milestone M6f). Same route: Ξ(s)/(s − p) = G₁(s) + Ξ(p) exp((s − p)²)/(s − p), with
  G₁ = dslope (Ξ − Ξ(p) exp((· − p)²)) p shifted by `lineInt_sub_eq_resCirc_annulusSc` and the
  second term by `lineInt_shift_simple_pole`.
  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingShift

open Complex MeasureTheory Filter Topology Set


namespace ZetaGap.Paper1

/-- Integrability on a vertical line from continuity and an integrable majorant for |y| ≥ Y. -/
private lemma scSh2_integrable_of_bound {f : ℝ → ℂ} (hf : Continuous f) {Y : ℝ} {B : ℝ → ℝ}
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


/-- Linearity of `lineInt` for two functions integrable on the line. -/
private lemma scSh2_lineInt_add {f g : ℂ → ℂ} {x : ℝ}
    (hf : Integrable (fun t : ℝ => f (x + t * I))) (hg : Integrable (fun t : ℝ => g (x + t * I))) :
    lineInt (fun s => f s + g s) x = lineInt f x + lineInt g x := by
  unfold lineInt
  rw [integral_add hf hg, mul_add]

/-- The shifted Gaussian exp(−(y − m)²) is integrable and tends to 0 at ±∞. -/
private lemma scSh2_gauss (m : ℝ) :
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

/-- As `lineInt_sub_eq_resCirc_annulus_poleSc`, with the majorant for Ξ(s)/(s − p). -/
theorem lineInt_sub_eq_resCirc_annulus_poleSc' {Ξ : ℂ → ℂ} {a b : ℝ} {c p : ℂ} {ρ r : ℝ}
    (hρ : 0 ≤ ρ) (hρr : ρ < r) (hra : a < c.re - r) (hrb : c.re + r < b)
    (hpa : a < p.re) (hpb : p.re < b) (hpc : r < ‖p - c‖)
    (hΞ : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ρ < ‖s - c‖ → DifferentiableAt ℂ Ξ s)
    {Y : ℝ} {B : ℝ → ℝ}
    (hB : ∀ x y : ℝ, a ≤ x → x ≤ b → Y ≤ |y| → ‖Ξ (x + y * I) / (x + y * I - p)‖ ≤ B y)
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
  obtain ⟨hgi0, hgt0, hgb0⟩ := scSh2_gauss p.im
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
    rw [hG₁ne _ (hnp x y hy2), sub_div]
    calc ‖Ξ ((x : ℂ) + y * I) / ((x : ℂ) + y * I - p) -
          Ξ p * E ((x : ℂ) + y * I) / ((x : ℂ) + y * I - p)‖
        ≤ ‖Ξ ((x : ℂ) + y * I) / ((x : ℂ) + y * I - p)‖ +
          ‖Ξ p * E ((x : ℂ) + y * I) / ((x : ℂ) + y * I - p)‖ := norm_sub_le _ _
      _ ≤ B y + ‖Ξ p‖ * g y := by
          refine add_le_add (hB x y hx1 hx2 hy1) ?_
          rw [norm_div, norm_mul]
          exact (div_le_self (by positivity) h1).trans
            (mul_le_mul_of_nonneg_left (hEb x y hx1 hx2) (norm_nonneg _))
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
      scSh2_integrable_of_bound hc1 (fun y hy => hB₁b x y hx1 hx2 hy) hB₁int
    have hi2 : Integrable (fun t : ℝ => G₂ (x + t * I)) := by
      refine scSh2_integrable_of_bound hc2 (Y := |p.im| + 1) (B := fun y => ‖Ξ p‖ * g y)
        (fun y hy => ?_) (hgint.const_mul _)
      have h1 := hfar x y hy
      simp only [hG₂, norm_div, norm_mul]
      rw [div_le_iff₀ (by linarith)]
      calc ‖Ξ p‖ * ‖E (x + y * I)‖ ≤ ‖Ξ p‖ * g y :=
            mul_le_mul_of_nonneg_left (hEb x y hx1 hx2) (norm_nonneg _)
        _ = ‖Ξ p‖ * g y * 1 := (mul_one _).symm
        _ ≤ ‖Ξ p‖ * g y * ‖(x : ℂ) + y * I - p‖ :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (hgnn y))
    rw [← scSh2_lineInt_add hi1 hi2]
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
