/-
  ZetaGap/Paper1/Smoothed.lean -- Gaussian-smoothed indicators: the building
  block of W_in and W_out (Corollary 6.3, lines 1965-1967), their entire
  extension, and the verification of "entire, even and real on ℝ" and of
  condition (H) for them (the sentence of the proof of Corollary 6.3, lines
  1986-1990: "the argument of Lemma 2.3(a), (b), applied to the convolution
  of G_σ with an indicator function alone, gives (H) with h = 0,
  c_w = 2e^{9/(4σ²)}, X_w = T + δ_σ, σ₁ = σ"; for W_out, lines 2008-2010).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

    smooth s a b (t) := ∫_a^b G_s(t − u) du           (t real),
    smoothC s a b (z) := ∫_a^b G_s(z − u) du          (z complex),

  so that W_in = smooth σ (−T−δ) (T+δ) / (1 − erfc(δ/σ)) and
  W_out = smooth (2σ) T (T+σ) + smooth (2σ) (−T−σ) (−T) (Section6Defs.lean).
-/
import ZetaGap.Paper1.ExplicitFormula
import ZetaGap.Paper1.Section6Mass

open MeasureTheory intervalIntegral Complex Set

namespace ZetaGap.Paper1

/-! ## Definitions -/

/-- ∫_a^b G_s(t − u) du on the real line. -/
noncomputable def smooth (s a b : ℝ) (t : ℝ) : ℝ := ∫ u in a..b, gaussR s (t - u)

/-- ∫_a^b G_s(z − u) du, the entire extension of `smooth`. -/
noncomputable def smoothC (s a b : ℝ) (z : ℂ) : ℂ := ∫ u in a..b, Gauss s (z - u)

theorem Win_eq_smooth (σ T δ t : ℝ) :
    Win σ T δ t = smooth σ (-(T + δ)) (T + δ) t / gaussMass σ δ := rfl

theorem Wout_eq_smooth (σ T t : ℝ) :
    Wout σ T t = smooth (2 * σ) T (T + σ) t + smooth (2 * σ) (-(T + σ)) (-T) t := rfl

/-- The complex extension is real on ℝ and equals `smooth` there. -/
theorem smoothC_ofReal (s a b t : ℝ) : smoothC s a b (t : ℂ) = ((smooth s a b t : ℝ) : ℂ) := by
  unfold smoothC smooth
  have h : ∀ u : ℝ, Gauss s ((t : ℂ) - (u : ℂ)) = ((gaussR s (t - u) : ℝ) : ℂ) := by
    intro u
    rw [← Complex.ofReal_sub, Gauss_ofReal]
  simp_rw [h]
  rw [intervalIntegral.integral_ofReal]

theorem smoothC_im (s a b t : ℝ) : (smoothC s a b (t : ℂ)).im = 0 := by
  rw [smoothC_ofReal, Complex.ofReal_im]

/-! ## Evenness -/

theorem Gauss_neg (s : ℝ) (z : ℂ) : Gauss s (-z) = Gauss s z := by
  unfold Gauss; rw [neg_sq]

/-- ∫_{−b}^{−a} G_s(−z − u) du = ∫_a^b G_s(z − u) du. -/
theorem smoothC_neg (s a b : ℝ) (z : ℂ) : smoothC s (-b) (-a) (-z) = smoothC s a b z := by
  unfold smoothC
  have h := intervalIntegral.integral_comp_neg (a := a) (b := b) (fun u : ℝ => Gauss s (-z - u))
  rw [← h]
  apply intervalIntegral.integral_congr
  intro u _
  simp only
  rw [← Gauss_neg s (z - u)]
  congr 1
  push_cast
  ring

/-! ## Pointwise bounds on ℝ -/

theorem smooth_nonneg {s : ℝ} (hs : 0 ≤ s) {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    0 ≤ smooth s a b t := by
  unfold smooth
  apply intervalIntegral.integral_nonneg hab
  intro u _; exact gaussR_nonneg hs _

/-- ∫_a^b G_s(t − u) du = ∫_{t−b}^{t−a} G_s. -/
theorem smooth_eq_shift (s a b t : ℝ) : smooth s a b t = ∫ v in (t - b)..(t - a), gaussR s v := by
  unfold smooth
  exact intervalIntegral.integral_comp_sub_left (gaussR s) t

theorem smooth_le_one {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    smooth s a b t ≤ 1 := by
  rw [smooth_eq_shift, intervalIntegral.integral_of_le (by linarith), ← integral_gaussR hs]
  exact setIntegral_le_integral (integrable_gaussR hs)
    (Filter.Eventually.of_forall fun v => (gaussR_pos hs v).le)

/-- For t ≥ b: ∫_a^b G_s(t−u) du ≤ (1/2) e^{−(t−b)²/s²}. -/
theorem smooth_le_tail_right {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : b ≤ t) :
    smooth s a b t ≤ 1 / 2 * Real.exp (-((t - b) ^ 2) / s ^ 2) := by
  rw [smooth_eq_shift, intervalIntegral.integral_of_le (by linarith)]
  calc ∫ v in Ioc (t - b) (t - a), gaussR s v
      ≤ ∫ v in Ioi (t - b), gaussR s v := by
        apply setIntegral_mono_set (integrable_gaussR hs).integrableOn
          (Filter.Eventually.of_forall fun v => (gaussR_pos hs v).le)
        exact Filter.Eventually.of_forall Ioc_subset_Ioi_self
    _ ≤ 1 / 2 * Real.exp (-((t - b) ^ 2) / s ^ 2) := gaussR_tail_le hs (by linarith)

theorem smooth_neg (s a b t : ℝ) : smooth s (-b) (-a) (-t) = smooth s a b t := by
  have h := smoothC_neg s a b (t : ℂ)
  rw [show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring, smoothC_ofReal, smoothC_ofReal] at h
  exact_mod_cast h

/-- For t ≤ a: ∫_a^b G_s(t−u) du ≤ (1/2) e^{−(a−t)²/s²}. -/
theorem smooth_le_tail_left {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ≤ a) :
    smooth s a b t ≤ 1 / 2 * Real.exp (-((a - t) ^ 2) / s ^ 2) := by
  rw [← smooth_neg s a b t]
  have := smooth_le_tail_right hs (a := -b) (b := -a) (by linarith) (t := -t) (by linarith)
  rwa [show -t - -a = a - t by ring] at this

/-! ## The modulus of the complex Gaussian: |G_s(x+iy)| = e^{y²/s²} G_s(x) (line 284) -/

theorem norm_Gauss {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    ‖Gauss s (x + y * I)‖ = Real.exp (y ^ 2 / s ^ 2) * gaussR s x := by
  unfold Gauss gaussR
  rw [norm_mul, Complex.norm_exp, norm_inv]
  have hsq : (-((x : ℂ) + y * I) ^ 2 / (s : ℂ) ^ 2).re = (-(x ^ 2) + y ^ 2) / s ^ 2 := by
    rw [show ((s : ℂ)) ^ 2 = ((s ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    congr 1
    simp only [sq, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hsq]
  have hn : ‖(s : ℂ) * (Real.sqrt Real.pi : ℂ)‖ = s * Real.sqrt Real.pi := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hn]
  have : (-(x ^ 2) + y ^ 2) / s ^ 2 = y ^ 2 / s ^ 2 + -(x ^ 2) / s ^ 2 := by ring
  rw [this, Real.exp_add]
  ring

/-- |∫_a^b G_s(x+iy−u) du| ≤ e^{y²/s²} ∫_a^b G_s(x−u) du. -/
theorem norm_smoothC_le {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    ‖smoothC s a b (x + y * I)‖ ≤ Real.exp (y ^ 2 / s ^ 2) * smooth s a b x := by
  unfold smoothC smooth
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab
  · apply Filter.Eventually.of_forall
    intro u _
    have : (x : ℂ) + y * I - u = ((x - u : ℝ) : ℂ) + y * I := by push_cast; ring
    rw [this, norm_Gauss hs]
  · exact ((continuous_gaussR s).comp (continuous_sub_left x)).const_mul _ |>.intervalIntegrable _ _

/-! ## Condition (H) for the smoothed indicator (lines 1986-1990, 2008-2010) -/

/-- The real-line decay: smooth s a b x ≤ e^{−((|x| − max(|a|,|b|))₊)²/s²}. -/
theorem smooth_le_H {s : ℝ} (hs0 : 0 < s) {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    smooth s a b x ≤ Real.exp (-(max (|x| - max |a| |b|) 0) ^ 2 / s ^ 2) := by
  rcases le_or_gt |x| (max |a| |b|) with hx | hx
  · rw [max_eq_right (by linarith), zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero]
    exact smooth_le_one hs0 hab x
  · rw [max_eq_left (by linarith)]
    have hb : |b| ≤ max |a| |b| := le_max_right _ _
    have ha : |a| ≤ max |a| |b| := le_max_left _ _
    have hb' := abs_le.mp hb
    have ha' := abs_le.mp ha
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx ⊢
      have hbt : b ≤ x := by linarith
      refine (smooth_le_tail_right hs0 hab hbt).trans ?_
      have : Real.exp (-((x - b) ^ 2) / s ^ 2) ≤ Real.exp (-((x - max |a| |b|) ^ 2) / s ^ 2) := by
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith
      linarith [Real.exp_pos (-((x - b) ^ 2) / s ^ 2)]
    · rw [abs_of_neg hx0] at hx ⊢
      have hat : x ≤ a := by linarith
      refine (smooth_le_tail_left hs0 hab hat).trans ?_
      have : Real.exp (-((a - x) ^ 2) / s ^ 2) ≤ Real.exp (-((-x - max |a| |b|) ^ 2) / s ^ 2) := by
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith
      linarith [Real.exp_pos (-((a - x) ^ 2) / s ^ 2)]

/-- (|x| − X)₊² is decreasing in X: the Gaussian factor of (H) is monotone in X_w. -/
theorem exp_H_mono {s x X X' : ℝ} (hXX : X ≤ X') :
    Real.exp (-(max (|x| - X) 0) ^ 2 / s ^ 2) ≤ Real.exp (-(max (|x| - X') 0) ^ 2 / s ^ 2) := by
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : max (|x| - X') 0 ≤ max (|x| - X) 0 := max_le_max (by linarith) le_rfl
  have h2 : 0 ≤ max (|x| - X') 0 := le_max_right _ _
  nlinarith

/-- (H) with h = 0, c_w = e^{9/(4s²)}, X_w = max(|a|,|b|), σ₁ = s, for 0 < s ≤ 1. -/
theorem condH_smoothC {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    CondH (smoothC s a b) := by
  refine ⟨0, Real.exp (9 / (4 * s ^ 2)), max |a| |b|, s, le_rfl, Real.exp_pos _,
    le_max_of_le_left (abs_nonneg a), hs0, hs1, ?_⟩
  intro x y hy
  rw [Real.rpow_zero, mul_one]
  have hexp : Real.exp (y ^ 2 / s ^ 2) ≤ Real.exp (9 / (4 * s ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have : y ^ 2 ≤ (3 / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h1 := norm_smoothC_le hs0 hab x y
  have hsm0 := smooth_nonneg hs0.le hab x
  refine h1.trans ?_
  exact mul_le_mul hexp (smooth_le_H hs0 hab x) hsm0 (Real.exp_pos _).le

/-- (H) for the sum of two smoothed indicators of the same width (W_out, lines 2008-2010):
    h = 0, c_w = 2e^{9/(4s²)}, X_w = the larger of the two, σ₁ = s. -/
theorem condH_smoothC_add {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) : CondH (fun z => smoothC s a b z + smoothC s c d z) := by
  refine ⟨0, 2 * Real.exp (9 / (4 * s ^ 2)), max (max |a| |b|) (max |c| |d|), s, le_rfl,
    by positivity, le_max_of_le_left (le_max_of_le_left (abs_nonneg a)), hs0, hs1, ?_⟩
  intro x y hy
  rw [Real.rpow_zero, mul_one]
  have hexp : Real.exp (y ^ 2 / s ^ 2) ≤ Real.exp (9 / (4 * s ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have : y ^ 2 ≤ (3 / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h1 := norm_smoothC_le hs0 hab x y
  have h2 := norm_smoothC_le hs0 hcd x y
  have hH1 := (smooth_le_H hs0 hab x).trans
    (exp_H_mono (s := s) (x := x) (X' := max (max |a| |b|) (max |c| |d|)) (le_max_left _ _))
  have hH2 := (smooth_le_H hs0 hcd x).trans
    (exp_H_mono (s := s) (x := x) (X' := max (max |a| |b|) (max |c| |d|)) (le_max_right _ _))
  have hsm1 := smooth_nonneg hs0.le hab x
  have hsm2 := smooth_nonneg hs0.le hcd x
  have hE := Real.exp_pos (y ^ 2 / s ^ 2)
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add h1 h2).trans ?_
  have hA : Real.exp (y ^ 2 / s ^ 2) * smooth s a b x ≤ Real.exp (9 / (4 * s ^ 2)) *
      Real.exp (-(max (|x| - max (max |a| |b|) (max |c| |d|)) 0) ^ 2 / s ^ 2) :=
    mul_le_mul hexp hH1 hsm1 (Real.exp_pos _).le
  have hB : Real.exp (y ^ 2 / s ^ 2) * smooth s c d x ≤ Real.exp (9 / (4 * s ^ 2)) *
      Real.exp (-(max (|x| - max (max |a| |b|) (max |c| |d|)) 0) ^ 2 / s ^ 2) :=
    mul_le_mul hexp hH2 hsm2 (Real.exp_pos _).le
  linarith

/-! ## Differentiability of the complex extension -/

/-- d/dz G_s(z − u) = −2(z−u)/s² · G_s(z − u). -/
theorem hasDerivAt_Gauss_sub {s : ℝ} (_hs : 0 < s) (u : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => Gauss s (z - u)) (-2 * (z - u) / (s : ℂ) ^ 2 * Gauss s (z - u)) z := by
  unfold Gauss
  have h0 : HasDerivAt (fun z : ℂ => z - u) 1 z := (hasDerivAt_id z).sub_const (u : ℂ)
  have h1 := h0.pow 2
  have h2 := h1.neg
  have h3 := h2.div_const ((s : ℂ) ^ 2)
  have h4 := h3.cexp
  have h5 := h4.const_mul (((s : ℂ) * (Real.sqrt Real.pi : ℂ))⁻¹)
  refine h5.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  ring

theorem norm_Gauss_le {s : ℝ} (hs : 0 < s) (w : ℂ) :
    ‖Gauss s w‖ ≤ (s * Real.sqrt Real.pi)⁻¹ * Real.exp (‖w‖ ^ 2 / s ^ 2) := by
  unfold Gauss
  rw [norm_mul, Complex.norm_exp, norm_inv]
  have hn : ‖(s : ℂ) * (Real.sqrt Real.pi : ℂ)‖ = s * Real.sqrt Real.pi := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hre : (-w ^ 2 / (s : ℂ) ^ 2).re = (-(w.re ^ 2) + w.im ^ 2) / s ^ 2 := by
    rw [show ((s : ℂ)) ^ 2 = ((s ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    congr 1
    simp only [sq, Complex.neg_re, Complex.mul_re]
    ring
  rw [hre]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg w.re]

/-- `smoothC s a b` is entire (differentiation under the integral sign). -/
theorem differentiable_smoothC {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    Differentiable ℂ (smoothC s a b) := by
  intro z₀
  set R : ℝ := ‖z₀‖ + 1 + max |a| |b| with hR
  have hR0 : 0 ≤ R := by positivity
  set B : ℝ := 2 * R / s ^ 2 * ((s * Real.sqrt Real.pi)⁻¹ * Real.exp (R ^ 2 / s ^ 2)) with hB
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (𝕜 := ℂ)
    (F := fun z (u : ℝ) => Gauss s (z - u))
    (F' := fun z (u : ℝ) => -2 * (z - u) / (s : ℂ) ^ 2 * Gauss s (z - u))
    (x₀ := z₀) (s := Metric.ball z₀ 1) (bound := fun _ => B)
    (Metric.ball_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  · apply Filter.Eventually.of_forall
    intro z
    apply Continuous.aestronglyMeasurable
    unfold Gauss; fun_prop
  · apply Continuous.intervalIntegrable
    unfold Gauss; fun_prop
  · apply Continuous.aestronglyMeasurable
    unfold Gauss; fun_prop
  · apply Filter.Eventually.of_forall
    intro u hu z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hu' : |u| ≤ max |a| |b| := by
      rcases Set.mem_uIoc.mp hu with h | h
      · rw [abs_le]; constructor
        · linarith [(abs_le.mp (le_max_left |a| |b|)).1]
        · linarith [(abs_le.mp (le_max_right |a| |b|)).2]
      · rw [abs_le]; constructor
        · linarith [(abs_le.mp (le_max_right |a| |b|)).1]
        · linarith [(abs_le.mp (le_max_left |a| |b|)).2]
    have hzu : ‖z - (u : ℂ)‖ ≤ R := by
      calc ‖z - (u : ℂ)‖ = ‖(z - z₀) + z₀ - (u : ℂ)‖ := by congr 1; ring
        _ ≤ ‖z - z₀‖ + ‖z₀‖ + ‖(u : ℂ)‖ := by
            refine (norm_sub_le _ _).trans ?_
            gcongr
            exact norm_add_le _ _
        _ ≤ 1 + ‖z₀‖ + max |a| |b| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            linarith
        _ = R := by rw [hR]; ring
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [norm_mul, norm_div, norm_mul, norm_neg, h2, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs]
    rw [hB]
    have hG := norm_Gauss_le hs (z - u)
    have hexp : Real.exp (‖z - (u : ℂ)‖ ^ 2 / s ^ 2) ≤ Real.exp (R ^ 2 / s ^ 2) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (norm_nonneg _) hzu 2
    have hs2 : 0 < s ^ 2 := by positivity
    have hinv : 0 ≤ (s * Real.sqrt Real.pi)⁻¹ := by positivity
    have hG' : ‖Gauss s (z - u)‖ ≤ (s * Real.sqrt Real.pi)⁻¹ * Real.exp (R ^ 2 / s ^ 2) :=
      hG.trans (mul_le_mul_of_nonneg_left hexp hinv)
    have hdiv : 2 * ‖z - (u : ℂ)‖ / s ^ 2 ≤ 2 * R / s ^ 2 := by
      apply div_le_div_of_nonneg_right _ hs2.le; linarith
    exact mul_le_mul hdiv hG' (norm_nonneg _) (by positivity)
  · exact intervalIntegrable_const
  · apply Filter.Eventually.of_forall
    intro u _ z _
    exact hasDerivAt_Gauss_sub hs u z

/-- "W_in is entire, even and real on ℝ" (line 1983), for the unnormalised
    smoothed indicator of a symmetric interval [−b, b]. -/
theorem entireEvenReal_smoothC_symm {s : ℝ} (hs : 0 < s) (b : ℝ) :
    EntireEvenReal (smoothC s (-b) b) := by
  refine ⟨differentiable_smoothC hs _ _, ?_, fun t => smoothC_im s _ _ t⟩
  intro z
  have := smoothC_neg s (-b) b z
  rwa [neg_neg] at this

/-- The same for the two-sided smoothed indicator of {a ≤ |u| ≤ b}
    (W_out, line 1983). -/
theorem entireEvenReal_smoothC_two {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    EntireEvenReal (fun z => smoothC s a b z + smoothC s (-b) (-a) z) := by
  refine ⟨(differentiable_smoothC hs _ _).add (differentiable_smoothC hs _ _), ?_, ?_⟩
  · intro z
    simp only
    rw [smoothC_neg s a b z]
    have := smoothC_neg s (-b) (-a) z
    rw [neg_neg, neg_neg] at this
    rw [this, add_comm]
  · intro t
    simp only [Complex.add_im, smoothC_im, add_zero]

/-- `smooth s a b` is continuous. -/
theorem continuous_smooth {s : ℝ} (hs : 0 < s) (a b : ℝ) : Continuous (smooth s a b) := by
  have h : smooth s a b = fun t : ℝ => (smoothC s a b (t : ℂ)).re := by
    funext t; rw [smoothC_ofReal, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp
    ((differentiable_smoothC hs a b).continuous.comp Complex.continuous_ofReal)

end ZetaGap.Paper1
