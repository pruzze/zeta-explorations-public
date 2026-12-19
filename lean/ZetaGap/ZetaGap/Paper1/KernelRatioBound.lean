/-
  ZetaGap/Paper1/KernelRatioBound.lean -- Lemma 3.6(b) of paper 1 (milestone M4c):
  the bound

      |ρ(u,τ)| ≤ C₁ (1+|τ|)^{Re u} e^{π|Im u|/2}      (|u| ≤ 1/4, τ real)

  for ρ(u,τ) = Γ(1/2+u−iτ)/Γ(1/2−iτ) (lines 707-710; proof lines 2480-2484),
  with the explicit constant C₁ = 216 (the paper's C₁ is an unspecified absolute
  constant).

  Route (the paper's): ρ = exp ∫_0^1 u ψ(a+vu) dv with a = 1/2−iτ, since
  v ↦ Γ(a+vu) exp(−∫_0^v uψ(a+su) ds) has derivative zero (ψ = Γ'/Γ, Mathlib's
  `Complex.digamma = logDeriv Gamma`). For |τ| ≥ 2, Lemma 3.6(a) in the M4b form
  `norm_digamma_sub_log_le` (constant 7/2) bounds ψ − log by 2 on the segment
  (|Im| ≥ 7/4), and Re(u log z) ≤ Re u · log(1+|τ|) + (log 2)/4 + (π/2)|Im u|
  since (1+|τ|)/2 ≤ |z| ≤ 1+|τ| and |arg z| ≤ π/2; this gives the constant
  e^{3/4} < 3. For |τ| ≤ 2 the paper argues by compactness; here directly:
  |Γ(a+u)| ≤ Γ(1/2+Re u) ≤ 4 (Γ ≤ 1 on [1,2] by convexity, Γ(x) = Γ(x+1)/x) and
  |Γ(a)|² = π/cosh πτ ≥ π/e^{2π} > 1/729, so |ρ| ≤ 108 ≤ 216 (1+|τ|)^{Re u}
  (as (1+|τ|)^{Re u} ≥ 3^{−1/4} ≥ 1/2).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.KernelRatio

open Complex MeasureTheory Filter Topology Set intervalIntegral

namespace ZetaGap.Paper1

/-! ## Γ and ψ on the right half-plane -/

theorem Gamma_ne_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  rw [h] at hz
  simp only [neg_re, natCast_re] at hz
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem differentiableOn_Gamma_re_pos : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
  fun z hz => (Complex.differentiableAt_Gamma z (Gamma_ne_neg_nat_of_re_pos hz)).differentiableWithinAt

theorem isOpen_re_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re

theorem continuousOn_deriv_Gamma : ContinuousOn (deriv Complex.Gamma) {z : ℂ | 0 < z.re} :=
  (differentiableOn_Gamma_re_pos.analyticOnNhd isOpen_re_pos).deriv.continuousOn

/-- ψ = Γ'/Γ is continuous on Re z > 0. -/
theorem continuousOn_digamma : ContinuousOn Complex.digamma {z : ℂ | 0 < z.re} := by
  rw [Complex.digamma_def]
  show ContinuousOn (fun z => deriv Complex.Gamma z / Complex.Gamma z) _
  exact continuousOn_deriv_Gamma.div differentiableOn_Gamma_re_pos.continuousOn
    (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)

/-- ψ(z) Γ(z) = Γ'(z) for Re z > 0. -/
theorem digamma_mul_Gamma {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z * Complex.Gamma z = deriv Complex.Gamma z := by
  rw [Complex.digamma_def, logDeriv_apply, div_mul_cancel₀ _ (Complex.Gamma_ne_zero_of_re_pos hz)]

/-! ## Γ(a+u) = Γ(a) exp ∫_0^1 u ψ(a+vu) dv (the identity behind line 2480-2481) -/

section Segment

variable (a u : ℂ)

/-- The open set of real v with Re(a+vu) > 0. -/
def segSet : Set ℝ := {v : ℝ | 0 < (a + (v : ℂ) * u).re}

theorem isOpen_segSet : IsOpen (segSet a u) :=
  isOpen_lt continuous_const (by fun_prop)

theorem hasDerivAt_segGamma {v : ℝ} (hv : v ∈ segSet a u) :
    HasDerivAt (fun x : ℝ => Complex.Gamma (a + (x : ℂ) * u))
      (deriv Complex.Gamma (a + (v : ℂ) * u) * u) v := by
  have h1 : HasDerivAt (fun z : ℂ => a + z * u) u (v : ℂ) := by
    simpa using ((hasDerivAt_id (v : ℂ)).mul_const u).const_add a
  have h2 : HasDerivAt Complex.Gamma (deriv Complex.Gamma (a + (v : ℂ) * u)) (a + (v : ℂ) * u) :=
    (Complex.differentiableAt_Gamma _ (Gamma_ne_neg_nat_of_re_pos hv)).hasDerivAt
  exact (h2.comp (v : ℂ) h1).comp_ofReal

/-- v ↦ u ψ(a+vu) is continuous on the open set `segSet`. -/
theorem continuousOn_segDigamma :
    ContinuousOn (fun v : ℝ => u * Complex.digamma (a + (v : ℂ) * u)) (segSet a u) := by
  apply ContinuousOn.mul continuousOn_const
  exact continuousOn_digamma.comp (by fun_prop) (fun v hv => hv)

/-- The identity Γ(a+u) = Γ(a) exp ∫_0^1 u ψ(a+vu) dv when Re(a+vu) > 0 on [0,1]. -/
theorem Gamma_add_eq_exp_integral (h : ∀ v ∈ Icc (0 : ℝ) 1, v ∈ segSet a u) :
    Complex.Gamma (a + u) =
      Complex.Gamma a * Complex.exp (∫ v in (0 : ℝ)..1, u * Complex.digamma (a + (v : ℂ) * u)) := by
  set g : ℝ → ℂ := fun v => u * Complex.digamma (a + (v : ℂ) * u) with hg
  set J : ℝ → ℂ := fun v => ∫ s in (0 : ℝ)..v, g s with hJ
  set F : ℝ → ℂ := fun v => Complex.Gamma (a + (v : ℂ) * u) * Complex.exp (-J v) with hF
  have hgc : ContinuousOn g (segSet a u) := continuousOn_segDigamma a u
  have hopen := isOpen_segSet a u
  -- F has derivative 0 at every point of Icc 0 1
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt F 0 x := by
    intro x hx
    have hxs := h x hx
    have hΓ := hasDerivAt_segGamma a u hxs
    have hJd : HasDerivAt J (g x) x := by
      apply intervalIntegral.integral_hasDerivAt_right
      · apply ContinuousOn.intervalIntegrable
        apply hgc.mono
        intro y hy
        rw [uIcc_of_le hx.1] at hy
        exact h y ⟨hy.1, hy.2.trans hx.2⟩
      · exact hgc.stronglyMeasurableAtFilter hopen x hxs
      · exact hgc.continuousAt (hopen.mem_nhds hxs)
    have hE : HasDerivAt (fun v => Complex.exp (-J v)) (Complex.exp (-J x) * -g x) x :=
      hJd.neg.cexp
    have hprod := hΓ.mul hE
    apply hprod.congr_deriv
    have hz : 0 < (a + (x : ℂ) * u).re := hxs
    have := digamma_mul_Gamma hz
    simp only [hg]
    linear_combination (-Complex.exp (-J x) * u) * this
  have hcont : ContinuousOn F (Icc 0 1) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun x hx => (hderiv x (Ico_subset_Icc_self hx)).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
  have hF0 : F 0 = Complex.Gamma a := by
    simp only [hF, hJ, Complex.ofReal_zero, zero_mul, add_zero, intervalIntegral.integral_same,
      neg_zero, Complex.exp_zero, mul_one]
  have hF1 : F 1 = Complex.Gamma (a + u) * Complex.exp (-J 1) := by
    simp only [hF, Complex.ofReal_one, one_mul]
  rw [hF1, hF0] at hconst
  have hJ1 : J 1 = ∫ v in (0 : ℝ)..1, u * Complex.digamma (a + (v : ℂ) * u) := rfl
  rw [← hJ1]
  have hne : Complex.exp (-J 1) ≠ 0 := Complex.exp_ne_zero _
  calc Complex.Gamma (a + u) = Complex.Gamma (a + u) * Complex.exp (-J 1) * Complex.exp (J 1) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.Gamma a * Complex.exp (J 1) := by rw [hconst]

end Segment

/-! ## Lemma 3.6(b) for |τ| ≥ 2 (the Stirling range) -/

/-- The pointwise bound on the segment: for a = 1/2−iτ, |τ| ≥ 2, |u| ≤ 1/4, 0 ≤ v ≤ 1,
    Re(u ψ(a+vu)) ≤ 3/4 + Re u · log(1+|τ|) + π|Im u|/2. -/
theorem re_mul_digamma_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) {τ : ℝ} (hτ : 2 ≤ |τ|) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (u * Complex.digamma ((1 / 2 - (τ : ℂ) * I) + (v : ℂ) * u)).re ≤
      3 / 4 + u.re * Real.log (1 + |τ|) + Real.pi * |u.im| / 2 := by
  set z : ℂ := (1 / 2 - (τ : ℂ) * I) + (v : ℂ) * u with hz
  have hre_u : |u.re| ≤ 1 / 4 := (Complex.abs_re_le_norm u).trans hu
  have him_u : |u.im| ≤ 1 / 4 := (Complex.abs_im_le_norm u).trans hu
  have hzre : z.re = 1 / 2 + v * u.re := by simp [hz]
  have hzim : z.im = -τ + v * u.im := by simp [hz]
  have hvre : |v * u.re| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hv0]
    calc v * |u.re| ≤ 1 * (1 / 4) := by
          apply mul_le_mul hv1 hre_u (abs_nonneg _) zero_le_one
      _ = 1 / 4 := by norm_num
  have hvim : |v * u.im| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hv0]
    calc v * |u.im| ≤ 1 * (1 / 4) := by
          apply mul_le_mul hv1 him_u (abs_nonneg _) zero_le_one
      _ = 1 / 4 := by norm_num
  have hzre_pos : 0 < z.re := by
    rw [hzre]; linarith [(abs_le.mp hvre).1]
  have hzim_ge : 7 / 4 ≤ |z.im| := by
    rw [hzim]
    have := (abs_le.mp hvim)
    rcases le_or_gt 0 τ with h0 | h0
    · rw [abs_of_nonneg h0] at hτ
      rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_neg h0] at hτ
      rw [abs_of_nonneg (by linarith)]; linarith
  have hzim1 : 1 ≤ |z.im| := by linarith
  -- |ψ(z) − log z| ≤ 2
  have hψ : ‖Complex.digamma z - Complex.log z‖ ≤ 2 := by
    have := norm_digamma_sub_log_le hzre_pos hzim1
    refine this.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- |z| between (1+|τ|)/2 and 1+|τ|
  have hz_le : ‖z‖ ≤ 1 + |τ| := by
    have h1 : ‖(1 / 2 - (τ : ℂ) * I)‖ ≤ 1 / 2 + |τ| := by
      calc ‖(1 / 2 - (τ : ℂ) * I)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(τ : ℂ) * I‖ := norm_sub_le _ _
        _ = 1 / 2 + |τ| := by simp
    have h2 : ‖(v : ℂ) * u‖ ≤ 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv0]
      calc v * ‖u‖ ≤ 1 * (1 / 4) := mul_le_mul hv1 hu (norm_nonneg _) zero_le_one
        _ = 1 / 4 := by norm_num
    calc ‖z‖ ≤ ‖(1 / 2 - (τ : ℂ) * I)‖ + ‖(v : ℂ) * u‖ := norm_add_le _ _
      _ ≤ 1 / 2 + |τ| + 1 / 4 := add_le_add h1 h2
      _ ≤ 1 + |τ| := by linarith
  have hz_ge : (1 + |τ|) / 2 ≤ ‖z‖ := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have h2 : |τ| - 1 / 4 ≤ |z.im| := by
      rw [hzim]
      have := (abs_le.mp hvim)
      rcases le_or_gt 0 τ with h0 | h0
      · rw [abs_of_nonneg h0] at hτ ⊢
        rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_neg h0] at hτ ⊢
        rw [abs_of_nonneg (by linarith)]; linarith
    linarith
  have hz_pos : 0 < ‖z‖ := by linarith [abs_nonneg τ]
  have hlog_le : Real.log ‖z‖ ≤ Real.log (1 + |τ|) :=
    Real.log_le_log hz_pos hz_le
  have hlog_ge : Real.log (1 + |τ|) - Real.log 2 ≤ Real.log ‖z‖ := by
    have := Real.log_le_log (by positivity) hz_ge
    rwa [Real.log_div (by positivity) (by norm_num)] at this
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  -- the real part of u log z
  have harg : |Complex.arg z| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hzre_pos.le
  have hre_log : (u * Complex.log z).re ≤ u.re * Real.log (1 + |τ|) + 1 / 4 + Real.pi * |u.im| / 2 := by
    rw [Complex.mul_re, Complex.log_re, Complex.log_im]
    have h1 : u.re * Real.log ‖z‖ ≤ u.re * Real.log (1 + |τ|) + 1 / 4 := by
      rcases le_or_gt 0 u.re with h0 | h0
      · have := mul_le_mul_of_nonneg_left hlog_le h0
        linarith
      · have := mul_le_mul_of_nonpos_left hlog_ge h0.le
        have h3 : -u.re * Real.log 2 ≤ 1 / 4 := by
          have h4 : -u.re ≤ 1 / 4 := by linarith [(abs_le.mp hre_u).1]
          have h5 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          calc -u.re * Real.log 2 ≤ 1 / 4 * 1 := by
                apply mul_le_mul h4 hlog2 h5 (by norm_num)
            _ = 1 / 4 := by norm_num
        nlinarith
    have h2 : -(u.im * Complex.arg z) ≤ Real.pi * |u.im| / 2 := by
      have : |u.im * Complex.arg z| ≤ |u.im| * (Real.pi / 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left harg (abs_nonneg _)
      have := (abs_le.mp this).1
      linarith
    linarith
  -- assemble
  have hsplit : (u * Complex.digamma z).re =
      (u * (Complex.digamma z - Complex.log z)).re + (u * Complex.log z).re := by
    rw [← Complex.add_re]; congr 1; ring
  have h1 : (u * (Complex.digamma z - Complex.log z)).re ≤ 1 / 2 := by
    calc (u * (Complex.digamma z - Complex.log z)).re
        ≤ ‖u * (Complex.digamma z - Complex.log z)‖ := Complex.re_le_norm _
      _ = ‖u‖ * ‖Complex.digamma z - Complex.log z‖ := norm_mul _ _
      _ ≤ 1 / 4 * 2 := mul_le_mul hu hψ (norm_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  rw [hsplit]
  linarith

/-- Lemma 3.6(b) on |τ| ≥ 2: |ρ(u,τ)| ≤ 3 (1+|τ|)^{Re u} e^{π|Im u|/2} for |u| ≤ 1/4. -/
theorem norm_rhoG_le_of_two_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) {τ : ℝ} (hτ : 2 ≤ |τ|) :
    ‖rhoG u τ‖ ≤ 3 * (1 + |τ|) ^ u.re * Real.exp (Real.pi * |u.im| / 2) := by
  set a : ℂ := 1 / 2 - (τ : ℂ) * I with ha
  have hre_u : |u.re| ≤ 1 / 4 := (Complex.abs_re_le_norm u).trans hu
  have hseg : ∀ v ∈ Icc (0 : ℝ) 1, v ∈ segSet a u := by
    intro v hv
    show 0 < (a + (v : ℂ) * u).re
    have : (a + (v : ℂ) * u).re = 1 / 2 + v * u.re := by simp [ha]
    rw [this]
    have hvre : |v * u.re| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hv.1]
      calc v * |u.re| ≤ 1 * (1 / 4) := mul_le_mul hv.2 hre_u (abs_nonneg _) zero_le_one
        _ = 1 / 4 := by norm_num
    linarith [(abs_le.mp hvre).1]
  have hid := Gamma_add_eq_exp_integral a u hseg
  have hρ : rhoG u τ = Complex.exp (∫ v in (0 : ℝ)..1, u * Complex.digamma (a + (v : ℂ) * u)) := by
    unfold rhoG
    rw [show (1 / 2 + u - (τ : ℂ) * I) = a + u by rw [ha]; ring, hid,
      mul_div_cancel_left₀ _ (Gamma_half_sub_ne_zero τ)]
  rw [hρ, Complex.norm_exp]
  -- the real part of the integral
  set g : ℝ → ℂ := fun v => u * Complex.digamma (a + (v : ℂ) * u) with hg
  have hgc : ContinuousOn g (segSet a u) := continuousOn_segDigamma a u
  have hint : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply hgc.mono
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    exact hseg y hy
  have hint' : IntegrableOn g (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint
  set B : ℝ := 3 / 4 + u.re * Real.log (1 + |τ|) + Real.pi * |u.im| / 2 with hB
  have hre : (∫ v in (0 : ℝ)..1, g v).re ≤ B := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hri := integral_re hint'
    simp only [RCLike.re_to_complex] at hri
    rw [← hri]
    calc ∫ v in Ioc (0 : ℝ) 1, (g v).re ≤ ∫ v in Ioc (0 : ℝ) 1, B := by
          apply setIntegral_mono_on hint'.re (integrableOn_const (by simp)) measurableSet_Ioc
          intro v hv
          exact re_mul_digamma_le hu hτ hv.1.le hv.2
      _ = B := by simp
  have hexp : Real.exp B = Real.exp (3 / 4) * (1 + |τ|) ^ u.re * Real.exp (Real.pi * |u.im| / 2) := by
    rw [hB, Real.exp_add, Real.exp_add, Real.rpow_def_of_pos (by positivity), mul_comm (Real.log _)]
  have h34 : Real.exp (3 / 4) ≤ 3 := by
    have := Real.exp_one_lt_three
    have h := Real.exp_le_exp.mpr (show (3 / 4 : ℝ) ≤ 1 by norm_num)
    linarith
  calc Real.exp (∫ v in (0 : ℝ)..1, g v).re ≤ Real.exp B := Real.exp_le_exp.mpr hre
    _ = Real.exp (3 / 4) * (1 + |τ|) ^ u.re * Real.exp (Real.pi * |u.im| / 2) := hexp
    _ ≤ 3 * (1 + |τ|) ^ u.re * Real.exp (Real.pi * |u.im| / 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_right h34 (Real.rpow_nonneg (by positivity) _)

/-! ## Lemma 3.6(b) for |τ| ≤ 2 (the compact range, made explicit) -/

/-- Γ ≤ 1 on [1,2] (convexity, Γ(1) = Γ(2) = 1). -/
theorem Real_Gamma_le_one_of_mem {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 2) : Real.Gamma y ≤ 1 := by
  have hconv := Real.convexOn_Gamma
  have hmem : y ∈ segment ℝ (1 : ℝ) 2 := by
    rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩
  have := hconv.le_on_segment (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (2 : ℝ) ∈ Ioi 0) hmem
  rwa [Real.Gamma_one, Real.Gamma_two, max_self] at this

/-- Γ(x) ≤ 4 on [1/4, 3/4]. -/
theorem Real_Gamma_le_four_of_mem {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 3 / 4) : Real.Gamma x ≤ 4 := by
  have hx : x ≠ 0 := by positivity
  have hG := Real.Gamma_add_one hx
  have hle := Real_Gamma_le_one_of_mem (y := x + 1) (by linarith) (by linarith)
  rw [hG] at hle
  have hxpos : 0 < x := by linarith
  have hΓpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hxpos
  by_contra hcon
  push Not at hcon
  have : x * Real.Gamma x > 1 / 4 * 4 := by nlinarith
  linarith

/-- cosh(2π) ≤ 2187 (from e < 3, π < 3.15: cosh 2π ≤ e^{2π} ≤ e^7 < 3^7). -/
theorem cosh_two_pi_le : Real.cosh (2 * Real.pi) ≤ 2187 := by
  have hx : 0 ≤ 2 * Real.pi := by positivity
  have h1 : Real.cosh (2 * Real.pi) ≤ Real.exp (2 * Real.pi) := by
    rw [Real.cosh_eq]
    have : Real.exp (-(2 * Real.pi)) ≤ Real.exp (2 * Real.pi) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have h2 : Real.exp (2 * Real.pi) ≤ Real.exp 7 := Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d2])
  have h3 : Real.exp 7 ≤ 3 ^ 7 := by
    have := Real.exp_one_lt_three
    calc Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ 3 ^ 7 := pow_le_pow_left₀ (Real.exp_pos 1).le this.le 7
  linarith [show ((3 : ℝ) ^ 7) = 2187 by norm_num]

/-- 1/27 ≤ |Γ(1/2 − iτ)| for |τ| ≤ 2. -/
theorem norm_Gamma_half_sub_ge {τ : ℝ} (hτ : |τ| ≤ 2) :
    1 / 27 ≤ ‖Complex.Gamma (1 / 2 - (τ : ℂ) * I)‖ := by
  have h := norm_Gamma_half_sq (-τ)
  have heq : (1 / 2 + ((-τ : ℝ) : ℂ) * I) = 1 / 2 - (τ : ℂ) * I := by push_cast; ring
  rw [heq] at h
  have hcosh : Real.cosh (Real.pi * -τ) ≤ 2187 := by
    refine le_trans ?_ cosh_two_pi_le
    rw [Real.cosh_le_cosh, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
    nlinarith [Real.pi_pos]
  have hpos : 0 < Real.cosh (Real.pi * -τ) := Real.cosh_pos _
  have hsq : (1 / 27 : ℝ) ^ 2 ≤ ‖Complex.Gamma (1 / 2 - (τ : ℂ) * I)‖ ^ 2 := by
    rw [h, le_div_iff₀ hpos]
    nlinarith [Real.pi_gt_three]
  exact (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).mp hsq

/-- 1/2 ≤ (1+|τ|)^{Re u} for |τ| ≤ 2 and Re u ≥ −1/4. -/
theorem half_le_rpow_re {u : ℂ} (hu : -(1 / 4) ≤ u.re) {τ : ℝ} (hτ : |τ| ≤ 2) :
    1 / 2 ≤ (1 + |τ|) ^ u.re := by
  have hb : 1 ≤ 1 + |τ| := by linarith [abs_nonneg τ]
  have h1 : (1 + |τ|) ^ (-(1 / 4 : ℝ)) ≤ (1 + |τ|) ^ u.re :=
    Real.rpow_le_rpow_of_exponent_le hb hu
  have h2 : (3 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (1 + |τ|) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h3 : (1 / 2 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), le_inv_comm₀ (by norm_num) (by positivity)]
    have : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h4 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) := by rw [this]; norm_num
    have := pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (4 : ℕ) ≠ 0) |>.mp h4
    rw [inv_eq_one_div]
    linarith
  linarith

/-- Lemma 3.6(b) on |τ| ≤ 2: |ρ(u,τ)| ≤ 216 (1+|τ|)^{Re u} e^{π|Im u|/2} for |u| ≤ 1/4. -/
theorem norm_rhoG_le_of_le_two {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) {τ : ℝ} (hτ : |τ| ≤ 2) :
    ‖rhoG u τ‖ ≤ 216 * (1 + |τ|) ^ u.re * Real.exp (Real.pi * |u.im| / 2) := by
  have hre_u : |u.re| ≤ 1 / 4 := (Complex.abs_re_le_norm u).trans hu
  have hnum : ‖Complex.Gamma (1 / 2 + u - (τ : ℂ) * I)‖ ≤ 4 := by
    have hre : (1 / 2 + u - (τ : ℂ) * I).re = 1 / 2 + u.re := by simp
    have hpos : 0 < (1 / 2 + u - (τ : ℂ) * I).re := by rw [hre]; linarith [(abs_le.mp hre_u).1]
    refine (norm_Gamma_le_Gamma_re hpos).trans ?_
    rw [hre]
    exact Real_Gamma_le_four_of_mem (by linarith [(abs_le.mp hre_u).1]) (by linarith [(abs_le.mp hre_u).2])
  have hden := norm_Gamma_half_sub_ge hτ
  have h108 : ‖rhoG u τ‖ ≤ 108 := by
    unfold rhoG
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hhalf := half_le_rpow_re (u := u) (by linarith [(abs_le.mp hre_u).1]) hτ
  have hexp : 1 ≤ Real.exp (Real.pi * |u.im| / 2) := Real.one_le_exp (by positivity)
  calc ‖rhoG u τ‖ ≤ 108 := h108
    _ = 216 * (1 / 2) * 1 := by norm_num
    _ ≤ 216 * (1 + |τ|) ^ u.re * Real.exp (Real.pi * |u.im| / 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hhalf (by norm_num)) hexp zero_le_one
        positivity

/-! ## Lemma 3.6(b) -/

/-- The explicit absolute constant C₁ of Lemma 3.6(b). -/
def rhoC : ℝ := 216

theorem rhoC_pos : 0 < rhoC := by unfold rhoC; norm_num

/-- **Lemma 3.6(b)** (lines 707-710): |ρ(u,τ)| ≤ C₁ (1+|τ|)^{Re u} e^{π|Im u|/2} for |u| ≤ 1/4
    and real τ, with C₁ = `rhoC` = 216. -/
theorem norm_rhoG_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) (τ : ℝ) :
    ‖rhoG u τ‖ ≤ rhoC * (1 + |τ|) ^ u.re * Real.exp (Real.pi * |u.im| / 2) := by
  unfold rhoC
  rcases le_or_gt 2 |τ| with h | h
  · refine (norm_rhoG_le_of_two_le hu h).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by positivity) _)
  · exact norm_rhoG_le_of_le_two hu h.le

end ZetaGap.Paper1
