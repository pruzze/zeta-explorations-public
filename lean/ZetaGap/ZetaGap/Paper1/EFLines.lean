/-
  ZetaGap/Paper1/EFLines.lean -- the vertical lines Re s = 3/2 and Re s = −1/2 of the
  proof of Proposition 6.1 (Appendix B, lines 2522-2544): continuity and
  integrability of the integrands, the reflection s ↦ 1−s of the left line onto
  the right one (lines 2522-2525), the bound on the horizontal segments, the
  archimedean term moved to Re s = 1/2 and written in the real form of ℓ_κ
  (lines 2531-2537), and the Dirichlet-series term integrated termwise
  (lines 2537-2544).
-/
import ZetaGap.Paper1.EFSeries
import ZetaGap.Paper1.EFSummable

open DirichletCharacter Complex Set MeasureTheory Filter Topology ArithmeticFunction

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## The master majorant -/

/-- Bmaj(y) = c e^{(h+1+2X/σ₁²)²σ₁²} e^{−y²/(4σ₁²)}: dominates hmaj(y)(1+|y|). -/
noncomputable def Bmaj (h c X σ₁ : ℝ) (y : ℝ) : ℝ :=
  c * Real.exp ((h + 1 + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) * Real.exp (-y ^ 2 / (4 * σ₁ ^ 2))

theorem Bmaj_nonneg {h c X σ₁ : ℝ} (hc : 0 ≤ c) (y : ℝ) : 0 ≤ Bmaj h c X σ₁ y := by
  unfold Bmaj; positivity

theorem hmaj_mul_one_add_le {h c X σ₁ : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    (y : ℝ) : hmaj h c X σ₁ y * (1 + |y|) ≤ Bmaj h c X σ₁ y := by
  have h1 := hmaj_mul_exp_le hh hc hX hσ (a := 1) zero_le_one y
  have h2 : 1 + |y| ≤ Real.exp (1 * |y|) := by
    rw [one_mul]; linarith [Real.add_one_le_exp |y|]
  unfold Bmaj
  calc hmaj h c X σ₁ y * (1 + |y|) ≤ hmaj h c X σ₁ y * Real.exp (1 * |y|) :=
        mul_le_mul_of_nonneg_left h2 (hmaj_nonneg hc y)
    _ ≤ _ := h1

theorem hmaj_le_Bmaj {h c X σ₁ : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hX : 0 ≤ X) (hσ : 0 < σ₁) (y : ℝ) :
    hmaj h c X σ₁ y ≤ Bmaj h c X σ₁ y := by
  have := hmaj_mul_one_add_le hh hc hX hσ y
  have h0 : 0 ≤ hmaj h c X σ₁ y := hmaj_nonneg hc y
  nlinarith [abs_nonneg y]

theorem integrable_Bmaj {h c X σ₁ : ℝ} (hσ : 0 < σ₁) : Integrable (Bmaj h c X σ₁) := by
  unfold Bmaj
  exact (integrable_gauss4 hσ).const_mul _

theorem continuous_hmaj {h : ℝ} (hh : 0 ≤ h) (c X σ₁ : ℝ) : Continuous (hmaj h c X σ₁) := by
  unfold hmaj; fun_prop (disch := positivity)

theorem integrable_hmaj {h c X σ₁ : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hX : 0 ≤ X) (hσ : 0 < σ₁) :
    Integrable (hmaj h c X σ₁) := by
  refine (integrable_Bmaj (h := h) (c := c) (X := X) hσ).mono'
    (continuous_hmaj hh c X σ₁).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (hmaj_nonneg hc y)]
  exact hmaj_le_Bmaj hh hc hX hσ y

/-! ## Coordinates on the lines -/

theorem re_three_half (y : ℝ) : ((3 / 2 : ℂ) + y * I).re = 3 / 2 := by simp
theorem im_three_half (y : ℝ) : ((3 / 2 : ℂ) + y * I).im = y := by simp
theorem re_half (y : ℝ) : ((1 / 2 : ℂ) + y * I).re = 1 / 2 := by simp
theorem im_half (y : ℝ) : ((1 / 2 : ℂ) + y * I).im = y := by simp
theorem re_neg_half (y : ℝ) : ((-1 / 2 : ℂ) + y * I).re = -1 / 2 := by simp
theorem im_neg_half (y : ℝ) : ((-1 / 2 : ℂ) + y * I).im = y := by simp

/-- An archimedean strip constant is nonnegative. -/
theorem archim_M_nonneg {χ : DirichletCharacter ℂ q} {M : ℝ}
    (hM : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖archim χ s‖ ≤ M * (1 + |s.im|)) : 0 ≤ M := by
  have := hM (3 / 2 + (0 : ℝ) * I) (by rw [re_three_half]; norm_num) (by rw [re_three_half])
  rw [im_three_half, abs_zero, add_zero, mul_one] at this
  exact (norm_nonneg _).trans this

/-! ## Continuity along vertical lines -/

theorem continuous_Ft_line {F : ℂ → ℂ} (hF : Differentiable ℂ F) (a : ℂ) :
    Continuous (fun y : ℝ => Ft F (a + y * I)) :=
  (differentiable_Ft hF).continuous.comp (by fun_prop)

theorem continuous_archim_line (χ : DirichletCharacter ℂ q) {a : ℂ} (ha : 0 < a.re) :
    Continuous (fun y : ℝ => archim χ (a + y * I)) := by
  unfold archim
  have hmap : Continuous (fun y : ℝ => (a + y * I + kappa χ) / 2) := by fun_prop
  have hψ : Continuous (fun y : ℝ => digamma ((a + y * I + kappa χ) / 2)) := by
    refine continuousOn_digamma_right.comp_continuous hmap fun y => ?_
    show 0 < ((a + y * I + kappa χ) / 2).re
    simp
    have : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
    linarith
  fun_prop

theorem continuous_logDeriv_line {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ)
    (hne : ∀ y : ℝ, f (a + y * I) ≠ 0) :
    Continuous (fun y : ℝ => logDeriv f (a + y * I)) := by
  have hd : Continuous (deriv f) := by
    have : Differentiable ℂ (deriv f) := fun z => ((hf.analyticAt z).deriv).differentiableAt
    exact this.continuous
  have hmap : Continuous (fun y : ℝ => a + y * I) := by fun_prop
  have h1 : Continuous (fun y : ℝ => deriv f (a + y * I)) := hd.comp hmap
  have h2 : Continuous (fun y : ℝ => f (a + y * I)) := hf.continuous.comp hmap
  exact h1.div h2 hne

/-! ## Nonvanishing on the two lines -/

theorem LFunction_three_half_ne_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (y : ℝ) :
    LFunction χ (3 / 2 + y * I) ≠ 0 :=
  LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; norm_num)

theorem Gammaℝ_three_half_ne_zero (χ : DirichletCharacter ℂ q) (y : ℝ) :
    Gammaℝ (3 / 2 + y * I + kappa χ) ≠ 0 := by
  apply Gammaℝ_ne_zero_of_re_eq (x := 3 / 2 + kappa χ) (by simp)
  intro n h
  have h1 : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  linarith

theorem Xi_three_half_ne_zero (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    (y : ℝ) : Xi χ (3 / 2 + y * I) ≠ 0 := by
  rw [Ne, Xi_eq_zero_iff hq hprim]
  rintro ⟨-, -, h⟩
  simp at h
  norm_num at h

theorem Xi_neg_half_ne_zero (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    (y : ℝ) : Xi χ (-1 / 2 + y * I) ≠ 0 := by
  rw [Ne, Xi_eq_zero_iff hq hprim]
  rintro ⟨-, h, -⟩
  simp at h
  norm_num at h

/-- Ξ'/Ξ = archim + L'/L on Re s = 3/2. -/
theorem logDeriv_Xi_three_half (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (y : ℝ) :
    logDeriv (Xi χ) (3 / 2 + y * I) =
      archim χ (3 / 2 + y * I) + logDeriv (LFunction χ) (3 / 2 + y * I) :=
  logDeriv_Xi_eq hq hχ (Gammaℝ_three_half_ne_zero χ y) (LFunction_three_half_ne_zero hχ y)

/-! ## Bounds and integrability on Re s = 3/2 -/

section Lines

variable {χ : DirichletCharacter ℂ q} {F : ℂ → ℂ} {h c X σ₁ M : ℝ}

/-- The standing bound hypotheses for this section: F entire with the strip bound of (H),
    and M an archimedean strip constant for χ. -/
theorem norm_Ft_mul_archim_le (hc : 0 ≤ c)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (hM : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖archim χ s‖ ≤ M * (1 + |s.im|))
    (y : ℝ) :
    ‖Ft F (3 / 2 + y * I) * archim χ (3 / 2 + y * I)‖ ≤ M * (hmaj h c X σ₁ y * (1 + |y|)) := by
  rw [norm_mul]
  have h1 := norm_Ft_three_half_le hH y
  have h2 := hM (3 / 2 + y * I) (by rw [re_three_half]; norm_num) (by rw [re_three_half])
  rw [im_three_half] at h2
  have h0' : 0 ≤ ‖archim χ (3 / 2 + y * I)‖ := norm_nonneg _
  calc ‖Ft F (3 / 2 + y * I)‖ * ‖archim χ (3 / 2 + y * I)‖
      ≤ hmaj h c X σ₁ y * (M * (1 + |y|)) := mul_le_mul h1 h2 h0' (hmaj_nonneg hc y)
    _ = M * (hmaj h c X σ₁ y * (1 + |y|)) := by ring

theorem norm_Ft_mul_logDeriv_L_le
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (ψ : DirichletCharacter ℂ q) (y : ℝ) :
    ‖Ft F (3 / 2 + y * I) * logDeriv (LFunction ψ) (3 / 2 + y * I)‖ ≤
      lamBd * hmaj h c X σ₁ y := by
  rw [norm_mul]
  have h1 := norm_Ft_three_half_le hH y
  have h2 := norm_logDeriv_LFunction_le ψ (s := 3 / 2 + y * I) (re_three_half y)
  have h0 : 0 ≤ hmaj h c X σ₁ y := (norm_nonneg _).trans h1
  calc ‖Ft F (3 / 2 + y * I)‖ * ‖logDeriv (LFunction ψ) (3 / 2 + y * I)‖
      ≤ hmaj h c X σ₁ y * lamBd := mul_le_mul h1 h2 (norm_nonneg _) h0
    _ = lamBd * hmaj h c X σ₁ y := mul_comm _ _

theorem integrable_Ft_archim (hF : Differentiable ℂ F) (hh : 0 ≤ h) (hc : 0 < c) (hX : 0 ≤ X)
    (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (hM : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖archim χ s‖ ≤ M * (1 + |s.im|)) :
    Integrable (fun y : ℝ => Ft F (3 / 2 + y * I) * archim χ (3 / 2 + y * I)) := by
  have hcont : Continuous (fun y : ℝ => Ft F (3 / 2 + y * I) * archim χ (3 / 2 + y * I)) :=
    (continuous_Ft_line hF _).mul (continuous_archim_line χ (by norm_num))
  refine ((integrable_Bmaj (h := h) (c := c) (X := X) hσ).const_mul M).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  refine (norm_Ft_mul_archim_le hc.le hH hM y).trans ?_
  exact mul_le_mul_of_nonneg_left (hmaj_mul_one_add_le hh hc.le hX hσ y) (archim_M_nonneg hM)

theorem integrable_Ft_logDeriv_L (hF : Differentiable ℂ F) (hh : 0 ≤ h) (hc : 0 < c) (hX : 0 ≤ X)
    (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) :
    Integrable (fun y : ℝ => Ft F (3 / 2 + y * I) * logDeriv (LFunction ψ) (3 / 2 + y * I)) := by
  have hcont : Continuous
      (fun y : ℝ => Ft F (3 / 2 + y * I) * logDeriv (LFunction ψ) (3 / 2 + y * I)) :=
    (continuous_Ft_line hF _).mul (continuous_logDeriv_line (differentiable_LFunction hψ) _
      (LFunction_three_half_ne_zero hψ))
  refine ((integrable_hmaj hh hc.le hX hσ).const_mul lamBd).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => norm_Ft_mul_logDeriv_L_le hH ψ y)

theorem integrable_Ft_logDeriv_Xi (hq : 1 < q) (hχ : χ ≠ 1) (hF : Differentiable ℂ F) (hh : 0 ≤ h)
    (hc : 0 < c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (hM : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖archim χ s‖ ≤ M * (1 + |s.im|)) :
    Integrable (fun y : ℝ => Ft F (3 / 2 + y * I) * logDeriv (Xi χ) (3 / 2 + y * I)) := by
  have := (integrable_Ft_archim hF hh hc hX hσ hH hM).add
    (integrable_Ft_logDeriv_L hF hh hc hX hσ hH hχ)
  refine this.congr (Eventually.of_forall fun y => ?_)
  show _ = Ft F (3 / 2 + y * I) * logDeriv (Xi χ) (3 / 2 + y * I)
  rw [Pi.add_apply, logDeriv_Xi_three_half hq hχ y]
  ring

/-! ## The reflection of the left line (lines 2522-2525) -/

/-- On Re s = −1/2: w̃(s)(Ξ'/Ξ)(s,χ) = −w̃(1−s)(Ξ'/Ξ)(1−s,χ̄) with 1−s on Re = 3/2 at
    height −y. -/
theorem left_integrand_eq (hq : 1 < q) (hprim : χ.IsPrimitive) (hFe : ∀ z, F (-z) = F z) (y : ℝ) :
    Ft F (-1 / 2 + y * I) * logDeriv (Xi χ) (-1 / 2 + y * I) =
      -(Ft F (3 / 2 + ((-y : ℝ) : ℂ) * I) * logDeriv (Xi χ⁻¹) (3 / 2 + ((-y : ℝ) : ℂ) * I)) := by
  have h1 : (-1 / 2 : ℂ) + y * I = 1 - (3 / 2 + ((-y : ℝ) : ℂ) * I) := by push_cast; ring
  rw [h1, Ft_one_sub hFe, logDeriv_Xi_one_sub hq hprim]
  ring

theorem integrable_left (hq : 1 < q) (hprim : χ.IsPrimitive) (hF : Differentiable ℂ F)
    (hFe : ∀ z, F (-z) = F z) (hh : 0 ≤ h) (hc : 0 < c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (hM : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖archim χ⁻¹ s‖ ≤ M * (1 + |s.im|)) :
    Integrable (fun y : ℝ => Ft F (-1 / 2 + y * I) * logDeriv (Xi χ) (-1 / 2 + y * I)) := by
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr (Zeta23.ThmE.ne_one_of_primitive hq hprim)
  have hI := integrable_Ft_logDeriv_Xi hq hχ' hF hh hc hX hσ hH hM
  have := hI.comp_neg.neg
  refine this.congr (Eventually.of_forall fun y => ?_)
  show _ = Ft F (-1 / 2 + y * I) * logDeriv (Xi χ) (-1 / 2 + y * I)
  rw [Pi.neg_apply, left_integrand_eq hq hprim hFe y]

/-- ∫ over Re s = −1/2 equals −∫ over Re s = 3/2 for χ̄. -/
theorem integral_left_eq (hq : 1 < q) (hprim : χ.IsPrimitive) (hFe : ∀ z, F (-z) = F z) :
    ∫ y : ℝ, Ft F (-1 / 2 + y * I) * logDeriv (Xi χ) (-1 / 2 + y * I) =
      -∫ y : ℝ, Ft F (3 / 2 + y * I) * logDeriv (Xi χ⁻¹) (3 / 2 + y * I) := by
  simp_rw [left_integrand_eq hq hprim hFe]
  rw [integral_neg]
  congr 1
  exact integral_neg_eq_self (fun y : ℝ => Ft F (3 / 2 + y * I) * logDeriv (Xi χ⁻¹) (3 / 2 + y * I))
    volume

/-! ## The bound on the horizontal segments (lines 2512-2515) -/

/-- On a horizontal segment Im s = U with |U| ≥ 1, −1/2 ≤ Re s ≤ 3/2 and L(s,χ) ≠ 0:
    ‖w̃(s)(Ξ'/Ξ)(s,χ)‖ ≤ hmaj(U) (log q + log(|U|+4) + 19 + ‖(L'/L)(s,χ)‖). -/
theorem norm_horizontal_le (hq : 1 < q) (hχ : χ ≠ 1)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    {x U : ℝ} (hx1 : -1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) (hU : 1 ≤ |U|)
    (hL : LFunction χ (x + U * I) ≠ 0) :
    ‖Ft F (x + U * I) * logDeriv (Xi χ) (x + U * I)‖ ≤
      hmaj h c X σ₁ U * (Real.log q + Real.log (|U| + 4) + 19 +
        ‖logDeriv (LFunction χ) (x + U * I)‖) := by
  have hγ : Gammaℝ (x + U * I + kappa χ) ≠ 0 := by
    apply Gammaℝ_ne_zero_of_im_ne_zero
    simp
    intro h0; rw [h0] at hU; norm_num at hU
  rw [logDeriv_Xi_eq hq hχ hγ hL, norm_mul]
  have h1 := norm_Ft_le hH (x := x) (by linarith) (by linarith) U
  have h2 := norm_archim_le hq χ (s := x + U * I) (by simpa using hx1) (by simpa using hx2)
    (by simpa using hU)
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] at h2
  norm_num at h2
  have h0 : 0 ≤ hmaj h c X σ₁ U := (norm_nonneg _).trans h1
  calc ‖Ft F (x + U * I)‖ * ‖archim χ (x + U * I) + logDeriv (LFunction χ) (x + U * I)‖
      ≤ hmaj h c X σ₁ U * (‖archim χ (x + U * I)‖ + ‖logDeriv (LFunction χ) (x + U * I)‖) :=
        mul_le_mul h1 (norm_add_le _ _) (norm_nonneg _) h0
    _ ≤ hmaj h c X σ₁ U * (Real.log q + Real.log (|U| + 4) + 19 +
          ‖logDeriv (LFunction χ) (x + U * I)‖) := by gcongr

/-! ## The archimedean term (lines 2531-2537) -/

/-- 2 archim(1/2 + iy) = log(q/π) + ψ(1/4 + κ/2 + iy/2). -/
theorem two_archim_half (χ : DirichletCharacter ℂ q) (y : ℝ) :
    2 * archim χ (1 / 2 + y * I) =
      (Real.log (q / Real.pi) : ℂ) + digamma (1 / 4 + (kappa χ : ℂ) / 2 + I * y / 2) := by
  unfold archim
  have : ((1 / 2 : ℂ) + y * I + kappa χ) / 2 = 1 / 4 + (kappa χ : ℂ) / 2 + I * y / 2 := by ring
  rw [this]
  ring

theorem ellHalf_eq_C (κ q : ℕ) (y : ℝ) :
    (ellHalf κ q y : ℂ) =
      (Real.log (q / Real.pi) : ℂ) + ((digamma (1 / 4 + (κ : ℂ) / 2 + I * y / 2)).re : ℂ) := by
  unfold ellHalf; push_cast; rfl

/-- The odd part integrates to zero: ∫ F(y) (ψ(w_y) − Re ψ(w_y)) dy = 0 for F even. -/
theorem integral_odd_part (κ : ℕ) {F : ℂ → ℂ} (hFe : ∀ z, F (-z) = F z) :
    ∫ y : ℝ, F y * (digamma (1 / 4 + (κ : ℂ) / 2 + I * y / 2) -
      ((digamma (1 / 4 + (κ : ℂ) / 2 + I * y / 2)).re : ℂ)) = 0 := by
  set φ : ℝ → ℂ := fun y => F y * (digamma (1 / 4 + (κ : ℂ) / 2 + I * y / 2) -
    ((digamma (1 / 4 + (κ : ℂ) / 2 + I * y / 2)).re : ℂ)) with hφ
  have hodd : ∀ y : ℝ, φ (-y) = -φ y := by
    intro y
    simp only [hφ]
    have hw : (1 / 4 + (κ : ℂ) / 2 + I * ((-y : ℝ) : ℂ) / 2) =
        (starRingEnd ℂ) (1 / 4 + (κ : ℂ) / 2 + I * y / 2) := by
      simp only [map_add, map_div₀, map_mul, map_one, map_ofNat, map_natCast, Complex.conj_I,
        Complex.conj_ofReal]
      push_cast; ring
    rw [hw, Zeta23.digamma_conj, Complex.conj_re]
    have hF' : F ((-y : ℝ) : ℂ) = F y := by rw [Complex.ofReal_neg, hFe]
    rw [hF']
    set z := digamma (1 / 4 + (κ : ℂ) / 2 + I * y / 2)
    have : (starRingEnd ℂ) z - (z.re : ℂ) = -(z - (z.re : ℂ)) := by
      apply Complex.ext <;> simp
    rw [this]; ring
  have h1 : ∫ y : ℝ, φ y = ∫ y : ℝ, φ (-y) := (integral_neg_eq_self φ volume).symm
  have h2 : ∫ y : ℝ, φ (-y) = -∫ y : ℝ, φ y := by
    simp_rw [hodd]; exact integral_neg φ
  have : ∫ y : ℝ, φ y = 0 := by linear_combination (1 / 2 : ℂ) * (h1.trans h2)
  exact this

/-- The archimedean integrand is integrable on Re s = 1/2 in both forms. -/
theorem integrable_F_mul_digamma (hF : Differentiable ℂ F) (hh : 0 ≤ h) (hc : 0 < c) (hX : 0 ≤ X)
    (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (hM : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖archim χ s‖ ≤ M * (1 + |s.im|)) :
    Integrable (fun y : ℝ => F y * (2 * archim χ (1 / 2 + y * I))) := by
  have hcont : Continuous (fun y : ℝ => F y * (2 * archim χ (1 / 2 + y * I))) := by
    have h1 : Continuous (fun y : ℝ => F y) := hF.continuous.comp Complex.continuous_ofReal
    exact h1.mul (continuous_const.mul (continuous_archim_line χ (by norm_num)))
  have hM0 : 0 ≤ M := archim_M_nonneg hM
  refine ((integrable_Bmaj (h := h) (c := c) (X := X) hσ).const_mul (2 * M)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_mul, Complex.norm_ofNat]
  have h1 : ‖F y‖ ≤ hmaj h c X σ₁ y := by
    have := hH y 0 (by norm_num)
    simpa [hmaj] using this
  have h2 := hM (1 / 2 + y * I) (by rw [re_half]) (by rw [re_half]; norm_num)
  rw [im_half] at h2
  calc ‖F y‖ * (2 * ‖archim χ (1 / 2 + y * I)‖)
      ≤ hmaj h c X σ₁ y * (2 * (M * (1 + |y|))) :=
        mul_le_mul h1 (by gcongr) (by positivity) (hmaj_nonneg hc.le y)
    _ = 2 * M * (hmaj h c X σ₁ y * (1 + |y|)) := by ring
    _ ≤ 2 * M * Bmaj h c X σ₁ y := by
        gcongr; exact hmaj_mul_one_add_le hh hc.le hX hσ y

/-- **The archimedean term** (lines 2531-2537): the line Re s = 3/2 moved to Re s = 1/2 and
    written with ℓ_κ(1/2+it) in real form:
      ∫ w̃(3/2+iy) · 2 archim(3/2+iy) dy = ∫ ℓ_κ(1/2+iy) w(y) dy. -/
theorem archim_integral_eq (hF : Differentiable ℂ F) (hFe : ∀ z, F (-z) = F z)
    (hh : 0 ≤ h) (hc : 0 < c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (hM : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖archim χ s‖ ≤ M * (1 + |s.im|)) :
    ∫ y : ℝ, Ft F (3 / 2 + y * I) * (2 * archim χ (3 / 2 + y * I)) =
      ∫ y : ℝ, (ellHalf (kappa χ) q y : ℂ) * F y := by
  have hM0 : 0 ≤ M := archim_M_nonneg hM
  -- the shift from 3/2 to 1/2
  set G : ℂ → ℂ := fun s => Ft F s * (2 * archim χ s) with hG
  have hshift : ∫ y : ℝ, G (((1 / 2 : ℝ) : ℂ) + y * I) = ∫ y : ℝ, G (((3 / 2 : ℝ) : ℂ) + y * I) := by
    refine lineIntegral_shift (by norm_num) (U := {s : ℂ | 0 < s.re}) ?_ ?_
      (B := fun y => 2 * M * Bmaj h c X σ₁ y) ?_ ((integrable_Bmaj hσ).const_mul _) ?_ ?_
    · -- G is holomorphic on Re s > 0
      intro s hs
      have hs' : 0 < s.re := hs
      apply DifferentiableAt.differentiableWithinAt
      refine ((differentiable_Ft hF) s).mul (DifferentiableAt.const_mul ?_ _)
      unfold archim
      refine (differentiableAt_const _).add (DifferentiableAt.const_mul ?_ _)
      have hψ : DifferentiableAt ℂ digamma ((s + kappa χ) / 2) := by
        apply (Zeta23.ThmE.GammaChi.analyticAt_digamma' _).differentiableAt
        simp
        have : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
        linarith
      exact hψ.comp s ((differentiableAt_id.add_const _).div_const _)
    · intro s h1 _
      show 0 < s.re
      linarith
    · intro x y hx1 hx2
      rw [hG]
      simp only
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have h1 := norm_Ft_le hH (x := x) (by linarith) (by linarith) y
      have h2 := hM (x + y * I) (by simpa using hx1) (by simpa using hx2)
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] at h2
      norm_num at h2
      calc ‖Ft F (x + y * I)‖ * (2 * ‖archim χ (x + y * I)‖)
          ≤ hmaj h c X σ₁ y * (2 * (M * (1 + |y|))) :=
            mul_le_mul h1 (by gcongr) (by positivity) (hmaj_nonneg hc.le y)
        _ = 2 * M * (hmaj h c X σ₁ y * (1 + |y|)) := by ring
        _ ≤ 2 * M * Bmaj h c X σ₁ y := by
            gcongr; exact hmaj_mul_one_add_le hh hc.le hX hσ y
    · have := ((tendsto_gauss4_atTop hσ).const_mul
        (2 * M * (c * Real.exp ((h + 1 + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2))))
      rw [mul_zero] at this
      refine this.congr fun y => ?_
      unfold Bmaj; ring
    · have := ((tendsto_gauss4_atBot hσ).const_mul
        (2 * M * (c * Real.exp ((h + 1 + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2))))
      rw [mul_zero] at this
      refine this.congr fun y => ?_
      unfold Bmaj; ring
  have h32 : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; ring
  have h12 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  rw [h32, h12] at hshift
  rw [hG] at hshift
  simp only at hshift
  rw [← hshift]
  -- the line Re s = 1/2: Ft F (1/2 + iy) = F y, and the real form
  have hpt : ∀ y : ℝ, Ft F (1 / 2 + y * I) * (2 * archim χ (1 / 2 + y * I)) =
      (ellHalf (kappa χ) q y : ℂ) * F y +
        F y * (digamma (1 / 4 + (kappa χ : ℂ) / 2 + I * y / 2) -
          ((digamma (1 / 4 + (kappa χ : ℂ) / 2 + I * y / 2)).re : ℂ)) := by
    intro y
    rw [Ft_half, two_archim_half, ellHalf_eq_C]
    ring
  simp_rw [hpt]
  have hint1 : Integrable (fun y : ℝ => F y * (2 * archim χ (1 / 2 + y * I))) :=
    integrable_F_mul_digamma hF hh hc hX hσ hH hM
  have hint2 : Integrable (fun y : ℝ => (ellHalf (kappa χ) q y : ℂ) * F y) := by
    have hcont : Continuous (fun y : ℝ => (ellHalf (kappa χ) q y : ℂ) * F y) := by
      have h1 : Continuous (fun y : ℝ => F y) := hF.continuous.comp Complex.continuous_ofReal
      have h2 : Continuous (fun y : ℝ => (ellHalf (kappa χ) q y : ℂ)) := by
        simp_rw [ellHalf_eq_C]
        have : Continuous (fun y : ℝ => digamma (1 / 4 + (kappa χ : ℂ) / 2 + I * y / 2)) := by
          refine continuousOn_digamma_right.comp_continuous (by fun_prop) fun y => ?_
          show 0 < (1 / 4 + (kappa χ : ℂ) / 2 + I * y / 2).re
          simp
          have : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
          linarith
        fun_prop
      exact h2.mul h1
    refine ((integrable_Bmaj (h := h) (c := c) (X := X) hσ).const_mul (2 * M + 2)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖F y‖ ≤ hmaj h c X σ₁ y := by
      have := hH y 0 (by norm_num)
      simpa [hmaj] using this
    -- |ellHalf| ≤ |2 archim(1/2+iy)| + ... : ellHalf = Re(2 archim(1/2+iy))
    have h2 : |ellHalf (kappa χ) q y| ≤ 2 * (M * (1 + |y|)) := by
      have hre : (ellHalf (kappa χ) q y : ℂ) = ((2 * archim χ (1 / 2 + y * I)).re : ℂ) := by
        rw [two_archim_half, ellHalf_eq_C]
        apply Complex.ext <;> simp
      have hre' : ellHalf (kappa χ) q y = (2 * archim χ (1 / 2 + y * I)).re := by
        exact_mod_cast hre
      rw [hre']
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_ofNat]
      have h3 := hM (1 / 2 + y * I) (by rw [re_half]) (by rw [re_half]; norm_num)
      rw [im_half] at h3
      gcongr
    calc |ellHalf (kappa χ) q y| * ‖F y‖ ≤ 2 * (M * (1 + |y|)) * hmaj h c X σ₁ y :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = 2 * M * (hmaj h c X σ₁ y * (1 + |y|)) := by ring
      _ ≤ 2 * M * Bmaj h c X σ₁ y := by
          gcongr; exact hmaj_mul_one_add_le hh hc.le hX hσ y
      _ ≤ (2 * M + 2) * Bmaj h c X σ₁ y :=
          mul_le_mul_of_nonneg_right (by linarith) (Bmaj_nonneg hc.le y)
  have hint3 : Integrable (fun y : ℝ => F y * (digamma (1 / 4 + (kappa χ : ℂ) / 2 + I * y / 2) -
      ((digamma (1 / 4 + (kappa χ : ℂ) / 2 + I * y / 2)).re : ℂ))) := by
    have := hint1.sub hint2
    refine this.congr (Eventually.of_forall fun y => ?_)
    rw [Pi.sub_apply, two_archim_half, ellHalf_eq_C]
    ring
  rw [integral_add hint2 hint3, integral_odd_part (kappa χ) hFe, add_zero]

/-! ## The Dirichlet-series term (lines 2537-2544) -/

/-- The n-th term of the field's Dirichlet sum. -/
noncomputable def efTerm (χ : DirichletCharacter ℂ q) (F : ℂ → ℂ) (n : ℕ) : ℂ :=
  (vonMangoldt n : ℂ) / Real.sqrt n * (χ n + (starRingEnd ℂ) (χ n)) * fourierHat F (Real.log n)

omit [NeZero q] in
/-- ∫ w̃(3/2+iy) · dterm_n(3/2+iy) dy = 2π · efTerm n. -/
theorem integral_Ft_dterm_eq (hF : Differentiable ℂ F) (hh : 0 ≤ h) (hc : 0 < c) (hX : 0 ≤ X)
    (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ∫ y : ℝ, Ft F (3 / 2 + y * I) * dterm χ (3 / 2 + y * I) n = 2 * Real.pi * efTerm χ F n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    unfold dterm efTerm
    simp
  have hpt : ∀ y : ℝ, Ft F (3 / 2 + y * I) * dterm χ (3 / 2 + y * I) n =
      ((χ n + (starRingEnd ℂ) (χ n)) * (Λ n : ℂ)) *
        (Ft F (3 / 2 + y * I) * (n : ℂ) ^ (-((3 / 2 : ℂ) + y * I))) := by
    intro y; unfold dterm; ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have h1 := integral_Ft_cpow_eq hF hh hc hX hσ hH hn
  have hπ : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have h2 : ∫ y : ℝ, Ft F (3 / 2 + y * I) * (n : ℂ) ^ (-((3 / 2 : ℂ) + y * I)) =
      2 * Real.pi * ((1 / Real.sqrt n : ℝ) * fourierHat F (Real.log n)) := by
    rw [← h1]; push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
  rw [h2]
  unfold efTerm
  push_cast
  ring

/-- **The Dirichlet term** (lines 2537-2544): termwise integration on Re s = 3/2,
      ∫ w̃(3/2+iy) [(L'/L)(χ) + (L'/L)(χ̄)](3/2+iy) dy = −2π Σ_n efTerm n,
    with the sum absolutely convergent. -/
theorem dirichlet_integral_eq (hF : Differentiable ℂ F) (hh : 0 ≤ h) (hc : 0 < c) (hX : 0 ≤ X)
    (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (χ : DirichletCharacter ℂ q) :
    Summable (efTerm χ F) ∧
    ∫ y : ℝ, Ft F (3 / 2 + y * I) *
        (logDeriv (LFunction χ) (3 / 2 + y * I) + logDeriv (LFunction χ⁻¹) (3 / 2 + y * I)) =
      -(2 * Real.pi * ∑' n : ℕ, efTerm χ F n) := by
  have hre : ∀ y : ℝ, 1 < ((3 / 2 : ℂ) + y * I).re := by intro y; simp; norm_num
  -- the integrand as a tsum
  have hpt : ∀ y : ℝ, Ft F (3 / 2 + y * I) *
      (logDeriv (LFunction χ) (3 / 2 + y * I) + logDeriv (LFunction χ⁻¹) (3 / 2 + y * I)) =
      -∑' n : ℕ, Ft F (3 / 2 + y * I) * dterm χ (3 / 2 + y * I) n := by
    intro y
    rw [logDeriv_add_logDeriv_inv χ (hre y), (summable_dterm χ (hre y)).tsum_mul_left]
    ring
  simp_rw [hpt]
  rw [integral_neg]
  -- the swap
  have hint : ∀ n : ℕ, Integrable (fun y : ℝ => Ft F (3 / 2 + y * I) * dterm χ (3 / 2 + y * I) n) :=
    fun n => (integrable_Ft_cpow hF hh hc hX hσ hH χ n).1
  have hnorm : Summable fun n : ℕ => ∫ y : ℝ, ‖Ft F (3 / 2 + y * I) * dterm χ (3 / 2 + y * I) n‖ := by
    refine (summable_lamTerm.mul_left (2 * ∫ y : ℝ, hmaj h c X σ₁ y)).of_nonneg_of_le
      (fun n => integral_nonneg fun y => norm_nonneg _) fun n => ?_
    have := (integrable_Ft_cpow hF hh hc hX hσ hH χ n).2
    linarith [this]
  have hswap := integral_tsum_of_summable_integral_norm hint hnorm
  have hhas := hasSum_integral_of_summable_integral_norm hint hnorm
  rw [← hswap]
  -- termwise identity
  have hterm : ∀ n : ℕ, ∫ y : ℝ, Ft F (3 / 2 + y * I) * dterm χ (3 / 2 + y * I) n =
      2 * Real.pi * efTerm χ F n := fun n => integral_Ft_dterm_eq hF hh hc hX hσ hH χ n
  have hsum : Summable (fun n : ℕ => 2 * Real.pi * efTerm χ F n) := by
    refine hhas.summable.congr fun n => ?_
    exact hterm n
  have hπ : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hsum' : Summable (efTerm χ F) := by
    have := hsum.mul_left (2 * Real.pi : ℂ)⁻¹
    refine this.congr fun n => ?_
    rw [← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  refine ⟨hsum', ?_⟩
  rw [tsum_congr hterm, hsum'.tsum_mul_left]

end Lines

end ZetaGap.Paper1
