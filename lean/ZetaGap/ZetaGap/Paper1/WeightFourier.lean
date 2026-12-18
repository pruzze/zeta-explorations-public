/-
  ZetaGap/Paper1/WeightFourier.lean -- Lemma 2.3(e) of paper 1, the identity
  (milestone M4c; lines 266-271, proof lines 323-326):

      ŵ(u) = (1/4 − d²/du²)² [φ_S(u) e^{−σ²u²/4}],    ŵ(u) := (2π)^{-1} ∫ w(τ) e^{−iτu} dτ,

  together with its differentiated form, for every j ≥ 0,

      ŵ^{(j)}(u) = (1/16) Φ^{(j)}(u) − (1/2) Φ^{(j+2)}(u) + Φ^{(j+4)}(u),
      Φ(u) := φ_S(u) e^{−σ²u²/4}

  (the bounds |ŵ^{(j)}(u)| ≪ (1+T)^4 D_σ(u) are in WeightFourierBounds.lean).

  Route (the paper's): w(τ) = (1/4+τ²)² C(τ) with the convolution
  C(τ) = ∫_S G_σ(τ−v)(1/4+v²)^{−2} dv (`convW`); the Fourier integral of C is
  φ_S(u) e^{−σ²u²/4} by Fubini and the Gaussian transform (M2b's
  `integral_Gauss_mul_exp`), and multiplication by τ² is −d²/du² under the integral
  sign. The k-th derivative of a Fourier integral (2π)^{-1} ∫ C(τ) e^{−iτu} dτ is
  (2π)^{-1} ∫ C(τ)(−iτ)^k e^{−iτu} dτ whenever (1+|τ|)^k C is integrable for all k
  (`iteratedDeriv_fourierR`, Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le`);
  both ŵ^{(j)} and Φ^{(k)} are given by such integrals, and the identity is then the
  pointwise identity (1/4+τ²)²(−iτ)^j = (1/16)(−iτ)^j − (1/2)(−iτ)^{j+2} + (−iτ)^{j+4}.

  `fourierHat` is M3b's definition (ExplicitFormula.lean): fourierHat F u =
  (2π)^{-1} ∫ F(τ) e^{−iτu} dτ for F : ℂ → ℂ; the paper's ŵ is `fourierHat (w σ T)`.
  `phiS` is M3a's definition (WeightTail.lean).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.SmoothedFourier
import ZetaGap.Paper1.WeightTail
import ZetaGap.Paper1.KernelDefs
import ZetaGap.Paper1.ExplicitFormula

open Complex MeasureTheory Set Filter Topology

namespace ZetaGap.Paper1

/-! ## The convolution C(τ) := ∫_S G_σ(τ−v)(1/4+v²)^{−2} dv, with w = (1/4+τ²)² C -/

/-- C(τ) := ∫_{−T}^T G_σ(τ−v)(1/4+v²)^{−2} dv (line 323-324: "w is (1/4+t²)² times the
    convolution of G_σ with 1_S(u)(1/4+u²)^{−2}"). -/
noncomputable def convW (σ T : ℝ) (τ : ℝ) : ℝ := ∫ v in (-T)..T, wIntegrand σ τ v

theorem wR_eq_convW (σ T τ : ℝ) : wR σ T τ = (1 / 4 + τ ^ 2) ^ 2 * convW σ T τ := wR_eq σ T τ

theorem convW_nonneg {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 ≤ T) (τ : ℝ) : 0 ≤ convW σ T τ := by
  unfold convW
  apply intervalIntegral.integral_nonneg (by linarith)
  intro v _
  unfold wIntegrand
  have := gaussR_pos hσ0 (τ - v)
  positivity

/-- C ≤ 16 w on ℝ (since (1/4+τ²)² ≥ 1/16). -/
theorem convW_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 ≤ T) (τ : ℝ) : convW σ T τ ≤ 16 * wR σ T τ := by
  rw [wR_eq_convW]
  have h0 := convW_nonneg hσ0 hT τ
  have : (1 : ℝ) ≤ 16 * (1 / 4 + τ ^ 2) ^ 2 := by nlinarith [sq_nonneg τ, sq_nonneg (τ ^ 2)]
  nlinarith

theorem continuous_convW (σ T : ℝ) : Continuous (convW σ T) := by
  have h : convW σ T = fun τ => wR σ T τ / (1 / 4 + τ ^ 2) ^ 2 := by
    funext τ
    have hne : (1 / 4 + τ ^ 2) ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hne, wR_eq_convW]
    ring
  rw [h]
  exact (continuous_wR σ T).div (by fun_prop) (fun τ => (by positivity : (1 / 4 + τ ^ 2) ^ 2 ≠ 0))

/-! ## Derivatives of a Fourier integral (2π)^{-1} ∫ C(τ) e^{−iτu} dτ -/

/-- The Fourier integral of a real function C: (2π)^{-1} ∫ C(τ) e^{−iτu} dτ. -/
noncomputable def fourierR (C : ℝ → ℝ) (u : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ * ∫ τ : ℝ, (C τ : ℂ) * Complex.exp (-(I * τ * u))

theorem fourierHat_eq_fourierR_wR (σ T : ℝ) : fourierHat (w σ T) = fourierR (wR σ T) := by
  funext u
  unfold fourierHat fourierR
  simp_rw [w_eq_wR_ofReal]

theorem norm_fourierR_integrand (C : ℝ → ℝ) (k : ℕ) (u τ : ℝ) :
    ‖(C τ : ℂ) * (-(I * τ)) ^ k * Complex.exp (-(I * τ * u))‖ = |C τ| * |τ| ^ k := by
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have : (-(I * τ * u)).re = 0 := by simp
  rw [this, Real.exp_zero, mul_one]

theorem abs_pow_le_one_add_pow (τ : ℝ) (k : ℕ) : |τ| ^ k ≤ (1 + |τ|) ^ k :=
  pow_le_pow_left₀ (abs_nonneg τ) (by linarith [abs_nonneg τ]) k

theorem continuous_fourierR_integrand {C : ℝ → ℝ} (hC : Continuous C) (k : ℕ) (u : ℝ) :
    Continuous fun τ : ℝ => (C τ : ℂ) * (-(I * τ)) ^ k * Complex.exp (-(I * τ * u)) := by
  fun_prop

theorem integrable_fourierR_integrand {C : ℝ → ℝ} (hC : Continuous C) {k : ℕ}
    (hint : Integrable fun τ => (1 + |τ|) ^ k * |C τ|) (u : ℝ) :
    Integrable fun τ : ℝ => (C τ : ℂ) * (-(I * τ)) ^ k * Complex.exp (-(I * τ * u)) := by
  refine hint.mono' (continuous_fourierR_integrand hC k u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [norm_fourierR_integrand, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_pow_le_one_add_pow τ k) (abs_nonneg _)

theorem hasDerivAt_fourierR_integrand (C : ℝ → ℝ) (k : ℕ) (τ u : ℝ) :
    HasDerivAt (fun x : ℝ => (C τ : ℂ) * (-(I * τ)) ^ k * Complex.exp (-(I * τ * x)))
      ((C τ : ℂ) * (-(I * τ)) ^ (k + 1) * Complex.exp (-(I * τ * u))) u := by
  have h1 : HasDerivAt (fun z : ℂ => -(I * τ * z)) (-(I * τ)) (u : ℂ) := by
    have := ((hasDerivAt_id (u : ℂ)).const_mul (I * τ)).neg
    rw [mul_one] at this
    exact this
  have h2 := (h1.cexp.const_mul ((C τ : ℂ) * (-(I * τ)) ^ k)).comp_ofReal
  convert h2 using 1
  ring

/-- The k-th derivative of the Fourier integral of C: (2π)^{-1} ∫ C(τ)(−iτ)^k e^{−iτu} dτ,
    for continuous C with (1+|τ|)^k C integrable for every k. -/
theorem iteratedDeriv_fourierR {C : ℝ → ℝ} (hC : Continuous C)
    (hint : ∀ k : ℕ, Integrable fun τ => (1 + |τ|) ^ k * |C τ|) (k : ℕ) :
    iteratedDeriv k (fourierR C) = fun u : ℝ =>
      (2 * Real.pi)⁻¹ * ∫ τ : ℝ, (C τ : ℂ) * (-(I * τ)) ^ k * Complex.exp (-(I * τ * u)) := by
  induction k with
  | zero => funext u; simp [fourierR]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    apply HasDerivAt.deriv
    apply HasDerivAt.const_mul
    have hk1 := hint (k + 1)
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := u) (s := univ)
      (F := fun (x : ℝ) τ => (C τ : ℂ) * (-(I * τ)) ^ k * Complex.exp (-(I * τ * x)))
      (F' := fun (x : ℝ) τ => (C τ : ℂ) * (-(I * τ)) ^ (k + 1) * Complex.exp (-(I * τ * x)))
      (bound := fun τ => (1 + |τ|) ^ (k + 1) * |C τ|)
      univ_mem
      (Filter.Eventually.of_forall fun x =>
        (integrable_fourierR_integrand hC (hint k) x).aestronglyMeasurable)
      (integrable_fourierR_integrand hC (hint k) u)
      (integrable_fourierR_integrand hC hk1 u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ x _ => by
        rw [norm_fourierR_integrand, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_pow_le_one_add_pow τ (k + 1)) (abs_nonneg _))
      hk1
      (Filter.Eventually.of_forall fun τ x _ => hasDerivAt_fourierR_integrand C k τ x)
    exact h.2

/-! ## The moments of w and of C -/

theorem integrable_moment_abs_wR {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (k : ℕ) :
    Integrable fun τ : ℝ => (1 + |τ|) ^ k * |wR σ T τ| := by
  refine (integrable_moment hσ0 hσ1 hT k).congr (Filter.Eventually.of_forall fun τ => ?_)
  simp [abs_of_nonneg (wR_nonneg hσ0 hT τ)]

theorem integrable_moment_abs_convW {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (k : ℕ) :
    Integrable fun τ : ℝ => (1 + |τ|) ^ k * |convW σ T τ| := by
  have h := (integrable_moment hσ0 hσ1 hT k).const_mul 16
  have hcont : Continuous fun τ : ℝ => (1 + |τ|) ^ k * |convW σ T τ| :=
    (by fun_prop : Continuous fun τ : ℝ => (1 + |τ|) ^ k).mul (continuous_convW σ T).abs
  refine h.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (convW_nonneg hσ0 hT.le τ)]
  have h1 := convW_le hσ0 hT.le τ
  have h2 : (0 : ℝ) ≤ (1 + |τ|) ^ k := by positivity
  calc (1 + |τ|) ^ k * convW σ T τ ≤ (1 + |τ|) ^ k * (16 * wR σ T τ) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = 16 * ((1 + |τ|) ^ k * wR σ T τ) := by ring

/-! ## The Fourier integral of C is φ_S(u) e^{−σ²u²/4} (line 324-325) -/

/-- The integrand (τ, v) ↦ G_σ(τ−v)(1/4+v²)^{−2} e^{−iτu} on ℝ × (−T, T] is integrable. -/
theorem integrable_convW_kernel {σ T : ℝ} (hσ0 : 0 < σ) (u : ℝ) :
    Integrable (Function.uncurry fun (τ v : ℝ) =>
        ((wIntegrand σ τ v : ℝ) : ℂ) * Complex.exp (-(I * τ * u)))
      (volume.prod (volume.restrict (Ioc (-T) T))) := by
  have hW : Continuous (Function.uncurry (wIntegrand σ)) := by
    unfold wIntegrand Function.uncurry
    exact ((continuous_gaussR σ).comp (continuous_fst.sub continuous_snd)).mul
      (((continuous_const.add (continuous_snd.pow 2)).pow 2).inv₀
        (fun p => (by positivity : (1 / 4 + p.2 ^ 2) ^ 2 ≠ 0)))
  have hcont : Continuous (Function.uncurry fun (τ v : ℝ) =>
      ((wIntegrand σ τ v : ℝ) : ℂ) * Complex.exp (-(I * τ * u))) := by
    have h2 : Continuous (Function.uncurry fun (τ v : ℝ) => Complex.exp (-(I * τ * u))) := by
      unfold Function.uncurry; fun_prop
    exact (Complex.continuous_ofReal.comp hW).mul h2
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  have hnorm : ∀ τ v : ℝ, ‖((wIntegrand σ τ v : ℝ) : ℂ) * Complex.exp (-(I * τ * u))‖ =
      gaussR σ (τ - v) * ((1 / 4 + v ^ 2) ^ 2)⁻¹ := by
    intro τ v
    rw [norm_mul, Complex.norm_exp]
    have h1 : (-(I * τ * u)).re = 0 := by simp
    rw [h1, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
    unfold wIntegrand
    rw [abs_of_nonneg (by have := gaussR_pos hσ0 (τ - v); positivity)]
  constructor
  · apply Filter.Eventually.of_forall
    intro v
    refine Integrable.mono' (((integrable_gaussR hσ0).comp_sub_right v).const_mul
      ((1 / 4 + v ^ 2) ^ 2)⁻¹) ?_ ?_
    · exact (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun τ => (hnorm τ v).le.trans (le_of_eq (mul_comm _ _))
  · have h1 : ∀ v : ℝ, ∫ τ : ℝ, ‖((wIntegrand σ τ v : ℝ) : ℂ) * Complex.exp (-(I * τ * u))‖ =
        ((1 / 4 + v ^ 2) ^ 2)⁻¹ := by
      intro v
      simp_rw [hnorm]
      rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_sub_right_eq_self (gaussR σ) v, integral_gaussR hσ0, one_mul]
    change Integrable (fun v : ℝ => ∫ τ : ℝ, ‖((wIntegrand σ τ v : ℝ) : ℂ) *
      Complex.exp (-(I * τ * u))‖) (volume.restrict (Ioc (-T) T))
    simp_rw [h1]
    exact (by fun_prop (disch := intros; positivity) :
      Continuous fun v : ℝ => ((1 / 4 + v ^ 2) ^ 2)⁻¹).integrableOn_Ioc

/-- Φ(u) := φ_S(u) e^{−σ²u²/4}, as a function of the real variable u. -/
noncomputable def PhiW (σ T : ℝ) (u : ℝ) : ℂ :=
  phiS T u * Complex.exp (-((σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 4))

/-- The Fourier integral of the convolution C is φ_S(u) e^{−σ²u²/4} (line 324-325). -/
theorem fourierR_convW {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 ≤ T) (u : ℝ) :
    fourierR (convW σ T) u = PhiW σ T u := by
  unfold fourierR convW PhiW phiS
  have hpt : ∀ τ : ℝ, ((∫ v in (-T)..T, wIntegrand σ τ v : ℝ) : ℂ) * Complex.exp (-(I * τ * u))
      = ∫ v in Ioc (-T) T, ((wIntegrand σ τ v : ℝ) : ℂ) * Complex.exp (-(I * τ * u)) := by
    intro τ
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_mul_const]
  simp_rw [hpt]
  rw [MeasureTheory.integral_integral_swap (integrable_convW_kernel hσ0 u)]
  have hin : ∀ v : ℝ, ∫ τ : ℝ, ((wIntegrand σ τ v : ℝ) : ℂ) * Complex.exp (-(I * τ * u))
      = ((((1 / 4 + v ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (-((σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 4)) * Complex.exp (-(I * v * u))) := by
    intro v
    have h1 : ∀ τ : ℝ, ((wIntegrand σ τ v : ℝ) : ℂ) * Complex.exp (-(I * τ * u))
        = ((((1 / 4 + v ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) *
          ((Gauss σ ((τ - v : ℝ)) * Complex.exp (-(I * ((τ - v : ℝ) : ℂ) * u))) *
            Complex.exp (-(I * v * u))) := by
      intro τ
      have he : Complex.exp (-(I * ((τ - v : ℝ) : ℂ) * u)) * Complex.exp (-(I * v * u)) =
          Complex.exp (-(I * τ * u)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [Gauss_ofReal, mul_assoc ((gaussR σ (τ - v) : ℝ) : ℂ), he]
      unfold wIntegrand
      push_cast
      ring
    simp_rw [h1]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const,
      MeasureTheory.integral_sub_right_eq_self
        (fun x : ℝ => Gauss σ x * Complex.exp (-(I * x * u))) v,
      integral_Gauss_mul_exp hσ0]
  simp_rw [hin]
  rw [intervalIntegral.integral_of_le (by linarith)]
  have h2 : ∀ v : ℝ, ((((1 / 4 + v ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) *
      (Complex.exp (-((σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 4)) * Complex.exp (-(I * v * u))) =
      Complex.exp (-((σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 4)) *
        (Complex.exp (-(I * v * u)) * ((1 / 4 + (v : ℂ) ^ 2) ^ 2)⁻¹) := by
    intro v; push_cast; ring
  simp_rw [h2]
  rw [MeasureTheory.integral_const_mul]
  ring

theorem PhiW_eq_fourierR {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 ≤ T) :
    PhiW σ T = fourierR (convW σ T) := by
  funext u; exact (fourierR_convW hσ0 hT u).symm

/-! ## Lemma 2.3(e), the identity (lines 270-271) -/

/-- The derivatives of Φ as Fourier integrals of C. -/
theorem iteratedDeriv_PhiW {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (k : ℕ) :
    iteratedDeriv k (PhiW σ T) = fun u : ℝ => (2 * Real.pi)⁻¹ *
      ∫ τ : ℝ, (convW σ T τ : ℂ) * (-(I * τ)) ^ k * Complex.exp (-(I * τ * u)) := by
  rw [PhiW_eq_fourierR hσ0 hT.le]
  exact iteratedDeriv_fourierR (continuous_convW σ T) (integrable_moment_abs_convW hσ0 hσ1 hT) k

/-- The derivatives of ŵ as Fourier integrals of w. -/
theorem iteratedDeriv_fourierHat_w_eq {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (k : ℕ) :
    iteratedDeriv k (fourierHat (w σ T)) = fun u : ℝ => (2 * Real.pi)⁻¹ *
      ∫ τ : ℝ, (wR σ T τ : ℂ) * (-(I * τ)) ^ k * Complex.exp (-(I * τ * u)) := by
  rw [fourierHat_eq_fourierR_wR]
  exact iteratedDeriv_fourierR (continuous_wR σ T) (integrable_moment_abs_wR hσ0 hσ1 hT) k

/-- (1/4+τ²)²(−iτ)^j = (1/16)(−iτ)^j − (1/2)(−iτ)^{j+2} + (−iτ)^{j+4}. -/
theorem quarter_add_sq_mul_pow (τ : ℝ) (j : ℕ) :
    ((1 / 4 + τ ^ 2) ^ 2 : ℝ) * (-(I * τ)) ^ j =
      (1 / 16 : ℂ) * (-(I * τ)) ^ j - (1 / 2 : ℂ) * (-(I * τ)) ^ (j + 2) + (-(I * τ)) ^ (j + 4) := by
  have hI : (-(I * (τ : ℂ))) ^ 2 = -((τ : ℂ) ^ 2) := by
    rw [neg_sq, mul_pow, Complex.I_sq]; ring
  rw [pow_add, pow_add, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hI]
  push_cast
  ring

/-- **Lemma 2.3(e), the identity, differentiated j times** (lines 270-271): for 0 < σ ≤ 1,
    T > 0 and every j ≥ 0, u ∈ ℝ,
    ŵ^{(j)}(u) = (1/16) Φ^{(j)}(u) − (1/2) Φ^{(j+2)}(u) + Φ^{(j+4)}(u) with Φ = φ_S · e^{−σ²u²/4}.
    For j = 0 this is ŵ = (1/4 − d²/du²)²[φ_S(u) e^{−σ²u²/4}]. -/
theorem iteratedDeriv_fourierHat_w {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (j : ℕ)
    (u : ℝ) :
    iteratedDeriv j (fourierHat (w σ T)) u =
      (1 / 16 : ℂ) * iteratedDeriv j (PhiW σ T) u - (1 / 2 : ℂ) * iteratedDeriv (j + 2) (PhiW σ T) u
        + iteratedDeriv (j + 4) (PhiW σ T) u := by
  rw [iteratedDeriv_fourierHat_w_eq hσ0 hσ1 hT, iteratedDeriv_PhiW hσ0 hσ1 hT,
    iteratedDeriv_PhiW hσ0 hσ1 hT, iteratedDeriv_PhiW hσ0 hσ1 hT]
  simp only
  have hC := continuous_convW σ T
  have hi := integrable_moment_abs_convW hσ0 hσ1 hT
  have h0 := integrable_fourierR_integrand hC (hi j) u
  have h2 := integrable_fourierR_integrand hC (hi (j + 2)) u
  have h4 := integrable_fourierR_integrand hC (hi (j + 4)) u
  have hlin : (1 / 16 : ℂ) * (∫ τ : ℝ, (convW σ T τ : ℂ) * (-(I * τ)) ^ j * Complex.exp (-(I * τ * u)))
      - (1 / 2 : ℂ) * (∫ τ : ℝ, (convW σ T τ : ℂ) * (-(I * τ)) ^ (j + 2) * Complex.exp (-(I * τ * u)))
      + ∫ τ : ℝ, (convW σ T τ : ℂ) * (-(I * τ)) ^ (j + 4) * Complex.exp (-(I * τ * u)) =
      ∫ τ : ℝ, ((1 / 16 : ℂ) * ((convW σ T τ : ℂ) * (-(I * τ)) ^ j * Complex.exp (-(I * τ * u)))
        - (1 / 2 : ℂ) * ((convW σ T τ : ℂ) * (-(I * τ)) ^ (j + 2) * Complex.exp (-(I * τ * u)))
        + (convW σ T τ : ℂ) * (-(I * τ)) ^ (j + 4) * Complex.exp (-(I * τ * u))) := by
    have hsub : Integrable fun τ : ℝ =>
        (1 / 16 : ℂ) * ((convW σ T τ : ℂ) * (-(I * τ)) ^ j * Complex.exp (-(I * τ * u)))
        - (1 / 2 : ℂ) * ((convW σ T τ : ℂ) * (-(I * τ)) ^ (j + 2) * Complex.exp (-(I * τ * u))) :=
      (h0.const_mul _).sub (h2.const_mul _)
    rw [integral_add hsub h4, integral_sub (h0.const_mul _) (h2.const_mul _), integral_const_mul,
      integral_const_mul]
  have hpt : ∫ τ : ℝ, (wR σ T τ : ℂ) * (-(I * τ)) ^ j * Complex.exp (-(I * τ * u)) =
      ∫ τ : ℝ, ((1 / 16 : ℂ) * ((convW σ T τ : ℂ) * (-(I * τ)) ^ j * Complex.exp (-(I * τ * u)))
        - (1 / 2 : ℂ) * ((convW σ T τ : ℂ) * (-(I * τ)) ^ (j + 2) * Complex.exp (-(I * τ * u)))
        + (convW σ T τ : ℂ) * (-(I * τ)) ^ (j + 4) * Complex.exp (-(I * τ * u))) := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro τ
    simp only
    rw [wR_eq_convW]
    have := quarter_add_sq_mul_pow τ j
    push_cast at this ⊢
    linear_combination (convW σ T τ : ℂ) * Complex.exp (-(I * τ * u)) * this
  rw [hpt, ← hlin]
  ring

/-- **Lemma 2.3(e), the identity** (lines 270-271): ŵ(u) = (1/4 − d²/du²)²[φ_S(u) e^{−σ²u²/4}],
    written out as (1/16)Φ(u) − (1/2)Φ''(u) + Φ''''(u). -/
theorem fourierHat_w_eq {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (u : ℝ) :
    fourierHat (w σ T) u =
      (1 / 16 : ℂ) * PhiW σ T u - (1 / 2 : ℂ) * iteratedDeriv 2 (PhiW σ T) u
        + iteratedDeriv 4 (PhiW σ T) u := by
  have := iteratedDeriv_fourierHat_w hσ0 hσ1 hT 0 u
  simpa using this

end ZetaGap.Paper1
