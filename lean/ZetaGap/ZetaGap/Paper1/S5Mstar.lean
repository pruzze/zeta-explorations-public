/-
  ZetaGap/Paper1/S5Mstar.lean -- the function 𝓜*(a,b) of paper 1 and (eq:Mstar0)
  (lines 1732-1750 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M5e).

  With `Mstar` the closed form ab θ I₂ φ(ς) + ½(1 + e^{−ς}) + (J/θ) φ(ς), ς = a + b, and
  φ(ς) = ∫_0^1 e^{−ςx} dx (`S5MstarDefs.lean`), this file proves:
  * φ is entire and φ(ς) = (1 − e^{−ς})/ς for ς ≠ 0 (`differentiable_phiMstar_smd`,
    `phiMstar_eq_smd`); 𝓜* is entire in (a,b) (`differentiable_Mstar_smd`);
  * for a + b ≠ 0, θ ≠ 0 and P(0) = 0, P(1) = 1, 𝓜* equals the paper's quotient
    (f(a,b) − e^{−(a+b)} f(−a,−b)) / (θ(a+b)) (`Mstar_eq_div_smd`), via
    f(±a,±b) = ab θ² I₂ ± (a+b) θ ∫PP' + J and ∫_0^1 PP' = (P(1)² − P(0)²)/2 = 1/2;
  * (eq:Mstar0): 𝓜*(0,0) = 1 + J/θ and ∂_a∂_b 𝓜*(0,0) = θI₂ + 1/2 + J/(3θ)
    (`Mstar_zero_smd`, `deriv_deriv_Mstar_zero_smd`).

  Derivatives of φ are taken under the integral sign: ψ_n(ς) := ∫_0^1 x^n e^{−ςx} dx has
  ψ_n' = −ψ_{n+1} (`hasDerivAt_psi_smd`), so φ = ψ_0, φ' = −ψ_1, φ'' = ψ_2 and
  φ''(0) = ∫_0^1 x² dx = 1/3. The mixed derivative is computed as in the paper:
  ∂_b 𝓜*(a,0) = aθI₂φ(a) − e^{−a}/2 + (J/θ)φ'(a), then differentiated at a = 0.
  For θ = 0 both sides of the last two identities use Lean's J/0 = 0 consistently.
-/
import ZetaGap.Paper1.S5MstarDefs

open Complex MeasureTheory

namespace ZetaGap.Paper1

/-- ψ_n(ς) := ∫_0^1 x^n e^{−ςx} dx. -/
noncomputable def psi_smd (n : ℕ) (ς : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (x : ℂ) ^ n * cexp (-(ς * x))

/-- ψ_n' = −ψ_{n+1}, by differentiation under the integral sign. -/
theorem hasDerivAt_psi_smd (n : ℕ) (ς₀ : ℂ) :
    HasDerivAt (psi_smd n) (-psi_smd (n + 1) ς₀) ς₀ := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun ς (x : ℝ) => (x : ℂ) ^ n * cexp (-(ς * x)))
    (F' := fun ς (x : ℝ) => (x : ℂ) ^ n * (cexp (-(ς * x)) * -(x : ℂ)))
    (x₀ := ς₀) (s := Metric.ball ς₀ 1) (bound := fun _ => Real.exp (‖ς₀‖ + 1))
    (Metric.ball_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun ς =>
      (Continuous.aestronglyMeasurable (by fun_prop)))
    ((Continuous.intervalIntegrable (by fun_prop) _ _))
    (Continuous.aestronglyMeasurable (by fun_prop))
    ?_ intervalIntegrable_const ?_
  · have h2 : (∫ x in (0 : ℝ)..1, (x : ℂ) ^ n * (cexp (-(ς₀ * x)) * -(x : ℂ)))
        = -psi_smd (n + 1) ς₀ := by
      rw [psi_smd, ← intervalIntegral.integral_neg]
      congr 1; funext x; ring
    rw [← h2]; exact key.2
  · refine Filter.Eventually.of_forall fun x hx ς hς => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : x ≤ 1 := hx.2
    have hς' : ‖ς‖ ≤ ‖ς₀‖ + 1 := by
      have := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hς)
      linarith
    have hxn : ‖(x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
    rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_exp]
    have he : Real.exp (-(ς * (x : ℂ))).re ≤ Real.exp (‖ς₀‖ + 1) := by
      apply Real.exp_le_exp.mpr
      calc (-(ς * (x : ℂ))).re ≤ ‖-(ς * (x : ℂ))‖ := Complex.re_le_norm _
        _ = ‖ς‖ * ‖(x : ℂ)‖ := by rw [norm_neg, norm_mul]
        _ ≤ (‖ς₀‖ + 1) * 1 := by
          apply mul_le_mul hς' hxn (norm_nonneg _); positivity
        _ = ‖ς₀‖ + 1 := mul_one _
    calc ‖(x : ℂ)‖ ^ n * (Real.exp (-(ς * (x : ℂ))).re * ‖(x : ℂ)‖)
        ≤ 1 * (Real.exp (‖ς₀‖ + 1) * 1) := by
          apply mul_le_mul (pow_le_one₀ (norm_nonneg _) hxn)
            (mul_le_mul he hxn (norm_nonneg _) (Real.exp_pos _).le) (by positivity) zero_le_one
      _ = Real.exp (‖ς₀‖ + 1) := by ring
  · refine Filter.Eventually.of_forall fun x _ ς _ => ?_
    exact (((hasDerivAt_mul_const (x : ℂ)).neg).cexp).const_mul _


theorem phiMstar_eq_psi_smd : phiMstar = psi_smd 0 := by
  funext ς; simp [phiMstar, psi_smd]

/-- φ(ς) = ∫_0^1 e^{−ςx} dx is entire. -/
theorem differentiable_phiMstar_smd : Differentiable ℂ phiMstar := by
  rw [phiMstar_eq_psi_smd]; exact fun ς => (hasDerivAt_psi_smd 0 ς).differentiableAt

/-- φ(ς) = (1 − e^{−ς})/ς for ς ≠ 0. -/
theorem phiMstar_eq_smd {ς : ℂ} (h : ς ≠ 0) : phiMstar ς = (1 - cexp (-ς)) / ς := by
  have h' : -ς ≠ 0 := neg_ne_zero.mpr h
  have := integral_exp_mul_complex (a := 0) (b := 1) h'
  simp only [phiMstar, neg_mul_eq_neg_mul]
  rw [this]
  push_cast
  rw [mul_one, mul_zero, Complex.exp_zero]
  field_simp
  ring

theorem phiMstar_zero_smd : phiMstar 0 = 1 := by simp [phiMstar]

theorem deriv_phiMstar_smd : deriv phiMstar = fun ς => -psi_smd 1 ς := by
  funext ς; rw [phiMstar_eq_psi_smd]; exact (hasDerivAt_psi_smd 0 ς).deriv

theorem hasDerivAt_deriv_phiMstar_smd (ς : ℂ) :
    HasDerivAt (deriv phiMstar) (psi_smd 2 ς) ς := by
  rw [deriv_phiMstar_smd]
  have := (hasDerivAt_psi_smd 1 ς).neg
  rw [neg_neg] at this
  exact this

theorem psi_two_zero_smd : psi_smd 2 0 = 1 / 3 := by
  simp only [psi_smd, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  have : (∫ x in (0 : ℝ)..1, ((x : ℂ)) ^ 2) = ((∫ x in (0 : ℝ)..1, x ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]; push_cast; rfl
  rw [this, integral_pow]; push_cast; norm_num

/-- 𝓜*(a,b) is entire in (a,b) (line 1739). -/
theorem differentiable_Mstar_smd (θ : ℝ) (P : Polynomial ℝ) :
    Differentiable ℂ (fun p : ℂ × ℂ => Mstar θ P p.1 p.2) := by
  have hφ := differentiable_phiMstar_smd
  unfold Mstar
  fun_prop

/-- (eq:Mstar0), first part: 𝓜*(0,0) = 1 + J/θ. -/
theorem Mstar_zero_smd (θ : ℝ) (P : Polynomial ℝ) : Mstar θ P 0 0 = 1 + JMstar P / θ := by
  simp [Mstar, phiMstar_zero_smd]


/-- f(a,b) = ab θ² I₂ + (a+b) θ ∫PP' + J. -/
theorem fMstar_eq_smd (θ : ℝ) (P : Polynomial ℝ) (a b : ℂ) :
    fMstar θ P a b = a * b * (θ : ℂ) ^ 2 * (I2Mstar P : ℂ) +
      (a + b) * θ * ((∫ x in (0 : ℝ)..1, P.eval x * P.derivative.eval x : ℝ) : ℂ) +
      (JMstar P : ℂ) := by
  have hc1 : Continuous fun x : ℝ => ((P.eval x ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (P.continuous.pow 2)
  have hc2 : Continuous fun x : ℝ => ((P.eval x * P.derivative.eval x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (P.continuous.mul P.derivative.continuous)
  have hc3 : Continuous fun x : ℝ => ((P.derivative.eval x ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (P.derivative.continuous.pow 2)
  calc fMstar θ P a b
      = ∫ x in (0 : ℝ)..1, ((a * b * (θ : ℂ) ^ 2) * ((P.eval x ^ 2 : ℝ) : ℂ) +
          ((a + b) * θ) * ((P.eval x * P.derivative.eval x : ℝ) : ℂ)) +
          ((P.derivative.eval x ^ 2 : ℝ) : ℂ) := by
        unfold fMstar; congr 1; funext x; push_cast; ring
    _ = _ := by
        rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
          intervalIntegral.integral_ofReal, I2Mstar, JMstar]
        · exact (continuous_const.mul hc1).intervalIntegrable _ _
        · exact (continuous_const.mul hc2).intervalIntegrable _ _
        · exact ((continuous_const.mul hc1).add (continuous_const.mul hc2)).intervalIntegrable _ _
        · exact hc3.intervalIntegrable _ _

/-- ∫_0^1 P P' = 1/2 for P(0) = 0, P(1) = 1. -/
theorem integral_PP_smd {P : Polynomial ℝ} (hP : AdmissibleP P) :
    (∫ x in (0 : ℝ)..1, P.eval x * P.derivative.eval x) = 1 / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => P.eval x ^ 2 / 2)]
  · simp [hP.1, hP.2]
  · intro x _
    have h1 : HasDerivAt (fun x => P.eval x ^ 2 / 2)
        (↑2 * Polynomial.eval x P ^ (2 - 1) * Polynomial.eval x (Polynomial.derivative P) / 2) x :=
      ((P.hasDerivAt x).pow 2).div_const 2
    exact h1.congr_deriv (by norm_num; ring)
  · exact (P.continuous.mul P.derivative.continuous).intervalIntegrable _ _

/-- For a + b ≠ 0 the closed form agrees with the paper's definition
    𝓜*(a,b) = (f(a,b) − e^{−(a+b)} f(−a,−b)) / (θ(a+b)) (lines 1732-1745). -/
theorem Mstar_eq_div_smd {θ : ℝ} (hθ : θ ≠ 0) {P : Polynomial ℝ} (hP : AdmissibleP P) {a b : ℂ}
    (hab : a + b ≠ 0) :
    Mstar θ P a b = (fMstar θ P a b - cexp (-(a + b)) * fMstar θ P (-a) (-b)) / (θ * (a + b)) := by
  have hθ' : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  rw [fMstar_eq_smd, fMstar_eq_smd, integral_PP_smd hP, Mstar, phiMstar_eq_smd hab]
  push_cast
  field_simp
  ring

/-- ∂_b 𝓜*(a,b) at b = 0. -/
theorem hasDerivAt_Mstar_b_smd (θ : ℝ) (P : Polynomial ℝ) (a : ℂ) :
    HasDerivAt (fun b => Mstar θ P a b)
      (a * θ * I2Mstar P * phiMstar a - cexp (-a) / 2 + JMstar P / θ * deriv phiMstar a) 0 := by
  have hφ : HasDerivAt (fun b => phiMstar (a + b)) (deriv phiMstar a) 0 := by
    have := HasDerivAt.comp_const_add a 0 (differentiable_phiMstar_smd (a + 0)).hasDerivAt
    simpa using this
  have he : HasDerivAt (fun b : ℂ => cexp (-(a + b))) (cexp (-(a + 0)) * (-1)) 0 :=
    ((hasDerivAt_id' (0 : ℂ)).const_add a).neg.cexp
  have := (((((hasDerivAt_id' (0 : ℂ)).const_mul a).mul_const (θ : ℂ)).mul_const
    (I2Mstar P : ℂ)).mul hφ).add ((he.const_add 1).div_const 2) |>.add
    (hφ.const_mul ((JMstar P : ℂ) / θ))
  have h2 : HasDerivAt (fun b => Mstar θ P a b)
      (a * 1 * ↑θ * ↑(I2Mstar P) * phiMstar (a + 0) + a * 0 * ↑θ * ↑(I2Mstar P) * deriv phiMstar a +
        cexp (-(a + 0)) * -1 / 2 + ↑(JMstar P) / ↑θ * deriv phiMstar a) 0 := this
  exact h2.congr_deriv (by simp; ring)

/-- (eq:Mstar0), second part: ∂_a∂_b 𝓜*(0,0) = θI₂ + 1/2 + J/(3θ). -/
theorem deriv_deriv_Mstar_zero_smd (θ : ℝ) (P : Polynomial ℝ) :
    deriv (fun a => deriv (fun b => Mstar θ P a b) 0) 0 =
      θ * I2Mstar P + 1 / 2 + JMstar P / (3 * θ) := by
  have hg : (fun a => deriv (fun b => Mstar θ P a b) 0) = fun a =>
      a * θ * I2Mstar P * phiMstar a - cexp (-a) / 2 + JMstar P / θ * deriv phiMstar a :=
    funext fun a => (hasDerivAt_Mstar_b_smd θ P a).deriv
  rw [hg]
  have := (((((hasDerivAt_id' (0 : ℂ)).mul_const (θ : ℂ)).mul_const (I2Mstar P : ℂ)).mul
    (differentiable_phiMstar_smd 0).hasDerivAt).sub
    (((hasDerivAt_id' (0 : ℂ)).neg.cexp).div_const 2)).add
    ((hasDerivAt_deriv_phiMstar_smd 0).const_mul ((JMstar P : ℂ) / θ))
  have h2 : HasDerivAt (fun a =>
      a * θ * I2Mstar P * phiMstar a - cexp (-a) / 2 + JMstar P / θ * deriv phiMstar a)
      (1 * ↑θ * ↑(I2Mstar P) * phiMstar 0 + 0 * ↑θ * ↑(I2Mstar P) * deriv phiMstar 0 -
        cexp (-(0 : ℂ)) * -1 / 2 + ↑(JMstar P) / ↑θ * psi_smd 2 0) 0 := this
  rw [h2.deriv, phiMstar_zero_smd, psi_two_zero_smd]
  simp; ring

end ZetaGap.Paper1
