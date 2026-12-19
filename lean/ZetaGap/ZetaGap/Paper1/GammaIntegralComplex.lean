/-
  ZetaGap/Paper1/GammaIntegralComplex.lean -- Euler's integral with a complex
  scale (milestone M4b, a reusable analytic lemma):

      ∫_0^∞ t^{a−1} e^{−ct} dt = Γ(a) c^{−a}      (Re a > 0, Re c > 0),

  with the principal branch of c^{−a}. Mathlib has the case of a positive real
  scale (`Complex.integral_cpow_mul_exp_neg_mul_Ioi`); the complex case follows
  by the identity theorem: both sides are holomorphic in c on the half-plane
  Re c > 0 (differentiation under the integral sign on the left) and agree on
  the positive real axis. Section 3 of paper 1 uses it with c = ε − 2πi
  (line 571, "integrating in r first gives … Γ(z−s)(ε−2πi)^{s−z}").

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition).
-/
import Mathlib
import ZetaGap.Prelude.RealIrreducible

open Complex MeasureTheory Filter Topology Set Metric

namespace ZetaGap.Paper1

/-- ‖t^{a−1} e^{−ct}‖ = t^{Re a − 1} e^{−Re c · t} for t > 0. -/
theorem norm_cpow_mul_exp_neg_mul {a c : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (a - 1) * Complex.exp (-(c * t))‖ = t ^ (a.re - 1) * Real.exp (-(c.re * t)) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  congr 2 <;> simp [Complex.mul_re]

/-- t^{x−1} e^{−μt} is integrable on (0, ∞) for x > 0, μ > 0 (the real Gamma integral, scaled). -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi' {x μ : ℝ} (hx : 0 < x) (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ => t ^ (x - 1) * Real.exp (-(μ * t))) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent hx
  have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => Real.exp (-t) * t ^ (x - 1)) 0 hμ).mpr
    (by simpa using h)
  have h3 : IntegrableOn (fun t : ℝ => μ ^ (1 - x) * (Real.exp (-(μ * t)) * (μ * t) ^ (x - 1)))
      (Ioi 0) := h2.const_mul (μ ^ (1 - x))
  refine IntegrableOn.congr_fun h3 (fun t ht => ?_) measurableSet_Ioi
  have ht : 0 < t := ht
  rw [Real.mul_rpow hμ.le ht.le]
  have h1 : μ ^ (1 - x) * μ ^ (x - 1) = 1 := by
    rw [← Real.rpow_add hμ, show (1 - x) + (x - 1) = 0 by ring, Real.rpow_zero]
  linear_combination (Real.exp (-(μ * t)) * t ^ (x - 1)) * h1

/-- **Integrability of Euler's integrand with a complex scale**: t^{a−1} e^{−ct} is integrable
    on (0, ∞) for Re a > 0, Re c > 0. -/
theorem integrableOn_cpow_mul_exp_neg_mul_Ioi {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * Complex.exp (-(c * t))) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * Complex.exp (-(c * t))) (Ioi 0) := by
    intro t ht
    have ht : 0 < t := ht
    apply ContinuousAt.continuousWithinAt
    exact (Complex.continuousAt_ofReal_cpow_const t (a - 1) (Or.inr ht.ne')).mul (by fun_prop)
  refine (integrableOn_rpow_mul_exp_neg_mul_Ioi' ha hc).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun t ht => le_of_eq (norm_cpow_mul_exp_neg_mul ht)

/-- The left side as a function of c. -/
noncomputable def eulerInt (a : ℂ) (c : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * Complex.exp (-(c * t))

/-- Euler's integral is holomorphic in the scale c on Re c > 0. -/
theorem differentiableOn_eulerInt {a : ℂ} (ha : 0 < a.re) :
    DifferentiableOn ℂ (eulerInt a) {c : ℂ | 0 < c.re} := by
  intro c₀ hc₀
  have hc₀ : 0 < c₀.re := hc₀
  apply DifferentiableAt.differentiableWithinAt
  set δ : ℝ := c₀.re / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hball : ∀ c ∈ ball c₀ δ, δ ≤ c.re := by
    intro c hc
    rw [mem_ball, Complex.dist_eq] at hc
    have := Complex.abs_re_le_norm (c - c₀)
    rw [Complex.sub_re] at this
    have := (abs_le.mp this).1
    linarith
  have hmeas : ∀ c : ℂ, AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (a - 1) * Complex.exp (-(c * t)))
      (volume.restrict (Ioi 0)) := by
    intro c
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht : 0 < t := ht
    apply ContinuousAt.continuousWithinAt
    exact (Complex.continuousAt_ofReal_cpow_const t (a - 1) (Or.inr ht.ne')).mul (by fun_prop)
  have hmeas' : AEStronglyMeasurable
      (fun t : ℝ => (t : ℂ) ^ (a - 1) * (Complex.exp (-(c₀ * t)) * -(1 * (t : ℂ))))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht : 0 < t := ht
    apply ContinuousAt.continuousWithinAt
    exact (Complex.continuousAt_ofReal_cpow_const t (a - 1) (Or.inr ht.ne')).mul (by fun_prop)
  have hbound : IntegrableOn (fun t : ℝ => t ^ (a.re + 1 - 1) * Real.exp (-(δ * t))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi' (by linarith) hδ0
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun c (t : ℝ) => (t : ℂ) ^ (a - 1) * Complex.exp (-(c * t)))
    (F' := fun c (t : ℝ) => (t : ℂ) ^ (a - 1) * (Complex.exp (-(c * t)) * -(1 * (t : ℂ))))
    (x₀ := c₀) (bound := fun t : ℝ => t ^ (a.re + 1 - 1) * Real.exp (-(δ * t)))
    (ball_mem_nhds c₀ hδ0) (Eventually.of_forall hmeas)
    (integrableOn_cpow_mul_exp_neg_mul_Ioi ha hc₀) hmeas' ?_ hbound ?_
  · exact key.2.differentiableAt
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht c hc => ?_
    have ht : 0 < t := ht
    have hre := hball c hc
    rw [norm_mul, norm_mul, norm_neg, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    have hre' : (-(c * (t : ℂ))).re = -(c.re * t) := by simp [Complex.mul_re]
    rw [hre', Complex.sub_re, Complex.one_re]
    have e : t ^ (a.re - 1) * (Real.exp (-(c.re * t)) * t) = t ^ (a.re + 1 - 1) * Real.exp (-(c.re * t)) := by
      rw [show a.re + 1 - 1 = (a.re - 1) + 1 by ring, Real.rpow_add ht, Real.rpow_one]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith
  · refine Eventually.of_forall fun t c _ => ?_
    exact ((((hasDerivAt_id' c).mul_const (t : ℂ)).neg).cexp).const_mul _

/-- Γ(a) c^{−a} is holomorphic in c on Re c > 0. -/
theorem differentiableOn_Gamma_mul_cpow_neg (a : ℂ) :
    DifferentiableOn ℂ (fun c : ℂ => Complex.Gamma a * c ^ (-a)) {c : ℂ | 0 < c.re} := by
  intro c hc
  have hc : 0 < c.re := hc
  apply DifferentiableAt.differentiableWithinAt
  exact ((hasDerivAt_id' c).cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hc))).differentiableAt.const_mul _

/-- Agreement on the positive real axis (Mathlib's `integral_cpow_mul_exp_neg_mul_Ioi`). -/
theorem eulerInt_ofReal {a : ℂ} (ha : 0 < a.re) {r : ℝ} (hr : 0 < r) :
    eulerInt a r = Complex.Gamma a * (r : ℂ) ^ (-a) := by
  unfold eulerInt
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr, mul_comm]
  congr 1
  rw [one_div, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm), Complex.cpow_neg]

/-- The sequence 1 + 1/(n+1) tends to 1 within ℂ \ {1}. -/
theorem tendsto_one_add_inv_nhdsWithin :
    Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
    have h' := (Complex.continuous_ofReal.tendsto (1 + 0)).comp h
    rw [add_zero, Complex.ofReal_one] at h'
    exact h'
  · refine Eventually.of_forall fun n => ?_
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    have h' : (1 + 1 / ((n : ℝ) + 1)) = 1 := by exact_mod_cast h
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- **Euler's integral with a complex scale**: for Re a > 0 and Re c > 0,
    ∫_0^∞ t^{a−1} e^{−ct} dt = Γ(a) c^{−a} (principal branch). -/
theorem integral_cpow_mul_exp_neg_mul_Ioi_complex {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * Complex.exp (-(c * t)) = Complex.Gamma a * c ^ (-a) := by
  have hU : IsOpen {c : ℂ | 0 < c.re} := isOpen_lt continuous_const Complex.continuous_re
  have hF := (differentiableOn_eulerInt ha).analyticOnNhd hU
  have hG := (differentiableOn_Gamma_mul_cpow_neg a).analyticOnNhd hU
  have hconn : IsPreconnected {c : ℂ | 0 < c.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ {c : ℂ | 0 < c.re} := by simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), eulerInt a z = Complex.Gamma a * z ^ (-a) := by
    apply tendsto_one_add_inv_nhdsWithin.frequently
    apply Eventually.frequently
    refine Eventually.of_forall fun n => ?_
    exact eulerInt_ofReal ha (by positivity)
  have := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hF hG hconn h1 hfreq
  exact this hc

end ZetaGap.Paper1
