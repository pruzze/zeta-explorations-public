/-
  ZetaGap/Paper1/SmoothedFourier.lean -- the Fourier transform of a
  Gaussian-smoothed indicator and condition (H') for W_in and W_out
  (proof of Corollary 6.3, lines 1990-1994 and 2010-2013):

    Ŵ_in(u) = (1 − erfc(δ_σ/σ))^{-1} 1̂_{[−T−δ_σ, T+δ_σ]}(u) e^{−σ²u²/4},
    Ŵ_out(u) = b' 1̂_{S''}(u) e^{−(2σ)²u²/4},  |1̂_{S''}| ≤ σ/π,

  with 1̂_I(u) := (2π)^{-1} ∫_I e^{−ivu} dv, giving (H') with h = 0,
  β_w ≤ 2(T+1)/π, σ₂ = σ for W_in and β_w = b'σ/π, σ₂ = 2σ for W_out.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.
-/
import ZetaGap.Paper1.Smoothed

open MeasureTheory intervalIntegral Complex Set

namespace ZetaGap.Paper1

/-! ## The Fourier transform of the Gaussian: ∫ G_s(x) e^{−ixu} dx = e^{−s²u²/4} -/

theorem integral_Gauss_mul_exp {s : ℝ} (hs : 0 < s) (u : ℝ) :
    ∫ x : ℝ, Gauss s x * exp (-(I * x * u)) = exp (-(s ^ 2 * u ^ 2 / 4)) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hb : 0 < (1 / (s : ℂ) ^ 2).re := by
    rw [show (1 / (s : ℂ) ^ 2) = ((1 / s ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    positivity
  have key := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (u * s ^ 2 / 2)
  have hpt : ∀ x : ℝ, Gauss s x * exp (-(I * x * u))
      = (((s : ℂ) * (Real.sqrt Real.pi : ℂ))⁻¹ * exp (-(s ^ 2 * u ^ 2 / 4))) *
          exp (-(1 / (s : ℂ) ^ 2) * ((x : ℂ) + ((u * s ^ 2 / 2 : ℝ) : ℂ) * I) ^ 2) := by
    intro x
    unfold Gauss
    simp only [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, key]
  have hcpow : ((Real.pi : ℂ) / (1 / (s : ℂ) ^ 2)) ^ (1 / 2 : ℂ)
      = (s : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    have h1 : (Real.pi : ℂ) / (1 / (s : ℂ) ^ 2) = ((Real.pi * s ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp
    have h2 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [h1, ← h2, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hs.le]
    push_cast
    ring
  rw [hcpow]
  have hsπ : (s : ℂ) * (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    apply mul_ne_zero hs'
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-! ## Fubini for the smoothed indicator -/

/-- The integrand (τ, v) ↦ G_s(τ − v) e^{−iτu} on ℝ × (a, b] is integrable. -/
theorem integrable_smoothFourier_kernel {s : ℝ} (hs : 0 < s) (a b u : ℝ) :
    Integrable (Function.uncurry fun (τ v : ℝ) => Gauss s (τ - v) * exp (-(I * τ * u)))
      (volume.prod (volume.restrict (Ioc a b))) := by
  have hcont : Continuous
      (Function.uncurry fun (τ v : ℝ) => Gauss s (τ - v) * exp (-(I * τ * u))) := by
    unfold Gauss Function.uncurry; fun_prop
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  have hnorm : ∀ τ v : ℝ, ‖Gauss s (τ - v) * exp (-(I * τ * u))‖ = gaussR s (τ - v) := by
    intro τ v
    rw [norm_mul, Complex.norm_exp]
    have h1 : (-(I * τ * u)).re = 0 := by simp
    rw [h1, Real.exp_zero, mul_one]
    have h2 : (τ : ℂ) - v = (((τ - v : ℝ) : ℂ) + (0 : ℝ) * I) := by push_cast; ring
    rw [h2, norm_Gauss hs, sq, zero_mul, zero_div, Real.exp_zero, one_mul]
  constructor
  · apply Filter.Eventually.of_forall
    intro v
    refine Integrable.mono' ((integrable_gaussR hs).comp_sub_right v) ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold Gauss; fun_prop
    · exact Filter.Eventually.of_forall fun τ => (hnorm τ v).le
  · have h1 : ∀ v : ℝ, ∫ τ : ℝ, ‖Gauss s (τ - v) * exp (-(I * τ * u))‖ = 1 := by
      intro v
      simp_rw [hnorm]
      rw [MeasureTheory.integral_sub_right_eq_self (gaussR s) v, integral_gaussR hs]
    change Integrable (fun v : ℝ => ∫ τ : ℝ, ‖Gauss s (τ - v) * exp (-(I * τ * u))‖)
      (volume.restrict (Ioc a b))
    simp_rw [h1]
    exact integrableOn_const measure_Ioc_lt_top.ne

/-- Ŵ for the smoothed indicator: fourierHat (smoothC s a b) u
    = (2π)^{-1} e^{−s²u²/4} ∫_a^b e^{−ivu} dv (lines 1990-1993). -/
theorem fourierHat_smoothC {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    fourierHat (smoothC s a b) u
      = (2 * Real.pi)⁻¹ * (exp (-(s ^ 2 * u ^ 2 / 4)) * ∫ v in a..b, exp (-(I * v * u))) := by
  unfold fourierHat smoothC
  congr 1
  have hpt : ∀ τ : ℝ, (∫ v in a..b, Gauss s (τ - v)) * exp (-(I * τ * u))
      = ∫ v in Ioc a b, Gauss s (τ - v) * exp (-(I * τ * u)) := by
    intro τ
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_mul_const]
  simp_rw [hpt]
  rw [MeasureTheory.integral_integral_swap (integrable_smoothFourier_kernel hs a b u)]
  have hin : ∀ v : ℝ, ∫ τ : ℝ, Gauss s (τ - v) * exp (-(I * τ * u))
      = exp (-(s ^ 2 * u ^ 2 / 4)) * exp (-(I * v * u)) := by
    intro v
    have h1 : ∀ τ : ℝ, Gauss s (τ - v) * exp (-(I * τ * u))
        = (Gauss s ((τ - v : ℝ)) * exp (-(I * ((τ - v : ℝ) : ℂ) * u))) * exp (-(I * v * u)) := by
      intro τ
      push_cast
      rw [mul_assoc (Gauss s ((τ : ℂ) - v)), ← Complex.exp_add]
      congr 2
      ring
    simp_rw [h1]
    rw [MeasureTheory.integral_mul_const,
      MeasureTheory.integral_sub_right_eq_self (fun x : ℝ => Gauss s x * exp (-(I * x * u))) v,
      integral_Gauss_mul_exp hs]
  simp_rw [hin]
  rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hab]

/-- |∫_a^b e^{−ivu} dv| ≤ b − a. -/
theorem norm_integral_exp_le {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ‖∫ v in a..b, exp (-(I * v * u))‖ ≤ b - a := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
    (f := fun v : ℝ => exp (-(I * v * u))) ?_
  · rwa [one_mul, abs_of_nonneg (by linarith)] at h
  · intro v _
    rw [Complex.norm_exp]
    have : (-(I * v * u)).re = 0 := by simp
    rw [this, Real.exp_zero]

/-- **(H') for the smoothed indicator**: |ŵ(u)| ≤ (2π)^{-1}(b − a) e^{−s²u²/4}. -/
theorem norm_fourierHat_smoothC_le {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ‖fourierHat (smoothC s a b) u‖
      ≤ (2 * Real.pi)⁻¹ * (b - a) * Real.exp (-(s ^ 2 * u ^ 2 / 4)) := by
  rw [fourierHat_smoothC hs hab u, norm_mul, norm_mul, Complex.norm_exp]
  have hre : (-((s : ℂ) ^ 2 * (u : ℂ) ^ 2 / 4)).re = -(s ^ 2 * u ^ 2 / 4) := by
    rw [show -((s : ℂ) ^ 2 * (u : ℂ) ^ 2 / 4) = ((-(s ^ 2 * u ^ 2 / 4) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [hre]
  have h2π : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2π]
  have := norm_integral_exp_le hab u
  have hexp := Real.exp_pos (-(s ^ 2 * u ^ 2 / 4))
  have h1 : (2 * Real.pi)⁻¹ * (Real.exp (-(s ^ 2 * u ^ 2 / 4)) * ‖∫ v in a..b, exp (-(I * v * u))‖)
      ≤ (2 * Real.pi)⁻¹ * (Real.exp (-(s ^ 2 * u ^ 2 / 4)) * (b - a)) := by gcongr
  linarith [show (2 * Real.pi)⁻¹ * (Real.exp (-(s ^ 2 * u ^ 2 / 4)) * (b - a))
      = (2 * Real.pi)⁻¹ * (b - a) * Real.exp (-(s ^ 2 * u ^ 2 / 4)) by ring]

/-! ## Linearity of ŵ -/

/-- The restriction of `smoothC` to ℝ times a unimodular factor is integrable. -/
theorem integrable_smoothC_mul_exp {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    Integrable (fun τ : ℝ => smoothC s a b τ * exp (-(I * τ * u))) := by
  have hint : Integrable (smooth s a b) := integrable_intervalConv (integrable_gaussR hs) hab
  refine Integrable.mono' hint ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hc : Continuous (fun τ : ℝ => smoothC s a b τ) :=
      (differentiable_smoothC hs a b).continuous.comp Complex.continuous_ofReal
    fun_prop
  · apply Filter.Eventually.of_forall
    intro τ
    rw [norm_mul, Complex.norm_exp]
    have : (-(I * τ * u)).re = 0 := by simp
    rw [this, Real.exp_zero, mul_one, smoothC_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (smooth_nonneg hs.le hab τ)]

theorem fourierHat_const_mul (c : ℂ) (F : ℂ → ℂ) (u : ℝ) :
    fourierHat (fun z => c * F z) u = c * fourierHat F u := by
  unfold fourierHat
  simp_rw [mul_assoc]
  rw [MeasureTheory.integral_const_mul]
  ring

theorem fourierHat_add {F G : ℂ → ℂ} (u : ℝ)
    (hF : Integrable (fun τ : ℝ => F τ * exp (-(I * τ * u))))
    (hG : Integrable (fun τ : ℝ => G τ * exp (-(I * τ * u)))) :
    fourierHat (fun z => F z + G z) u = fourierHat F u + fourierHat G u := by
  unfold fourierHat
  simp_rw [add_mul]
  rw [MeasureTheory.integral_add hF hG]
  ring

end ZetaGap.Paper1
