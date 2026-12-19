/-
  ZetaGap/Paper1/KernelReal.lean -- Proposition 3.4(a) of paper 1 (milestone M4c;
  lines 589-596, proof lines 607-617): with a(u) := 1 − e^{−u} and H(u) := e^{−u/2} ŵ(u),

      W_+(r) = ∫_ℝ e(r a(u)) H(u) du      (r > 0), absolutely convergent,

  together with the integrability of H (line 591-592: |H(u)| ≪ (1+T)^4 e^{|u|/2} D_σ(u)).

  Route (the paper's): on Re s = 1/2, V_+(r) = (2π)^{-1} ∫ Γ(s)(2πir)^{−s} w(τ) dτ. For
  η > 0 the complex Euler integral (M4b, `integral_cpow_mul_exp_neg_mul_Ioi_complex`)
  gives Γ(s)(η+2πir)^{−s} = ∫_0^∞ e^{−(η+2πir)v} v^{s−1} dv; Fubini and the substitution
  v = e^{−u} (Mathlib's `integral_image_eq_integral_abs_deriv_smul`) turn the regularised
  integral into ∫ e^{−(η+2πir)e^{−u}} H(u) du; η → 0+ is dominated convergence on both
  sides (|Γ(1/2+iτ)| e^{π|τ|/2} ≤ (2π)^{1/2} and |(η+2πir)^{−s}| ≤ (2πr)^{−1/2} e^{π|τ|/2}
  on the left, |H| ∈ L¹ on the right). Multiplying by e(r) gives (a).

  Proposition 3.4(b) is in `KernelRealB.lean`.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.WeightFourierBounds
import ZetaGap.Paper1.KernelRatioBound

open Complex MeasureTheory Set Filter Topology

namespace ZetaGap.Paper1

/-! ## a(u), H(u) and the integrability of H (lines 589-592) -/

/-- a(u) := 1 − e^{−u} (line 589). -/
noncomputable def aFun (u : ℝ) : ℝ := 1 - Real.exp (-u)

/-- H(u) := e^{−u/2} ŵ(u) (line 590). -/
noncomputable def Hker (σ T : ℝ) (u : ℝ) : ℂ := ((Real.exp (-u / 2) : ℝ) : ℂ) * fourierHat (w σ T) u

/-- The Fourier integral of an integrable continuous real function is continuous. -/
theorem continuous_fourierR {C : ℝ → ℝ} (hC : Continuous C) (hint : Integrable fun τ => |C τ|) :
    Continuous (fourierR C) := by
  unfold fourierR
  apply Continuous.mul continuous_const
  apply continuous_of_dominated (bound := fun τ => |C τ|)
  · intro u
    exact (by fun_prop : Continuous fun τ : ℝ => (C τ : ℂ) * Complex.exp (-(I * τ * u))).aestronglyMeasurable
  · intro u
    refine Filter.Eventually.of_forall fun τ => ?_
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have : (-(I * τ * u)).re = 0 := by simp
    rw [this, Real.exp_zero, mul_one]
  · exact hint
  · exact Filter.Eventually.of_forall fun τ => by fun_prop

theorem continuous_fourierHat_w {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    Continuous (fourierHat (w σ T)) := by
  rw [fourierHat_eq_fourierR_wR]
  exact continuous_fourierR (continuous_wR σ T) (integrable_wR hσ0 hσ1 hT).abs

theorem continuous_Hker {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    Continuous (Hker σ T) := by
  unfold Hker
  have := continuous_fourierHat_w hσ0 hσ1 hT
  fun_prop

/-- e^{|u|/2} D_σ(u) ≤ e^{1/(2σ²)+1/(2σ)+1/8} exp(−(|u|−1/σ)²/(4(√2/σ)²)): the Gaussian
    envelope that makes H integrable (line 591-592, "so H is integrable"). -/
theorem exp_half_abs_mul_Dsigma_le {σ : ℝ} (hσ0 : 0 < σ) (u : ℝ) :
    Real.exp (|u| / 2) * Dsigma σ u ≤ Real.exp (1 / (2 * σ ^ 2) + 1 / (2 * σ) + 1 / 8) *
      Real.exp (-((|u| - 1 / σ) ^ 2) / (4 * (Real.sqrt 2 / σ) ^ 2)) := by
  unfold Dsigma
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : (Real.sqrt 2 / σ) ^ 2 = 2 / σ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  rw [hs]
  have hσ2 : 0 < σ ^ 2 := by positivity
  have h8 : 4 * (2 / σ ^ 2) = 8 / σ ^ 2 := by ring
  rw [h8]
  have hdiv : ∀ x : ℝ, -(x ^ 2) / (8 / σ ^ 2) = -(σ ^ 2 * x ^ 2 / 8) := by
    intro x; field_simp
  rw [hdiv]
  have hu0 := abs_nonneg u
  rcases le_or_gt |u| (1 / σ) with h | h
  · rw [max_eq_right (by linarith)]
    have h1 : (|u| - 1 / σ) ^ 2 ≤ (1 / σ) ^ 2 := by nlinarith
    have h2 : σ ^ 2 * (1 / σ) ^ 2 = 1 := by field_simp
    have h3 : |u| / 2 ≤ 1 / (2 * σ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : |u| * σ ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h hσ0.le
        rwa [one_div_mul_cancel hσ0.ne'] at this
      linarith
    have h4 : 0 ≤ 1 / (2 * σ ^ 2) := by positivity
    have h5 : σ ^ 2 * (|u| - 1 / σ) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · rw [max_eq_left (by linarith)]
    set x := |u| - 1 / σ with hx
    have hx0 : 0 ≤ x := by linarith
    have hu : |u| = x + 1 / σ := by rw [hx]; ring
    rw [hu]
    have hsq := sq_nonneg (σ * x - 2 / σ)
    have hσσ : σ * (2 / σ) = 2 := mul_div_cancel₀ _ hσ0.ne'
    have h4 : (2 / σ) ^ 2 = 4 / σ ^ 2 := by rw [div_pow]; norm_num
    have h5 : 1 / (2 * σ ^ 2) = (4 / σ ^ 2) / 8 := by field_simp; ring
    have e : (σ * x - 2 / σ) ^ 2 = σ ^ 2 * x ^ 2 - 2 * x * (σ * (2 / σ)) + (2 / σ) ^ 2 := by ring
    rw [e, hσσ, h4] at hsq
    have h6 : 1 / (2 * σ) = (1 / σ) / 2 := by ring
    linarith

theorem norm_Hker_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (u : ℝ) :
    ‖Hker σ T u‖ ≤ whatC * (1 + T) ^ 4 * (Real.exp (|u| / 2) * Dsigma σ u) := by
  unfold Hker
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := norm_fourierHat_w_le hσ0 hσ1 hT u
  have he : Real.exp (-u / 2) ≤ Real.exp (|u| / 2) :=
    Real.exp_le_exp.mpr (by linarith [neg_le_abs u])
  have hD : 0 ≤ Dsigma σ u := by unfold Dsigma; positivity
  have hC : 0 ≤ whatC * (1 + T) ^ 4 := mul_nonneg whatC_pos.le (by positivity)
  calc Real.exp (-u / 2) * ‖fourierHat (w σ T) u‖
      ≤ Real.exp (|u| / 2) * (whatC * (1 + T) ^ 4 * Dsigma σ u) :=
        mul_le_mul he h (norm_nonneg _) (Real.exp_pos _).le
    _ = whatC * (1 + T) ^ 4 * (Real.exp (|u| / 2) * Dsigma σ u) := by ring

/-- H is integrable (line 592). -/
theorem integrable_Hker {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    Integrable (Hker σ T) := by
  have hσ' : 0 < Real.sqrt 2 / σ := by positivity
  set K : ℝ := whatC * (1 + T) ^ 4 * Real.exp (1 / (2 * σ ^ 2) + 1 / (2 * σ) + 1 / 8) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (mul_nonneg whatC_pos.le (by positivity)) (Real.exp_pos _).le
  have henv := (integrable_envelope hσ' (1 / σ)).const_mul K
  refine henv.mono' (continuous_Hker hσ0 hσ1 hT).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  have h1 := norm_Hker_le hσ0 hσ1 hT u
  have h2 := exp_half_abs_mul_Dsigma_le hσ0 u
  have hC : 0 ≤ whatC * (1 + T) ^ 4 := mul_nonneg whatC_pos.le (by positivity)
  calc ‖Hker σ T u‖ ≤ whatC * (1 + T) ^ 4 * (Real.exp (|u| / 2) * Dsigma σ u) := h1
    _ ≤ whatC * (1 + T) ^ 4 * (Real.exp (1 / (2 * σ ^ 2) + 1 / (2 * σ) + 1 / 8) *
        Real.exp (-((|u| - 1 / σ) ^ 2) / (4 * (Real.sqrt 2 / σ) ^ 2))) :=
        mul_le_mul_of_nonneg_left h2 hC
    _ = K * Real.exp (-((|u| - 1 / σ) ^ 2) / (4 * (Real.sqrt 2 / σ) ^ 2)) := by rw [hK]; ring

/-! ## The substitution v = e^{−u} on (0, ∞) -/

/-- ∫_0^∞ g(v) dv = ∫_ℝ e^{−u} g(e^{−u}) du (for every g, as Bochner integrals). -/
theorem integral_Ioi_eq_integral_exp_neg (g : ℝ → ℂ) :
    ∫ v in Ioi (0 : ℝ), g v = ∫ u : ℝ, ((Real.exp (-u) : ℝ) : ℂ) * g (Real.exp (-u)) := by
  have hderiv : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-x) * (-1)) univ x := by
    intro x _
    exact ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => Real.exp (-u)) univ := by
    intro x _ y _ hxy
    have := Real.exp_injective hxy
    linarith
  have himg : (fun u : ℝ => Real.exp (-u)) '' univ = Ioi 0 := by
    rw [image_univ]
    ext v
    constructor
    · rintro ⟨u, rfl⟩; exact Real.exp_pos _
    · intro hv
      exact ⟨-Real.log v, by simp [Real.exp_log hv]⟩
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj g
  rw [himg, setIntegral_univ] at h
  rw [h]
  congr 1
  funext u
  rw [Complex.real_smul, mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _)]

/-! ## The regularised identity for η > 0 (lines 608-616) -/

/-- The point s = 1/2 + iτ, in the form used by `lineInt`. -/
theorem sLine_re (τ : ℝ) : (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I).re = 1 / 2 := by simp

/-- The double integrand (τ, v) ↦ w(τ) e^{(s−1) log v} e^{−cv}, s = 1/2+iτ. -/
noncomputable def Hdbl (σ T : ℝ) (c : ℂ) (τ v : ℝ) : ℂ :=
  ((wR σ T τ : ℝ) : ℂ) * Complex.exp (((((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) - 1) * (Real.log v : ℂ)) *
    Complex.exp (-(c * v))

theorem norm_Hdbl {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (c : ℂ) (τ : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖Hdbl σ T c τ v‖ = wR σ T τ * (v ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c.re * v))) := by
  unfold Hdbl
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wR_nonneg hσ0 hT τ),
    norm_exp_mul_log hv, Complex.norm_exp]
  have h1 : ((((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) - 1).re = 1 / 2 - 1 := by simp
  have h2 : (-(c * (v : ℂ))).re = -(c.re * v) := by simp
  rw [h1, h2, mul_assoc]

/-- Fubini's hypothesis for the double integral, for Re c > 0. -/
theorem integrable_Hdbl {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {c : ℂ}
    (hc : 0 < c.re) :
    Integrable (Function.uncurry (Hdbl σ T c)) (volume.prod (volume.restrict (Ioi 0))) := by
  have hμ : (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) =
      (volume.prod volume).restrict ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hf : Integrable (wR σ T) := integrable_wR hσ0 hσ1 hT
  have hg : IntegrableOn (fun v : ℝ => v ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c.re * v))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi' (by norm_num) hc
  have hfg : Integrable (fun p : ℝ × ℝ => wR σ T p.1 *
      (p.2 ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c.re * p.2)))) (volume.prod (volume.restrict (Ioi 0))) :=
    Integrable.mul_prod hf hg
  have hmeas : AEStronglyMeasurable (Function.uncurry (Hdbl σ T c))
      (volume.prod (volume.restrict (Ioi 0))) := by
    apply Measurable.aestronglyMeasurable
    unfold Hdbl Function.uncurry
    have hw : Measurable fun p : ℝ × ℝ => ((wR σ T p.1 : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.comp ((continuous_wR σ T).comp continuous_fst)).measurable
    fun_prop
  refine hfg.mono' hmeas ?_
  rw [hμ, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)]
  refine Filter.Eventually.of_forall fun p hp => le_of_eq ?_
  have hv : 0 < p.2 := hp.2
  exact norm_Hdbl hσ0 hT c p.1 hv

/-- The inner integral in v: ∫_0^∞ Hdbl(τ, v) dv = w(τ) Γ(s) c^{−s} (line 609-610). -/
theorem integral_Hdbl_v (σ T : ℝ) {c : ℂ} (hc : 0 < c.re) (τ : ℝ) :
    ∫ v in Ioi (0 : ℝ), Hdbl σ T c τ v =
      ((wR σ T τ : ℝ) : ℂ) * (Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) *
        c ^ (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I))) := by
  have hsre : 0 < (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I).re := by rw [sLine_re]; norm_num
  rw [← integral_cpow_mul_exp_neg_mul_Ioi_complex hsre hc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hv : 0 < v := hv
  simp only
  unfold Hdbl
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hv.ne'), ← Complex.ofReal_log hv.le,
    mul_comm ((Real.log v : ℝ) : ℂ)]
  ring

/-- The inner integral in τ: ∫ Hdbl(τ, v) dτ = e^{−cv} e^{−(1/2) log v} · 2π ŵ(−log v). -/
theorem integral_Hdbl_τ (σ T : ℝ) (c : ℂ) (v : ℝ) :
    ∫ τ : ℝ, Hdbl σ T c τ v =
      Complex.exp (-(c * v)) * Complex.exp (-(1 / 2 : ℂ) * (Real.log v : ℂ)) *
        ((2 * Real.pi : ℝ) : ℂ) * fourierHat (w σ T) (-Real.log v) := by
  rw [fourierHat_eq_fourierR_wR]
  unfold fourierR
  have hpt : ∀ τ : ℝ, Hdbl σ T c τ v =
      (Complex.exp (-(c * v)) * Complex.exp (-(1 / 2 : ℂ) * (Real.log v : ℂ))) *
        (((wR σ T τ : ℝ) : ℂ) * Complex.exp (-(I * τ * ((-Real.log v : ℝ) : ℂ)))) := by
    intro τ
    unfold Hdbl
    have he : Complex.exp (((((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) - 1) * (Real.log v : ℂ)) =
        Complex.exp (-(1 / 2 : ℂ) * (Real.log v : ℂ)) *
          Complex.exp (-(I * τ * ((-Real.log v : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he]; ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have h2π : ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  calc (Complex.exp (-(c * v)) * Complex.exp (-(1 / 2 : ℂ) * (Real.log v : ℂ))) *
        ∫ τ : ℝ, ((wR σ T τ : ℝ) : ℂ) * Complex.exp (-(I * τ * ((-Real.log v : ℝ) : ℂ)))
      = Complex.exp (-(c * v)) * Complex.exp (-(1 / 2 : ℂ) * (Real.log v : ℂ)) *
        (((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ)) *
        ∫ τ : ℝ, ((wR σ T τ : ℝ) : ℂ) * Complex.exp (-(I * τ * ((-Real.log v : ℝ) : ℂ))) := by
        rw [h2π, mul_one]
    _ = _ := by push_cast; ring

/-- The regularised V-integral: (2π)^{-1} ∫ Γ(s) c^{−s} w(τ) dτ on Re s = 1/2. -/
noncomputable def Vreg (σ T : ℝ) (c : ℂ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℝ) * ∫ τ : ℝ, Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) *
    c ^ (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)) * ((wR σ T τ : ℝ) : ℂ)

/-- **The regularised identity** (lines 608-616): for Re c > 0,
    (2π)^{-1} ∫ Γ(s) c^{−s} w(τ) dτ = ∫ e^{−c e^{−u}} H(u) du. -/
theorem Vreg_eq {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {c : ℂ} (hc : 0 < c.re) :
    Vreg σ T c = ∫ u : ℝ, Complex.exp (-(c * ((Real.exp (-u) : ℝ) : ℂ))) * Hker σ T u := by
  unfold Vreg
  have h1 : ∀ τ : ℝ, Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) *
      c ^ (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)) * ((wR σ T τ : ℝ) : ℂ) =
      ∫ v in Ioi (0 : ℝ), Hdbl σ T c τ v := by
    intro τ; rw [integral_Hdbl_v σ T hc τ]; ring
  simp_rw [h1]
  rw [integral_integral_swap (integrable_Hdbl hσ0 hσ1 hT hc)]
  have h2 : ∀ v ∈ Ioi (0 : ℝ), ∫ τ : ℝ, Hdbl σ T c τ v =
      ((2 * Real.pi : ℝ) : ℂ) * (Complex.exp (-(c * v)) *
        Complex.exp (-(1 / 2 : ℂ) * (Real.log v : ℂ)) * fourierHat (w σ T) (-Real.log v)) := by
    intro v _
    rw [integral_Hdbl_τ σ T c v]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul, ← mul_assoc]
  have h2π : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  rw [h2π, one_mul, integral_Ioi_eq_integral_exp_neg]
  congr 1
  funext u
  unfold Hker
  rw [Real.log_exp]
  have he : Complex.exp (-(1 / 2 : ℂ) * ((-u : ℝ) : ℂ)) = ((Real.exp (u / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have he2 : ((Real.exp (-u) : ℝ) : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) = ((Real.exp (-u / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [he, neg_neg]
  calc ((Real.exp (-u) : ℝ) : ℂ) * (Complex.exp (-(c * ((Real.exp (-u) : ℝ) : ℂ))) *
        ((Real.exp (u / 2) : ℝ) : ℂ) * fourierHat (w σ T) u)
      = Complex.exp (-(c * ((Real.exp (-u) : ℝ) : ℂ))) *
        ((((Real.exp (-u) : ℝ) : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ)) * fourierHat (w σ T) u) := by ring
    _ = _ := by rw [he2]

/-! ## The limit η → 0+ (lines 610-612, 616) -/

/-- |Γ(1/2+iτ)| e^{π|τ|/2} ≤ (2π)^{1/2} (line 537). -/
theorem norm_Gamma_half_mul_exp_half_le (τ : ℝ) :
    ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ * Real.exp (Real.pi * |τ| / 2) ≤
      Real.sqrt (2 * Real.pi) := by
  have hs : (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) = 1 / 2 + (τ : ℂ) * I := by push_cast; ring
  rw [hs]
  have h : ‖Complex.Gamma (1 / 2 + (τ : ℂ) * I)‖ ^ 2 * Real.exp (Real.pi * |τ|) ≤ 2 * Real.pi := by
    rcases le_or_gt 0 τ with h0 | h0
    · have := norm_Gamma_half_sq_mul_exp_le τ 1 (by simp)
      have e : Real.pi * |τ| = 1 * Real.pi * τ := by rw [abs_of_nonneg h0]; ring
      rw [e]; exact this
    · have := norm_Gamma_half_sq_mul_exp_le τ (-1) (by simp)
      have e : Real.pi * |τ| = -1 * Real.pi * τ := by rw [abs_of_neg h0]; ring
      rw [e]; exact this
  rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, ← Real.exp_natCast_mul]
  convert h using 3
  push_cast; ring

/-- The dominator for the left side: for Re c ≥ 0 and |c| ≥ 2πr,
    |Γ(s) c^{−s} w(τ)| ≤ (2π)^{1/2} (2πr)^{−1/2} w(τ). -/
theorem norm_Vreg_integrand_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) {r : ℝ} (hr : 0 < r) {c : ℂ}
    (hc0 : c ≠ 0) (hcre : 0 ≤ c.re) (hcn : 2 * Real.pi * r ≤ ‖c‖) (τ : ℝ) :
    ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) * c ^ (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)) *
        ((wR σ T τ : ℝ) : ℂ)‖ ≤
      Real.sqrt (2 * Real.pi) * (2 * Real.pi * r) ^ (-(1 / 2 : ℝ)) * wR σ T τ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wR_nonneg hσ0 hT τ),
    Complex.norm_cpow_of_ne_zero hc0]
  have hre : (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
  have him : (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)).im = -τ := by simp
  rw [hre, him]
  have h2πr : 0 < 2 * Real.pi * r := by positivity
  have hn : (‖c‖) ^ (-(1 / 2 : ℝ)) ≤ (2 * Real.pi * r) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos h2πr hcn (by norm_num)
  have harg : |Complex.arg c| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hcre
  have hexp : 1 / Real.exp (Complex.arg c * -τ) ≤ Real.exp (Real.pi * |τ| / 2) := by
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have : |Complex.arg c * τ| ≤ Real.pi / 2 * |τ| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right harg (abs_nonneg _)
    have := (abs_le.mp this).2
    linarith
  have hΓ := norm_Gamma_half_mul_exp_half_le τ
  have hw := wR_nonneg hσ0 hT τ
  have hΓ0 := norm_nonneg (Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I))
  have hrpow0 : 0 ≤ (2 * Real.pi * r) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h2πr.le _
  calc ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ *
        (‖c‖ ^ (-(1 / 2 : ℝ)) / Real.exp (Complex.arg c * -τ)) * wR σ T τ
      = (‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ * (1 / Real.exp (Complex.arg c * -τ))) *
        ‖c‖ ^ (-(1 / 2 : ℝ)) * wR σ T τ := by ring
    _ ≤ (‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ * Real.exp (Real.pi * |τ| / 2)) *
        (2 * Real.pi * r) ^ (-(1 / 2 : ℝ)) * wR σ T τ := by
        gcongr
    _ ≤ Real.sqrt (2 * Real.pi) * (2 * Real.pi * r) ^ (-(1 / 2 : ℝ)) * wR σ T τ := by
        gcongr

/-- c₀ := 2πir, as ((2πr : ℝ) : ℂ) · I. -/
noncomputable def cZero (r : ℝ) : ℂ := ((2 * Real.pi * r : ℝ) : ℂ) * I

theorem cZero_re (r : ℝ) : (cZero r).re = 0 := by simp [cZero]

theorem cZero_im (r : ℝ) : (cZero r).im = 2 * Real.pi * r := by simp [cZero]

theorem norm_cZero {r : ℝ} (hr : 0 < r) : ‖cZero r‖ = 2 * Real.pi * r := by
  unfold cZero
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem cZero_ne_zero {r : ℝ} (hr : 0 < r) : cZero r ≠ 0 := by
  intro h
  have := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_zero] at this
  rw [norm_cZero hr] at this
  have : (0 : ℝ) < 2 * Real.pi * r := by positivity
  linarith

theorem cZero_mem_slitPlane {r : ℝ} (hr : 0 < r) : cZero r ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  rw [cZero_im]
  positivity

theorem norm_add_cZero_ge {r : ℝ} (hr : 0 < r) (η : ℝ) : 2 * Real.pi * r ≤ ‖(η : ℂ) + cZero r‖ := by
  have := Complex.abs_im_le_norm ((η : ℂ) + cZero r)
  have him : ((η : ℂ) + cZero r).im = 2 * Real.pi * r := by simp [cZero]
  rw [him, abs_of_pos (by positivity)] at this
  exact this

theorem add_cZero_ne_zero {r : ℝ} (hr : 0 < r) (η : ℝ) : (η : ℂ) + cZero r ≠ 0 := by
  intro h
  have := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_zero] at this
  have h2 : (0 : ℝ) < 2 * Real.pi * r := by positivity
  linarith [norm_add_cZero_ge hr η]

theorem add_cZero_re (r η : ℝ) : ((η : ℂ) + cZero r).re = η := by simp [cZero]

/-- Γ(s)(2πir)^{−s} w(τ) is the V-integrand on Re s = 1/2:
    (2πir)^{−s} = e^{−πis/2}(2πr)^{−s} (principal branch, arg(2πir) = π/2). -/
theorem Vker_line_eq_cZero (σ T : ℝ) {r : ℝ} (hr : 0 < r) (τ : ℝ) :
    Vker σ T 1 r (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) =
      Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) * (cZero r) ^ (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)) *
        ((wR σ T τ : ℝ) : ℂ) := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I with hs
  unfold Vker
  have hw : wtilde σ T s = ((wR σ T τ : ℝ) : ℂ) := by
    rw [hs, show (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) = 1 / 2 + (τ : ℂ) * I by push_cast; ring,
      wtilde_half, w_eq_wR_ofReal]
  rw [hw]
  have hlog : Complex.log (cZero r) = (Real.log (2 * Real.pi * r) : ℂ) + Real.pi / 2 * I := by
    unfold cZero
    rw [Complex.log_ofReal_mul (by positivity) Complex.I_ne_zero, Complex.log_I]
  rw [Complex.cpow_def_of_ne_zero (cZero_ne_zero hr), hlog]
  have : Complex.exp (((-1 : ℝ) : ℂ) * Real.pi * I * s / 2) * Complex.exp (-s * (Real.log (2 * Real.pi * r) : ℂ)) =
      Complex.exp (((Real.log (2 * Real.pi * r) : ℂ) + Real.pi / 2 * I) * -s) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← this]
  ring

/-- V_+(r) = Vreg(2πir). -/
theorem V_eq_Vreg_cZero (σ T : ℝ) {r : ℝ} (hr : 0 < r) :
    V σ T 1 r = Vreg σ T (cZero r) := by
  unfold V lineInt Vreg
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun τ => Vker_line_eq_cZero σ T hr τ

theorem continuous_Vreg_integrand (σ T : ℝ) {c : ℂ} (hc : c ≠ 0) :
    Continuous fun τ : ℝ => Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) *
      c ^ (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)) * ((wR σ T τ : ℝ) : ℂ) := by
  have hG : Continuous fun τ : ℝ => Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) := by
    rw [continuous_iff_continuousAt]
    intro τ
    apply ContinuousAt.comp (g := Complex.Gamma)
    · apply (Complex.differentiableAt_Gamma _ _).continuousAt
      exact Gamma_ne_neg_nat_of_re_pos (by rw [sLine_re]; norm_num)
    · fun_prop
  have hc' : Continuous fun τ : ℝ => c ^ (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)) :=
    (by fun_prop : Continuous fun τ : ℝ => -(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)).const_cpow (Or.inl hc)
  have hw : Continuous fun τ : ℝ => ((wR σ T τ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_wR σ T)
  exact (hG.mul hc').mul hw

/-- The left side: Vreg(η + 2πir) → V_+(r) as η → 0+ (line 610-612). -/
theorem tendsto_Vreg {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun η : ℝ => Vreg σ T ((η : ℂ) + cZero r)) (𝓝[>] 0) (𝓝 (V σ T 1 r)) := by
  rw [V_eq_Vreg_cZero σ T hr]
  unfold Vreg
  apply Tendsto.const_mul
  have hbound : Integrable fun τ : ℝ =>
      Real.sqrt (2 * Real.pi) * (2 * Real.pi * r) ^ (-(1 / 2 : ℝ)) * wR σ T τ :=
    (integrable_wR hσ0 hσ1 hT).const_mul _
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbound ?_
  · exact Eventually.of_forall fun η =>
      (continuous_Vreg_integrand σ T (add_cZero_ne_zero hr η)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : 0 < η := hη
    exact Eventually.of_forall fun τ => norm_Vreg_integrand_le hσ0 hT hr (add_cZero_ne_zero hr η)
      (by rw [add_cZero_re]; exact hη.le) (norm_add_cZero_ge hr η) τ
  · refine Eventually.of_forall fun τ => ?_
    apply Tendsto.mul_const
    apply Tendsto.const_mul
    have hbase : Tendsto (fun η : ℝ => (η : ℂ) + cZero r) (𝓝[>] 0) (𝓝 (cZero r)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hcont : Continuous fun η : ℝ => (η : ℂ) + cZero r := by fun_prop
      have := hcont.tendsto 0
      simpa using this
    exact ((continuousAt_cpow_const (cZero_mem_slitPlane hr)).tendsto).comp hbase

/-- The right side: ∫ e^{−(η+2πir)e^{−u}} H(u) du → ∫ e^{−2πir e^{−u}} H(u) du as η → 0+
    (line 616, "dominated convergence (H ∈ L¹)"). -/
theorem tendsto_integral_exp_Hker {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (r : ℝ) :
    Tendsto (fun η : ℝ => ∫ u : ℝ, Complex.exp (-(((η : ℂ) + cZero r) * ((Real.exp (-u) : ℝ) : ℂ))) *
        Hker σ T u) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ, Complex.exp (-(cZero r * ((Real.exp (-u) : ℝ) : ℂ))) * Hker σ T u)) := by
  have hH := continuous_Hker hσ0 hσ1 hT
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖Hker σ T u‖) ?_ ?_
    (integrable_Hker hσ0 hσ1 hT).norm ?_
  · exact Eventually.of_forall fun η => (by fun_prop : Continuous fun u : ℝ =>
      Complex.exp (-(((η : ℂ) + cZero r) * ((Real.exp (-u) : ℝ) : ℂ))) * Hker σ T u).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : 0 < η := hη
    refine Eventually.of_forall fun u => ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(((η : ℂ) + cZero r) * ((Real.exp (-u) : ℝ) : ℂ))).re = -(η * Real.exp (-u)) := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, add_cZero_re]
    rw [hre]
    have : Real.exp (-(η * Real.exp (-u))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [Real.exp_pos (-u)]
    calc Real.exp (-(η * Real.exp (-u))) * ‖Hker σ T u‖ ≤ 1 * ‖Hker σ T u‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = ‖Hker σ T u‖ := one_mul _
  · refine Eventually.of_forall fun u => ?_
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hcont : Continuous fun η : ℝ =>
        Complex.exp (-(((η : ℂ) + cZero r) * ((Real.exp (-u) : ℝ) : ℂ))) * Hker σ T u := by fun_prop
    have := hcont.tendsto 0
    simpa using this

/-! ## Proposition 3.4(a) (lines 595-596) -/

/-- V_+(r) = ∫ e^{−2πir e^{−u}} H(u) du for r > 0. -/
theorem V_pos_eq_integral {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {r : ℝ} (hr : 0 < r) :
    V σ T 1 r = ∫ u : ℝ, Complex.exp (-(cZero r * ((Real.exp (-u) : ℝ) : ℂ))) * Hker σ T u := by
  have h1 := tendsto_Vreg hσ0 hσ1 hT hr
  have h2 := tendsto_integral_exp_Hker hσ0 hσ1 hT r
  have h3 : Tendsto (fun η : ℝ => Vreg σ T ((η : ℂ) + cZero r)) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ, Complex.exp (-(cZero r * ((Real.exp (-u) : ℝ) : ℂ))) * Hker σ T u)) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : 0 < η := hη
    exact (Vreg_eq hσ0 hσ1 hT (c := (η : ℂ) + cZero r) (by rw [add_cZero_re]; exact hη)).symm
  exact tendsto_nhds_unique h1 h3

/-- The integrand of Proposition 3.4(a) has modulus |H(u)|. -/
theorem norm_W_integrand (σ T r : ℝ) (u : ℝ) :
    ‖Complex.exp (2 * Real.pi * I * (r * aFun u)) * Hker σ T u‖ = ‖Hker σ T u‖ := by
  rw [norm_mul, Complex.norm_exp]
  have : (2 * Real.pi * I * ((r * aFun u : ℝ) : ℂ)).re = 0 := by simp
  push_cast at this
  rw [this, Real.exp_zero, one_mul]

/-- **Proposition 3.4(a), absolute convergence** (line 596): u ↦ e(r a(u)) H(u) is integrable. -/
theorem integrable_W_integrand {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (r : ℝ) :
    Integrable fun u : ℝ => Complex.exp (2 * Real.pi * I * (r * aFun u)) * Hker σ T u := by
  have hH := continuous_Hker hσ0 hσ1 hT
  refine (integrable_Hker hσ0 hσ1 hT).norm.mono' (by unfold aFun; fun_prop)
    (Eventually.of_forall fun u => ?_)
  rw [norm_W_integrand]

/-- **Proposition 3.4(a)** (lines 595-596): W_+(r) = ∫_ℝ e(r a(u)) H(u) du for every r > 0,
    with e(x) = e^{2πix}, a(u) = 1 − e^{−u}, H(u) = e^{−u/2} ŵ(u). -/
theorem W_pos_eq_integral {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {r : ℝ} (hr : 0 < r) :
    W σ T 1 r = ∫ u : ℝ, Complex.exp (2 * Real.pi * I * (r * aFun u)) * Hker σ T u := by
  unfold W
  rw [V_pos_eq_integral hσ0 hσ1 hT hr, ← integral_const_mul]
  congr 1
  funext u
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  unfold cZero aFun
  push_cast
  ring

end ZetaGap.Paper1
