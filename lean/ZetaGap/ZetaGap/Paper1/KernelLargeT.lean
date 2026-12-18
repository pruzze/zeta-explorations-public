/-
  ZetaGap/Paper1/KernelLargeT.lean -- Theorem 3.5(ii) of paper 1 (milestone M4d; paper lines
  630-634, proof lines 643-691):

      |Ŵ_±(x+it)| ≪ 𝒦 (1+|t|)^{−2}   for 1/2 ≤ x ≤ 3/2 and real t,
      𝒦 := (1+T)^4 σ^{−1} exp(5/(2σ) + 25/(4σ²)).

  The range |t| ≥ 1 (lines 678-691) from (eq:ibp) on 0 < Re z < 4 (KernelAnalytic.lean):
  |I_+^{(3)}| ≤ 14 whatC (1+T)^4 ∫_0^∞ e^{5u/2} D_σ(u) du with the split at u = 1/σ
  (lines 679-687: ≤ σ^{-1}e^{5/(2σ)}(1 + 2√π e^{25/(4σ²)})), |I_−^{(3)}| ≤ 14 whatC (1+T)^4 ∫ D_σ
  (lines 688-689: (a⁻)^{3−x}|φ_3| ≪ (1+T)^4 e^{(1/2−x)|u|} D_σ(u) ≤ (1+T)^4 D_σ(u)),
  |Γ(z)|e^{π|t|/2} ≤ 2√(2π)(1+|t|) (Lemma 3.1 with Γ ≤ √π on [1/2, 3/2]), (2π)^{−x} ≤ 1 and
  |(1−z)(2−z)(3−z)| ≥ |t|³ ≥ (1+|t|)³/8 (lines 690-691). The constant `largeC` is explicit;
  the range |t| ≥ 1 needs only 0 < σ ≤ 1 and T > 0. The assembly with M4b's
  `What_small_t_bound` (|t| ≤ 1, σ admissible) gives the theorem for all t with an
  existential absolute constant (the paper's "≪"), `What_bound`; e^{1/(16σ²)}(1+T)³ ≤ 𝒦 is
  `small_le_Kcal`.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.KernelAnalytic
import ZetaGap.Paper1.KernelSmallT

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-- 𝒦 := (1+T)^4 σ^{−1} exp(5/(2σ) + 25/(4σ²)) (line 633). -/
noncomputable def Kcal (σ T : ℝ) : ℝ :=
  (1 + T) ^ 4 * σ⁻¹ * Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2))

theorem Kcal_pos {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 ≤ T) : 0 < Kcal σ T := by
  unfold Kcal; positivity

/-! ## The integrals ∫_0^∞ e^{5u/2} D_σ and ∫ D_σ (lines 679-689) -/

theorem integrable_exp_mul_Dsigma {σ : ℝ} (hσ0 : 0 < σ) (k : ℝ) :
    Integrable fun u : ℝ => Real.exp (k * u) * Dsigma σ u := by
  have h := integrable_exp_mul_abs_mul_Dsigma hσ0 (k := |k|) (abs_nonneg k)
  have hD := continuous_Dsigma σ
  refine h.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Dsigma_nonneg σ u))]
  apply mul_le_mul_of_nonneg_right _ (Dsigma_nonneg σ u)
  apply Real.exp_le_exp.mpr
  calc k * u ≤ |k * u| := le_abs_self _
    _ = |k| * |u| := abs_mul k u

/-- For u ≥ 1/σ: e^{5u/2} D_σ(u) = e^{5/(2σ)+25/(4σ²)} exp(−(σ²/4)(u − 1/σ − 5/σ²)²)
    (the completion of the square of lines 683-686). -/
theorem exp_mul_Dsigma_eq_of_ge {σ u : ℝ} (hσ0 : 0 < σ) (hu : 1 / σ ≤ u) :
    Real.exp (5 / 2 * u) * Dsigma σ u = Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2)) *
      Real.exp (-(σ ^ 2 / 4) * (u - (1 / σ + 5 / σ ^ 2)) ^ 2) := by
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  unfold Dsigma
  rw [abs_of_nonneg hu0, max_eq_left (by linarith), ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- ∫_0^∞ e^{5u/2} D_σ(u) du ≤ (1 + 2√π) σ^{−1} e^{5/(2σ)+25/(4σ²)} (lines 679-687). -/
theorem integral_Ioi_exp_mul_Dsigma_le {σ : ℝ} (hσ0 : 0 < σ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (5 / 2 * u) * Dsigma σ u ≤
      (1 + 2 * Real.sqrt Real.pi) * σ⁻¹ * Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2)) := by
  have hint := integrable_exp_mul_Dsigma hσ0 (5 / 2)
  have hb : (0 : ℝ) ≤ 1 / σ := by positivity
  have hsplit : ∫ u in Ioi (0 : ℝ), Real.exp (5 / 2 * u) * Dsigma σ u =
      (∫ u in Ioc (0 : ℝ) (1 / σ), Real.exp (5 / 2 * u) * Dsigma σ u) +
        ∫ u in Ioi (1 / σ), Real.exp (5 / 2 * u) * Dsigma σ u := by
    rw [← Ioc_union_Ioi_eq_Ioi hb]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn
      hint.integrableOn
  -- the range 0 < u ≤ 1/σ: the integrand is at most e^{5/(2σ)}
  have h1 : ∫ u in Ioc (0 : ℝ) (1 / σ), Real.exp (5 / 2 * u) * Dsigma σ u ≤
      σ⁻¹ * Real.exp (5 / (2 * σ)) := by
    have hle : ∀ u ∈ Ioc (0 : ℝ) (1 / σ), Real.exp (5 / 2 * u) * Dsigma σ u ≤
        Real.exp (5 / (2 * σ)) := by
      intro u hu
      calc Real.exp (5 / 2 * u) * Dsigma σ u ≤ Real.exp (5 / 2 * u) * 1 :=
            mul_le_mul_of_nonneg_left (Dsigma_le_one σ u) (Real.exp_pos _).le
        _ = Real.exp (5 / 2 * u) := mul_one _
        _ ≤ Real.exp (5 / (2 * σ)) := by
            apply Real.exp_le_exp.mpr
            have := hu.2
            rw [show 5 / (2 * σ) = 5 / 2 * (1 / σ) by ring]
            linarith
    have hfin : volume (Ioc (0 : ℝ) (1 / σ)) < ⊤ := measure_Ioc_lt_top
    calc ∫ u in Ioc (0 : ℝ) (1 / σ), Real.exp (5 / 2 * u) * Dsigma σ u
        ≤ ∫ _ in Ioc (0 : ℝ) (1 / σ), Real.exp (5 / (2 * σ)) :=
          setIntegral_mono_on hint.integrableOn (integrableOn_const hfin.ne) measurableSet_Ioc hle
      _ = σ⁻¹ * Real.exp (5 / (2 * σ)) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hb, smul_eq_mul, sub_zero, one_div]
  -- the range u ≥ 1/σ: a Gaussian
  set c : ℝ := 1 / σ + 5 / σ ^ 2 with hc
  have hgauss : Integrable fun u : ℝ => Real.exp (-(σ ^ 2 / 4) * (u - c) ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < σ ^ 2 / 4)).comp_sub_right c
  have hgint : ∫ u : ℝ, Real.exp (-(σ ^ 2 / 4) * (u - c) ^ 2) = 2 / σ * Real.sqrt Real.pi := by
    rw [integral_sub_right_eq_self (fun v : ℝ => Real.exp (-(σ ^ 2 / 4) * v ^ 2)) c,
      integral_gaussian]
    have hπ := Real.pi_pos
    rw [show Real.pi / (σ ^ 2 / 4) = (2 / σ) ^ 2 * Real.pi by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h2 : ∫ u in Ioi (1 / σ), Real.exp (5 / 2 * u) * Dsigma σ u ≤
      Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2)) * (2 / σ * Real.sqrt Real.pi) := by
    have heq : ∫ u in Ioi (1 / σ), Real.exp (5 / 2 * u) * Dsigma σ u =
        ∫ u in Ioi (1 / σ), Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2)) *
          Real.exp (-(σ ^ 2 / 4) * (u - c) ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      exact exp_mul_Dsigma_eq_of_ge hσ0 (le_of_lt hu)
    rw [heq, integral_const_mul, ← hgint]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact setIntegral_le_integral hgauss (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
  rw [hsplit]
  have hE : 1 ≤ Real.exp (25 / (4 * σ ^ 2)) := Real.one_le_exp (by positivity)
  have hσi : 0 < σ⁻¹ := inv_pos.mpr hσ0
  have hex : 0 < Real.exp (5 / (2 * σ)) := Real.exp_pos _
  have hsq : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  calc (∫ u in Ioc (0 : ℝ) (1 / σ), Real.exp (5 / 2 * u) * Dsigma σ u) +
        ∫ u in Ioi (1 / σ), Real.exp (5 / 2 * u) * Dsigma σ u
      ≤ σ⁻¹ * Real.exp (5 / (2 * σ)) +
        Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2)) * (2 / σ * Real.sqrt Real.pi) := add_le_add h1 h2
    _ = σ⁻¹ * Real.exp (5 / (2 * σ)) * 1 +
        σ⁻¹ * Real.exp (5 / (2 * σ)) * (2 * Real.sqrt Real.pi * Real.exp (25 / (4 * σ ^ 2))) := by
        rw [Real.exp_add]; field_simp
    _ ≤ σ⁻¹ * Real.exp (5 / (2 * σ)) * Real.exp (25 / (4 * σ ^ 2)) +
        σ⁻¹ * Real.exp (5 / (2 * σ)) * (2 * Real.sqrt Real.pi * Real.exp (25 / (4 * σ ^ 2))) := by
        gcongr
    _ = (1 + 2 * Real.sqrt Real.pi) * σ⁻¹ * Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2)) := by
        rw [Real.exp_add]; ring

/-- The constant of ∫ D_σ ≤ DC/σ: e^{1/8}·4√2·√π. -/
noncomputable def DC : ℝ := Real.exp (1 / 8) * 4 * Real.sqrt 2 * Real.sqrt Real.pi

theorem DC_pos : 0 < DC := by unfold DC; positivity

theorem integrable_Dsigma {σ : ℝ} (hσ0 : 0 < σ) : Integrable (Dsigma σ) := by
  have := integrable_exp_mul_Dsigma hσ0 0
  simpa using this

/-- ∫_ℝ D_σ(u) du ≤ DC σ^{−1} (the Gaussian envelope with k = 0 and M3a's `integral_envelope_le`). -/
theorem integral_Dsigma_le {σ : ℝ} (hσ0 : 0 < σ) : ∫ u : ℝ, Dsigma σ u ≤ DC * σ⁻¹ := by
  have hσ' : 0 < Real.sqrt 2 / σ := by positivity
  have henv := integrable_envelope hσ' (1 / σ)
  have hpt : ∀ u : ℝ, Dsigma σ u ≤ Real.exp (1 / 8) *
      Real.exp (-((|u| - 1 / σ) ^ 2) / (4 * (Real.sqrt 2 / σ) ^ 2)) := by
    intro u
    have := exp_mul_abs_mul_Dsigma_le hσ0 (k := 0) le_rfl u
    simpa using this
  calc ∫ u : ℝ, Dsigma σ u
      ≤ ∫ u : ℝ, Real.exp (1 / 8) * Real.exp (-((|u| - 1 / σ) ^ 2) / (4 * (Real.sqrt 2 / σ) ^ 2)) :=
        integral_mono (integrable_Dsigma hσ0) (henv.const_mul _) hpt
    _ = Real.exp (1 / 8) * ∫ u : ℝ, Real.exp (-((|u| - 1 / σ) ^ 2) / (4 * (Real.sqrt 2 / σ) ^ 2)) :=
        integral_const_mul _ _
    _ ≤ Real.exp (1 / 8) * (4 * (Real.sqrt 2 / σ) * Real.sqrt Real.pi) :=
        mul_le_mul_of_nonneg_left (integral_envelope_le hσ' (1 / σ)) (Real.exp_pos _).le
    _ = DC * σ⁻¹ := by unfold DC; field_simp

/-! ## The bounds for I_±^{(3)} on 1/2 ≤ Re z ≤ 3/2 (lines 678-689) -/

/-- |I_+^{(3)}(z)| ≤ 14 whatC (1+T)^4 (1+2√π) σ^{−1} e^{5/(2σ)+25/(4σ²)} for Re z ≤ 3
    (a^{3−x} ≤ 1 for u > 0, line 679). -/
theorem norm_Ip3_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ} (hx3 : z.re ≤ 3) :
    ‖Ip3 σ T z‖ ≤ 14 * (whatC * (1 + T) ^ 4) *
      ((1 + 2 * Real.sqrt Real.pi) * σ⁻¹ * Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2))) := by
  have hK := whatC_mul_nonneg T
  have hint := (integrable_exp_mul_Dsigma hσ0 (5 / 2)).const_mul (14 * (whatC * (1 + T) ^ 4))
  have hbd : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ‖phi3 σ T u * ((aFun u : ℝ) : ℂ) ^ (3 - z)‖ ≤
      14 * (whatC * (1 + T) ^ 4) * (Real.exp (5 / 2 * u) * Dsigma σ u) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu : 0 < u := hu
    have ha := aFun_pos_of_pos hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha]
    have hpow : aFun u ^ (3 - z).re ≤ 1 := by
      apply Real.rpow_le_one ha.le (aFun_lt_one u).le
      simp only [Complex.sub_re, Complex.re_ofNat]; linarith
    calc ‖phi3 σ T u‖ * aFun u ^ (3 - z).re ≤ ‖phi3 σ T u‖ * 1 :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = ‖phi3 σ T u‖ := mul_one _
      _ ≤ 14 * (whatC * (1 + T) ^ 4) * (Real.exp (5 / 2 * u) * Dsigma σ u) :=
          norm_phi3_le hσ0 hσ1 hT u
  unfold Ip3
  calc ‖∫ u in Ioi (0 : ℝ), phi3 σ T u * ((aFun u : ℝ) : ℂ) ^ (3 - z)‖
      ≤ ∫ u in Ioi (0 : ℝ), 14 * (whatC * (1 + T) ^ 4) * (Real.exp (5 / 2 * u) * Dsigma σ u) :=
        norm_integral_le_of_norm_le hint.integrableOn hbd
    _ = 14 * (whatC * (1 + T) ^ 4) * ∫ u in Ioi (0 : ℝ), Real.exp (5 / 2 * u) * Dsigma σ u :=
        integral_const_mul _ _
    _ ≤ 14 * (whatC * (1 + T) ^ 4) *
        ((1 + 2 * Real.sqrt Real.pi) * σ⁻¹ * Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2))) :=
        mul_le_mul_of_nonneg_left (integral_Ioi_exp_mul_Dsigma_le hσ0) (by positivity)

/-- |I_−^{(3)}(z)| ≤ 14 whatC (1+T)^4 DC σ^{−1} for 1/2 ≤ Re z ≤ 3 (lines 688-689). -/
theorem norm_Im3_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (hx1 : 1 / 2 ≤ z.re) (hx3 : z.re ≤ 3) :
    ‖Im3 σ T z‖ ≤ 14 * (whatC * (1 + T) ^ 4) * (DC * σ⁻¹) := by
  have hK := whatC_mul_nonneg T
  have hint := (integrable_Dsigma hσ0).const_mul (14 * (whatC * (1 + T) ^ 4))
  have hbd : ∀ᵐ u ∂(volume.restrict (Iic (0 : ℝ))),
      ‖phi3 σ T u * ((-aFun u : ℝ) : ℂ) ^ (3 - z)‖ ≤
        14 * (whatC * (1 + T) ^ 4) * Dsigma σ u := by
    have hae : ∀ᵐ u ∂(volume.restrict (Iic (0 : ℝ))), u ≠ 0 := ae_restrict_of_ae ae_ne_zero
    filter_upwards [hae, ae_restrict_mem measurableSet_Iic] with u hu0 hu
    have hu : u < 0 := lt_of_le_of_ne hu hu0
    have hb : 0 < -aFun u := by linarith [aFun_neg_of_neg hu]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hb]
    have hre : (3 - z).re = 3 - z.re := by simp
    rw [hre]
    have hpow : (-aFun u) ^ (3 - z.re) ≤ Real.exp ((3 - z.re) * |u|) := by
      calc (-aFun u) ^ (3 - z.re) ≤ (Real.exp |u|) ^ (3 - z.re) :=
            Real.rpow_le_rpow hb.le (neg_aFun_le_exp hu) (by linarith)
        _ = Real.exp (|u| * (3 - z.re)) := (Real.exp_mul _ _).symm
        _ = Real.exp ((3 - z.re) * |u|) := by rw [mul_comm]
    have hD := Dsigma_nonneg σ u
    have hexp : Real.exp (5 / 2 * u) * Real.exp ((3 - z.re) * |u|) ≤ 1 := by
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      rw [abs_of_neg hu]
      nlinarith
    calc ‖phi3 σ T u‖ * (-aFun u) ^ (3 - z.re)
        ≤ (14 * (whatC * (1 + T) ^ 4) * (Real.exp (5 / 2 * u) * Dsigma σ u)) *
          Real.exp ((3 - z.re) * |u|) :=
          mul_le_mul (norm_phi3_le hσ0 hσ1 hT u) hpow (Real.rpow_nonneg hb.le _) (by positivity)
      _ = 14 * (whatC * (1 + T) ^ 4) * Dsigma σ u *
          (Real.exp (5 / 2 * u) * Real.exp ((3 - z.re) * |u|)) := by ring
      _ ≤ 14 * (whatC * (1 + T) ^ 4) * Dsigma σ u * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 14 * (whatC * (1 + T) ^ 4) * Dsigma σ u := mul_one _
  unfold Im3
  calc ‖∫ u in Iic (0 : ℝ), phi3 σ T u * ((-aFun u : ℝ) : ℂ) ^ (3 - z)‖
      ≤ ∫ u in Iic (0 : ℝ), 14 * (whatC * (1 + T) ^ 4) * Dsigma σ u :=
        norm_integral_le_of_norm_le hint.integrableOn hbd
    _ ≤ ∫ u : ℝ, 14 * (whatC * (1 + T) ^ 4) * Dsigma σ u :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun u => by
          have := Dsigma_nonneg σ u; positivity)
    _ = 14 * (whatC * (1 + T) ^ 4) * ∫ u : ℝ, Dsigma σ u := integral_const_mul _ _
    _ ≤ 14 * (whatC * (1 + T) ^ 4) * (DC * σ⁻¹) :=
        mul_le_mul_of_nonneg_left (integral_Dsigma_le hσ0) (by positivity)

/-! ## The Gamma factor and the polynomial (lines 690-691) -/

/-- Γ ≤ √π on [1/2, 3/2] (convexity; Γ(1/2) = √π, Γ(3/2) = √π/2). -/
theorem Real_Gamma_le_sqrt_pi_of_mem {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 3 / 2) :
    Real.Gamma x ≤ Real.sqrt Real.pi := by
  have hconv := Real.convexOn_Gamma
  have hmem : x ∈ segment ℝ (1 / 2 : ℝ) (3 / 2) := by
    rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩
  have := hconv.le_on_segment (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0)
    (by norm_num : (3 / 2 : ℝ) ∈ Ioi 0) hmem
  rw [Real.Gamma_one_half_eq, Real_Gamma_three_halves] at this
  have hsq : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  rw [max_eq_left (by linarith)] at this
  exact this

/-- |Γ(z)| e^{π|t|/2} ≤ 2√2√π (1+|t|) for 1/2 ≤ Re z ≤ 3/2 (Lemma 3.1, line 690). -/
theorem norm_Gamma_mul_exp_le {z : ℂ} (hx1 : 1 / 2 ≤ z.re) (hx2 : z.re ≤ 3 / 2) :
    ‖Complex.Gamma z‖ * Real.exp (Real.pi * |z.im| / 2) ≤
      2 * Real.sqrt 2 * Real.sqrt Real.pi * (1 + |z.im|) := by
  have h := norm_Gamma_le_decay (a := z.re) (by linarith) hx2 z.im
  rw [Complex.re_add_im] at h
  have hG := Real_Gamma_le_sqrt_pi_of_mem hx1 hx2
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsqπ : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  have hΓ0 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < z.re)
  have hpoly : 1 + 2 * |z.im| ≤ 2 * (1 + |z.im|) := by linarith [abs_nonneg z.im]
  have hcancel : Real.exp (-(Real.pi * |z.im|) / 2) * Real.exp (Real.pi * |z.im| / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc ‖Complex.Gamma z‖ * Real.exp (Real.pi * |z.im| / 2)
      ≤ (Real.sqrt 2 * Real.Gamma z.re * (1 + 2 * |z.im|) * Real.exp (-(Real.pi * |z.im|) / 2)) *
        Real.exp (Real.pi * |z.im| / 2) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Real.sqrt 2 * Real.Gamma z.re * (1 + 2 * |z.im|) *
        (Real.exp (-(Real.pi * |z.im|) / 2) * Real.exp (Real.pi * |z.im| / 2)) := by ring
    _ = Real.sqrt 2 * Real.Gamma z.re * (1 + 2 * |z.im|) := by rw [hcancel, mul_one]
    _ ≤ Real.sqrt 2 * Real.sqrt Real.pi * (2 * (1 + |z.im|)) := by gcongr
    _ = 2 * Real.sqrt 2 * Real.sqrt Real.pi * (1 + |z.im|) := by ring

/-- (1+|t|)³ ≤ 8 |(1−z)(2−z)(3−z)| for |t| ≥ 1 (line 691). -/
theorem one_add_abs_im_pow_three_le {z : ℂ} (ht : 1 ≤ |z.im|) :
    (1 + |z.im|) ^ 3 ≤ 8 * ‖(1 - z) * (2 - z) * (3 - z)‖ := by
  have h1 : |z.im| ≤ ‖1 - z‖ := by
    have := Complex.abs_im_le_norm (1 - z)
    rwa [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at this
  have h2 : |z.im| ≤ ‖2 - z‖ := by
    have := Complex.abs_im_le_norm (2 - z)
    rwa [Complex.sub_im, Complex.im_ofNat, zero_sub, abs_neg] at this
  have h3 : |z.im| ≤ ‖3 - z‖ := by
    have := Complex.abs_im_le_norm (3 - z)
    rwa [Complex.sub_im, Complex.im_ofNat, zero_sub, abs_neg] at this
  have ht0 : 0 ≤ |z.im| := abs_nonneg _
  have hprod : |z.im| ^ 3 ≤ ‖(1 - z) * (2 - z) * (3 - z)‖ := by
    rw [norm_mul, norm_mul]
    calc |z.im| ^ 3 = |z.im| * |z.im| * |z.im| := by ring
      _ ≤ ‖1 - z‖ * ‖2 - z‖ * ‖3 - z‖ :=
          mul_le_mul (mul_le_mul h1 h2 ht0 (norm_nonneg _)) h3 ht0 (by positivity)
  have hA : (1 + |z.im|) ^ 3 ≤ 8 * |z.im| ^ 3 := by
    have : 1 + |z.im| ≤ 2 * |z.im| := by linarith
    calc (1 + |z.im|) ^ 3 ≤ (2 * |z.im|) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      _ = 8 * |z.im| ^ 3 := by ring
  linarith

theorem norm_exp_neg_mul_log_two_pi_le_one {z : ℂ} (hx : 0 ≤ z.re) :
    ‖Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  have : (-z * (Real.log (2 * Real.pi) : ℂ)).re = -(z.re * Real.log (2 * Real.pi)) := by
    simp [Complex.mul_re]
  rw [this]
  have hlog : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  nlinarith

theorem norm_exp_pi_I_mul_div_two_le (z : ℂ) :
    ‖Complex.exp ((Real.pi : ℂ) * I * z / 2)‖ ≤ Real.exp (Real.pi * |z.im| / 2) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have : ((Real.pi : ℂ) * I * z / 2).re = -(Real.pi * z.im) / 2 := by
    simp [Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im]
  rw [this]
  have := neg_abs_le z.im
  nlinarith [Real.pi_pos]

theorem norm_exp_neg_pi_I_mul_div_two_le (z : ℂ) :
    ‖Complex.exp (-((Real.pi : ℂ) * I * z / 2))‖ ≤ Real.exp (Real.pi * |z.im| / 2) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have : (-((Real.pi : ℂ) * I * z / 2)).re = Real.pi * z.im / 2 := by
    simp [Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im]; ring
  rw [this]
  have := le_abs_self z.im
  nlinarith [Real.pi_pos]

/-! ## Theorem 3.5(ii), the range |t| ≥ 1 (lines 659-691) -/

/-- The explicit constant of the range |t| ≥ 1:
    8 · 2√2√π · 14 · whatC · (1 + 2√π + DC). -/
noncomputable def largeC : ℝ :=
  8 * (2 * Real.sqrt 2 * Real.sqrt Real.pi) * 14 * whatC * ((1 + 2 * Real.sqrt Real.pi) + DC)

theorem largeC_pos : 0 < largeC := by
  unfold largeC
  have := whatC_pos; have := DC_pos
  positivity

/-- |F_ibp(z)| ≤ 2√2√π·14·whatC·(1 + 2√π + DC)·𝒦·(1+|t|) on 1/2 ≤ Re z ≤ 3/2. -/
theorem norm_Fibp_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (hx1 : 1 / 2 ≤ z.re) (hx2 : z.re ≤ 3 / 2) :
    ‖Fibp σ T z‖ ≤ (2 * Real.sqrt 2 * Real.sqrt Real.pi) * 14 * whatC *
      ((1 + 2 * Real.sqrt Real.pi) + DC) * Kcal σ T * (1 + |z.im|) := by
  have hK := whatC_mul_nonneg T
  have hE : 1 ≤ Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2)) := Real.one_le_exp (by positivity)
  have hσi : 0 < σ⁻¹ := inv_pos.mpr hσ0
  have hIp := norm_Ip3_le hσ0 hσ1 hT (z := z) (by linarith)
  have hIm := norm_Im3_le hσ0 hσ1 hT hx1 (by linarith)
  have hΓ := norm_Gamma_mul_exp_le hx1 hx2
  have hlog := norm_exp_neg_mul_log_two_pi_le_one (z := z) (by linarith)
  have hph1 := norm_exp_pi_I_mul_div_two_le z
  have hph2 := norm_exp_neg_pi_I_mul_div_two_le z
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsqπ : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  have hDC := DC_pos
  have hex := Real.exp_pos (Real.pi * |z.im| / 2)
  have hT4 : 0 ≤ (1 + T) ^ 4 := by positivity
  -- the bracket
  have hbr : ‖-(Complex.exp ((Real.pi : ℂ) * I * z / 2)) * Ip3 σ T z +
      Complex.exp (-((Real.pi : ℂ) * I * z / 2)) * Im3 σ T z‖ ≤
      Real.exp (Real.pi * |z.im| / 2) * (‖Ip3 σ T z‖ + ‖Im3 σ T z‖) := by
    calc _ ≤ ‖-(Complex.exp ((Real.pi : ℂ) * I * z / 2)) * Ip3 σ T z‖ +
          ‖Complex.exp (-((Real.pi : ℂ) * I * z / 2)) * Im3 σ T z‖ := norm_add_le _ _
      _ = ‖Complex.exp ((Real.pi : ℂ) * I * z / 2)‖ * ‖Ip3 σ T z‖ +
          ‖Complex.exp (-((Real.pi : ℂ) * I * z / 2))‖ * ‖Im3 σ T z‖ := by
          rw [norm_mul, norm_mul, norm_neg]
      _ ≤ Real.exp (Real.pi * |z.im| / 2) * ‖Ip3 σ T z‖ +
          Real.exp (Real.pi * |z.im| / 2) * ‖Im3 σ T z‖ := by gcongr
      _ = Real.exp (Real.pi * |z.im| / 2) * (‖Ip3 σ T z‖ + ‖Im3 σ T z‖) := by ring
  -- the sum of the two integrals
  have hsum : ‖Ip3 σ T z‖ + ‖Im3 σ T z‖ ≤
      14 * whatC * ((1 + 2 * Real.sqrt Real.pi) + DC) * Kcal σ T := by
    unfold Kcal
    calc ‖Ip3 σ T z‖ + ‖Im3 σ T z‖
        ≤ 14 * (whatC * (1 + T) ^ 4) *
            ((1 + 2 * Real.sqrt Real.pi) * σ⁻¹ * Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2))) +
          14 * (whatC * (1 + T) ^ 4) * (DC * σ⁻¹) := add_le_add hIp hIm
      _ ≤ 14 * (whatC * (1 + T) ^ 4) *
            ((1 + 2 * Real.sqrt Real.pi) * σ⁻¹ * Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2))) +
          14 * (whatC * (1 + T) ^ 4) *
            (DC * σ⁻¹ * Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2))) := by
          have hw := whatC_pos
          apply add_le_add le_rfl
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_mul_of_one_le_right (by positivity) hE
      _ = 14 * whatC * ((1 + 2 * Real.sqrt Real.pi) + DC) *
          ((1 + T) ^ 4 * σ⁻¹ * Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2))) := by ring
  unfold Fibp
  rw [norm_mul, norm_mul]
  calc ‖Complex.Gamma z‖ * ‖Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ))‖ *
        ‖-(Complex.exp ((Real.pi : ℂ) * I * z / 2)) * Ip3 σ T z +
          Complex.exp (-((Real.pi : ℂ) * I * z / 2)) * Im3 σ T z‖
      ≤ ‖Complex.Gamma z‖ * 1 *
        (Real.exp (Real.pi * |z.im| / 2) * (14 * whatC * ((1 + 2 * Real.sqrt Real.pi) + DC) *
          Kcal σ T)) := by
        gcongr
        exact hbr.trans (mul_le_mul_of_nonneg_left hsum hex.le)
    _ = (‖Complex.Gamma z‖ * Real.exp (Real.pi * |z.im| / 2)) *
        (14 * whatC * ((1 + 2 * Real.sqrt Real.pi) + DC) * Kcal σ T) := by ring
    _ ≤ (2 * Real.sqrt 2 * Real.sqrt Real.pi * (1 + |z.im|)) *
        (14 * whatC * ((1 + 2 * Real.sqrt Real.pi) + DC) * Kcal σ T) := by
        apply mul_le_mul_of_nonneg_right hΓ
        have := Kcal_pos hσ0 hT.le; have := whatC_pos
        positivity
    _ = (2 * Real.sqrt 2 * Real.sqrt Real.pi) * 14 * whatC *
        ((1 + 2 * Real.sqrt Real.pi) + DC) * Kcal σ T * (1 + |z.im|) := by ring

/-- **Theorem 3.5(ii), the range |t| ≥ 1, for Ŵ_+** (lines 659-691): for 0 < σ ≤ 1, T > 0,
    1/2 ≤ Re z ≤ 3/2 and |Im z| ≥ 1, |Ŵ_+(z)| ≤ largeC · 𝒦 / (1+|Im z|)². -/
theorem What_pos_large_t_bound {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {z : ℂ}
    (hx1 : 1 / 2 ≤ z.re) (hx2 : z.re ≤ 3 / 2) (ht : 1 ≤ |z.im|) :
    ‖What σ T 1 z‖ ≤ largeC * Kcal σ T / (1 + |z.im|) ^ 2 := by
  have hid := ibp_identity hσ0 hσ1 hT (z := z) (by linarith) (by linarith)
  have hnorm : ‖(1 - z) * (2 - z) * (3 - z)‖ * ‖What σ T 1 z‖ = ‖Fibp σ T z‖ := by
    rw [← norm_mul, hid]
  have hA3 := one_add_abs_im_pow_three_le ht
  have hF := norm_Fibp_le hσ0 hσ1 hT hx1 hx2
  set A : ℝ := 1 + |z.im| with hA
  have hA0 : 0 < A := by rw [hA]; linarith [abs_nonneg z.im]
  set B : ℝ := (2 * Real.sqrt 2 * Real.sqrt Real.pi) * 14 * whatC *
    ((1 + 2 * Real.sqrt Real.pi) + DC) * Kcal σ T with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    have := Kcal_pos hσ0 hT.le; have := whatC_pos; have := DC_pos
    positivity
  have hW0 := norm_nonneg (What σ T 1 z)
  have key : ‖What σ T 1 z‖ * A ^ 3 ≤ 8 * B * A := by
    calc ‖What σ T 1 z‖ * A ^ 3 ≤ ‖What σ T 1 z‖ * (8 * ‖(1 - z) * (2 - z) * (3 - z)‖) :=
          mul_le_mul_of_nonneg_left hA3 hW0
      _ = 8 * (‖(1 - z) * (2 - z) * (3 - z)‖ * ‖What σ T 1 z‖) := by ring
      _ = 8 * ‖Fibp σ T z‖ := by rw [hnorm]
      _ ≤ 8 * (B * A) := by gcongr
      _ = 8 * B * A := by ring
  have key2 : ‖What σ T 1 z‖ * A ^ 2 ≤ 8 * B := by
    have h3 : ‖What σ T 1 z‖ * A ^ 2 * A ≤ 8 * B * A := by
      calc ‖What σ T 1 z‖ * A ^ 2 * A = ‖What σ T 1 z‖ * A ^ 3 := by ring
        _ ≤ 8 * B * A := key
    exact le_of_mul_le_mul_right h3 hA0
  rw [le_div_iff₀ (by positivity)]
  calc ‖What σ T 1 z‖ * A ^ 2 ≤ 8 * B := key2
    _ = largeC * Kcal σ T := by rw [hB]; unfold largeC; ring

/-- **Theorem 3.5(ii), the range |t| ≥ 1** (lines 659-691), both signs: for 0 < σ ≤ 1, T > 0,
    ε = ±1, 1/2 ≤ Re z ≤ 3/2 and |Im z| ≥ 1, |Ŵ_ε(z)| ≤ largeC · 𝒦 / (1+|Im z|)². -/
theorem What_large_t_bound {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) {z : ℂ} (hx1 : 1 / 2 ≤ z.re) (hx2 : z.re ≤ 3 / 2) (ht : 1 ≤ |z.im|) :
    ‖What σ T ε z‖ ≤ largeC * Kcal σ T / (1 + |z.im|) ^ 2 := by
  rcases (abs_eq (zero_le_one)).mp hε with h | h
  · rw [h]; exact What_pos_large_t_bound hσ0 hσ1 hT hx1 hx2 ht
  · rw [h, What_neg_eq_conj σ T 1 z, Complex.norm_conj]
    have := What_pos_large_t_bound hσ0 hσ1 hT (z := (starRingEnd ℂ) z)
      (by rw [Complex.conj_re]; exact hx1) (by rw [Complex.conj_re]; exact hx2)
      (by rw [Complex.conj_im, abs_neg]; exact ht)
    rwa [Complex.conj_im, abs_neg] at this

/-! ## Theorem 3.5(ii) for all t (lines 630-634) -/

/-- e^{1/(16σ²)}(1+T)³ ≤ 𝒦 for 0 < σ ≤ 1, T ≥ 0: the |t| ≤ 1 bound is at most 𝒦
    (line 656-657, "which is ≪ 𝒦(1+|t|)^{−2}"). -/
theorem small_le_Kcal {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 ≤ T) :
    Real.exp (1 / (16 * σ ^ 2)) * (1 + T) ^ 3 ≤ Kcal σ T := by
  unfold Kcal
  have h1 : (1 + T) ^ 3 ≤ (1 + T) ^ 4 := by
    have : (1 : ℝ) ≤ 1 + T := by linarith
    calc (1 + T) ^ 3 = (1 + T) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (1 + T) ^ 3 * (1 + T) := by gcongr
      _ = (1 + T) ^ 4 := by ring
  have h2 : (1 : ℝ) ≤ σ⁻¹ := one_le_inv₀ hσ0 |>.mpr hσ1
  have h3 : Real.exp (1 / (16 * σ ^ 2)) ≤ Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hσ2 : 0 < σ ^ 2 := by positivity
    have : 1 / (16 * σ ^ 2) ≤ 25 / (4 * σ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have : 0 ≤ 5 / (2 * σ) := by positivity
    linarith
  have hE := (Real.exp_pos (1 / (16 * σ ^ 2))).le
  have hT3 : 0 ≤ (1 + T) ^ 3 := by positivity
  calc Real.exp (1 / (16 * σ ^ 2)) * (1 + T) ^ 3
      ≤ Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2)) * (1 + T) ^ 4 := mul_le_mul h3 h1 hT3 (by positivity)
    _ = (1 + T) ^ 4 * 1 * Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2)) := by ring
    _ ≤ (1 + T) ^ 4 * σ⁻¹ * Real.exp (5 / (2 * σ) + 25 / (4 * σ ^ 2)) := by gcongr

/-- **Theorem 3.5(ii)** (lines 630-634): there is an absolute constant C such that for σ
    admissible for T, ε = ±1 and 1/2 ≤ Re z ≤ 3/2,
    ‖Ŵ_ε(z)‖ ≤ C · 𝒦 / (1 + |Im z|)², 𝒦 = (1+T)^4 σ^{−1} e^{5/(2σ)+25/(4σ²)}. -/
theorem What_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ T : ℝ), 0 < σ → 0 < T → Admissible σ T →
    ∀ (ε : ℝ), |ε| = 1 → ∀ (z : ℂ), 1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
    ‖What σ T ε z‖ ≤ C * Kcal σ T / (1 + |z.im|) ^ 2 := by
  obtain ⟨C₀, hC₀, hsmall⟩ := What_small_t_bound
  refine ⟨max (4 * C₀) largeC, le_max_of_le_right largeC_pos.le, ?_⟩
  intro σ T hσ0 hT hadm ε hε z hx1 hx2
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hK := Kcal_pos hσ0 hT.le
  have hA0 : 0 < (1 + |z.im|) ^ 2 := by positivity
  rcases le_or_gt |z.im| 1 with ht | ht
  · -- |t| ≤ 1: M4b's bound, e^{1/(16σ²)}(1+T)³ ≤ 𝒦 and (1+|t|)² ≤ 4
    have h1 := hsmall hσ0 hT hadm hε hx1 hx2 ht
    have h2 := small_le_Kcal hσ0 hσ1 hT.le
    have h3 : (1 + |z.im|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg z.im]
    rw [le_div_iff₀ hA0]
    calc ‖What σ T ε z‖ * (1 + |z.im|) ^ 2 ≤ (C₀ * Real.exp (1 / (16 * σ ^ 2)) * (1 + T) ^ 3) * 4 :=
          mul_le_mul h1 h3 hA0.le (by positivity)
      _ = 4 * C₀ * (Real.exp (1 / (16 * σ ^ 2)) * (1 + T) ^ 3) := by ring
      _ ≤ 4 * C₀ * Kcal σ T := by gcongr
      _ ≤ max (4 * C₀) largeC * Kcal σ T := by gcongr; exact le_max_left _ _
  · have h1 := What_large_t_bound hσ0 hσ1 hT hε hx1 hx2 ht.le
    calc ‖What σ T ε z‖ ≤ largeC * Kcal σ T / (1 + |z.im|) ^ 2 := h1
      _ ≤ max (4 * C₀) largeC * Kcal σ T / (1 + |z.im|) ^ 2 := by
          gcongr; exact le_max_right _ _

end ZetaGap.Paper1
