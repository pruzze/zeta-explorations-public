/-
  ZetaGap/Paper1/KernelBarnes.lean -- Proposition 3.3 of paper 1 (milestone M4b),
  the Mellin–Barnes representation of Ŵ_±:

      Ŵ_±(z) = (2π)^{−z} e^{±iπz/2} (2πi)^{-1} ∫_{(c')} Γ(s)Γ(z−s) e^{∓πis} w̃(s) ds
                                                  (0 < c' < Re z ≤ c' + 3/2),

  the integral converging absolutely, and its corollary Ŵ_±(1) =
  (2π)^{-1}∫ w(τ)/(1+e^{∓2πτ}) dτ, Ŵ(1) = 𝔪(w) (lines 548-587).

  Proof, as in the paper (lines 562-587): Ŵ_ε(z) = lim_{η→0+} ∫_0^∞ e^{−ηr}
  W_ε(r) r^{z−1} dr by dominated convergence (`tendsto_Mreg`); for η > 0 insert
  V_ε on Re s = c', apply Fubini, and integrate in r first with Euler's integral
  at the complex scale λ = η − 2πiε (GammaIntegralComplex.lean):
  ∫_0^∞ e^{−ηr}W_ε(r)r^{z−1}dr = (2π)^{-1}∫ Γ(s)e^{−επis/2}(2π)^{−s}w̃(s)Γ(z−s)
  λ^{s−z} dτ (`Mreg_eq`); let η → 0+ under the integral sign (`tendsto_barnes`),
  the integrand being dominated by Lemma 3.1 (|Γ(z−s)| decays like
  e^{−π|t−τ|/2}, |λ^{s−z}| grows at most like e^{π|t−τ|/2}, and Γ(s)e^{−επis/2}
  is polynomial in τ against the Gaussian decay of w̃); finally
  (−2πiε)^{s−z} = (2π)^{s−z}e^{−iεπ(s−z)/2}.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file. Conventions as in KernelDefs.lean (ε = ±1
  is the sign, `lineInt` the normalised line integral, and (2π)^{−z} is
  written exp(−z log 2π)).
-/
import ZetaGap.Paper1.KernelDefs
import ZetaGap.Paper1.GammaIntegralComplex

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## The regularised Mellin transform and the Barnes integrand -/

/-- ∫_0^∞ e^{−ηr} W_ε(r) r^{z−1} dr, with r^{z−1} written exp((z−1) log r) (line 563-564). -/
noncomputable def Mreg (σ T ε η : ℝ) (z : ℂ) : ℂ :=
  ∫ r : ℝ in Ioi 0, Complex.exp ((z - 1) * (Real.log r : ℂ)) * Complex.exp (-(η : ℂ) * r) *
    W σ T ε r

/-- The integrand Γ(s) e^{−επis/2} (2π)^{−s} w̃(s) Γ(z−s) λ^{s−z} (line 568-571); the first
    four factors are `Vker σ T ε 1 s` (the V-integrand at r = 1, where (2πr)^{−s} = (2π)^{−s}). -/
noncomputable def barnesInt (σ T ε : ℝ) (lam z : ℂ) (s : ℂ) : ℂ :=
  Vker σ T ε 1 s * Complex.Gamma (z - s) * lam ^ (s - z)

/-- Vker(r)(s) = Vker(1)(s) · exp(−s log r) for r > 0 (log(2πr) = log 2π + log r). -/
theorem Vker_split (σ T ε : ℝ) {r : ℝ} (hr : 0 < r) (s : ℂ) :
    Vker σ T ε r s = Vker σ T ε 1 s * Complex.exp (-s * (Real.log r : ℂ)) := by
  unfold Vker
  rw [mul_one, Real.log_mul (by positivity) hr.ne', Complex.ofReal_add,
    show -s * ((Real.log (2 * Real.pi) : ℂ) + (Real.log r : ℂ)) =
      -s * (Real.log (2 * Real.pi) : ℂ) + -s * (Real.log r : ℂ) by ring, Complex.exp_add]
  ring

/-- ‖exp(w log r)‖ = r^{Re w} for r > 0. -/
theorem norm_exp_mul_log {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖Complex.exp (w * (Real.log r : ℂ))‖ = r ^ w.re := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos hr]
  congr 1
  simp [Complex.mul_re]
  ring

/-! ## Fubini for η > 0 (lines 565-572) -/

/-- The double integrand: e^{(z−1)log r} e^{−ηr} e^{2πiεr} · Vker(1)(c'+iτ) · e^{−(c'+iτ) log r}. -/
noncomputable def Gdbl (σ T ε η c' : ℝ) (z : ℂ) (r τ : ℝ) : ℂ :=
  Complex.exp ((z - 1) * (Real.log r : ℂ)) * Complex.exp (-(η : ℂ) * r) *
    Complex.exp (2 * Real.pi * I * ε * r) * Vker σ T ε 1 ((c' : ℂ) + (τ : ℂ) * I) *
    Complex.exp (-((c' : ℂ) + (τ : ℂ) * I) * (Real.log r : ℂ))

/-- The double integrand is integrable on (0,∞) × ℝ for 0 < c' < Re z, η > 0. -/
theorem integrable_Gdbl {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) {c' : ℝ} (hc : 0 < c') {z : ℂ} (hcz : c' < z.re) {η : ℝ} (hη : 0 < η) :
    Integrable (Function.uncurry (Gdbl σ T ε η c' z)) ((volume.restrict (Ioi 0)).prod volume) := by
  have hμ : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) =
      (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  -- the product bound
  have hf : IntegrableOn (fun r : ℝ => r ^ (z.re - c' - 1) * Real.exp (-(η * r))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi' (by linarith) hη
  have hg : Integrable fun τ : ℝ => ‖Vker σ T ε 1 ((c' : ℂ) + (τ : ℂ) * I)‖ :=
    (integrable_Vker_line hσ0 hσ1 hT hc hε one_pos).norm
  have hfg : Integrable (fun p : ℝ × ℝ => (p.1 ^ (z.re - c' - 1) * Real.exp (-(η * p.1))) *
      ‖Vker σ T ε 1 ((c' : ℂ) + (p.2 : ℂ) * I)‖) ((volume.restrict (Ioi 0)).prod volume) :=
    Integrable.mul_prod hf hg
  -- measurability
  have hmeas : AEStronglyMeasurable (Function.uncurry (Gdbl σ T ε η c' z))
      ((volume.restrict (Ioi 0)).prod volume) := by
    apply Measurable.aestronglyMeasurable
    unfold Gdbl Function.uncurry
    have hV : Measurable fun τ : ℝ => Vker σ T ε 1 ((c' : ℂ) + (τ : ℂ) * I) :=
      (continuous_Vker_line hσ0 T ε 1 hc).measurable
    have hV' : Measurable fun p : ℝ × ℝ => Vker σ T ε 1 ((c' : ℂ) + (p.2 : ℂ) * I) :=
      hV.comp measurable_snd
    fun_prop
  refine hfg.mono' hmeas ?_
  rw [hμ, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
  refine Eventually.of_forall fun p hp => le_of_eq ?_
  have hr : 0 < p.1 := hp.1
  unfold Gdbl Function.uncurry
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_exp_mul_log hr, norm_exp_mul_log hr,
    Complex.norm_exp, Complex.norm_exp]
  have h1 : (-(η : ℂ) * (p.1 : ℂ)).re = -(η * p.1) := by simp
  have h2 : (2 * Real.pi * I * (ε : ℂ) * (p.1 : ℂ)).re = 0 := by simp
  have h3 : (-((c' : ℂ) + (p.2 : ℂ) * I)).re = -c' := by simp
  have h4 : (z - 1).re = z.re - 1 := by simp
  rw [h1, h2, h3, h4, Real.exp_zero, mul_one]
  have h5 : p.1 ^ (z.re - c' - 1) = p.1 ^ (z.re - 1) * p.1 ^ (-c') := by
    rw [← Real.rpow_add hr]; congr 1; ring
  rw [h5]
  ring

/-- The inner integral in r (line 566-571): for 0 < c' < Re z and η > 0,
    ∫_0^∞ Gdbl(r, τ) dr = Vker(1)(s) Γ(z−s) λ^{−(z−s)}, λ = η − 2πiε, s = c'+iτ. -/
theorem integral_Gdbl_r {σ T : ℝ} (ε : ℝ) {c' : ℝ} {z : ℂ} (hcz : c' < z.re) {η : ℝ}
    (hη : 0 < η) (τ : ℝ) :
    ∫ r : ℝ in Ioi 0, Gdbl σ T ε η c' z r τ =
      Vker σ T ε 1 ((c' : ℂ) + (τ : ℂ) * I) *
        (Complex.Gamma (z - ((c' : ℂ) + (τ : ℂ) * I)) *
          ((η : ℂ) - 2 * Real.pi * I * ε) ^ (-(z - ((c' : ℂ) + (τ : ℂ) * I)))) := by
  set s : ℂ := (c' : ℂ) + (τ : ℂ) * I with hs
  set lam : ℂ := (η : ℂ) - 2 * Real.pi * I * ε with hlam
  have hsre : s.re = c' := by simp [hs]
  have ha : 0 < (z - s).re := by rw [Complex.sub_re, hsre]; linarith
  have hl : 0 < lam.re := by simp [hlam]; exact hη
  rw [← integral_cpow_mul_exp_neg_mul_Ioi_complex ha hl, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr : 0 < r := hr
  simp only
  unfold Gdbl
  have e1 : (r : ℂ) ^ (z - s - 1) = Complex.exp ((z - 1) * (Real.log r : ℂ)) *
      Complex.exp (-s * (Real.log r : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ← Complex.ofReal_log hr.le,
      ← Complex.exp_add]
    congr 1; ring
  have e2 : Complex.exp (-(lam * r)) = Complex.exp (-(η : ℂ) * r) *
      Complex.exp (2 * Real.pi * I * ε * r) := by
    rw [← Complex.exp_add]
    congr 1; rw [hlam]; ring
  rw [e1, e2]
  ring

/-- **The regularised identity** (lines 565-572): for 0 < c' < Re z and η > 0,
    ∫_0^∞ e^{−ηr} W_ε(r) r^{z−1} dr = (2π)^{-1} ∫ Vker(1)(s) Γ(z−s) (η−2πiε)^{s−z} dτ. -/
theorem Mreg_eq {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {c' : ℝ} (hc : 0 < c') {z : ℂ} (hcz : c' < z.re) {η : ℝ} (hη : 0 < η) :
    Mreg σ T ε η z = ((2 * Real.pi)⁻¹ : ℝ) *
      ∫ τ : ℝ, barnesInt σ T ε ((η : ℂ) - 2 * Real.pi * I * ε) z ((c' : ℂ) + (τ : ℂ) * I) := by
  unfold Mreg
  -- insert V on the line Re s = c' and rearrange, for r > 0
  have h1 : ∀ r ∈ Ioi (0 : ℝ),
      Complex.exp ((z - 1) * (Real.log r : ℂ)) * Complex.exp (-(η : ℂ) * r) * W σ T ε r =
        ((2 * Real.pi)⁻¹ : ℝ) * ∫ τ : ℝ, Gdbl σ T ε η c' z r τ := by
    intro r hr
    have hr : 0 < r := hr
    unfold W
    rw [V_eq_lineInt hσ0 hσ1 hT hε hr hc]
    unfold lineInt
    have hG : ∫ τ : ℝ, Gdbl σ T ε η c' z r τ = ∫ τ : ℝ,
        (Complex.exp ((z - 1) * (Real.log r : ℂ)) * Complex.exp (-(η : ℂ) * r) *
          Complex.exp (2 * Real.pi * I * ε * r)) * Vker σ T ε r ((c' : ℂ) + (τ : ℂ) * I) := by
      congr 1
      funext τ
      unfold Gdbl
      rw [Vker_split σ T ε hr]
      ring
    rw [hG, integral_const_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul]
  congr 1
  rw [integral_integral_swap (integrable_Gdbl hσ0 hσ1 hT hε hc hcz hη)]
  congr 1
  funext τ
  rw [integral_Gdbl_r ε hcz hη τ]
  unfold barnesInt
  rw [neg_sub]
  ring

/-! ## The limit η → 0+ on the Mellin side (lines 563-564) -/

/-- **Dominated convergence on the Mellin side**: ∫_0^∞ e^{−ηr} W_ε(r) r^{z−1} dr → Ŵ_ε(z)
    as η → 0+, for Re z > 0. -/
theorem tendsto_Mreg {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun η : ℝ => Mreg σ T ε η z) (𝓝[>] 0) (𝓝 (What σ T ε z)) := by
  rw [What_eq]
  unfold Mreg
  have hW : AEStronglyMeasurable (W σ T ε) (volume.restrict (Ioi 0)) :=
    (continuousOn_W hσ0 hσ1 hT hε).aestronglyMeasurable measurableSet_Ioi
  have hconv := mellinConvergent_W hσ0 hσ1 hT hε hz
  unfold MellinConvergent at hconv
  simp only [smul_eq_mul] at hconv
  apply tendsto_integral_filter_of_dominated_convergence
    (fun r : ℝ => ‖(r : ℂ) ^ (z - 1) * W σ T ε r‖)
  · refine Eventually.of_forall fun η => ?_
    exact (Measurable.aestronglyMeasurable (by fun_prop)).mul hW
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : 0 < η := hη
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun r hr => ?_
    have hr : 0 < r := hr
    rw [norm_mul, norm_mul, norm_exp_mul_log hr, Complex.norm_exp, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hr]
    have h1 : (-(η : ℂ) * (r : ℂ)).re = -(η * r) := by simp
    rw [h1]
    have h2 : Real.exp (-(η * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h3 : 0 ≤ r ^ (z - 1).re := Real.rpow_nonneg hr.le _
    calc r ^ (z - 1).re * Real.exp (-(η * r)) * ‖W σ T ε r‖
        ≤ r ^ (z - 1).re * 1 * ‖W σ T ε r‖ := by gcongr
      _ = r ^ (z - 1).re * ‖W σ T ε r‖ := by ring
  · exact hconv.norm
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun r hr => ?_
    have hr : 0 < r := hr
    have hcont : Continuous fun η : ℝ => Complex.exp ((z - 1) * (Real.log r : ℂ)) *
        Complex.exp (-(η : ℂ) * r) * W σ T ε r := by fun_prop
    have h : Tendsto (fun η : ℝ => Complex.exp ((z - 1) * (Real.log r : ℂ)) *
        Complex.exp (-(η : ℂ) * r) * W σ T ε r) (𝓝[>] 0)
        (𝓝 (Complex.exp ((z - 1) * (Real.log r : ℂ)) * Complex.exp (-((0 : ℝ) : ℂ) * r) *
          W σ T ε r)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    have e : Complex.exp ((z - 1) * (Real.log r : ℂ)) * Complex.exp (-((0 : ℝ) : ℂ) * r) *
        W σ T ε r = (r : ℂ) ^ (z - 1) * W σ T ε r := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ← Complex.ofReal_log hr.le]
      simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
      ring_nf
    rw [e] at h
    exact h

/-! ## The bound on λ^{s−z} and the dominated convergence on the τ side (lines 573-583) -/

/-- ‖λ^w‖ ≤ (2π)^{Re w} e^{(π/2)|Im w|} for Re λ ≥ 0, ‖λ‖ ≥ 2π and Re w ≤ 0. -/
theorem norm_cpow_le_of_re_nonneg {lam w : ℂ} (hre : 0 ≤ lam.re) (hn : 2 * Real.pi ≤ ‖lam‖)
    (hw : w.re ≤ 0) :
    ‖lam ^ w‖ ≤ (2 * Real.pi) ^ w.re * Real.exp (Real.pi / 2 * |w.im|) := by
  refine (Complex.norm_cpow_le lam w).trans ?_
  have h2π : 0 < 2 * Real.pi := by positivity
  have hl : 0 < ‖lam‖ := lt_of_lt_of_le h2π hn
  have harg : |Complex.arg lam| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre
  have h1 : ‖lam‖ ^ w.re ≤ (2 * Real.pi) ^ w.re := by
    rw [← neg_neg w.re, Real.rpow_neg hl.le, Real.rpow_neg h2π.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h2π _) (Real.rpow_le_rpow h2π.le hn (by linarith))
  have h2 : 1 / Real.exp (Complex.arg lam * w.im) ≤ Real.exp (Real.pi / 2 * |w.im|) := by
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have : |Complex.arg lam * w.im| ≤ Real.pi / 2 * |w.im| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right harg (abs_nonneg _)
    linarith [neg_abs_le (Complex.arg lam * w.im)]
  calc ‖lam‖ ^ w.re / Real.exp (Complex.arg lam * w.im)
      = ‖lam‖ ^ w.re * (1 / Real.exp (Complex.arg lam * w.im)) := by ring
    _ ≤ (2 * Real.pi) ^ w.re * Real.exp (Real.pi / 2 * |w.im|) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The dominating function for the Barnes integrand on Re s = c':
    ‖Vker(1)(c'+iτ)‖ · √2 Γ(Re z − c') (2π)^{c'−Re z} (1+2|Im z|) · (1+2|τ|). -/
noncomputable def bbound (σ T ε c' : ℝ) (z : ℂ) (τ : ℝ) : ℝ :=
  ‖Vker σ T ε 1 ((c' : ℂ) + (τ : ℂ) * I)‖ *
    (Real.sqrt 2 * Real.Gamma (z.re - c') * (2 * Real.pi) ^ (c' - z.re) * (1 + 2 * |z.im|)) *
    (1 + 2 * |τ|)

/-- z − (c'+iτ) = (Re z − c') + (Im z − τ) i, in the form of Lemma 3.1. -/
theorem sub_line_eq (z : ℂ) (c' τ : ℝ) :
    z - ((c' : ℂ) + (τ : ℂ) * I) = ((z.re - c' : ℝ) : ℂ) + ((z.im - τ : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp

/-- **The Barnes integrand is dominated** (lines 573-582): for 0 < c' < Re z ≤ c' + 3/2 and
    λ with Re λ ≥ 0, ‖λ‖ ≥ 2π, ‖barnesInt λ z (c'+iτ)‖ ≤ bbound τ. -/
theorem norm_barnesInt_le (σ T ε : ℝ) {c' : ℝ} (_hc : 0 < c') {z : ℂ} (hcz : c' < z.re)
    (hz : z.re ≤ c' + 3 / 2) {lam : ℂ} (hre : 0 ≤ lam.re) (hn : 2 * Real.pi ≤ ‖lam‖) (τ : ℝ) :
    ‖barnesInt σ T ε lam z ((c' : ℂ) + (τ : ℂ) * I)‖ ≤ bbound σ T ε c' z τ := by
  unfold barnesInt bbound
  rw [norm_mul, norm_mul]
  set s : ℂ := (c' : ℂ) + (τ : ℂ) * I with hs
  have hΓ : ‖Complex.Gamma (z - s)‖ ≤ Real.sqrt 2 * Real.Gamma (z.re - c') *
      (1 + 2 * |z.im - τ|) * Real.exp (-(Real.pi * |z.im - τ|) / 2) := by
    rw [hs, sub_line_eq]
    exact norm_Gamma_le_decay (by linarith) (by linarith) _
  have hre' : (s - z).re = c' - z.re := by simp [hs]
  have him' : (s - z).im = τ - z.im := by simp [hs]
  have hpow : ‖lam ^ (s - z)‖ ≤ (2 * Real.pi) ^ (c' - z.re) * Real.exp (Real.pi / 2 * |z.im - τ|) := by
    have := norm_cpow_le_of_re_nonneg hre hn (w := s - z) (by rw [hre']; linarith)
    rw [hre', him', abs_sub_comm] at this
    exact this
  have hG0 := Real.Gamma_pos_of_pos (by linarith : 0 < z.re - c')
  have hexp : Real.exp (-(Real.pi * |z.im - τ|) / 2) * Real.exp (Real.pi / 2 * |z.im - τ|) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hpoly : 1 + 2 * |z.im - τ| ≤ (1 + 2 * |z.im|) * (1 + 2 * |τ|) := by
    have := abs_sub z.im τ
    nlinarith [abs_nonneg z.im, abs_nonneg τ]
  calc ‖Vker σ T ε 1 s‖ * ‖Complex.Gamma (z - s)‖ * ‖lam ^ (s - z)‖
      ≤ ‖Vker σ T ε 1 s‖ * (Real.sqrt 2 * Real.Gamma (z.re - c') * (1 + 2 * |z.im - τ|) *
          Real.exp (-(Real.pi * |z.im - τ|) / 2)) *
          ((2 * Real.pi) ^ (c' - z.re) * Real.exp (Real.pi / 2 * |z.im - τ|)) := by
        gcongr
    _ = ‖Vker σ T ε 1 s‖ * (Real.sqrt 2 * Real.Gamma (z.re - c') * (2 * Real.pi) ^ (c' - z.re)) *
          (1 + 2 * |z.im - τ|) *
          (Real.exp (-(Real.pi * |z.im - τ|) / 2) * Real.exp (Real.pi / 2 * |z.im - τ|)) := by ring
    _ = ‖Vker σ T ε 1 s‖ * (Real.sqrt 2 * Real.Gamma (z.re - c') * (2 * Real.pi) ^ (c' - z.re)) *
          (1 + 2 * |z.im - τ|) := by rw [hexp, mul_one]
    _ ≤ ‖Vker σ T ε 1 s‖ * (Real.sqrt 2 * Real.Gamma (z.re - c') * (2 * Real.pi) ^ (c' - z.re)) *
          ((1 + 2 * |z.im|) * (1 + 2 * |τ|)) := by gcongr
    _ = _ := by ring

/-- The dominating function is integrable (0 < σ ≤ 1, T > 0, |ε| = 1, c' > 0). -/
theorem integrable_bbound {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {c' : ℝ} (hc : 0 < c') (z : ℂ) : Integrable (bbound σ T ε c' z) := by
  set n : ℕ := ⌈c'⌉₊ with hn
  have hcn : c' ≤ 3 / 2 + n := by linarith [Nat.le_ceil c']
  set K : ℝ := Real.sqrt 2 * Real.Gamma (z.re - c') * (2 * Real.pi) ^ (c' - z.re) * (1 + 2 * |z.im|)
    with hK
  have hcont : Continuous (bbound σ T ε c' z) := by
    unfold bbound
    exact ((continuous_Vker_line hσ0 T ε 1 hc).norm.mul continuous_const).mul (by fun_prop)
  refine (((integrable_moment hσ0 hσ1 hT (n + 2)).const_mul
    ((2 * Real.pi * 1) ^ (-c') * Vbd σ n c' * |K| * 2)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_))
  rw [Real.norm_eq_abs]
  unfold bbound
  rw [← hK, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * |τ|)]
  have h1 := norm_Vker_line_le hσ0 hT n hc hcn hε one_pos τ
  have h2 : 1 + 2 * |τ| ≤ 2 * (1 + |τ|) := by linarith [abs_nonneg τ]
  have hw := wR_nonneg hσ0 hT τ
  have hp : 0 ≤ (2 * Real.pi * 1) ^ (-c') * Vbd σ n c' := by
    have := Vbd_nonneg (σ := σ) n hc; positivity
  calc ‖Vker σ T ε 1 ((c' : ℂ) + (τ : ℂ) * I)‖ * |K| * (1 + 2 * |τ|)
      ≤ ((2 * Real.pi * 1) ^ (-c') * Vbd σ n c' * ((1 + |τ|) ^ (n + 1) * wR σ T τ)) * |K| *
          (2 * (1 + |τ|)) := by gcongr
    _ = (2 * Real.pi * 1) ^ (-c') * Vbd σ n c' * |K| * 2 * ((1 + |τ|) ^ (n + 2) * wR σ T τ) := by
        ring

/-- −2πiε ≠ 0 for ε = ±1. -/
theorem neg_two_pi_I_ne_zero {ε : ℝ} (hε : |ε| = 1) : (-(2 * Real.pi * I * ε) : ℂ) ≠ 0 := by
  intro h
  have := congrArg (fun x : ℂ => ‖x‖) h
  simp only [norm_zero, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, hε, Complex.norm_ofNat, abs_of_pos Real.pi_pos] at this
  linarith [Real.pi_pos]

theorem lam_re (ε η : ℝ) : ((η : ℂ) - 2 * Real.pi * I * ε).re = η := by simp

theorem lam_norm_ge {ε : ℝ} (hε : |ε| = 1) (η : ℝ) :
    2 * Real.pi ≤ ‖(η : ℂ) - 2 * Real.pi * I * ε‖ := by
  have him : ((η : ℂ) - 2 * Real.pi * I * ε).im = -(2 * Real.pi * ε) := by simp
  calc 2 * Real.pi = |((η : ℂ) - 2 * Real.pi * I * ε).im| := by
        rw [him, abs_neg, abs_mul, hε, mul_one, abs_of_pos (by positivity)]
    _ ≤ ‖(η : ℂ) - 2 * Real.pi * I * ε‖ := Complex.abs_im_le_norm _

/-- The Barnes integrand is continuous on the line Re s = c' (0 < c' < Re z, λ ≠ 0). -/
theorem continuous_barnesInt_line {σ : ℝ} (hσ : 0 < σ) (T ε : ℝ) {c' : ℝ} (hc : 0 < c') {z : ℂ}
    (hcz : c' < z.re) {lam : ℂ} (hl : lam ≠ 0) :
    Continuous fun τ : ℝ => barnesInt σ T ε lam z ((c' : ℂ) + (τ : ℂ) * I) := by
  unfold barnesInt
  have hΓ : Continuous fun τ : ℝ => Complex.Gamma (z - ((c' : ℂ) + (τ : ℂ) * I)) := by
    rw [continuous_iff_continuousAt]
    intro τ
    refine (Complex.differentiableAt_Gamma _ ?_).continuousAt.comp (by fun_prop)
    intro m h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hp : Continuous fun τ : ℝ => lam ^ (((c' : ℂ) + (τ : ℂ) * I) - z) := by
    rw [continuous_iff_continuousAt]
    intro τ
    exact (continuousAt_const_cpow hl).comp (by fun_prop)
  exact ((continuous_Vker_line hσ T ε 1 hc).mul hΓ).mul hp

/-- The Barnes integrand at λ = −2πiε is integrable on Re s = c' (absolute convergence,
    line 554). -/
theorem integrable_barnesInt {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) {c' : ℝ} (hc : 0 < c') {z : ℂ} (hcz : c' < z.re) (hz : z.re ≤ c' + 3 / 2) :
    Integrable fun τ : ℝ => barnesInt σ T ε (-(2 * Real.pi * I * ε)) z ((c' : ℂ) + (τ : ℂ) * I) := by
  have hl0 : (-(2 * Real.pi * I * ε) : ℂ) ≠ 0 := neg_two_pi_I_ne_zero hε
  have hl : (-(2 * Real.pi * I * ε) : ℂ) = ((0 : ℝ) : ℂ) - 2 * Real.pi * I * ε := by simp
  refine (integrable_bbound hσ0 hσ1 hT hε hc z).mono'
    (continuous_barnesInt_line hσ0 T ε hc hcz hl0).aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  rw [hl]
  exact norm_barnesInt_le σ T ε hc hcz hz (by rw [lam_re]) (lam_norm_ge hε 0) τ

/-- **Dominated convergence on the τ side** (lines 573-583): the Barnes integral at
    λ = η − 2πiε tends to the one at λ = −2πiε as η → 0+. -/
theorem tendsto_barnes {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {c' : ℝ} (hc : 0 < c') {z : ℂ} (hcz : c' < z.re) (hz : z.re ≤ c' + 3 / 2) :
    Tendsto (fun η : ℝ => ∫ τ : ℝ, barnesInt σ T ε ((η : ℂ) - 2 * Real.pi * I * ε) z
        ((c' : ℂ) + (τ : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (∫ τ : ℝ, barnesInt σ T ε (-(2 * Real.pi * I * ε)) z ((c' : ℂ) + (τ : ℂ) * I))) := by
  have hl0 : (-(2 * Real.pi * I * ε) : ℂ) ≠ 0 := neg_two_pi_I_ne_zero hε
  have hslit : (-(2 * Real.pi * I * ε) : ℂ) ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simp only [Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    intro h
    have hε0 : ε ≠ 0 := by intro h0; rw [h0, abs_zero] at hε; norm_num at hε
    have : (2 * Real.pi) * ε = 0 := by nlinarith [h]
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith [Real.pi_pos]
    · exact hε0 h1
  apply tendsto_integral_filter_of_dominated_convergence (bbound σ T ε c' z)
  · refine Eventually.of_forall fun η => ?_
    have hη0 : ((η : ℂ) - 2 * Real.pi * I * ε) ≠ 0 := by
      intro h
      have := congrArg (fun x : ℂ => ‖x‖) h
      simp only [norm_zero] at this
      linarith [lam_norm_ge hε η, Real.pi_pos]
    exact (continuous_barnesInt_line hσ0 T ε hc hcz hη0).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : 0 < η := hη
    refine Eventually.of_forall fun τ => ?_
    exact norm_barnesInt_le σ T ε hc hcz hz (by rw [lam_re]; exact hη.le) (lam_norm_ge hε η) τ
  · exact integrable_bbound hσ0 hσ1 hT hε hc z
  · refine Eventually.of_forall fun τ => ?_
    unfold barnesInt
    apply Tendsto.mul tendsto_const_nhds
    have hbase : Tendsto (fun η : ℝ => (η : ℂ) - 2 * Real.pi * I * ε) (𝓝[>] 0)
        (𝓝 (-(2 * Real.pi * I * ε))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hcont : Continuous fun η : ℝ => (η : ℂ) - 2 * Real.pi * I * ε := by fun_prop
      have := hcont.tendsto 0
      simpa using this
    exact ((continuousAt_cpow_const hslit).tendsto).comp hbase

/-! ## Proposition 3.3 (lines 548-560) -/

/-- The raw form of Proposition 3.3: Ŵ_ε(z) = (2π)^{-1} ∫ Vker(1)(s) Γ(z−s) (−2πiε)^{s−z} dτ on
    Re s = c', for 0 < c' < Re z ≤ c' + 3/2. -/
theorem What_eq_barnes_raw {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) {c' : ℝ} (hc : 0 < c') {z : ℂ} (hcz : c' < z.re) (hz : z.re ≤ c' + 3 / 2) :
    What σ T ε z = ((2 * Real.pi)⁻¹ : ℝ) *
      ∫ τ : ℝ, barnesInt σ T ε (-(2 * Real.pi * I * ε)) z ((c' : ℂ) + (τ : ℂ) * I) := by
  have h1 := tendsto_Mreg hσ0 hσ1 hT hε (by linarith : 0 < z.re)
  have h2 := (tendsto_barnes hσ0 hσ1 hT hε hc hcz hz).const_mul (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
  have h3 : Tendsto (fun η : ℝ => Mreg σ T ε η z) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi)⁻¹ : ℝ) *
        ∫ τ : ℝ, barnesInt σ T ε (-(2 * Real.pi * I * ε)) z ((c' : ℂ) + (τ : ℂ) * I))) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (Mreg_eq hσ0 hσ1 hT hε hc hcz hη).symm
  exact tendsto_nhds_unique h1 h3

/-- log(−2πiε) = log 2π − επi/2 for ε = ±1. -/
theorem log_neg_two_pi_I {ε : ℝ} (hε : |ε| = 1) :
    Complex.log (-(2 * Real.pi * I * ε)) = (Real.log (2 * Real.pi) : ℂ) - ε * (Real.pi / 2) * I := by
  rcases abs_eq (zero_le_one) |>.mp hε with h | h
  · rw [h]
    have e : (-(2 * Real.pi * I * ((1 : ℝ) : ℂ)) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * (-I) := by
      push_cast; ring
    rw [e, Complex.log_ofReal_mul (by positivity) (by simp), Complex.log_neg_I]
    push_cast; ring
  · rw [h]
    have e : (-(2 * Real.pi * I * ((-1 : ℝ) : ℂ)) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e, Complex.log_ofReal_mul (by positivity) I_ne_zero, Complex.log_I]
    push_cast; ring

/-- The integrand of Proposition 3.3: Γ(s)Γ(z−s) e^{−επis} w̃(s). -/
noncomputable def barnesKer (σ T ε : ℝ) (z : ℂ) (s : ℂ) : ℂ :=
  Complex.Gamma s * Complex.Gamma (z - s) * Complex.exp (-(ε : ℂ) * Real.pi * I * s) * wtilde σ T s

/-- barnesInt at λ = −2πiε is (2π)^{−z} e^{iεπz/2} times the integrand of Proposition 3.3. -/
theorem barnesInt_eq {ε : ℝ} (hε : |ε| = 1) (σ T : ℝ) (z s : ℂ) :
    barnesInt σ T ε (-(2 * Real.pi * I * ε)) z s =
      Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) * Complex.exp ((ε : ℂ) * Real.pi * I * z / 2) *
        barnesKer σ T ε z s := by
  have hl0 : (-(2 * Real.pi * I * ε) : ℂ) ≠ 0 := neg_two_pi_I_ne_zero hε
  unfold barnesInt barnesKer Vker
  rw [Complex.cpow_def_of_ne_zero hl0, log_neg_two_pi_I hε, mul_one]
  have key : Complex.exp (((-ε : ℝ) : ℂ) * Real.pi * I * s / 2) *
      Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp (((Real.log (2 * Real.pi) : ℂ) - ε * (Real.pi / 2) * I) * (s - z)) =
      Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) * Complex.exp ((ε : ℂ) * Real.pi * I * z / 2) *
        Complex.exp (-(ε : ℂ) * Real.pi * I * s) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (Complex.Gamma s * wtilde σ T s * Complex.Gamma (z - s)) * key

/-- **Proposition 3.3** (lines 548-560): for 0 < c' < Re z ≤ c' + 3/2 and ε = ±1,
    Ŵ_ε(z) = (2π)^{−z} e^{iεπz/2} (2πi)^{-1} ∫_{(c')} Γ(s)Γ(z−s) e^{−επis} w̃(s) ds,
    with (2π)^{−z} = exp(−z log 2π). -/
theorem What_eq_barnes {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {c' : ℝ} (hc : 0 < c') {z : ℂ} (hcz : c' < z.re) (hz : z.re ≤ c' + 3 / 2) :
    What σ T ε z = Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp ((ε : ℂ) * Real.pi * I * z / 2) * lineInt (barnesKer σ T ε z) c' := by
  rw [What_eq_barnes_raw hσ0 hσ1 hT hε hc hcz hz]
  unfold lineInt
  simp_rw [barnesInt_eq hε]
  rw [integral_const_mul]
  ring

/-- **Proposition 3.3, absolute convergence**: the integrand Γ(s)Γ(z−s)e^{−επis}w̃(s) is
    integrable on Re s = c' for 0 < c' < Re z ≤ c' + 3/2. -/
theorem integrable_barnesKer {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) {c' : ℝ} (hc : 0 < c') {z : ℂ} (hcz : c' < z.re) (hz : z.re ≤ c' + 3 / 2) :
    Integrable fun τ : ℝ => barnesKer σ T ε z ((c' : ℂ) + (τ : ℂ) * I) := by
  have h := integrable_barnesInt hσ0 hσ1 hT hε hc hcz hz
  simp_rw [barnesInt_eq hε] at h
  have hC : Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp ((ε : ℂ) * Real.pi * I * z / 2) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have h2 := h.const_mul (Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp ((ε : ℂ) * Real.pi * I * z / 2))⁻¹
  refine h2.congr (Eventually.of_forall fun τ => ?_)
  simp only
  rw [← mul_assoc, inv_mul_cancel₀ hC, one_mul]

/-! ## The value at z = 1 (lines 555-559) -/

/-- e^{εx}/(2 cosh x) = 1/(1 + e^{−2εx}) for ε = ±1. -/
theorem exp_div_two_cosh {ε : ℝ} (hε : |ε| = 1) (x : ℝ) :
    Real.exp (ε * x) / (2 * Real.cosh x) = 1 / (1 + Real.exp (-(2 * ε * x))) := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have he : 0 < 1 + Real.exp (-(2 * ε * x)) := by positivity
  rw [div_eq_div_iff (by positivity) he.ne', Real.cosh_eq]
  rcases abs_eq (zero_le_one) |>.mp hε with h | h
  · rw [h]
    have e1 : Real.exp (1 * x) = Real.exp x := by rw [one_mul]
    have e2 : Real.exp (1 * x) * Real.exp (-(2 * 1 * x)) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination e1 + e2
  · rw [h]
    have e1 : Real.exp (-1 * x) = Real.exp (-x) := by congr 1; ring
    have e2 : Real.exp (-1 * x) * Real.exp (-(2 * -1 * x)) = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination e1 + e2

/-- The integrand of Proposition 3.3 at z = 1 on Re s = 1/2:
    Γ(s)Γ(1−s)e^{−επis}w̃(s) = (π/cosh πτ) e^{−επi/2} e^{επτ} w(τ). -/
theorem barnesKer_one_half {ε : ℝ} (σ T τ : ℝ) :
    barnesKer σ T ε 1 (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) =
      ((Real.pi / Real.cosh (Real.pi * τ) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * Real.pi * I / 2) *
        ((Real.exp (ε * Real.pi * τ) : ℝ) : ℂ) * ((wR σ T τ : ℝ) : ℂ) := by
  unfold barnesKer
  have hs : (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) = 1 / 2 + (τ : ℂ) * I := by push_cast; ring
  rw [hs, show (1 : ℂ) - (1 / 2 + (τ : ℂ) * I) = 1 / 2 - (τ : ℂ) * I by ring,
    Gamma_half_mul_Gamma_half_sub, wtilde_half, w_eq_wR_ofReal]
  have hc : Complex.cosh ((Real.pi : ℂ) * τ) = ((Real.cosh (Real.pi * τ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cosh]; push_cast; ring_nf
  have he : Complex.exp (-(ε : ℂ) * Real.pi * I * (1 / 2 + (τ : ℂ) * I)) =
      Complex.exp (-(ε : ℂ) * Real.pi * I / 2) * ((Real.exp (ε * Real.pi * τ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hc, he]
  push_cast
  ring

/-- **Proposition 3.3 at z = 1** (line 557-558): Ŵ_ε(1) = (2π)^{-1} ∫ w(τ)/(1+e^{−2επτ}) dτ. -/
theorem What_one {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1) :
    What σ T ε 1 = (((2 * Real.pi)⁻¹ * ∫ τ : ℝ, wR σ T τ / (1 + Real.exp (-(2 * ε * (Real.pi * τ)))) :
      ℝ) : ℂ) := by
  rw [What_eq_barnes hσ0 hσ1 hT hε (c' := 1 / 2) (by norm_num) (by norm_num) (by norm_num)]
  unfold lineInt
  simp_rw [barnesKer_one_half]
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the constant factors: exp(−log 2π) e^{επi/2} e^{−επi/2} = (2π)^{-1}
  have hc1 : Complex.exp (-(1 : ℂ) * (Real.log (2 * Real.pi) : ℂ)) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    rw [neg_one_mul, Complex.exp_neg, Complex.ofReal_log hπ.le, Complex.exp_log (by exact_mod_cast hπ.ne')]
    push_cast; ring
  have hc2 : Complex.exp ((ε : ℂ) * Real.pi * I * 1 / 2) * Complex.exp (-(ε : ℂ) * Real.pi * I / 2) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  -- pull the constant phase out of the integral and turn the integral into a real one
  have hint : ∫ τ : ℝ, ((Real.pi / Real.cosh (Real.pi * τ) : ℝ) : ℂ) *
      Complex.exp (-(ε : ℂ) * Real.pi * I / 2) * ((Real.exp (ε * Real.pi * τ) : ℝ) : ℂ) *
      ((wR σ T τ : ℝ) : ℂ) = Complex.exp (-(ε : ℂ) * Real.pi * I / 2) *
      ((∫ τ : ℝ, Real.pi / Real.cosh (Real.pi * τ) * Real.exp (ε * Real.pi * τ) * wR σ T τ : ℝ) : ℂ) := by
    have e1 : (fun τ : ℝ => ((Real.pi / Real.cosh (Real.pi * τ) : ℝ) : ℂ) *
        Complex.exp (-(ε : ℂ) * Real.pi * I / 2) * ((Real.exp (ε * Real.pi * τ) : ℝ) : ℂ) *
        ((wR σ T τ : ℝ) : ℂ)) = fun τ : ℝ => Complex.exp (-(ε : ℂ) * Real.pi * I / 2) *
        ((Real.pi / Real.cosh (Real.pi * τ) * Real.exp (ε * Real.pi * τ) * wR σ T τ : ℝ) : ℂ) := by
      funext τ; push_cast; ring
    rw [e1, integral_const_mul]
    congr 1
    exact integral_ofReal
  rw [hint]
  -- the real integrand is 2π · w(τ)/(1+e^{−2επτ})
  have hreal : ∀ τ : ℝ, Real.pi / Real.cosh (Real.pi * τ) * Real.exp (ε * Real.pi * τ) * wR σ T τ =
      2 * Real.pi * (wR σ T τ / (1 + Real.exp (-(2 * ε * (Real.pi * τ))))) := by
    intro τ
    have h := exp_div_two_cosh hε (Real.pi * τ)
    have hc : 0 < Real.cosh (Real.pi * τ) := Real.cosh_pos _
    have he : 0 < 1 + Real.exp (-(2 * ε * (Real.pi * τ))) := by positivity
    rw [div_eq_div_iff (by positivity) he.ne'] at h
    have hE : Real.exp (ε * (Real.pi * τ)) =
        2 * Real.cosh (Real.pi * τ) / (1 + Real.exp (-(2 * ε * (Real.pi * τ)))) := by
      rw [eq_div_iff he.ne']; linarith [h]
    rw [show ε * Real.pi * τ = ε * (Real.pi * τ) by ring, hE]
    field_simp
  simp_rw [hreal]
  rw [integral_const_mul]
  rw [hc1]
  calc (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Complex.exp ((ε : ℂ) * Real.pi * I * 1 / 2) *
        ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (Complex.exp (-(ε : ℂ) * Real.pi * I / 2) *
          ((2 * Real.pi * ∫ τ : ℝ, wR σ T τ / (1 + Real.exp (-(2 * ε * (Real.pi * τ)))) : ℝ) : ℂ)))
      = (Complex.exp ((ε : ℂ) * Real.pi * I * 1 / 2) * Complex.exp (-(ε : ℂ) * Real.pi * I / 2)) *
        ((((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
          (2 * Real.pi * ∫ τ : ℝ, wR σ T τ / (1 + Real.exp (-(2 * ε * (Real.pi * τ)))))) : ℝ) : ℂ) := by
        push_cast; ring
    _ = _ := by
        rw [hc2, one_mul]
        congr 1
        field_simp

/-- w(τ)/(1+e^{−2επτ}) is integrable (0 ≤ it ≤ w(τ)). -/
theorem integrable_wR_div {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (ε : ℝ) :
    Integrable fun τ : ℝ => wR σ T τ / (1 + Real.exp (-(2 * ε * (Real.pi * τ)))) := by
  have hcont : Continuous fun τ : ℝ => wR σ T τ / (1 + Real.exp (-(2 * ε * (Real.pi * τ)))) :=
    (continuous_wR σ T).div (by fun_prop) fun τ => by positivity
  refine (integrable_wR hσ0 hσ1 hT).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := wR_nonneg hσ0 hT τ; positivity)]
  have he : 1 ≤ 1 + Real.exp (-(2 * ε * (Real.pi * τ))) := by linarith [Real.exp_pos (-(2 * ε * (Real.pi * τ)))]
  exact div_le_self (wR_nonneg hσ0 hT τ) he

/-- 1/(1+e^{−a}) + 1/(1+e^{a}) = 1. -/
theorem inv_one_add_exp_add (a : ℝ) :
    1 / (1 + Real.exp (-a)) + 1 / (1 + Real.exp a) = 1 := by
  have h1 : 0 < 1 + Real.exp (-a) := by positivity
  have h2 : 0 < 1 + Real.exp a := by positivity
  have h3 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  field_simp
  nlinarith [h3]

/-- **Ŵ(1) = 𝔪(w)** (line 558; used in Theorem 4.12, line 1437-1438). -/
theorem Whatsum_one {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    Whatsum σ T 1 = ((mw σ T : ℝ) : ℂ) := by
  unfold Whatsum
  rw [What_one hσ0 hσ1 hT (ε := 1) (by simp), What_one hσ0 hσ1 hT (ε := -1) (by simp)]
  rw [← Complex.ofReal_add]
  congr 1
  unfold mw
  rw [← mul_add, ← integral_add (integrable_wR_div hσ0 hσ1 hT 1) (integrable_wR_div hσ0 hσ1 hT (-1))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp only
  have := inv_one_add_exp_add (2 * (Real.pi * τ))
  have e1 : -(2 * (1 : ℝ) * (Real.pi * τ)) = -(2 * (Real.pi * τ)) := by ring
  have e2 : -(2 * (-1 : ℝ) * (Real.pi * τ)) = 2 * (Real.pi * τ) := by ring
  rw [e1, e2]
  have h1 : 0 < 1 + Real.exp (-(2 * (Real.pi * τ))) := by positivity
  have h2 : 0 < 1 + Real.exp (2 * (Real.pi * τ)) := by positivity
  calc wR σ T τ / (1 + Real.exp (-(2 * (Real.pi * τ)))) + wR σ T τ / (1 + Real.exp (2 * (Real.pi * τ)))
      = wR σ T τ * (1 / (1 + Real.exp (-(2 * (Real.pi * τ)))) + 1 / (1 + Real.exp (2 * (Real.pi * τ)))) := by
        ring
    _ = wR σ T τ := by rw [this, mul_one]

end ZetaGap.Paper1
