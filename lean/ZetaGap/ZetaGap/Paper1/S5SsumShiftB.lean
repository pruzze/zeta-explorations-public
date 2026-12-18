/-
  ZetaGap/Paper1/S5SsumShiftB.lean -- tools for the contour argument in the proof of Lemma
  lem:Ssum(a) of paper 1 (lines 1593-1620 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`;
  milestone M5e). The double shift itself is in S5SsumShift.lean.

  * `cop_sds μ φ ω f` := ∫ ω(t) f(φ(t)) dμ(t), a parametrized contour integral covering both
    `lineInt f c` (the line Re z = c, weight (2π)⁻¹: `lineInt_eq_cop_sds`) and `resCirc f 0 r`
    (the circle |z| = r on (0, 2π], weight (2πi)⁻¹ r e^{iθ} i: `resCirc_eq_cop_sds`);
    linearity (`cop_add_sds`), Fubini (`cop_swap_sds`) and integrability of the partial
    integrals (`cop_int_left_sds`, `cop_int_right_sds`) for a jointly integrable integrand;
  * `GoodC_sds μ φ ω m E`: a contour avoiding 0 in Re z ≥ −3/16, with an integrable majorant m
    of |ω(t)| |E(φ(t))| (|Im φ(t)| + 3)^{1/16}; for two such contours and N with
    |N(z,w)| ≤ K_N (|Im z|+3)^{1/16} (|Im w|+3)^{1/16}, the integrand E₁(z) E₂(w) N(z,w) is
    jointly integrable (`pair_integrable_sds`) and its iterated contour integral is
    ≤ K_N ∫m₁ ∫m₂ (`cop_double_bound_sds`);
  * |P̂(z)| ≤ C₀/(Ly |z|²) for |z| ≥ 1/Ly, C₀ = Σ_j |p_j| j! (`norm_Phat_le_sds`);
  * the three contours of the argument for E(z) = e^{κz} P̂(z) Q(z): the lines Re z = 1 and
    Re z = −1/8 (`goodLine_sds`, majorant (2π)⁻¹ e^{κc} 256 C₀ K_Q Ly⁻¹ (1+|t|)^{−3/2}) and the
    circle |z| = 1/Ly (`goodCirc_sds`, majorant (2π)⁻¹ Ly⁻¹ 12 C₀ K_Q, using κ ≤ Ly);
  * the single line shift (`shift_sds`): for G holomorphic on Re w > −7/32 with
    |G(w)| ≤ B (|Im w|+3)^{1/8} on Re w ≥ −3/16, the integral of e^{κw} P̂(w) G(w) over
    Re w = 1 equals the integral over Re w = −1/8 plus the circle integral around the pole
    w = 0 (of order ≤ deg P + 1), radius 1/Ly; from `lineInt_sub_eq_resCirc_of_bound`.
-/
import ZetaGap.Paper1.S5SsumADefs

open Complex MeasureTheory Set Filter Topology

namespace ZetaGap.Paper1

/-- A parametrized contour integral ∫ ω(t) f(φ(t)) dμ(t). -/
noncomputable def cop_sds (μ : Measure ℝ) (φ ω : ℝ → ℂ) (f : ℂ → ℂ) : ℂ :=
  ∫ t, ω t * f (φ t) ∂μ

/-- The weight (2π)⁻¹ of a vertical line (`lineInt`). -/
noncomputable def ωL_sds : ℝ → ℂ := fun _ => (((2 * Real.pi)⁻¹ : ℝ) : ℂ)

/-- The parametrization t ↦ c + it of the line Re z = c. -/
noncomputable def φL_sds (c : ℝ) : ℝ → ℂ := fun t => (c : ℂ) + t * I

/-- Lebesgue measure on (0, 2π], the parameter range of a circle. -/
noncomputable abbrev μC_sds : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))

/-- The weight (2πi)⁻¹ · (d/dθ) r e^{iθ} of the circle |z| = r (`resCirc` around 0). -/
noncomputable def ωC_sds (r : ℝ) : ℝ → ℂ := fun θ => (2 * Real.pi * I)⁻¹ * (circleMap 0 r θ * I)

theorem lineInt_eq_cop_sds (f : ℂ → ℂ) (c : ℝ) :
    lineInt f c = cop_sds volume (φL_sds c) ωL_sds f := by
  unfold lineInt cop_sds φL_sds ωL_sds
  rw [integral_const_mul]

theorem resCirc_eq_cop_sds (f : ℂ → ℂ) (r : ℝ) :
    resCirc f 0 r = cop_sds μC_sds (circleMap 0 r) (ωC_sds r) f := by
  unfold resCirc circleIntegral cop_sds ωC_sds
  rw [intervalIntegral.integral_of_le (by positivity), ← integral_const_mul]
  congr 1
  funext θ
  rw [deriv_circleMap, smul_eq_mul]
  ring

theorem cop_congr_sds {μ : Measure ℝ} {φ ω : ℝ → ℂ} {f g : ℂ → ℂ}
    (h : ∀ s, f (φ s) = g (φ s)) : cop_sds μ φ ω f = cop_sds μ φ ω g := by
  unfold cop_sds
  congr 1
  funext s
  rw [h s]

theorem cop_add_sds {μ : Measure ℝ} {φ ω : ℝ → ℂ} {f g : ℂ → ℂ}
    (hf : Integrable (fun s => ω s * f (φ s)) μ) (hg : Integrable (fun s => ω s * g (φ s)) μ) :
    cop_sds μ φ ω (fun z => f z + g z) = cop_sds μ φ ω f + cop_sds μ φ ω g := by
  unfold cop_sds
  simp_rw [mul_add]
  exact integral_add hf hg

/-- Fubini for two contour integrals of a jointly integrable integrand. -/
theorem cop_swap_sds {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {φ ψ ω ϖ : ℝ → ℂ}
    {H : ℂ → ℂ → ℂ}
    (hI : Integrable (fun p : ℝ × ℝ => ω p.1 * ϖ p.2 * H (φ p.1) (ψ p.2)) (μ.prod ν)) :
    cop_sds μ φ ω (fun z => cop_sds ν ψ ϖ (fun w => H z w)) =
      cop_sds ν ψ ϖ (fun w => cop_sds μ φ ω (fun z => H z w)) := by
  unfold cop_sds
  have e1 : ∀ s, ω s * ∫ t, ϖ t * H (φ s) (ψ t) ∂ν = ∫ t, ω s * ϖ t * H (φ s) (ψ t) ∂ν := by
    intro s
    rw [← integral_const_mul]
    congr 1
    funext t
    ring
  have e2 : ∀ t, ϖ t * ∫ s, ω s * H (φ s) (ψ t) ∂μ = ∫ s, ω s * ϖ t * H (φ s) (ψ t) ∂μ := by
    intro t
    rw [← integral_const_mul]
    congr 1
    funext s
    ring
  simp_rw [e1, e2]
  exact integral_integral_swap (f := fun s t => ω s * ϖ t * H (φ s) (ψ t)) hI

theorem cop_int_left_sds {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {φ ψ ω ϖ : ℝ → ℂ}
    {H : ℂ → ℂ → ℂ}
    (hI : Integrable (fun p : ℝ × ℝ => ω p.1 * ϖ p.2 * H (φ p.1) (ψ p.2)) (μ.prod ν)) :
    Integrable (fun s => ω s * (fun z => cop_sds ν ψ ϖ (fun w => H z w)) (φ s)) μ := by
  refine hI.integral_prod_left.congr (Eventually.of_forall fun s => ?_)
  simp only [cop_sds]
  rw [← integral_const_mul]
  congr 1
  funext t
  ring

theorem cop_int_right_sds {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {φ ψ ω ϖ : ℝ → ℂ}
    {H : ℂ → ℂ → ℂ}
    (hI : Integrable (fun p : ℝ × ℝ => ω p.1 * ϖ p.2 * H (φ p.1) (ψ p.2)) (μ.prod ν)) :
    Integrable (fun t => ϖ t * (fun w => cop_sds μ φ ω (fun z => H z w)) (ψ t)) ν := by
  refine hI.integral_prod_right.congr (Eventually.of_forall fun t => ?_)
  simp only [cop_sds]
  rw [← integral_const_mul]
  congr 1
  funext s
  ring

/-- ρ(z) = (|Im z| + 3)^{1/16}. -/
noncomputable def rho_sds (z : ℂ) : ℝ := (|z.im| + 3) ^ (1 / 16 : ℝ)

theorem rho_pos_sds (z : ℂ) : 0 < rho_sds z := by
  unfold rho_sds
  positivity

/-- A contour (μ, φ, ω) in Re z > −7/32, Re z ≥ −3/16, with an integrable majorant m of
    |ω(t)| |E(φ(t))| ρ(φ(t)), E ∘ φ continuous. -/
structure GoodC_sds (μ : Measure ℝ) (φ ω : ℝ → ℂ) (m : ℝ → ℝ) (E : ℂ → ℂ) : Prop where
  cφ : Continuous φ
  cω : Continuous ω
  re7 : ∀ s, -7 / 32 < (φ s).re
  re3 : ∀ s, -3 / 16 ≤ (φ s).re
  cE : Continuous fun s => E (φ s)
  im : Integrable m μ
  bd : ∀ s, ‖ω s‖ * (‖E (φ s)‖ * rho_sds (φ s)) ≤ m s

theorem GoodC_sds.nonneg {μ : Measure ℝ} {φ ω : ℝ → ℂ} {m : ℝ → ℝ} {E : ℂ → ℂ}
    (h : GoodC_sds μ φ ω m E) (s : ℝ) : 0 ≤ m s :=
  le_trans (by have := rho_pos_sds (φ s); positivity) (h.bd s)

theorem KN_nonneg_sds {N : ℂ → ℂ → ℂ} {KN : ℝ}
    (hNb : ∀ z w : ℂ, -3 / 16 ≤ z.re → -3 / 16 ≤ w.re →
      ‖N z w‖ ≤ KN * rho_sds z * rho_sds w) : 0 ≤ KN := by
  have h := hNb 0 0 (by norm_num) (by norm_num)
  have h0 := rho_pos_sds 0
  by_contra hK
  replace hK := not_le.mp hK
  have : KN * rho_sds 0 * rho_sds 0 < 0 := by
    have := mul_neg_of_neg_of_pos hK h0
    exact mul_neg_of_neg_of_pos this h0
  linarith [norm_nonneg (N 0 0)]

/-- Joint integrability of E₁(z) E₂(w) N(z,w) on the product of two good contours. -/
theorem pair_integrable_sds {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {φ ψ ω ϖ : ℝ → ℂ}
    {m1 m2 : ℝ → ℝ} {E1 E2 : ℂ → ℂ} {N : ℂ → ℂ → ℂ} {KN : ℝ}
    (h1 : GoodC_sds μ φ ω m1 E1) (h2 : GoodC_sds ν ψ ϖ m2 E2)
    (hNc : ContinuousOn (fun p : ℂ × ℂ => N p.1 p.2) {p | -7 / 32 < p.1.re ∧ -7 / 32 < p.2.re})
    (hNb : ∀ z w : ℂ, -3 / 16 ≤ z.re → -3 / 16 ≤ w.re →
      ‖N z w‖ ≤ KN * rho_sds z * rho_sds w) :
    Integrable (fun p : ℝ × ℝ => ω p.1 * ϖ p.2 * (E1 (φ p.1) * E2 (ψ p.2) * N (φ p.1) (ψ p.2)))
      (μ.prod ν) := by
  have hKN := KN_nonneg_sds hNb
  have hcN : Continuous fun p : ℝ × ℝ => N (φ p.1) (ψ p.2) :=
    hNc.comp_continuous (f := fun p : ℝ × ℝ => (φ p.1, ψ p.2))
      ((h1.cφ.comp continuous_fst).prodMk (h2.cφ.comp continuous_snd))
      (fun p => ⟨h1.re7 _, h2.re7 _⟩)
  have hc : Continuous fun p : ℝ × ℝ =>
      ω p.1 * ϖ p.2 * (E1 (φ p.1) * E2 (ψ p.2) * N (φ p.1) (ψ p.2)) :=
    ((h1.cω.comp continuous_fst).mul (h2.cω.comp continuous_snd)).mul
      (((h1.cE.comp continuous_fst).mul (h2.cE.comp continuous_snd)).mul hcN)
  refine Integrable.mono' ((h1.im.const_mul KN).mul_prod h2.im) hc.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hN := hNb _ _ (h1.re3 p.1) (h2.re3 p.2)
  have b1 := h1.bd p.1
  have b2 := h2.bd p.2
  have r1 := rho_pos_sds (φ p.1)
  have r2 := rho_pos_sds (ψ p.2)
  simp only [norm_mul]
  calc ‖ω p.1‖ * ‖ϖ p.2‖ * (‖E1 (φ p.1)‖ * ‖E2 (ψ p.2)‖ * ‖N (φ p.1) (ψ p.2)‖)
      ≤ ‖ω p.1‖ * ‖ϖ p.2‖ * (‖E1 (φ p.1)‖ * ‖E2 (ψ p.2)‖ *
          (KN * rho_sds (φ p.1) * rho_sds (ψ p.2))) := by gcongr
    _ = KN * (‖ω p.1‖ * (‖E1 (φ p.1)‖ * rho_sds (φ p.1))) *
          (‖ϖ p.2‖ * (‖E2 (ψ p.2)‖ * rho_sds (ψ p.2))) := by ring
    _ ≤ KN * m1 p.1 * m2 p.2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left b1 hKN) b2 (by positivity)
          (mul_nonneg hKN (h1.nonneg _))

/-- The iterated contour integral of H(x,y) with |H(x,y)| ≤ K_N |E₁(x)|ρ(x) |E₂(y)|ρ(y) is
    at most K_N ∫m₁ ∫m₂. -/
theorem cop_double_bound_sds {μ ν : Measure ℝ} {φ ψ ω ϖ : ℝ → ℂ}
    {m1 m2 : ℝ → ℝ} {E1 E2 : ℂ → ℂ} {H : ℂ → ℂ → ℂ} {KN : ℝ}
    (h1 : GoodC_sds μ φ ω m1 E1) (h2 : GoodC_sds ν ψ ϖ m2 E2) (hKN : 0 ≤ KN)
    (hH : ∀ s t, ‖H (φ s) (ψ t)‖ ≤
      KN * (‖E1 (φ s)‖ * rho_sds (φ s)) * (‖E2 (ψ t)‖ * rho_sds (ψ t))) :
    ‖cop_sds μ φ ω (fun x => cop_sds ν ψ ϖ (fun y => H x y))‖ ≤
      KN * (∫ s, m1 s ∂μ) * ∫ t, m2 t ∂ν := by
  unfold cop_sds
  have hm2 : 0 ≤ ∫ t, m2 t ∂ν := integral_nonneg h2.nonneg
  have inner : ∀ s, ‖ω s * ∫ t, ϖ t * H (φ s) (ψ t) ∂ν‖ ≤ KN * (∫ t, m2 t ∂ν) * m1 s := by
    intro s
    have e1 := rho_pos_sds (φ s)
    have hb : ‖∫ t, ϖ t * H (φ s) (ψ t) ∂ν‖ ≤
        ∫ t, KN * (‖E1 (φ s)‖ * rho_sds (φ s)) * m2 t ∂ν := by
      refine norm_integral_le_of_norm_le (h2.im.const_mul _) (Eventually.of_forall fun t => ?_)
      have := hH s t
      have b2 := h2.bd t
      rw [norm_mul]
      calc ‖ϖ t‖ * ‖H (φ s) (ψ t)‖
          ≤ ‖ϖ t‖ * (KN * (‖E1 (φ s)‖ * rho_sds (φ s)) * (‖E2 (ψ t)‖ * rho_sds (ψ t))) := by
            gcongr
        _ = KN * (‖E1 (φ s)‖ * rho_sds (φ s)) * (‖ϖ t‖ * (‖E2 (ψ t)‖ * rho_sds (ψ t))) := by
            ring
        _ ≤ KN * (‖E1 (φ s)‖ * rho_sds (φ s)) * m2 t := by gcongr
    rw [integral_const_mul] at hb
    rw [norm_mul]
    calc ‖ω s‖ * ‖∫ t, ϖ t * H (φ s) (ψ t) ∂ν‖
        ≤ ‖ω s‖ * (KN * (‖E1 (φ s)‖ * rho_sds (φ s)) * ∫ t, m2 t ∂ν) := by gcongr
      _ = KN * (∫ t, m2 t ∂ν) * (‖ω s‖ * (‖E1 (φ s)‖ * rho_sds (φ s))) := by ring
      _ ≤ KN * (∫ t, m2 t ∂ν) * m1 s := by gcongr; exact h1.bd s
  calc ‖∫ s, ω s * ∫ t, ϖ t * H (φ s) (ψ t) ∂ν ∂μ‖
      ≤ ∫ s, KN * (∫ t, m2 t ∂ν) * m1 s ∂μ :=
        norm_integral_le_of_norm_le (h1.im.const_mul _) (Eventually.of_forall inner)
    _ = KN * (∫ s, m1 s ∂μ) * ∫ t, m2 t ∂ν := by rw [integral_const_mul]; ring


/-! ## P̂ and the majorant g -/

/-- C₀ = Σ_{j=1}^J |p_j| j!. -/
noncomputable def C0_sds (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 P.natDegree, |P.coeff j| * (j.factorial : ℝ)

theorem C0_nonneg_sds (P : Polynomial ℝ) : 0 ≤ C0_sds P :=
  Finset.sum_nonneg fun j _ => by positivity

theorem differentiableAt_Phat_sds (P : Polynomial ℝ) (Ly : ℝ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (Phat P Ly) z := by
  unfold Phat
  exact DifferentiableAt.fun_sum fun j _ =>
    (differentiableAt_const _).mul ((differentiableAt_pow _).inv (pow_ne_zero _ hz))

/-- |P̂(z)| ≤ C₀/(Ly |z|²) for Ly ≥ 1 and |z| ≥ 1/Ly. -/
theorem norm_Phat_le_sds (P : Polynomial ℝ) {Ly : ℝ} (hLy : 1 ≤ Ly) {z : ℂ}
    (hz : 1 / Ly ≤ ‖z‖) : ‖Phat P Ly z‖ ≤ C0_sds P / (Ly * ‖z‖ ^ 2) := by
  have hLy0 : 0 < Ly := by linarith
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have hLz : 1 ≤ Ly * ‖z‖ := by
    rw [div_le_iff₀ hLy0] at hz
    linarith [mul_comm ‖z‖ Ly]
  unfold Phat C0_sds
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by have := (Finset.mem_Icc.1 hj).1; omega⟩
  have hpow : Ly * ‖z‖ ^ 2 ≤ Ly ^ (k + 1) * ‖z‖ ^ (k + 1 + 1) := by
    have : Ly ^ (k + 1) * ‖z‖ ^ (k + 1 + 1) = Ly * ‖z‖ ^ 2 * (Ly * ‖z‖) ^ k := by ring
    rw [this]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLz)
  calc ‖(P.coeff (k + 1) : ℂ) * ((k + 1).factorial : ℂ) / (Ly : ℂ) ^ (k + 1) *
        (z ^ (k + 1 + 1))⁻¹‖
      = |P.coeff (k + 1)| * ((k + 1).factorial : ℝ) / (Ly ^ (k + 1) * ‖z‖ ^ (k + 1 + 1)) := by
        simp only [norm_mul, norm_div, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast, abs_of_pos hLy0]
        field_simp
    _ ≤ |P.coeff (k + 1)| * ((k + 1).factorial : ℝ) / (Ly * ‖z‖ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow

/-- The majorant g(t) = (1 + |t|)^{−3/2}. -/
noncomputable def g_sds (t : ℝ) : ℝ := (1 + |t|) ^ (-(3 / 2 : ℝ))

theorem g_integrable_sds : Integrable g_sds := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
  have e : g_sds = fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := by
    funext t
    simp [g_sds, Real.norm_eq_abs]
  rw [e]
  exact this

theorem g_nonneg_sds (t : ℝ) : 0 ≤ g_sds t := by
  unfold g_sds
  positivity

theorem g_tendsto_sds : Tendsto g_sds atTop (𝓝 0) ∧ Tendsto g_sds atBot (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (y := 3 / 2) (by norm_num)
  exact ⟨h.comp (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop),
    h.comp (tendsto_atTop_add_const_left _ 1 tendsto_abs_atBot_atTop)⟩

/-- (|t|+3)^{1/8} ≤ 256 g(t) (1/64 + t²). -/
theorem key_real_sds (t : ℝ) :
    (|t| + 3) ^ (1 / 8 : ℝ) ≤ 256 * g_sds t * (1 / 64 + t ^ 2) := by
  have ht := abs_nonneg t
  have hu0 : 0 < 1 + |t| := by linarith
  have h1 : (|t| + 3) ^ (1 / 8 : ℝ) ≤ (|t| + 3) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : (|t| + 3) ^ (1 / 2 : ℝ) ≤ (4 * (1 + |t|)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h3 : (4 * (1 + |t|)) ^ (1 / 2 : ℝ) = 2 * (1 + |t|) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hu0.le]
    congr 1
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4 : g_sds t * (1 + |t|) ^ 2 = (1 + |t|) ^ (1 / 2 : ℝ) := by
    unfold g_sds
    rw [← Real.rpow_natCast, ← Real.rpow_add hu0]
    norm_num
  have h5 : (1 + |t|) ^ 2 ≤ 128 * (1 / 64 + t ^ 2) := by
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have hg := g_nonneg_sds t
  calc (|t| + 3) ^ (1 / 8 : ℝ) ≤ 2 * (1 + |t|) ^ (1 / 2 : ℝ) := by linarith
    _ = 2 * (g_sds t * (1 + |t|) ^ 2) := by rw [h4]
    _ ≤ 2 * (g_sds t * (128 * (1 / 64 + t ^ 2))) := by gcongr
    _ = 256 * g_sds t * (1 / 64 + t ^ 2) := by ring

theorem const_nonneg_sds {G : ℂ → ℂ} {B e : ℝ}
    (hGb : ∀ w : ℂ, -3 / 16 ≤ w.re → ‖G w‖ ≤ B * (|w.im| + 3) ^ e) : 0 ≤ B := by
  have h := hGb 0 (by norm_num)
  have hp : (0 : ℝ) < (|(0 : ℂ).im| + 3) ^ e := by positivity
  by_contra hB
  have := mul_neg_of_neg_of_pos (not_le.mp hB) hp
  linarith [norm_nonneg (G 0)]

theorem differentiableAt_E_sds (P : Polynomial ℝ) (Ly κ : ℝ) {Q : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (hQ : DifferentiableAt ℂ Q z) :
    DifferentiableAt ℂ (fun z => cexp (κ * z) * Phat P Ly z * Q z) z :=
  (((differentiableAt_id.const_mul _).cexp).mul (differentiableAt_Phat_sds P Ly hz)).mul hQ


/-! ## The three contours -/

/-- The line Re z = c (1/8 ≤ |c|, c ≥ −3/16) is a good contour for e^{κz} P̂(z) Q(z). -/
theorem goodLine_sds (P : Polynomial ℝ) {Ly : ℝ} (hLy : 16 ≤ Ly) (κ : ℝ) {c : ℝ}
    (hc1 : 1 / 8 ≤ |c|) (hc2 : -3 / 16 ≤ c) {Q : ℂ → ℂ} {KQ : ℝ}
    (hQd : ∀ z : ℂ, -7 / 32 < z.re → DifferentiableAt ℂ Q z)
    (hQb : ∀ z : ℂ, -3 / 16 ≤ z.re → ‖Q z‖ ≤ KQ * (|z.im| + 3) ^ (1 / 16 : ℝ)) :
    GoodC_sds volume (φL_sds c) ωL_sds
      (fun t => (2 * Real.pi)⁻¹ * (Real.exp (κ * c) * (256 * C0_sds P * KQ / Ly) * g_sds t))
      (fun z => cexp (κ * z) * Phat P Ly z * Q z) where
  cφ := by unfold φL_sds; fun_prop
  cω := continuous_const
  re7 t := by simp [φL_sds]; linarith
  re3 t := by simp [φL_sds]; linarith
  cE := by
    rw [continuous_iff_continuousAt]
    intro t
    have hz : φL_sds c t ≠ 0 := by
      intro h
      have h0 : c = 0 := by simpa [φL_sds] using congrArg Complex.re h
      rw [h0] at hc1
      norm_num at hc1
    have hre : -7 / 32 < (φL_sds c t).re := by simp [φL_sds]; linarith
    exact ContinuousAt.comp (f := φL_sds c)
      (differentiableAt_E_sds P Ly κ hz (hQd _ hre)).continuousAt
      (by unfold φL_sds; fun_prop)
  im := (g_integrable_sds.const_mul _).const_mul _
  bd t := by
    have hLy0 : 0 < Ly := by linarith
    have hKQ := const_nonneg_sds hQb
    have hC0 := C0_nonneg_sds P
    set z := φL_sds c t with hzdef
    have hzre : z.re = c := by simp [hzdef, φL_sds]
    have hzim : z.im = t := by simp [hzdef, φL_sds]
    have hω : ‖ωL_sds t‖ = (2 * Real.pi)⁻¹ := by
      simp only [ωL_sds, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (by positivity)
    have hexp : ‖cexp (κ * z)‖ = Real.exp (κ * c) := by
      rw [Complex.norm_exp]
      congr 1
      simp [hzre]
    have hzn : |c| ≤ ‖z‖ := hzre ▸ Complex.abs_re_le_norm z
    have hz1 : 1 / Ly ≤ ‖z‖ := by
      have : 1 / Ly ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hLy
      linarith
    have hz2 : 1 / 64 + t ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
      have : 1 / 64 ≤ c * c := by nlinarith [abs_mul_abs_self c, abs_nonneg c]
      nlinarith
    have hD : 0 < 1 / 64 + t ^ 2 := by positivity
    have hP : ‖Phat P Ly z‖ ≤ C0_sds P / (Ly * (1 / 64 + t ^ 2)) :=
      (norm_Phat_le_sds P (by linarith) hz1).trans
        (div_le_div_of_nonneg_left hC0 (by positivity) (mul_le_mul_of_nonneg_left hz2 hLy0.le))
    have hQ : ‖Q z‖ * rho_sds z ≤ KQ * (|t| + 3) ^ (1 / 8 : ℝ) := by
      have h := hQb z (by rw [hzre]; exact hc2)
      unfold rho_sds
      rw [hzim] at h ⊢
      calc ‖Q z‖ * (|t| + 3) ^ (1 / 16 : ℝ)
          ≤ KQ * (|t| + 3) ^ (1 / 16 : ℝ) * (|t| + 3) ^ (1 / 16 : ℝ) := by gcongr
        _ = KQ * (|t| + 3) ^ (1 / 8 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]
          norm_num
    have key := key_real_sds t
    have hX : (|t| + 3) ^ (1 / 8 : ℝ) / (1 / 64 + t ^ 2) ≤ 256 * g_sds t := by
      rw [div_le_iff₀ hD]
      linarith
    have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    have hQρ : 0 ≤ ‖Q z‖ * rho_sds z := mul_nonneg (norm_nonneg _) (rho_pos_sds z).le
    rw [hω, norm_mul, norm_mul, hexp]
    calc (2 * Real.pi)⁻¹ * (Real.exp (κ * c) * ‖Phat P Ly z‖ * ‖Q z‖ * rho_sds z)
        = (2 * Real.pi)⁻¹ * (Real.exp (κ * c) * (‖Phat P Ly z‖ * (‖Q z‖ * rho_sds z))) := by
          ring
      _ ≤ (2 * Real.pi)⁻¹ * (Real.exp (κ * c) * (C0_sds P / (Ly * (1 / 64 + t ^ 2)) *
            (KQ * (|t| + 3) ^ (1 / 8 : ℝ)))) := by gcongr
      _ = (2 * Real.pi)⁻¹ * (Real.exp (κ * c) * (C0_sds P * KQ / Ly *
            ((|t| + 3) ^ (1 / 8 : ℝ) / (1 / 64 + t ^ 2)))) := by
          field_simp
      _ ≤ (2 * Real.pi)⁻¹ * (Real.exp (κ * c) * (C0_sds P * KQ / Ly * (256 * g_sds t))) := by
          gcongr
      _ = (2 * Real.pi)⁻¹ * (Real.exp (κ * c) * (256 * C0_sds P * KQ / Ly) * g_sds t) := by
          ring

/-- The circle |z| = 1/Ly is a good contour for e^{κz} P̂(z) Q(z) (0 ≤ κ ≤ Ly). -/
theorem goodCirc_sds (P : Polynomial ℝ) {Ly : ℝ} (hLy : 16 ≤ Ly) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ Ly) {Q : ℂ → ℂ} {KQ : ℝ}
    (hQd : ∀ z : ℂ, -7 / 32 < z.re → DifferentiableAt ℂ Q z)
    (hQc : ∀ z : ℂ, ‖z‖ = 1 / Ly → ‖Q z‖ ≤ KQ / Ly) :
    GoodC_sds μC_sds (circleMap 0 (1 / Ly)) (ωC_sds (1 / Ly))
      (fun _ => (2 * Real.pi)⁻¹ * (1 / Ly) * (12 * C0_sds P * KQ))
      (fun z => cexp (κ * z) * Phat P Ly z * Q z) where
  cφ := continuous_circleMap 0 _
  cω := continuous_const.mul ((continuous_circleMap 0 _).mul continuous_const)
  re7 θ := by
    have hLy0 : 0 < Ly := by linarith
    have h1 := Complex.abs_re_le_norm (circleMap 0 (1 / Ly) θ)
    rw [norm_circleMap_zero, abs_of_pos (show (0 : ℝ) < 1 / Ly by positivity)] at h1
    have : 1 / Ly ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hLy
    linarith [neg_abs_le (circleMap 0 (1 / Ly) θ).re]
  re3 θ := by
    have hLy0 : 0 < Ly := by linarith
    have h1 := Complex.abs_re_le_norm (circleMap 0 (1 / Ly) θ)
    rw [norm_circleMap_zero, abs_of_pos (show (0 : ℝ) < 1 / Ly by positivity)] at h1
    have : 1 / Ly ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hLy
    linarith [neg_abs_le (circleMap 0 (1 / Ly) θ).re]
  cE := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hLy0 : 0 < Ly := by linarith
    have hn : ‖circleMap 0 (1 / Ly) θ‖ = 1 / Ly := by
      rw [norm_circleMap_zero, abs_of_pos (by positivity)]
    have hz : circleMap 0 (1 / Ly) θ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hn
      have : (0 : ℝ) < 1 / Ly := by positivity
      linarith
    have hre : -7 / 32 < (circleMap 0 (1 / Ly) θ).re := by
      have h1 := Complex.abs_re_le_norm (circleMap 0 (1 / Ly) θ)
      rw [hn] at h1
      have : 1 / Ly ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hLy
      linarith [neg_abs_le (circleMap 0 (1 / Ly) θ).re]
    exact ContinuousAt.comp (f := circleMap 0 (1 / Ly))
      (differentiableAt_E_sds P Ly κ hz (hQd _ hre)).continuousAt
      (continuous_circleMap 0 _).continuousAt
  im := integrable_const _
  bd θ := by
    have hLy0 : 0 < Ly := by linarith
    have hC0 := C0_nonneg_sds P
    set z := circleMap 0 (1 / Ly) θ with hzdef
    have hn : ‖z‖ = 1 / Ly := by
      rw [hzdef, norm_circleMap_zero, abs_of_pos (by positivity)]
    have hKQ : 0 ≤ KQ := by
      have h := (norm_nonneg _).trans (hQc z hn)
      exact (div_nonneg_iff.mp h).elim (fun h => h.1) (fun h => by linarith [h.2])
    have hω : ‖ωC_sds (1 / Ly) θ‖ = (2 * Real.pi)⁻¹ * (1 / Ly) := by
      simp only [ωC_sds, norm_mul, norm_inv, Complex.norm_I, mul_one]
      rw [← hzdef, hn]
      simp only [Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    have hexp : ‖cexp (κ * z)‖ ≤ 3 := by
      rw [Complex.norm_exp]
      have hre : (κ * z).re = κ * z.re := by simp
      rw [hre]
      have h1 : z.re ≤ 1 / Ly := hn ▸ Complex.re_le_norm z
      have h2 : κ * z.re ≤ 1 := by
        calc κ * z.re ≤ κ * (1 / Ly) := mul_le_mul_of_nonneg_left h1 hκ0
          _ ≤ 1 := by rw [mul_one_div, div_le_one hLy0]; exact hκ
      calc Real.exp (κ * z.re) ≤ Real.exp 1 := Real.exp_le_exp.mpr h2
        _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    have hP : ‖Phat P Ly z‖ ≤ C0_sds P * Ly := by
      have h := norm_Phat_le_sds P (by linarith) (le_of_eq hn.symm)
      rw [hn] at h
      calc ‖Phat P Ly z‖ ≤ C0_sds P / (Ly * (1 / Ly) ^ 2) := h
        _ = C0_sds P * Ly := by field_simp
    have hQ := hQc z hn
    have hρ : rho_sds z ≤ 4 := by
      unfold rho_sds
      have h1 : |z.im| ≤ 1 / Ly := hn ▸ Complex.abs_im_le_norm z
      have h2 : 1 / Ly ≤ 1 := by rw [div_le_one hLy0]; linarith
      calc (|z.im| + 3) ^ (1 / 16 : ℝ) ≤ (|z.im| + 3) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.im]) (by norm_num)
        _ ≤ 4 := by rw [Real.rpow_one]; linarith
    have hρ0 := rho_pos_sds z
    rw [hω, norm_mul, norm_mul]
    have hprod : ‖cexp (κ * z)‖ * ‖Phat P Ly z‖ * ‖Q z‖ * rho_sds z ≤
        3 * (C0_sds P * Ly) * (KQ / Ly) * 4 := by gcongr
    have hfin : 3 * (C0_sds P * Ly) * (KQ / Ly) * 4 = 12 * C0_sds P * KQ := by
      field_simp
      ring
    have hpos : 0 ≤ (2 * Real.pi)⁻¹ * (1 / Ly) := by positivity
    calc (2 * Real.pi)⁻¹ * (1 / Ly) * (‖cexp (κ * z)‖ * ‖Phat P Ly z‖ * ‖Q z‖ * rho_sds z)
        ≤ (2 * Real.pi)⁻¹ * (1 / Ly) * (12 * C0_sds P * KQ) := by
          rw [← hfin]; exact mul_le_mul_of_nonneg_left hprod hpos


/-! ## The single line shift -/

/-- w^{J+1} P̂(w) as a polynomial: Σ_{j=1}^J p_j j!/Ly^j w^{J−j}. -/
noncomputable def PP_sds (P : Polynomial ℝ) (Ly : ℝ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 P.natDegree,
    (P.coeff j : ℂ) * (j.factorial : ℂ) / (Ly : ℂ) ^ j * s ^ (P.natDegree - j)

theorem pow_mul_Phat_sds (P : Polynomial ℝ) (Ly : ℝ) {s : ℂ} (hs : s ≠ 0) :
    s ^ (P.natDegree + 1) * Phat P Ly s = PP_sds P Ly s := by
  unfold Phat PP_sds
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjJ := (Finset.mem_Icc.1 hj).2
  have e : s ^ (P.natDegree + 1) = s ^ (P.natDegree - j) * s ^ (j + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hp : s ^ (j + 1) ≠ 0 := pow_ne_zero _ hs
  rw [e]
  field_simp

/-- **The single line shift** across the pole of P̂ at 0: for G holomorphic on Re w > −7/32
    with |G(w)| ≤ B (|Im w|+3)^{1/8} on Re w ≥ −3/16, the line Re w = 1 moves to Re w = −1/8
    plus the circle integral of radius 1/Ly around 0. -/
theorem shift_sds (P : Polynomial ℝ) {Ly : ℝ} (hLy : 16 ≤ Ly) (κ : ℝ) {G : ℂ → ℂ}
    (hGd : ∀ w : ℂ, -7 / 32 < w.re → DifferentiableAt ℂ G w) {Bg : ℝ}
    (hGb : ∀ w : ℂ, -3 / 16 ≤ w.re → ‖G w‖ ≤ Bg * (|w.im| + 3) ^ (1 / 8 : ℝ)) :
    lineInt (fun w => cexp (κ * w) * Phat P Ly w * G w) 1 =
      lineInt (fun w => cexp (κ * w) * Phat P Ly w * G w) (-1 / 8) +
        resCirc (fun w => cexp (κ * w) * Phat P Ly w * G w) 0 (1 / Ly) := by
  have hLy0 : 0 < Ly := by linarith
  have hBg : 0 ≤ Bg := const_nonneg_sds hGb
  have hC0 := C0_nonneg_sds P
  have hLyr : 1 / Ly ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hLy
  have hLyi : Ly⁻¹ ≤ 1 / 16 := by rw [← one_div]; exact hLyr
  have key := lineInt_sub_eq_resCirc_of_bound
    (F := fun w => cexp (κ * w) * Phat P Ly w * G w) (a := -1 / 8) (b := 1) (c := 0)
    (by norm_num) (by norm_num) ?hF (N := P.natDegree + 1) (r₀ := 1 / 8)
    (h := fun s => cexp (κ * s) * PP_sds P Ly s * G s) ?hh ?hFh (Y := 1)
    (B := fun y => Real.exp |κ| * (2 * C0_sds P) * Bg * (256 * g_sds y)) ?hB
    ((g_integrable_sds.const_mul 256).const_mul _)
    (by simpa using (g_tendsto_sds.1.const_mul 256).const_mul (Real.exp |κ| * (2 * C0_sds P) * Bg))
    (by simpa using (g_tendsto_sds.2.const_mul 256).const_mul (Real.exp |κ| * (2 * C0_sds P) * Bg))
    (r := 1 / Ly) (by positivity) (by linarith) (by simp; linarith) (by simp; linarith)
  · linear_combination key
  case hF =>
    intro s hs1 _ hs0
    exact differentiableAt_E_sds P Ly κ hs0 (hGd s (by linarith))
  case hh =>
    intro s hs
    have hre : -7 / 32 < s.re := by
      have h1 := Complex.abs_re_le_norm s
      rw [Metric.mem_ball, dist_zero_right] at hs
      linarith [neg_abs_le s.re]
    have hPP : DifferentiableAt ℂ (PP_sds P Ly) s := by
      unfold PP_sds
      exact DifferentiableAt.fun_sum fun j _ =>
        (differentiableAt_const _).mul (differentiableAt_pow _)
    exact ((((differentiableAt_id.const_mul _).cexp).mul hPP).mul
      (hGd s hre)).differentiableWithinAt
  case hFh =>
    intro s _ hs0
    simp only [sub_zero]
    rw [← pow_mul_Phat_sds P Ly hs0]
    ring
  case hB =>
    intro x y hx1 hx2 hy
    set w : ℂ := (x : ℂ) + y * I with hw
    have hwre : w.re = x := by simp [hw]
    have hwim : w.im = y := by simp [hw]
    have hexp : ‖cexp (κ * w)‖ ≤ Real.exp |κ| := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have : (κ * w).re = κ * x := by simp [hwre]
      rw [this]
      have hx : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx2⟩
      calc κ * x ≤ |κ * x| := le_abs_self _
        _ = |κ| * |x| := abs_mul _ _
        _ ≤ |κ| * 1 := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
        _ = |κ| := mul_one _
    have hwn : |y| ≤ ‖w‖ := hwim ▸ Complex.abs_im_le_norm w
    have hw1 : 1 / Ly ≤ ‖w‖ := by linarith
    have hD : 0 < 1 / 64 + y ^ 2 := by positivity
    have hP : ‖Phat P Ly w‖ ≤ 2 * C0_sds P / (1 / 64 + y ^ 2) := by
      refine (norm_Phat_le_sds P (by linarith) hw1).trans ?_
      have hy2 : 1 ≤ y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
      have hw2 : y ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hwn 2
      rw [div_le_div_iff₀ (mul_pos hLy0 (pow_pos (lt_of_lt_of_le (by positivity) hw1) 2)) hD]
      have : 1 / 64 + y ^ 2 ≤ 2 * (Ly * ‖w‖ ^ 2) := by nlinarith
      nlinarith
    have hG := hGb w (by rw [hwre]; linarith)
    rw [hwim] at hG
    have key := key_real_sds y
    have hG' : ‖G w‖ ≤ Bg * (256 * g_sds y * (1 / 64 + y ^ 2)) :=
      hG.trans (mul_le_mul_of_nonneg_left key hBg)
    simp only [norm_mul]
    calc ‖cexp (κ * w)‖ * ‖Phat P Ly w‖ * ‖G w‖
        ≤ Real.exp |κ| * (2 * C0_sds P / (1 / 64 + y ^ 2)) *
            (Bg * (256 * g_sds y * (1 / 64 + y ^ 2))) := by gcongr
      _ = Real.exp |κ| * (2 * C0_sds P) * Bg * (256 * g_sds y) := by
          field_simp

/-- The single shift in `cop_sds` form. -/
theorem shift_cop_sds (P : Polynomial ℝ) {Ly : ℝ} (hLy : 16 ≤ Ly) (κ : ℝ) {G : ℂ → ℂ}
    (hGd : ∀ w : ℂ, -7 / 32 < w.re → DifferentiableAt ℂ G w) {Bg : ℝ}
    (hGb : ∀ w : ℂ, -3 / 16 ≤ w.re → ‖G w‖ ≤ Bg * (|w.im| + 3) ^ (1 / 8 : ℝ)) :
    cop_sds volume (φL_sds 1) ωL_sds (fun w => cexp (κ * w) * Phat P Ly w * G w) =
      cop_sds volume (φL_sds (-1 / 8)) ωL_sds (fun w => cexp (κ * w) * Phat P Ly w * G w) +
        cop_sds μC_sds (circleMap 0 (1 / Ly)) (ωC_sds (1 / Ly))
          (fun w => cexp (κ * w) * Phat P Ly w * G w) := by
  rw [← lineInt_eq_cop_sds, ← lineInt_eq_cop_sds, ← resCirc_eq_cop_sds]
  exact shift_sds P hLy κ hGd hGb


end ZetaGap.Paper1
