/-
  ZetaGap/Paper1/S5SsumAKit.lean -- analytic tools for the contour proof of Lemma lem:Ssum(a)
  of paper 1 (milestone M5e), lines 1574-1646 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.

  * `norm_Phat_le_sak`: |P̂(z)| ≤ K_P/(Ly |z|²) for |z| ≥ 1/Ly, Ly ≥ 1 ("P̂(z)P̂(w) ≪
    |z|^{−2}|w|^{−2}", line 1606);
  * `exists_Phat_mul_pow_sak`: z^{J+1} P̂(z) is entire (P̂ has a pole of order ≤ J+1 at 0);
  * `exists_zetaInv_one_add_sak`: 1/ζ(1+s) = s + O(|s|²) near s = 0, unconditionally
    (𝒵(s) = sζ(1+s) is entire and 𝒵(0) = 1, line 1614);
  * `differentiable_zetaRegS5`, `zetaRegS5_eq`, `exists_norm_zetaRegS5_le`: ζ(1+s) − 1/s is entire
    and ≪ (|Im s|+3)^{1/16} on Re s ≥ −3/8 (under `ZetaRHBounds`);
  * `exists_norm_zetaInv_one_add_le`: |1/ζ(1+s)| ≪ (|Im s|+3)^{1/16} on Re s ≥ −3/8;
  * `resCirc_exp_Phat_sak`: (2πi)^{−1}∮ (ξ+z) P̂(z) e^{zu Ly} dz = ξP(u) + Ly^{−1}P'(u)
    (line 1643);
  * `exp_div_eq_sak`: e^{Ly s}/s = Ly ∫_0^1 e^{(1−x)Ly s} dx + 1/s (the splitting of 1/(z+w),
    line 1640).
  The line-integral identities (`lineInt_Phat_div_eq_zero_sak`, "the second part vanishes",
  line 1640, and the Fubini swap `lineInt_lineInt_integral_swap_sak`) are in S5SsumAKitB.lean.
-/
import ZetaGap.Paper1.S5SsumADefs

open Complex Filter Topology Set MeasureTheory

namespace ZetaGap.Paper1

/-! ## The bound for P̂ -/

/-- K_P := Σ_{j=1}^J |p_j| j!. -/
noncomputable def KPh (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 P.natDegree, |P.coeff j| * (j.factorial : ℝ)

theorem KPh_nonneg_sak (P : Polynomial ℝ) : 0 ≤ KPh P :=
  Finset.sum_nonneg fun j _ => by positivity

/-- **|P̂(z)| ≤ K_P/(Ly |z|²)** for Ly ≥ 1 and |z| ≥ 1/Ly. -/
theorem norm_Phat_le_sak (P : Polynomial ℝ) {Ly : ℝ} (hLy : 1 ≤ Ly) {z : ℂ} (hz : 1 / Ly ≤ ‖z‖) :
    ‖Phat P Ly z‖ ≤ KPh P / (Ly * ‖z‖ ^ 2) := by
  have hLy0 : 0 < Ly := by linarith
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have hLz : 1 ≤ Ly * ‖z‖ := by
    rw [div_le_iff₀ hLy0] at hz; linarith
  unfold Phat KPh
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  obtain ⟨hj1, -⟩ := Finset.mem_Icc.1 hj
  rw [norm_mul, norm_div, norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_real,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hLy0]
  have key : Ly * ‖z‖ ^ 2 ≤ Ly ^ j * ‖z‖ ^ (j + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h1 : 1 ≤ (Ly * ‖z‖) ^ k := one_le_pow₀ hLz
    have h2 : 0 ≤ Ly * ‖z‖ ^ 2 := by positivity
    calc Ly * ‖z‖ ^ 2 = Ly * ‖z‖ ^ 2 * 1 := by ring
      _ ≤ Ly * ‖z‖ ^ 2 * (Ly * ‖z‖) ^ k := mul_le_mul_of_nonneg_left h1 h2
      _ = Ly ^ (k + 1) * ‖z‖ ^ (k + 1 + 1) := by ring
  have e : |P.coeff j| * (j.factorial : ℝ) / Ly ^ j * (‖z‖ ^ (j + 1))⁻¹ =
      |P.coeff j| * (j.factorial : ℝ) / (Ly ^ j * ‖z‖ ^ (j + 1)) := by ring
  rw [e]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) key

/-- **z^{J+1} P̂(z) is entire** (J = deg P): it equals Σ_j p_j j! Ly^{−j} z^{J−j} off 0. -/
theorem exists_Phat_mul_pow_sak (P : Polynomial ℝ) (Ly : ℝ) : ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
    ∀ z : ℂ, z ≠ 0 → z ^ (P.natDegree + 1) * Phat P Ly z = h z := by
  refine ⟨fun z => ∑ j ∈ Finset.Icc 1 P.natDegree,
    (P.coeff j : ℂ) * (j.factorial : ℂ) / (Ly : ℂ) ^ j * z ^ (P.natDegree - j), ?_, ?_⟩
  · intro z
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (differentiableAt_id.pow _).const_mul _
  · intro z hz
    unfold Phat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨-, hjJ⟩ := Finset.mem_Icc.1 hj
    have hpow : z ^ (P.natDegree + 1) = z ^ (P.natDegree - j) * z ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hz' : z ^ (j + 1) ≠ 0 := pow_ne_zero _ hz
    field_simp

/-! ## 1/ζ near s = 1 -/

/-- |Z(1+s) − 1| ≤ K|s| on |s| ≤ 1. -/
theorem exists_Zfun_one_add_sub_le_sak : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, ‖s‖ ≤ 1 →
    ‖Zfun (1 + s) - 1‖ ≤ K * ‖s‖ := by
  set f : ℂ → ℂ := fun s => Zfun (1 + s) with hf
  have hfd : Differentiable ℂ f := fun s =>
    differentiable_Zfun.differentiableAt.comp s ((differentiableAt_const _).add differentiableAt_id)
  have hds : Continuous (dslope f 0) := by
    have := (differentiableOn_dslope (s := (univ : Set ℂ)) (f := f) (c := 0)
      Filter.univ_mem).2 hfd.differentiableOn
    exact (differentiableOn_univ.1 this).continuous
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hds.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun s hs => ?_⟩
  have h1 : f s - f 0 = s * dslope f 0 s := by
    have := sub_smul_dslope f 0 s
    rw [smul_eq_mul, sub_zero] at this
    exact this.symm
  have hf0 : f 0 = 1 := by simp [hf, Zfun_one]
  rw [hf0] at h1
  change ‖f s - 1‖ ≤ _
  rw [h1, norm_mul, mul_comm]
  have := hK s (by rw [Metric.mem_closedBall, dist_zero_right]; exact hs)
  exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (norm_nonneg _)

/-- **1/ζ(1+s) = s + O(|s|²) near 0**, unconditionally, with holomorphy of 1/ζ at 1+s. -/
theorem exists_zetaInv_one_add_sak : ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ s : ℂ, ‖s‖ < ρ →
    DifferentiableAt ℂ zetaInv (1 + s) ∧ ‖zetaInv (1 + s) - s‖ ≤ K * ‖s‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_Zfun_one_add_sub_le_sak
  set ρ : ℝ := min 1 (1 / (2 * (K + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρK : K * ρ ≤ 1 / 2 := by
    have h1 : ρ ≤ 1 / (2 * (K + 1)) := min_le_right _ _
    have h2 : K * ρ ≤ K * (1 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK0
    have h3 : K * (1 / (2 * (K + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  -- on |s| < ρ, |Z(1+s)| ≥ 1/2
  have hZlow : ∀ s : ℂ, ‖s‖ < ρ → 1 / 2 ≤ ‖Zfun (1 + s)‖ := by
    intro s hs
    have h1 := hK s (by linarith)
    have h2 : K * ‖s‖ ≤ K * ρ := mul_le_mul_of_nonneg_left hs.le hK0
    have h3 := norm_sub_norm_le (1 : ℂ) (1 - Zfun (1 + s))
    rw [sub_sub_cancel, norm_one, ← norm_neg, neg_sub] at h3
    linarith
  -- zetaInv w = (w − 1)/Z(w) whenever Z(w) ≠ 0
  have hrepr : ∀ w : ℂ, Zfun w ≠ 0 → zetaInv w = (w - 1) / Zfun w := by
    intro w hw
    by_cases hw1 : w = 1
    · rw [hw1, zetaInv_one, sub_self, zero_div]
    · rw [zetaInv_of_ne_one hw1, Zfun_of_ne_one hw1]
      have hw1' : w - 1 ≠ 0 := sub_ne_zero.2 hw1
      rw [Zfun_of_ne_one hw1] at hw
      have hz : riemannZeta w ≠ 0 := right_ne_zero_of_mul hw
      field_simp
  refine ⟨ρ, 2 * K, hρ0, by positivity, fun s hs => ⟨?_, ?_⟩⟩
  · -- differentiability: zetaInv = (w−1)/Z(w) on the open ball |w − 1| < ρ
    have hball : Metric.ball (1 : ℂ) ρ ∈ 𝓝 (1 + s) := by
      refine Metric.isOpen_ball.mem_nhds ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hs
    have hev : (fun w => (w - 1) / Zfun w) =ᶠ[𝓝 (1 + s)] zetaInv := by
      filter_upwards [hball] with w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h := hZlow (w - 1) hw
      rw [add_sub_cancel] at h
      have hw0 : Zfun w ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h; linarith
      exact (hrepr w hw0).symm
    have hZ0 : Zfun (1 + s) ≠ 0 := by
      intro h0; have := hZlow s hs; rw [h0, norm_zero] at this; linarith
    exact (((differentiableAt_id.sub_const 1).div differentiable_Zfun.differentiableAt
      hZ0)).congr_of_eventuallyEq hev.symm
  · have hl := hZlow s hs
    have hZ0 : Zfun (1 + s) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hl; linarith
    rw [hrepr _ hZ0, add_sub_cancel_left]
    have e : s / Zfun (1 + s) - s = s * (1 - Zfun (1 + s)) / Zfun (1 + s) := by
      field_simp
    rw [e, norm_div, norm_mul, ← norm_neg (1 - _), neg_sub]
    have h1 := hK s (by linarith)
    have hpos : 0 < ‖Zfun (1 + s)‖ := by linarith
    rw [div_le_iff₀ hpos]
    calc ‖s‖ * ‖Zfun (1 + s) - 1‖ ≤ ‖s‖ * (K * ‖s‖) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = 2 * K * ‖s‖ ^ 2 * (1 / 2) := by ring
      _ ≤ 2 * K * ‖s‖ ^ 2 * ‖Zfun (1 + s)‖ :=
          mul_le_mul_of_nonneg_left hl (by positivity)

/-! ## ζ(1+s) − 1/s -/

/-- ζ(1+s) − 1/s is entire. -/
theorem differentiable_zetaRegS5 : Differentiable ℂ zetaRegS5 := by
  have hfd : Differentiable ℂ (fun s => Zfun (1 + s)) := fun s =>
    differentiable_Zfun.differentiableAt.comp s ((differentiableAt_const _).add differentiableAt_id)
  have := (differentiableOn_dslope (s := (univ : Set ℂ)) (f := fun s => Zfun (1 + s)) (c := 0)
    Filter.univ_mem).2 hfd.differentiableOn
  exact differentiableOn_univ.1 this

theorem zetaRegS5_eq {s : ℂ} (hs : s ≠ 0) : zetaRegS5 s = riemannZeta (1 + s) - 1 / s := by
  unfold zetaRegS5
  rw [dslope_of_ne _ hs, slope_def_field, add_zero, Zfun_one, sub_zero]
  have h1 : (1 : ℂ) + s ≠ 1 := by intro h; apply hs; linear_combination h
  rw [Zfun_of_ne_one h1, add_sub_cancel_left]
  field_simp

/-- **|ζ(1+s) − 1/s| ≪ (|Im s|+3)^{1/16}** on Re s ≥ −3/8 (under `ZetaRHBounds`). -/
theorem exists_norm_zetaRegS5_le (hZ : ZetaRHBounds) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, -3 / 8 ≤ s.re →
    ‖zetaRegS5 s‖ ≤ K * (|s.im| + 3) ^ (1 / 16 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := hZ.zeta_pm (1 / 16) (by norm_num) le_rfl
  set S : Set ℂ := {s | -3 / 8 ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ 2} with hS
  have hSc : IsCompact S := by
    have : S = (Complex.equivRealProdCLM.symm '' (Icc (-3 / 8) 2 ×ˢ Icc (-2) 2)) := by
      ext s
      simp only [hS, mem_ofPred_eq, mem_image, mem_prod, mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨(s.re, s.im), ⟨⟨h1, h2⟩, abs_le.1 h3⟩, Complex.equivRealProdCLM.symm_apply_apply s⟩
      · rintro ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨h1, h2, abs_le.2 h3⟩
    rw [this]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  obtain ⟨C₃, hC₃⟩ :=
    hSc.exists_bound_of_continuousOn differentiable_zetaRegS5.continuous.continuousOn
  set M : ℝ := max (max (C₁ + 1) 3) (max C₃ 0) with hMdef
  have hM0 : 0 ≤ M := le_max_of_le_right (le_max_right _ _)
  have hM1 : C₁ + 1 ≤ M := le_max_of_le_left (le_max_left _ _)
  have hM3 : 3 ≤ M := le_max_of_le_left (le_max_right _ _)
  have hMC : C₃ ≤ M := le_max_of_le_right (le_max_left _ _)
  refine ⟨M, hM0, fun s hs => ?_⟩
  have hpow : 1 ≤ (|s.im| + 3) ^ (1 / 16 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
  rcases le_or_gt 2 |s.im| with h2 | h2
  · have hs0 : s ≠ 0 := by rintro rfl; simp at h2; linarith
    rw [zetaRegS5_eq hs0]
    have h1 := (hC₁ (1 + s) (by simp; linarith) (by simpa using h2)).2.1
    simp only [add_im, one_im, zero_add] at h1
    have h3 : ‖1 / s‖ ≤ 1 / 2 := by
      rw [norm_div, norm_one]
      have : 2 ≤ ‖s‖ := h2.trans (Complex.abs_im_le_norm s)
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    calc ‖riemannZeta (1 + s) - 1 / s‖ ≤ ‖riemannZeta (1 + s)‖ + ‖1 / s‖ := norm_sub_le _ _
      _ ≤ C₁ * (|s.im| + 3) ^ (1 / 16 : ℝ) + 1 * (|s.im| + 3) ^ (1 / 16 : ℝ) := by
          nlinarith
      _ = (C₁ + 1) * (|s.im| + 3) ^ (1 / 16 : ℝ) := by ring
      _ ≤ M * (|s.im| + 3) ^ (1 / 16 : ℝ) := mul_le_mul_of_nonneg_right hM1 (by linarith)
  rcases le_or_gt s.re 2 with hr | hr
  · have := hC₃ s ⟨hs, hr, h2.le⟩
    calc ‖zetaRegS5 s‖ ≤ C₃ := this
      _ ≤ M := hMC
      _ ≤ M * (|s.im| + 3) ^ (1 / 16 : ℝ) := le_mul_of_one_le_right hM0 hpow
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hr; linarith
    rw [zetaRegS5_eq hs0]
    have h1 := Zeta23.RvM.norm_riemannZeta_le_of_two_le_re (s := 1 + s) (by simp; linarith)
    have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
      have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
    have h3 : ‖1 / s‖ ≤ 1 / 2 := by
      rw [norm_div, norm_one]
      have : 2 ≤ ‖s‖ := hr.le.trans (Complex.re_le_norm s)
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    calc ‖riemannZeta (1 + s) - 1 / s‖ ≤ ‖riemannZeta (1 + s)‖ + ‖1 / s‖ := norm_sub_le _ _
      _ ≤ 3 := by linarith
      _ ≤ M := hM3
      _ ≤ M * (|s.im| + 3) ^ (1 / 16 : ℝ) := le_mul_of_one_le_right hM0 hpow

/-- **|1/ζ(1+s)| ≪ (|Im s|+3)^{1/16}** on Re s ≥ −3/8 (under `ZetaRHBounds`). -/
theorem exists_norm_zetaInv_one_add_le (hZ : ZetaRHBounds) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ,
    -3 / 8 ≤ s.re → ‖zetaInv (1 + s)‖ ≤ K * (|s.im| + 3) ^ (1 / 16 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_zetaInv_le hZ (ε := 1 / 16) (by norm_num) le_rfl
  refine ⟨C, hC0, fun s hs => ?_⟩
  have := hC (1 + s) (by simp; linarith)
  simpa using this

/-! ## The splitting of e^{Ly s}/s -/

/-- **e^{Ly s}/s = Ly ∫_0^1 e^{(1−x)Ly s} dx + 1/s** for s ≠ 0. -/
theorem exp_div_eq_sak (Ly : ℝ) {s : ℂ} (hs : s ≠ 0) :
    cexp ((Ly : ℂ) * s) / s = (Ly : ℂ) * (∫ x in (0 : ℝ)..1, cexp ((((1 - x) * Ly : ℝ) : ℂ) * s))
      + 1 / s := by
  rcases eq_or_ne Ly 0 with hL | hL
  · subst hL; simp
  have hc : -((Ly : ℂ) * s) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by exact_mod_cast hL) hs)
  have hfun : (fun x : ℝ => cexp ((((1 - x) * Ly : ℝ) : ℂ) * s)) =
      fun x : ℝ => cexp ((Ly : ℂ) * s) * cexp (-((Ly : ℂ) * s) * x) := by
    funext x
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
  have hL' : (Ly : ℂ) ≠ 0 := by exact_mod_cast hL
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
  rw [Complex.exp_neg]
  have he : cexp ((Ly : ℂ) * s) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

/-! ## The residue (2πi)^{−1}∮ (ξ+z) P̂(z) e^{zu Ly} dz -/

/-- (2πi)^{−1}∮_{|z|=r} f(z) z^{−j−1} dz = f^{(j)}(0)/j! for f entire (Cauchy's formula). -/
theorem resCirc_mul_inv_pow_sak {f : ℂ → ℂ} (hf : Differentiable ℂ f) (j : ℕ) {r : ℝ}
    (hr : 0 < r) :
    resCirc (fun z => f z * (z ^ (j + 1))⁻¹) 0 r = iteratedDeriv j f 0 / (j.factorial : ℂ) := by
  unfold resCirc
  have h := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := 0) hr j
    hf.differentiableOn
  have hfun : (fun z => f z * (z ^ (j + 1))⁻¹) = fun z => (1 / (z - 0) ^ (j + 1)) • f z := by
    funext z; rw [sub_zero, smul_eq_mul, one_div, mul_comm]
  rw [hfun, h, smul_eq_mul]
  have hf0 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

/-- The k-th derivative of e^{az}(ξ+z) is e^{az}(a^k(ξ+z) + k a^{k−1}). -/
theorem iteratedDeriv_cexp_mul_add_sak (a ξ : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z => cexp (a * z) * (ξ + z)) =
      fun z => cexp (a * z) * (a ^ k * (ξ + z) + (k : ℂ) * a ^ (k - 1)) := by
  induction k with
  | zero => funext z; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h1 : HasDerivAt (fun z => cexp (a * z)) (cexp (a * z) * a) z := by
      simpa using ((hasDerivAt_id z).const_mul a).cexp
    have h2 : HasDerivAt (fun z => a ^ k * (ξ + z) + (k : ℂ) * a ^ (k - 1)) (a ^ k) z := by
      simpa using (((hasDerivAt_id z).const_add ξ).const_mul (a ^ k)).add_const
        ((k : ℂ) * a ^ (k - 1))
    rw [(h1.fun_mul h2).deriv]
    rcases k with _ | k
    · simp; ring
    · simp only [Nat.add_sub_cancel]; push_cast; ring

/-- P'(x) = Σ_{j=1}^J j p_j x^{j−1}. -/
theorem derivative_eval_eq_sum_Icc_sak (P : Polynomial ℝ) (x : ℝ) :
    P.derivative.eval x = ∑ j ∈ Finset.Icc 1 P.natDegree, (j : ℝ) * P.coeff j * x ^ (j - 1) := by
  rw [Polynomial.derivative_eval, Polynomial.sum_over_range (h := fun n => by simp),
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **(2πi)^{−1}∮ e^{u Ly z} P̂(z)(ξ+z) dz = ξP(u) + Ly^{−1}P'(u)** (line 1643), for P(0) = 0,
    Ly > 0 and any radius r > 0. -/
theorem resCirc_exp_Phat_sak {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {Ly : ℝ} (hLy : 0 < Ly)
    (ξ : ℂ) (u : ℝ) {r : ℝ} (hr : 0 < r) :
    resCirc (fun z => cexp (((u * Ly : ℝ) : ℂ) * z) * Phat P Ly z * (ξ + z)) 0 r =
      ξ * ((P.eval u : ℝ) : ℂ) + ((P.derivative.eval u : ℝ) : ℂ) / (Ly : ℂ) := by
  set a : ℂ := ((u * Ly : ℝ) : ℂ) with ha
  set f : ℂ → ℂ := fun z => cexp (a * z) * (ξ + z) with hf
  have hfd : Differentiable ℂ f := fun z =>
    ((differentiableAt_id.const_mul a).cexp).mul
      ((differentiableAt_const ξ).add differentiableAt_id)
  have hfun : (fun z => cexp (a * z) * Phat P Ly z * (ξ + z)) = fun z =>
      ∑ j ∈ Finset.Icc 1 P.natDegree, (P.coeff j : ℂ) * (j.factorial : ℂ) / (Ly : ℂ) ^ j *
        (f z * (z ^ (j + 1))⁻¹) := by
    funext z
    unfold Phat
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hf]; ring
  have hcont : ∀ j ∈ Finset.Icc 1 P.natDegree, ContinuousOn (fun z =>
      (P.coeff j : ℂ) * (j.factorial : ℂ) / (Ly : ℂ) ^ j * (f z * (z ^ (j + 1))⁻¹))
      (Metric.sphere 0 |r|) := by
    intro j _ z hz
    have hz0 : z ≠ 0 := by
      rintro rfl; rw [Metric.mem_sphere, dist_self] at hz; rw [abs_of_pos hr] at hz; linarith
    refine (ContinuousAt.continuousWithinAt ?_)
    exact continuousAt_const.mul (hfd.continuous.continuousAt.mul
      ((continuousAt_id.pow _).inv₀ (pow_ne_zero _ hz0)))
  rw [hfun, resCirc_sum _ hcont]
  simp_rw [resCirc_const_mul, resCirc_mul_inv_pow_sak hfd _ hr, hf,
    iteratedDeriv_cexp_mul_add_sak]
  rw [eval_eq_sum_Icc hP0, derivative_eval_eq_sum_Icc_sak]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hj1, -⟩ := Finset.mem_Icc.1 hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hL : (Ly : ℂ) ≠ 0 := by exact_mod_cast hLy.ne'
  have hfac : ((k + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  simp only [ha, mul_zero, Complex.exp_zero, one_mul, add_zero, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end ZetaGap.Paper1
