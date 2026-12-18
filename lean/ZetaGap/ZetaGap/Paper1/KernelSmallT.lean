/-
  ZetaGap/Paper1/KernelSmallT.lean -- Theorem 3.5(ii) of paper 1, the range |t| ≤ 1
  (milestone M4b): for 1/2 ≤ x ≤ 3/2 and |t| ≤ 1,

      |Ŵ_±(x+it)| ≤ C e^{1/(16σ²)} (1+T)³          (σ admissible for T),

  with an absolute constant C (lines 644-657: Proposition 3.3 with c' = 1/4,
  Lemma 3.1, Lemma 2.3(a),(f)). This is the part of Theorem 3.5(ii) that needs
  nothing beyond Proposition 3.3; the range |t| ≥ 1 (lines 659-691) rests on
  Proposition 3.4 and Lemma 2.3(e) (M4c, PAPER1-M4c.md) and is formalised in M4d (KernelLargeT.lean).
  Since e^{1/(16σ²)}(1+T)³ ≤ 𝒦 = (1+T)⁴σ^{-1}e^{5/(2σ)+25/(4σ²)}, this is the bound
  |Ŵ_±(z)| ≪ 𝒦(1+|t|)^{-2} of the theorem on |t| ≤ 1.

  The paper's sign analysis (E₁ ≤ 0, lines 651-653) is replaced by the cruder
  e^{επτ}e^{−π|τ|/2}e^{−π|t−τ|/2} ≤ e^{π|t|/2} ≤ e^{π/2}, which costs an absolute
  constant only.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.KernelBarnes

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-- Γ is bounded on [1/4, 5/4]. -/
theorem exists_Gamma_bound_quarter : ∃ G : ℝ, 0 ≤ G ∧
    ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 5 / 4 → Real.Gamma x ≤ G := by
  have hc : ContinuousOn Real.Gamma (Icc (1 / 4) (5 / 4)) := by
    intro x hx
    have hx0 : (1 / 4 : ℝ) ≤ x := hx.1
    refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt.continuousWithinAt
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    intro h
    linarith
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max G 0, le_max_right _ _, fun x h1 h2 => ?_⟩
  have := hG x ⟨h1, h2⟩
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-- The pointwise bound for the integrand of Proposition 3.3 at c' = 1/4 (lines 645-653):
    ‖Γ(s)Γ(z−s)e^{−επis}w̃(s)‖ ≤ 24 Γ(1/4) Γ(x−1/4) e^{π/2} (3/2)^4 e^{1/(16σ²)} (1+|τ|)² w(τ)
    for s = 1/4+iτ, |t| ≤ 1. -/
theorem norm_barnesKer_quarter_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {z : ℂ} (hx1 : 1 / 2 ≤ z.re) (hx2 : z.re ≤ 3 / 2) (ht : |z.im| ≤ 1) (τ : ℝ) :
    ‖barnesKer σ T ε z (((1 / 4 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤
      24 * Real.Gamma (1 / 4) * Real.Gamma (z.re - 1 / 4) * Real.exp (Real.pi / 2) *
        (3 / 2) ^ 4 * Real.exp (1 / (16 * σ ^ 2)) * ((1 + |τ|) ^ 2 * wR σ T τ) := by
  unfold barnesKer
  rw [norm_mul, norm_mul, norm_mul]
  set s : ℂ := ((1 / 4 : ℝ) : ℂ) + (τ : ℂ) * I with hs
  -- the four factors
  have h1 : ‖Complex.Gamma s‖ ≤ Real.sqrt 2 * Real.Gamma (1 / 4) * (1 + 2 * |τ|) *
      Real.exp (-(Real.pi * |τ|) / 2) := norm_Gamma_le_decay (by norm_num) (by norm_num) τ
  have h2 : ‖Complex.Gamma (z - s)‖ ≤ Real.sqrt 2 * Real.Gamma (z.re - 1 / 4) *
      (1 + 2 * |z.im - τ|) * Real.exp (-(Real.pi * |z.im - τ|) / 2) := by
    rw [hs, sub_line_eq]
    exact norm_Gamma_le_decay (by linarith) (by linarith) _
  have h3 : ‖Complex.exp (-(ε : ℂ) * Real.pi * I * s)‖ = Real.exp (ε * Real.pi * τ) := by
    rw [Complex.norm_exp]
    congr 1
    simp [hs, Complex.mul_re, Complex.mul_im]
  have h4 : ‖wtilde σ T s‖ ≤ (3 / 2) ^ 4 * Real.exp (1 / (16 * σ ^ 2)) * wR σ T τ := by
    have := norm_wtilde_le_wR hσ hT.le (1 / 4) τ
    rw [show |(1 / 4 : ℝ) - 1 / 2| = 1 / 4 by norm_num,
      show ((1 / 4 : ℝ) - 1 / 2) ^ 2 / σ ^ 2 = 1 / (16 * σ ^ 2) by ring,
      show (1 : ℝ) + 2 * (1 / 4) = 3 / 2 by norm_num] at this
    exact this
  -- the exponentials: e^{επτ} e^{−π|τ|/2} e^{−π|t−τ|/2} ≤ e^{π/2}
  have hexp : Real.exp (-(Real.pi * |τ|) / 2) * Real.exp (-(Real.pi * |z.im - τ|) / 2) *
      Real.exp (ε * Real.pi * τ) ≤ Real.exp (Real.pi / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hετ : ε * τ ≤ |τ| := by
      calc ε * τ ≤ |ε * τ| := le_abs_self _
        _ = |τ| := by rw [abs_mul, hε, one_mul]
    have htri : |τ| - |z.im - τ| ≤ |z.im| := by
      have := abs_sub_abs_le_abs_sub τ (τ - z.im)
      rw [show τ - (τ - z.im) = z.im by ring, abs_sub_comm τ z.im] at this
      linarith
    nlinarith [Real.pi_pos]
  -- the polynomial: (1+2|τ|)(1+2|t−τ|) ≤ 12 (1+|τ|)²
  have hpoly : (1 + 2 * |τ|) * (1 + 2 * |z.im - τ|) ≤ 12 * (1 + |τ|) ^ 2 := by
    have h5 : |z.im - τ| ≤ 1 + |τ| := by
      calc |z.im - τ| ≤ |z.im| + |τ| := abs_sub _ _
        _ ≤ 1 + |τ| := by linarith
    have h6 : 1 + 2 * |τ| ≤ 2 * (1 + |τ|) := by linarith [abs_nonneg τ]
    have h7 : 1 + 2 * |z.im - τ| ≤ 3 * (1 + |τ|) := by linarith [abs_nonneg τ]
    calc (1 + 2 * |τ|) * (1 + 2 * |z.im - τ|) ≤ (2 * (1 + |τ|)) * (3 * (1 + |τ|)) :=
          mul_le_mul h6 h7 (by positivity) (by positivity)
      _ = 6 * (1 + |τ|) ^ 2 := by ring
      _ ≤ 12 * (1 + |τ|) ^ 2 := by nlinarith [sq_nonneg (1 + |τ|)]
  have hG1 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have hG2 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < z.re - 1 / 4)
  have hw := wR_nonneg hσ hT τ
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [h3]
  calc ‖Complex.Gamma s‖ * ‖Complex.Gamma (z - s)‖ * Real.exp (ε * Real.pi * τ) * ‖wtilde σ T s‖
      ≤ (Real.sqrt 2 * Real.Gamma (1 / 4) * (1 + 2 * |τ|) * Real.exp (-(Real.pi * |τ|) / 2)) *
        (Real.sqrt 2 * Real.Gamma (z.re - 1 / 4) * (1 + 2 * |z.im - τ|) *
          Real.exp (-(Real.pi * |z.im - τ|) / 2)) * Real.exp (ε * Real.pi * τ) *
        ((3 / 2) ^ 4 * Real.exp (1 / (16 * σ ^ 2)) * wR σ T τ) := by
        gcongr
    _ = (Real.sqrt 2 * Real.sqrt 2) * Real.Gamma (1 / 4) * Real.Gamma (z.re - 1 / 4) *
        ((1 + 2 * |τ|) * (1 + 2 * |z.im - τ|)) *
        (Real.exp (-(Real.pi * |τ|) / 2) * Real.exp (-(Real.pi * |z.im - τ|) / 2) *
          Real.exp (ε * Real.pi * τ)) *
        ((3 / 2) ^ 4 * Real.exp (1 / (16 * σ ^ 2)) * wR σ T τ) := by ring
    _ ≤ 2 * Real.Gamma (1 / 4) * Real.Gamma (z.re - 1 / 4) * (12 * (1 + |τ|) ^ 2) *
        Real.exp (Real.pi / 2) * ((3 / 2) ^ 4 * Real.exp (1 / (16 * σ ^ 2)) * wR σ T τ) := by
        rw [hsq]
        gcongr
    _ = 24 * Real.Gamma (1 / 4) * Real.Gamma (z.re - 1 / 4) * Real.exp (Real.pi / 2) *
        (3 / 2) ^ 4 * Real.exp (1 / (16 * σ ^ 2)) * ((1 + |τ|) ^ 2 * wR σ T τ) := by ring

/-- **Theorem 3.5(ii), the range |t| ≤ 1** (lines 644-657): there is an absolute constant C
    such that for σ admissible for T, ε = ±1, 1/2 ≤ Re z ≤ 3/2 and |Im z| ≤ 1,
    ‖Ŵ_ε(z)‖ ≤ C e^{1/(16σ²)} (1+T)³. -/
theorem What_small_t_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ T : ℝ}, 0 < σ → 0 < T → Admissible σ T →
    ∀ {ε : ℝ}, |ε| = 1 → ∀ {z : ℂ}, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 → |z.im| ≤ 1 →
    ‖What σ T ε z‖ ≤ C * Real.exp (1 / (16 * σ ^ 2)) * (1 + T) ^ 3 := by
  obtain ⟨G, hG0, hG⟩ := exists_Gamma_bound_quarter
  set C₂ : ℝ := 3 * 2 ^ 2 + 32 * Real.sqrt Real.pi * tailC (4 + 2) with hC₂
  have hC₂0 : 0 ≤ C₂ := by
    have := tailC_pos (4 + 2); have := Real.sqrt_nonneg Real.pi; rw [hC₂]; positivity
  have hG1 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨Real.exp (Real.pi / 2) * (2 * Real.pi)⁻¹ * (24 * Real.Gamma (1 / 4) * G *
    Real.exp (Real.pi / 2) * (3 / 2) ^ 4) * C₂, by positivity, ?_⟩
  intro σ T hσ0 hT hadm ε hε z hx1 hx2 ht
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  rw [What_eq_barnes hσ0 hσ1 hT hε (c' := 1 / 4) (by norm_num) (by linarith) (by linarith)]
  unfold lineInt
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  -- the two constant factors
  have hc1 : ‖Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have : (-z * (Real.log (2 * Real.pi) : ℂ)).re = -(z.re * Real.log (2 * Real.pi)) := by
      simp [Complex.mul_re]
    rw [this]
    have hlog : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    nlinarith
  have hc2 : ‖Complex.exp ((ε : ℂ) * Real.pi * I * z / 2)‖ ≤ Real.exp (Real.pi / 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : ((ε : ℂ) * Real.pi * I * z / 2).re = -(ε * Real.pi * z.im) / 2 := by
      simp [Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im]
    rw [this]
    have hεt : -(ε * z.im) ≤ 1 := by
      calc -(ε * z.im) ≤ |-(ε * z.im)| := le_abs_self _
        _ = |z.im| := by rw [abs_neg, abs_mul, hε, one_mul]
        _ ≤ 1 := ht
    nlinarith [Real.pi_pos]
  -- the integral
  have hint : ‖∫ τ : ℝ, barnesKer σ T ε z (((1 / 4 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤
      (24 * Real.Gamma (1 / 4) * G * Real.exp (Real.pi / 2) * (3 / 2) ^ 4) *
        Real.exp (1 / (16 * σ ^ 2)) * (C₂ * (1 + T) ^ 3) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hGx : Real.Gamma (z.re - 1 / 4) ≤ G := hG _ (by linarith) (by linarith)
    have hGx0 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < z.re - 1 / 4)
    have hbd : ∀ τ : ℝ, ‖barnesKer σ T ε z (((1 / 4 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤
        (24 * Real.Gamma (1 / 4) * G * Real.exp (Real.pi / 2) * (3 / 2) ^ 4 *
          Real.exp (1 / (16 * σ ^ 2))) * ((1 + |τ|) ^ 2 * wR σ T τ) := by
      intro τ
      refine (norm_barnesKer_quarter_le hσ0 hT hε hx1 hx2 ht τ).trans ?_
      have hw := wR_nonneg hσ0 hT τ
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      gcongr
    have hI := integrable_barnesKer hσ0 hσ1 hT hε (c' := 1 / 4) (z := z) (by norm_num)
      (by linarith) (by linarith)
    have hm := integrable_moment hσ0 hσ1 hT 2
    calc ∫ τ : ℝ, ‖barnesKer σ T ε z (((1 / 4 : ℝ) : ℂ) + (τ : ℂ) * I)‖
        ≤ ∫ τ : ℝ, (24 * Real.Gamma (1 / 4) * G * Real.exp (Real.pi / 2) * (3 / 2) ^ 4 *
            Real.exp (1 / (16 * σ ^ 2))) * ((1 + |τ|) ^ 2 * wR σ T τ) :=
          integral_mono hI.norm (hm.const_mul _) hbd
      _ = (24 * Real.Gamma (1 / 4) * G * Real.exp (Real.pi / 2) * (3 / 2) ^ 4 *
            Real.exp (1 / (16 * σ ^ 2))) * ∫ τ : ℝ, (1 + |τ|) ^ 2 * wR σ T τ := integral_const_mul _ _
      _ ≤ (24 * Real.Gamma (1 / 4) * G * Real.exp (Real.pi / 2) * (3 / 2) ^ 4 *
            Real.exp (1 / (16 * σ ^ 2))) * (C₂ * (1 + T) ^ 2 * T) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := moment_le_of_admissible hσ0 hT hadm 2
          rw [hC₂]
          exact this
      _ ≤ (24 * Real.Gamma (1 / 4) * G * Real.exp (Real.pi / 2) * (3 / 2) ^ 4) *
            Real.exp (1 / (16 * σ ^ 2)) * (C₂ * (1 + T) ^ 3) := by
          have : (1 + T) ^ 2 * T ≤ (1 + T) ^ 3 := by nlinarith [sq_nonneg (1 + T)]
          have h0 : 0 ≤ 24 * Real.Gamma (1 / 4) * G * Real.exp (Real.pi / 2) * (3 / 2) ^ 4 *
            Real.exp (1 / (16 * σ ^ 2)) * C₂ := by positivity
          nlinarith
  calc ‖Complex.exp (-z * (Real.log (2 * Real.pi) : ℂ))‖ *
        ‖Complex.exp ((ε : ℂ) * Real.pi * I * z / 2)‖ *
        ((2 * Real.pi)⁻¹ * ‖∫ τ : ℝ, barnesKer σ T ε z (((1 / 4 : ℝ) : ℂ) + (τ : ℂ) * I)‖)
      ≤ 1 * Real.exp (Real.pi / 2) * ((2 * Real.pi)⁻¹ *
        ((24 * Real.Gamma (1 / 4) * G * Real.exp (Real.pi / 2) * (3 / 2) ^ 4) *
          Real.exp (1 / (16 * σ ^ 2)) * (C₂ * (1 + T) ^ 3))) := by
        gcongr
    _ = Real.exp (Real.pi / 2) * (2 * Real.pi)⁻¹ * (24 * Real.Gamma (1 / 4) * G *
        Real.exp (Real.pi / 2) * (3 / 2) ^ 4) * C₂ * Real.exp (1 / (16 * σ ^ 2)) * (1 + T) ^ 3 := by
        ring

end ZetaGap.Paper1
