/-
  ZetaGap/Paper1/M7R1Weight.lean -- the integrals against w in the proof of Lemma lem:R1 of
  paper 1 (milestone M7), lines 2059-2067 and 2045-2048 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`: for |t| ≤ T + 1,
  ℓ_κ(1/2+it)² = L² + O(L log(T+3)), and for |t| > T + 1 the tail of Lemma 2.3(f); the same
  split for functions of polynomial growth (1+|t|)².

  The tail factor is 𝒯(σ,T) := 32√π C₁₄ (1+T)^{14} σ e^{−1/(2σ²)} (`tail_moment_le` with
  j = 10, as in M5e's `abs_integral_mul_wR_le_sct`).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S5ContB
import ZetaGap.Paper1.FamilyAverage

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-- The tail factor 32√π C₁₄ (1+T)^{14} σ e^{−1/(2σ²)} of Lemma 2.3(f) with j = 10. -/
noncomputable def tailM7 (σ T : ℝ) : ℝ :=
  32 * Real.sqrt Real.pi * tailC (4 + 10) * (1 + T) ^ (4 + 10) * σ *
    Real.exp (-1 / (2 * σ ^ 2))

theorem tailM7_nonneg {σ T : ℝ} (hσ : 0 ≤ σ) (hT : 0 ≤ T) : 0 ≤ tailM7 σ T := by
  unfold tailM7
  have := tailC_pos (4 + 10)
  positivity

/-- For g continuous with |g(t)| ≤ K(1+|t|)²: |∫ g w| ≤ K(T+2)² ∫ w + K 𝒯. -/
theorem abs_integral_poly2_mul_wR_le_M7 {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T)
    {g : ℝ → ℝ} (hg : Continuous g) {K : ℝ} (hK : 0 ≤ K)
    (hgK : ∀ t, |g t| ≤ K * (1 + |t|) ^ 2) :
    Integrable (fun t => g t * wR σ T t) ∧
      |∫ t, g t * wR σ T t| ≤ K * (T + 2) ^ 2 * (∫ t, wR σ T t) + K * tailM7 σ T := by
  have hout : ∀ t, |g t| ≤ K * (1 + |t|) ^ 10 := fun t => by
    refine (hgK t).trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by norm_num)
  refine ⟨integrable_mul_wR_sct hσ0 hσ1 hT hg hout, ?_⟩
  have hin : ∀ t, |t| ≤ T + 1 → |g t| ≤ 0 * Real.log (|t| + 2) + K * (T + 2) ^ 2 := by
    intro t ht
    rw [zero_mul, zero_add]
    refine (hgK t).trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h := abs_integral_mul_wR_le_sct hσ0 hσ1 hT hg le_rfl (by positivity) hin hout
  unfold tailM7
  simpa using h

/-- |ℓ_κ(1/2+it)² − L²| ≤ (log(|t|+2) + 6)(2L + log(|t|+2) + 6). -/
theorem abs_ellHalf_sq_sub_le_M7 {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) (t : ℝ) :
    |ellHalf κ q t ^ 2 - Lq q ^ 2| ≤
      (Real.log (|t| + 2) + 6) * (2 * Lq q + (Real.log (|t| + 2) + 6)) := by
  have hL : 0 ≤ Lq q := Real.log_nonneg (by exact_mod_cast hq)
  have hD := ellHalf_sub_Lq_le hκ hq t
  have e : ellHalf κ q t ^ 2 - Lq q ^ 2 = (ellHalf κ q t - Lq q) * (ellHalf κ q t + Lq q) := by
    ring
  have h2 : |ellHalf κ q t + Lq q| ≤ 2 * Lq q + (Real.log (|t| + 2) + 6) := by
    have : ellHalf κ q t + Lq q = (ellHalf κ q t - Lq q) + 2 * Lq q := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * Lq q)]
    linarith
  rw [e, abs_mul]
  exact mul_le_mul hD h2 (abs_nonneg _) (by
    have : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    linarith)

/-- The main term of lem:R1 at one parity (lines 2064-2067):
    |∫ (ℓ_κ(1/2+it)² − L²) w| ≤ (2L + D₀) D₀ ∫ w + 2(L+7)² 𝒯 with D₀ = log(T+3) + 6. -/
theorem abs_integral_ellHalf_sq_sub_M7 {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) {σ T : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    Integrable (fun t => (ellHalf κ q t ^ 2 - Lq q ^ 2) * wR σ T t) ∧
      |∫ t, (ellHalf κ q t ^ 2 - Lq q ^ 2) * wR σ T t| ≤
        (2 * Lq q + (Real.log (T + 3) + 6)) * (Real.log (T + 3) + 6) * (∫ t, wR σ T t) +
          2 * (Lq q + 7) ^ 2 * tailM7 σ T := by
  have hL : 0 ≤ Lq q := Real.log_nonneg (by exact_mod_cast hq)
  have hlog3 : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
  have hg : Continuous fun t => ellHalf κ q t ^ 2 - Lq q ^ 2 :=
    ((continuous_ellHalf κ q).pow 2).sub continuous_const
  have hout : ∀ t, |ellHalf κ q t ^ 2 - Lq q ^ 2| ≤ 2 * (Lq q + 7) ^ 2 * (1 + |t|) ^ 10 := by
    intro t
    have h1 := abs_ellHalf_le_sct hκ hq hL t
    have h1t : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hsq : ellHalf κ q t ^ 2 ≤ ((Lq q + 7) * (1 + |t|)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hp : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 10 := pow_le_pow_right₀ h1t (by norm_num)
    have hL2 : Lq q ^ 2 ≤ (Lq q + 7) ^ 2 := pow_le_pow_left₀ hL (by linarith) 2
    have hp1 : 1 ≤ (1 + |t|) ^ 10 := one_le_pow₀ h1t
    rw [abs_le]; constructor
    · have : 0 ≤ ellHalf κ q t ^ 2 := sq_nonneg _
      nlinarith
    · have : ((Lq q + 7) * (1 + |t|)) ^ 2 = (Lq q + 7) ^ 2 * (1 + |t|) ^ 2 := by ring
      nlinarith
  have hin : ∀ t, |t| ≤ T + 1 → |ellHalf κ q t ^ 2 - Lq q ^ 2| ≤
      (2 * Lq q + (Real.log (T + 3) + 6)) * Real.log (|t| + 2) +
        6 * (2 * Lq q + (Real.log (T + 3) + 6)) := by
    intro t ht
    have hlt : Real.log (|t| + 2) ≤ Real.log (T + 3) :=
      Real.log_le_log (by positivity) (by linarith)
    have hl0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    refine (abs_ellHalf_sq_sub_le_M7 hκ hq t).trans ?_
    nlinarith
  refine ⟨integrable_mul_wR_sct hσ0 hσ1 hT hg hout, ?_⟩
  have h := abs_integral_mul_wR_le_sct hσ0 hσ1 hT hg (by positivity) (by positivity) hin hout
  have e : (2 * Lq q + (Real.log (T + 3) + 6)) * Real.log (T + 3) +
      6 * (2 * Lq q + (Real.log (T + 3) + 6)) =
      (2 * Lq q + (Real.log (T + 3) + 6)) * (Real.log (T + 3) + 6) := by ring
  rw [e] at h
  unfold tailM7
  linarith

end ZetaGap.Paper1
