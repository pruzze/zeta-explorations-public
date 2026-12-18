/-
  ZetaGap/Paper1/M7Asymp.lean -- the asymptotics in q used in the proof of Theorem 7.2 of
  paper 1 (milestone M7), lines 2100-2113 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:
  e^{c/σ²} = q^{c/ω²} (line 2105, the identity PAPER1-M4d.md asked to be a named lemma),
  e^{1/σ²} ≤ q^{1/9}, 7/ω² → 0, log(T + e⁴) = o(L) uniformly for T ≤ L^A, q^{1−δ}L^D = o(q),
  the admissibility of σ(q) for T in the window, and the tail factor 𝒯.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.M7R1Weight
import ZetaGap.Paper1.KernelKcal

open Filter Topology

namespace ZetaGap.Paper1

/-- **e^{c/σ²} = q^{c/ω²}** (line 2105), for q ≥ 2 and every real c. -/
theorem exp_div_sigma_sq_M7 {q : ℕ} (hq : 2 ≤ q) (c : ℝ) :
    Real.exp (c / sigma q ^ 2) = (q : ℝ) ^ (c / omega q ^ 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hσ := sigma_pos hq
  have hω := omega_pos q
  have h := Lq_div_omega_sq hq
  rw [Real.rpow_def_of_pos hq0]
  congr 1
  have e : c / sigma q ^ 2 = c * (sigma q)⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  rw [e, ← h]
  unfold Lq
  field_simp

/-- e^{1/σ²} ≤ q^{1/9} for q ≥ 2 (ω ≥ 3). -/
theorem exp_inv_sigma_sq_le_M7 {q : ℕ} (hq : 2 ≤ q) :
    Real.exp (1 / sigma q ^ 2) ≤ (q : ℝ) ^ (1 / 9 : ℝ) := by
  rw [exp_div_sigma_sq_M7 hq]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  apply Real.rpow_le_rpow_of_exponent_le hq1
  have hω : 3 ≤ omega q := le_max_left _ _
  have : (9 : ℝ) ≤ omega q ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- ω(q) → ∞, in the form: eventually c ≤ ω(q). -/
theorem eventually_le_omega_M7 (c : ℝ) : ∀ᶠ q : ℕ in atTop, c ≤ omega q := by
  have h := (Real.tendsto_log_atTop.comp tendsto_Lq).eventually_ge_atTop c
  filter_upwards [h] with q hq
  exact hq.trans (le_max_right _ _)

/-- Eventually 7/ω² ≤ η (η > 0), so that 𝒦 ≤ q^{7/ω²} ≤ q^η. -/
theorem eventually_seven_div_omega_sq_le_M7 {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop, 7 / omega q ^ 2 ≤ η := by
  filter_upwards [eventually_le_omega_M7 (Real.sqrt (7 / η) + 1)] with q hq
  have hω := omega_pos q
  have hs := Real.sqrt_nonneg (7 / η)
  have h1 : 7 / η ≤ omega q ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ 7 / η by positivity)
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hη] at h1
  linarith

/-- log(T + e⁴) + 6 = o(L) uniformly for 0 ≤ T ≤ L^A: eventually ≤ η L. -/
theorem eventually_log_le_M7 {A : ℝ} (hA : 0 ≤ A) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → T ≤ Lq q ^ A →
      Real.log (T + Real.exp 4) + 6 ≤ η * Lq q := by
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log x ≤ η / (2 * (A + 1)) * x := by
    have := (Real.isLittleO_log_id_atTop).bound (show 0 < η / (2 * (A + 1)) by positivity)
    filter_upwards [this, eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1), id, Real.norm_of_nonneg (by linarith)] at hx
    exact hx
  have hc : ∀ᶠ x : ℝ in atTop, Real.log (1 + Real.exp 4) + 6 ≤ η / 2 * x :=
    eventually_ge_atTop ((Real.log (1 + Real.exp 4) + 6) / (η / 2)) |>.mono fun x hx => by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hx
  filter_upwards [tendsto_Lq.eventually hlog, tendsto_Lq.eventually hc,
    tendsto_Lq.eventually_ge_atTop 1] with q h1 h2 hL1 T hT0 hTA
  have hL0 : 0 < Lq q := by linarith
  have hLA1 : 1 ≤ Lq q ^ A := Real.one_le_rpow hL1 hA
  have hTe : T + Real.exp 4 ≤ (1 + Real.exp 4) * Lq q ^ A := by nlinarith [Real.exp_pos 4]
  have hlogT : Real.log (T + Real.exp 4) ≤ Real.log (1 + Real.exp 4) + A * Real.log (Lq q) := by
    calc Real.log (T + Real.exp 4) ≤ Real.log ((1 + Real.exp 4) * Lq q ^ A) :=
          Real.log_le_log (by positivity) hTe
      _ = Real.log (1 + Real.exp 4) + A * Real.log (Lq q) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hL0]
  have hAl : A * Real.log (Lq q) ≤ η / 2 * Lq q := by
    have hl0 : 0 ≤ Real.log (Lq q) := Real.log_nonneg hL1
    calc A * Real.log (Lq q) ≤ (A + 1) * Real.log (Lq q) := by nlinarith
      _ ≤ (A + 1) * (η / (2 * (A + 1)) * Lq q) := by gcongr
      _ = η / 2 * Lq q := by field_simp
  linarith

/-- q^{1−δ} L^D = o(q): for δ > 0, K ≥ 0, η > 0, eventually K q^{1−δ} L^D ≤ η q. -/
theorem eventually_pow_le_M7 {δ : ℝ} (hδ : 0 < δ) (D : ℝ) {K : ℝ} (hK : 0 ≤ K) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ q : ℕ in atTop, K * (q : ℝ) ^ (1 - δ) * Lq q ^ D ≤ η * q := by
  filter_upwards [eventually_Lq_rpow_le_sct D (c := η / (K + 1)) (by positivity) hδ,
    eventually_ge_atTop 1] with q h hq1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have e : (q : ℝ) ^ (1 - δ) * (q : ℝ) ^ δ = q := by
    rw [← Real.rpow_add hq0]; simp
  have hp : 0 ≤ (q : ℝ) ^ (1 - δ) := by positivity
  calc K * (q : ℝ) ^ (1 - δ) * Lq q ^ D ≤ K * (q : ℝ) ^ (1 - δ) * (η / (K + 1) * (q : ℝ) ^ δ) := by
        gcongr
    _ = K / (K + 1) * η * ((q : ℝ) ^ (1 - δ) * (q : ℝ) ^ δ) := by ring
    _ ≤ 1 * η * q := by
        rw [e]
        gcongr
        rw [div_le_one (by linarith)]; linarith
    _ = η * q := by ring

/-- σ(q) is admissible for every T in the window T₀ ≤ T ≤ L^A, for all large q. -/
theorem eventually_admissible_M7 {A T₀ : ℝ} (hA : 0 ≤ A) (hT₀ : 0 < T₀) :
    ∀ᶠ q : ℕ in atTop, ∀ T : ℝ, InWindow A T₀ q T → Admissible (sigma q) T := by
  have hσ := tendsto_sigma.eventually_le_const (show (0 : ℝ) < min (1 / 2400) (2 * T₀ / 5) from
    lt_min (by norm_num) (by positivity))
  filter_upwards [hσ, eventually_exp_sigma_sct (C := 16) (by norm_num) (A * 4),
    tendsto_Lq.eventually_ge_atTop 1, eventually_ge_atTop 2] with q hσq h4 hL1 hq2 T hTw
  have hL0 : 0 < Lq q := by linarith
  have hTA : T ≤ Lq q ^ A := hTw.2
  have hLA1 : 1 ≤ Lq q ^ A := Real.one_le_rpow hL1 hA
  have hT : 0 < T := lt_of_lt_of_le hT₀ hTw.1
  have h1T : 1 + T ≤ 2 * Lq q ^ A := by linarith
  have hσa : sigma q ≤ 1 / 2400 := le_trans hσq (min_le_left _ _)
  have hσb : sigma q ≤ 2 * T / 5 := by
    have := le_trans hσq (min_le_right _ _)
    have := hTw.1
    linarith
  refine ⟨by linarith, by unfold cTwo; norm_num; linarith, hσb, ?_⟩
  have e4 : (Lq q ^ A) ^ 4 = Lq q ^ (A * 4) := by
    rw [← Real.rpow_mul_natCast hL0.le]; norm_num
  calc (1 + T) ^ 4 * Real.exp (-1 / (2 * sigma q ^ 2))
      ≤ (2 * Lq q ^ A) ^ 4 * Real.exp (-1 / (2 * sigma q ^ 2)) := by gcongr
    _ = 16 * Lq q ^ (A * 4) * Real.exp (-1 / (2 * sigma q ^ 2)) := by rw [mul_pow, e4]; norm_num
    _ ≤ 1 := h4

/-- The tail factor for T ≤ L^A, σ ≤ 1, L ≥ 1: 𝒯 ≤ 32√π C₁₄ 2¹⁴ L^{14A} e^{−1/(2σ²)}. -/
theorem tailM7_le_M7 {A : ℝ} (hA : 0 ≤ A) {q : ℕ} (hL1 : 1 ≤ Lq q) {σ T : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hT0 : 0 ≤ T) (hTA : T ≤ Lq q ^ A) :
    tailM7 σ T ≤ 32 * Real.sqrt Real.pi * tailC (4 + 10) * 2 ^ 14 * Lq q ^ (A * 14) *
      Real.exp (-1 / (2 * σ ^ 2)) := by
  have hL0 : 0 < Lq q := by linarith
  have hLA1 : 1 ≤ Lq q ^ A := Real.one_le_rpow hL1 hA
  have h1T : 1 + T ≤ 2 * Lq q ^ A := by linarith
  have e14 : (Lq q ^ A) ^ 14 = Lq q ^ (A * 14) := by
    rw [← Real.rpow_mul_natCast hL0.le]; norm_num
  have hC := tailC_pos (4 + 10)
  unfold tailM7
  calc 32 * Real.sqrt Real.pi * tailC (4 + 10) * (1 + T) ^ (4 + 10) * σ *
        Real.exp (-1 / (2 * σ ^ 2))
      ≤ 32 * Real.sqrt Real.pi * tailC (4 + 10) * (2 * Lq q ^ A) ^ (4 + 10) * 1 *
        Real.exp (-1 / (2 * σ ^ 2)) := by gcongr
    _ = _ := by rw [show (4 + 10 : ℕ) = 14 by rfl, mul_pow, e14]; ring

end ZetaGap.Paper1
