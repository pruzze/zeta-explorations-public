/-
  ZetaGap/Paper1/Standing.lean

  The standing assumptions of paper 1 (lines 346-361): the elementary
  facts about L = log q, ω = max(3, log L) and σ = ω L^{-1/2} that the
  assembly in Section 7 uses:

    "For q ≥ q₀ one has ω ≤ L^{1/4}" (line 352), hence σ ≤ L^{-1/4} → 0,
    and "σ + δ_σ/T₀ ≪ ω L^{-1/2}(log L)^{1/2}(1 + 1/T₀)" (line 2245) → 0.

  Here: 0 < σ(q) for q ≥ 2, and σ(q) → 0 as q → ∞, in the form
  "for every δ > 0 there is Q₀ with σ(q) ≤ δ for all q ≥ Q₀".
-/
import ZetaGap.Paper1.Defs

open Filter Topology

namespace ZetaGap.Paper1

theorem Lq_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Lq q := by
  unfold Lq
  exact Real.log_pos (by exact_mod_cast hq)

theorem omega_pos (q : ℕ) : 0 < omega q :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem sigma_pos {q : ℕ} (hq : 2 ≤ q) : 0 < sigma q :=
  mul_pos (omega_pos q) (Real.rpow_pos_of_pos (Lq_pos hq) _)

/-- For L ≥ 1: σ ≤ 3 L^{-1/2} + 4 L^{-1/4}, from log L ≤ 4 L^{1/4}
    (`Real.log_le_rpow_div`). -/
theorem sigma_le {q : ℕ} (hL : 1 ≤ Lq q) :
    sigma q ≤ 3 * Lq q ^ (-(1 / 2 : ℝ)) + 4 * Lq q ^ (-(1 / 4 : ℝ)) := by
  have hL0 : 0 < Lq q := by linarith
  have hlog : Real.log (Lq q) ≤ 4 * Lq q ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hω : omega q ≤ 3 + 4 * Lq q ^ (1 / 4 : ℝ) := by
    unfold omega
    apply max_le
    · have := Real.rpow_nonneg hL0.le (1 / 4 : ℝ); linarith
    · linarith
  have hpow : 0 ≤ Lq q ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hL0.le _
  calc sigma q = omega q * Lq q ^ (-(1 / 2 : ℝ)) := rfl
    _ ≤ (3 + 4 * Lq q ^ (1 / 4 : ℝ)) * Lq q ^ (-(1 / 2 : ℝ)) := by gcongr
    _ = 3 * Lq q ^ (-(1 / 2 : ℝ)) + 4 * (Lq q ^ (1 / 4 : ℝ) * Lq q ^ (-(1 / 2 : ℝ))) := by ring
    _ = 3 * Lq q ^ (-(1 / 2 : ℝ)) + 4 * Lq q ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hL0]; norm_num

/-- L = log q → ∞ as q → ∞. -/
theorem tendsto_Lq : Tendsto Lq atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- σ(q) → 0: "σ = ω L^{-1/2} ≤ L^{-1/4}" for large q (line 352-353). -/
theorem tendsto_sigma : Tendsto sigma atTop (𝓝 0) := by
  have h1 : Tendsto (fun q : ℕ => 3 * Lq q ^ (-(1 / 2 : ℝ)) + 4 * Lq q ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 (3 * 0 + 4 * 0)) := by
    apply Tendsto.add
    · exact ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_Lq).const_mul 3
    · exact ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_Lq).const_mul 4
  simp only [mul_zero, add_zero] at h1
  have hL1 : ∀ᶠ q : ℕ in atTop, 1 ≤ Lq q := tendsto_Lq.eventually_ge_atTop 1
  have hq2 : ∀ᶠ q : ℕ in atTop, 2 ≤ q := eventually_ge_atTop 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · exact hq2.mono fun q hq => (sigma_pos hq).le
  · exact hL1.mono fun q hL => sigma_le hL

/-- The ε-threshold form of σ(q) → 0. -/
theorem sigma_eventually_le {δ : ℝ} (hδ : 0 < δ) : ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q → sigma q ≤ δ :=
  eventually_atTop.mp (tendsto_sigma.eventually_le_const hδ)

end ZetaGap.Paper1
