/-
  ZetaGap/Paper1/Section6Asymptotics.lean -- the elementary limits behind
  the uniformity sentence of the proof of Theorem 7.6 (lines 2244-2249):

    "The terms are uniform in T ∈ [T₀, L^A]: σ + δ_σ/T₀ ≪ ω L^{-1/2}
    (log L)^{1/2}(1 + 1/T₀), log(T+2)/L ≪ A log L/L, ..., and the additive
    errors of (7.4) and (7.5) divided by qTL, which are
    ≪ q^{-1+1/(4ω²)} L(1+T)/T."

  Each is proved as a `Tendsto ... atTop (𝓝 0)` in q (with every
  T-dependence first bounded by a T-free quantity on the window) and then
  extracted in the "∃ Q₀, ∀ q ≥ Q₀, ... ≤ η" form that ZeroCounts.lean
  consumes.
-/
import ZetaGap.Paper1.Standing
import ZetaGap.Paper1.Section6Defs

open Filter Topology

namespace ZetaGap.Paper1

/-- The ε-threshold form of a null sequence. -/
theorem eventually_le_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {η : ℝ}
    (hη : 0 < η) : ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q → f q ≤ η :=
  eventually_atTop.mp (hf.eventually_le_const hη)

/-- L = log q ≥ 1 for q ≥ 3 (e < 3). -/
theorem one_le_Lq {q : ℕ} (hq : 3 ≤ q) : 1 ≤ Lq q := by
  unfold Lq
  rw [← Real.log_exp 1]
  apply Real.log_le_log (Real.exp_pos 1)
  have := Real.exp_one_lt_d9
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  linarith

/-- ω = max(3, log L) ≥ 3 (line 349). -/
theorem three_le_omega (q : ℕ) : 3 ≤ omega q := le_max_left _ _

/-- "e^{c/σ²} = q^{c/ω²}" (line 353) bounded with ω ≥ 3: q^{1/(c ω²)} ≤ q^{1/(9c)}
    for q ≥ 1 and c > 0. -/
theorem rpow_inv_omega_le {q : ℕ} (hq : 1 ≤ q) {c : ℝ} (hc : 0 < c) :
    (q : ℝ) ^ (1 / (c * omega q ^ 2)) ≤ (q : ℝ) ^ (1 / (9 * c)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
  have hω := three_le_omega q
  have h9 : 9 ≤ omega q ^ 2 := by nlinarith
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  nlinarith

/-! ## δ_σ → 0 -/

/-- δ_σ ≤ √2 σ^{3/4} for σ > 0, from log(1/σ) ≤ 2 σ^{-1/2}
    (`Real.log_le_rpow_div`). -/
theorem deltaSigma_le {σ : ℝ} (h0 : 0 < σ) :
    deltaSigma σ ≤ Real.sqrt 2 * σ ^ (3 / 4 : ℝ) := by
  unfold deltaSigma
  have hlog : Real.log (1 / σ) ≤ 2 * σ ^ (-(1 / 2 : ℝ)) := by
    have := Real.log_le_rpow_div (x := 1 / σ) (ε := 1 / 2) (by positivity) (by norm_num)
    rw [one_div, Real.inv_rpow h0.le, ← Real.rpow_neg h0.le] at this
    rw [one_div]
    linarith [this]
  have hsqrt : Real.sqrt (Real.log (1 / σ)) ≤ Real.sqrt 2 * σ ^ (-(1 / 4 : ℝ)) := by
    calc Real.sqrt (Real.log (1 / σ)) ≤ Real.sqrt (2 * σ ^ (-(1 / 2 : ℝ))) := Real.sqrt_le_sqrt hlog
      _ = Real.sqrt 2 * Real.sqrt (σ ^ (-(1 / 2 : ℝ))) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * σ ^ (-(1 / 4 : ℝ)) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0.le]
          norm_num
  calc σ * Real.sqrt (Real.log (1 / σ)) ≤ σ * (Real.sqrt 2 * σ ^ (-(1 / 4 : ℝ))) := by
        gcongr
    _ = Real.sqrt 2 * (σ ^ (1 : ℝ) * σ ^ (-(1 / 4 : ℝ))) := by rw [Real.rpow_one]; ring
    _ = Real.sqrt 2 * σ ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add h0]; norm_num

/-- δ_σ(q) → 0 as q → ∞ (σ(q) → 0 and δ_σ ≤ √2 σ^{3/4}). -/
theorem tendsto_deltaSigma : Tendsto (fun q : ℕ => deltaSigma (sigma q)) atTop (𝓝 0) := by
  have hup : Tendsto (fun q : ℕ => Real.sqrt 2 * sigma q ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (3 / 4 : ℝ) (Or.inr (by norm_num))).tendsto.comp
      tendsto_sigma).const_mul (Real.sqrt 2)
    rw [Real.zero_rpow (by norm_num), mul_zero] at h
    exact h
  have hq2 : ∀ᶠ q : ℕ in atTop, 2 ≤ q := eventually_ge_atTop 2
  refine squeeze_zero' ?_ ?_ hup
  · exact hq2.mono fun q hq => deltaSigma_nonneg (sigma_pos hq).le
  · exact hq2.mono fun q hq => deltaSigma_le (sigma_pos hq)

/-! ## log(T + c)/L → 0 uniformly on the window -/

/-- log(L^A + c)/L → 0 for A ≥ 1 (the paper's "log(T+2)/L ≪ A log L/L",
    line 2246, with T ≤ L^A). -/
theorem tendsto_log_window {A c : ℝ} (hA : 1 ≤ A) (hc : 0 ≤ c) :
    Tendsto (fun q : ℕ => Real.log (Lq q ^ A + c) / Lq q) atTop (𝓝 0) := by
  have hL1 : ∀ᶠ q : ℕ in atTop, 1 ≤ Lq q := tendsto_Lq.eventually_ge_atTop 1
  have hlogdiv : Tendsto (fun q : ℕ => Real.log (Lq q) / Lq q ^ (1 : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero).comp tendsto_Lq
  simp only [Real.rpow_one] at hlogdiv
  have hinv : Tendsto (fun q : ℕ => (Lq q)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_Lq
  have hup : Tendsto (fun q : ℕ => Real.log (1 + c) * (Lq q)⁻¹ + A * (Real.log (Lq q) / Lq q))
      atTop (𝓝 (Real.log (1 + c) * 0 + A * 0)) :=
    (hinv.const_mul _).add (hlogdiv.const_mul _)
  simp only [mul_zero, add_zero] at hup
  refine squeeze_zero' ?_ ?_ hup
  · refine hL1.mono fun q hL => ?_
    have hL0 : 0 < Lq q := by linarith
    apply div_nonneg _ hL0.le
    apply Real.log_nonneg
    have := Real.one_le_rpow hL (by linarith : (0 : ℝ) ≤ A)
    linarith
  · refine hL1.mono fun q hL => ?_
    have hL0 : 0 < Lq q := by linarith
    have hpow1 : 1 ≤ Lq q ^ A := Real.one_le_rpow hL (by linarith)
    have hpow0 : 0 < Lq q ^ A := by linarith
    have hle : Real.log (Lq q ^ A + c) ≤ Real.log (1 + c) + A * Real.log (Lq q) := by
      calc Real.log (Lq q ^ A + c) ≤ Real.log ((1 + c) * Lq q ^ A) := by
            apply Real.log_le_log (by linarith)
            nlinarith
        _ = Real.log (1 + c) + A * Real.log (Lq q) := by
            rw [Real.log_mul (by linarith) hpow0.ne', Real.log_rpow hL0]
    calc Real.log (Lq q ^ A + c) / Lq q ≤ (Real.log (1 + c) + A * Real.log (Lq q)) / Lq q :=
          div_le_div_of_nonneg_right hle hL0.le
      _ = Real.log (1 + c) * (Lq q)⁻¹ + A * (Real.log (Lq q) / Lq q) := by ring

/-! ## q^a L/(q − 2) → 0 for 0 < a < 1 -/

/-- q^a log q/(q−2) → 0 for 0 < a < 1 (the additive errors of (7.4), (7.5)
    divided by (q−2)TL, line 2248-2249, with q^{1/(4ω²)} ≤ q^{1/36}). -/
theorem tendsto_rpow_log_div {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun q : ℕ => (q : ℝ) ^ a * Lq q / ((q : ℝ) - 2)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun q : ℕ => Real.log (q : ℝ) / (q : ℝ) ^ (1 - a)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < 1 - a)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have hup := hlog.const_mul 2
  rw [mul_zero] at hup
  have hq4 : ∀ᶠ q : ℕ in atTop, 4 ≤ q := eventually_ge_atTop 4
  refine squeeze_zero' ?_ ?_ hup
  · refine hq4.mono fun q hq => ?_
    have hq4' : (4 : ℝ) ≤ q := by exact_mod_cast hq
    have hL : 0 ≤ Lq q := Real.log_nonneg (by linarith)
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hL) (by linarith)
  · refine hq4.mono fun q hq => ?_
    have hq4' : (4 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < q := by linarith
    have hL : 0 ≤ Lq q := Real.log_nonneg (by linarith)
    have hnum : 0 ≤ (q : ℝ) ^ a * Lq q := mul_nonneg (Real.rpow_nonneg hq0.le _) hL
    calc (q : ℝ) ^ a * Lq q / ((q : ℝ) - 2) ≤ (q : ℝ) ^ a * Lq q / ((q : ℝ) / 2) :=
          div_le_div_of_nonneg_left hnum (by linarith) (by linarith)
      _ = 2 * (Real.log (q : ℝ) / (q : ℝ) ^ (1 - a)) := by
          rw [Real.rpow_sub hq0, Real.rpow_one]
          unfold Lq
          have hpa : 0 < (q : ℝ) ^ a := Real.rpow_pos_of_pos hq0 a
          field_simp

end ZetaGap.Paper1
