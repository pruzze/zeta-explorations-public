/-
  ZetaGap/Paper1/S5XBound.lean -- Lemma lem:stirling(b) (lines 1498-1499;
  milestone M5a): for |t| ≤ q and |α|,|β| ≤ C₀/L,
      |𝒳_κ(α,β,t)| ≪ e^{4C₀},   and   𝒳_κ(0,0,t) = 1,
  uniformly in κ ∈ {0,1}, t and q ≥ 3 (L = log q), with an absolute implied
  constant.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.

  Proof. 𝒳_κ = (q/π)^{−α−β} Γ(n₁)Γ(n₂)/(Γ(d₁)Γ(d₂)) with
  n₁ = (1−s₂+κ)/2, d₁ = (s₁+κ)/2, n₂ = (1−s₁+κ)/2, d₂ = (s₂+κ)/2. All four have
  real part in [3/16, 13/16], and Im n_j − Im d_j = ∓(Im α + Im β)/2 has modulus
  ≤ 1/8. The two-sided Stirling bound (S5Stirling.lean) on [3/16, 13/16] gives
  |Γ(n_j)| ≤ K₀ (1+|Im d_j|)^{Re n_j − Re d_j} |Γ(d_j)| (`exists_norm_Gamma_ratio_le`),
  and Re n_j − Re d_j = −(Re α + Re β)/2. With |Re α + Re β| ≤ 2C₀/L,
  1 + |Im d_j| ≤ q (|t| ≤ q, q ≥ 3) and q/π, π/q ≤ q, every factor is at most a
  power q^{C₀/L} or q^{2C₀/L}, and q^{4C₀/L} = e^{4C₀}.
-/
import ZetaGap.Paper1.S5Stirling

open Complex Set

namespace ZetaGap.Paper1

/-- **𝒳_κ(0,0,t) = 1** (line 1499): at α = β = 0, 1 − s₂ = s₁ and 1 − s₁ = s₂. -/
theorem XK_zero_zero (κ q : ℕ) (t : ℝ) : XK κ q 0 0 t = 1 := by
  have hden := gK_den_ne_zero κ (α := 0) (β := 0) (by simp) (by simp) t
  unfold XK
  rw [one_sub_s2, one_sub_s1, neg_zero]
  simp only [sub_zero, cpow_zero, one_mul]
  exact div_self hden

/-- The ratio of two Gamma values at nearby heights in the strip 3/16 ≤ Re ≤ 13/16:
    |Γ(a+iy)| ≤ K₀ (1+|z|)^{a−b} |Γ(b+iz)| for a, b ∈ [3/16, 13/16] and |y − z| ≤ 1/8. -/
theorem exists_norm_Gamma_ratio_le : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ a b y z : ℝ,
    3 / 16 ≤ a → a ≤ 13 / 16 → 3 / 16 ≤ b → b ≤ 13 / 16 → |y - z| ≤ 1 / 8 →
      ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * I)‖ ≤
        K₀ * (1 + |z|) ^ (a - b) * ‖Complex.Gamma ((b : ℂ) + (z : ℂ) * I)‖ := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_Gamma_two_sided (a₀ := 3 / 16) (a₁ := 13 / 16)
    (by norm_num) (by norm_num)
  have hπ := Real.pi_pos
  refine ⟨C / c * (2 : ℝ) ^ (5 / 16 : ℝ) * Real.exp (Real.pi / 16), by positivity,
    fun a b y z ha1 ha2 hb1 hb2 hyz => ?_⟩
  have hu := (h a y ha1 ha2).2
  have hl := (h b z hb1 hb2).1
  have hY : 0 < 1 + |y| := by positivity
  have hZ : 0 < 1 + |z| := by positivity
  have hyz' := abs_le.mp hyz
  have hy1 : |y| ≤ |z| + 1 / 8 := by
    have := abs_sub_abs_le_abs_sub y z; linarith
  have hz1 : |z| ≤ |y| + 1 / 8 := by
    have := abs_sub_abs_le_abs_sub z y; rw [abs_sub_comm] at this; linarith
  have hr : ((1 + |y|) / (1 + |z|)) ^ (a - 1 / 2) ≤ (2 : ℝ) ^ (5 / 16 : ℝ) := by
    refine rpow_le_of_le_of_inv_le (by positivity) (by norm_num) ?_ ?_ ?_
    · rw [div_le_iff₀ hZ]; linarith [abs_nonneg z]
    · rw [inv_div, div_le_iff₀ hY]; linarith [abs_nonneg y]
    · rw [abs_le]; constructor <;> linarith
  have he : Real.exp (-(Real.pi * |y|) / 2) ≤
      Real.exp (Real.pi / 16) * Real.exp (-(Real.pi * |z|) / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hz1 hπ.le
    linarith
  have hsplit : (1 + |y|) ^ (a - 1 / 2) =
      ((1 + |y|) / (1 + |z|)) ^ (a - 1 / 2) * ((1 + |z|) ^ (a - b) * (1 + |z|) ^ (b - 1 / 2)) := by
    rw [← Real.rpow_add hZ, Real.div_rpow hY.le hZ.le]
    rw [show a - b + (b - 1 / 2) = a - 1 / 2 by ring]
    field_simp
  calc ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * I)‖
      ≤ C * (1 + |y|) ^ (a - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := hu
    _ ≤ C * ((2 : ℝ) ^ (5 / 16 : ℝ) * ((1 + |z|) ^ (a - b) * (1 + |z|) ^ (b - 1 / 2))) *
          (Real.exp (Real.pi / 16) * Real.exp (-(Real.pi * |z|) / 2)) := by
        rw [hsplit]; gcongr
    _ = C / c * (2 : ℝ) ^ (5 / 16 : ℝ) * Real.exp (Real.pi / 16) * (1 + |z|) ^ (a - b) *
          (c * (1 + |z|) ^ (b - 1 / 2) * Real.exp (-(Real.pi * |z|) / 2)) := by
        field_simp
    _ ≤ C / c * (2 : ℝ) ^ (5 / 16 : ℝ) * Real.exp (Real.pi / 16) * (1 + |z|) ^ (a - b) *
          ‖Complex.Gamma ((b : ℂ) + (z : ℂ) * I)‖ := by gcongr

/-- (q/π)^{−s} ≤ q^{|s|}-type bound: for q ≥ 3 and |e| ≤ e₀, (q/π)^e ≤ q^{e₀}. -/
theorem q_div_pi_rpow_le {q : ℕ} (hq : 3 ≤ q) {e e₀ : ℝ} (he : |e| ≤ e₀) :
    ((q : ℝ) / Real.pi) ^ e ≤ (q : ℝ) ^ e₀ := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hπ3 := Real.pi_gt_three
  refine rpow_le_of_le_of_inv_le (by positivity) (by linarith) ?_ ?_ he
  · rw [div_le_iff₀ hπ]; nlinarith
  · rw [inv_div, div_le_iff₀ (by linarith)]; nlinarith

/-- **Lemma lem:stirling(b)** (lines 1498-1499): there is an absolute constant K such that for
    every C₀, q ≥ 3 (L = log q), κ ∈ {0,1}, |α|,|β| ≤ 1/8 with |α|,|β| ≤ C₀/L and |t| ≤ q,
      |𝒳_κ(α,β,t)| ≤ K e^{4C₀}.
    (The bound |α|,|β| ≤ 1/8 is the standing hypothesis of line 1455 under which 𝒳_κ is
    defined; only Re α, Re β enter through C₀/L.) -/
theorem exists_norm_XK_le : ∃ K : ℝ, 0 < K ∧ ∀ (C₀ : ℝ) (q : ℕ), 3 ≤ q → ∀ κ : ℕ, κ ≤ 1 →
    ∀ α β : ℂ, ‖α‖ ≤ 1 / 8 → ‖β‖ ≤ 1 / 8 → ‖α‖ ≤ C₀ / Lq q → ‖β‖ ≤ C₀ / Lq q →
      ∀ t : ℝ, |t| ≤ q → ‖XK κ q α β t‖ ≤ K * Real.exp (4 * C₀) := by
  obtain ⟨K₀, hK₀, hR⟩ := exists_norm_Gamma_ratio_le
  refine ⟨K₀ ^ 2, by positivity, fun C₀ q hq κ hκ α β hα hβ hαC hβC t ht => ?_⟩
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hL : 0 < Lq q := by unfold Lq; exact Real.log_pos (by linarith)
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hκ1 : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  obtain ⟨hαr1, hαr2⟩ := abs_le.mp (abs_re_le_of_norm_le hα)
  obtain ⟨hβr1, hβr2⟩ := abs_le.mp (abs_re_le_of_norm_le hβ)
  obtain ⟨hαi1, hαi2⟩ := abs_le.mp (abs_im_le_of_norm_le hα)
  obtain ⟨hβi1, hβi2⟩ := abs_le.mp (abs_im_le_of_norm_le hβ)
  obtain ⟨hαc1, hαc2⟩ := abs_le.mp (abs_re_le_of_norm_le hαC)
  obtain ⟨hβc1, hβc2⟩ := abs_le.mp (abs_re_le_of_norm_le hβC)
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  -- the four Gamma arguments
  have hn₁ : (1 - s2 β t + κ) / 2 = (((1 / 2 - β.re + κ) / 2 : ℝ) : ℂ) +
      (((t - β.im) / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [s2] <;> ring
  have hn₂ : (1 - s1 α t + κ) / 2 = (((1 / 2 - α.re + κ) / 2 : ℝ) : ℂ) +
      (((-α.im - t) / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [s1] <;> ring
  have hd₁ : (s1 α t + κ) / 2 = (((1 / 2 + α.re + κ) / 2 : ℝ) : ℂ) +
      (((α.im + t) / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [s1]
  have hd₂ : (s2 β t + κ) / 2 = (((1 / 2 + β.re + κ) / 2 : ℝ) : ℂ) +
      (((β.im - t) / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [s2]
  set e : ℝ := -(α.re + β.re) / 2 with he
  have R1 := hR ((1 / 2 - β.re + κ) / 2) ((1 / 2 + α.re + κ) / 2) ((t - β.im) / 2)
    ((α.im + t) / 2) (by linarith) (by linarith) (by linarith) (by linarith) (by
      rw [show (t - β.im) / 2 - (α.im + t) / 2 = -(α.im + β.im) / 2 by ring, abs_le]
      constructor <;> linarith)
  have R2 := hR ((1 / 2 - α.re + κ) / 2) ((1 / 2 + β.re + κ) / 2) ((-α.im - t) / 2)
    ((β.im - t) / 2) (by linarith) (by linarith) (by linarith) (by linarith) (by
      rw [show (-α.im - t) / 2 - (β.im - t) / 2 = -(α.im + β.im) / 2 by ring, abs_le]
      constructor <;> linarith)
  rw [show (1 / 2 - β.re + κ) / 2 - (1 / 2 + α.re + κ) / 2 = e by rw [he]; ring] at R1
  rw [show (1 / 2 - α.re + κ) / 2 - (1 / 2 + β.re + κ) / 2 = e by rw [he]; ring] at R2
  rw [← hn₁, ← hd₁] at R1
  rw [← hn₂, ← hd₂] at R2
  -- the power factors
  have hCL : |e| ≤ C₀ / Lq q := by
    rw [he, abs_le]; constructor <;> linarith
  have hP : ∀ Y : ℝ, |Y| ≤ (q + 1 / 8) / 2 → (1 + |Y|) ^ e ≤ (q : ℝ) ^ (C₀ / Lq q) := by
    intro Y hY
    refine rpow_le_of_le_of_inv_le (by positivity) (by linarith) (by linarith) ?_ hCL
    calc (1 + |Y|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg Y])
      _ ≤ q := by linarith
  have hP1 := hP ((α.im + t) / 2) (by
    rw [abs_div, abs_two]
    have := abs_add_le α.im t
    have := abs_le.mpr ⟨hαi1, hαi2⟩
    linarith)
  have hP2 := hP ((β.im - t) / 2) (by
    rw [abs_div, abs_two]
    have := abs_sub β.im t
    have := abs_le.mpr ⟨hβi1, hβi2⟩
    linarith)
  have hQ : ‖((q : ℂ) / Real.pi) ^ (-α - β)‖ ≤ (q : ℝ) ^ (2 * (C₀ / Lq q)) := by
    rw [show ((q : ℂ) / Real.pi) = (((q : ℝ) / Real.pi : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by positivity)]
    refine q_div_pi_rpow_le hq ?_
    simp only [sub_re, neg_re]
    rw [abs_le]; constructor <;> linarith
  -- assemble
  have hden := gK_den_ne_zero κ hα hβ t
  have hd1 : 0 < ‖Complex.Gamma ((s1 α t + κ) / 2)‖ := norm_pos_iff.mpr (left_ne_zero_of_mul hden)
  have hd2 : 0 < ‖Complex.Gamma ((s2 β t + κ) / 2)‖ :=
    norm_pos_iff.mpr (right_ne_zero_of_mul hden)
  have hexp : (q : ℝ) ^ (2 * (C₀ / Lq q)) * ((q : ℝ) ^ (C₀ / Lq q) * (q : ℝ) ^ (C₀ / Lq q)) =
      Real.exp (4 * C₀) := by
    rw [← Real.rpow_add hq0, ← Real.rpow_add hq0, Real.rpow_def_of_pos hq0]
    congr 1
    unfold Lq at hL ⊢
    field_simp
    ring
  unfold XK
  rw [norm_div, norm_mul, norm_mul, norm_mul, div_le_iff₀ (mul_pos hd1 hd2)]
  calc ‖((q : ℂ) / Real.pi) ^ (-α - β)‖ *
        (‖Complex.Gamma ((1 - s2 β t + κ) / 2)‖ * ‖Complex.Gamma ((1 - s1 α t + κ) / 2)‖)
      ≤ (q : ℝ) ^ (2 * (C₀ / Lq q)) *
        ((K₀ * (1 + |(α.im + t) / 2|) ^ e * ‖Complex.Gamma ((s1 α t + κ) / 2)‖) *
         (K₀ * (1 + |(β.im - t) / 2|) ^ e * ‖Complex.Gamma ((s2 β t + κ) / 2)‖)) := by
        gcongr
    _ = K₀ ^ 2 * ((1 + |(α.im + t) / 2|) ^ e * (1 + |(β.im - t) / 2|) ^ e) *
          (q : ℝ) ^ (2 * (C₀ / Lq q)) *
          (‖Complex.Gamma ((s1 α t + κ) / 2)‖ * ‖Complex.Gamma ((s2 β t + κ) / 2)‖) := by ring
    _ ≤ K₀ ^ 2 * ((q : ℝ) ^ (C₀ / Lq q) * (q : ℝ) ^ (C₀ / Lq q)) *
          (q : ℝ) ^ (2 * (C₀ / Lq q)) *
          (‖Complex.Gamma ((s1 α t + κ) / 2)‖ * ‖Complex.Gamma ((s2 β t + κ) / 2)‖) := by
        gcongr
    _ = K₀ ^ 2 * Real.exp (4 * C₀) *
          (‖Complex.Gamma ((s1 α t + κ) / 2)‖ * ‖Complex.Gamma ((s2 β t + κ) / 2)‖) := by
        rw [← hexp]; ring

end ZetaGap.Paper1
