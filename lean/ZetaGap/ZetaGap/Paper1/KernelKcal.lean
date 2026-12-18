/-
  ZetaGap/Paper1/KernelKcal.lean -- the bound 𝒦 ≤ q^{7/ω²} of Theorem 3.5(ii)
  (milestone M4d; paper lines 635-636, proof lines 693-696):

      "Under the standing assumptions, 𝒦 ≤ q^{7/ω²} for q ≥ q₀(A), and the same holds
      for 𝒦 times the implied constant."

  With x := L^{1/2}/ω = σ^{−1} (so that L/ω² = x² and q^{7/ω²} = e^{7x²}):
  log(C𝒦) = log C + 4 log(1+T) + log x + 5x/2 + 25x²/4, and for q ≥ q₀ one has ω ≤ L^{1/4},
  hence x ≥ L^{1/4}, L ≤ x⁴, 4 log(1+T) ≤ 4 log(2L^A) ≤ 4 log 2 + 16A log x ≤ 4 log 2 + 16A x,
  so log(C𝒦) − 25x²/4 ≤ log(16C) + (16A + 7/2)x ≤ (3/4)x² once x ≥ (4/3)(16A + 7/2 + |log 16C|) + 1.
  The statement is the standing assumptions' form: σ = σ(q) = ω L^{−1/2}, 0 ≤ T ≤ L^A (the
  paper: T₀ ≤ T ≤ L^A with A ≥ 1; here A ≥ 0 and T ≥ 0 suffice), eventually in q, with the
  threshold q₀ depending on A and C only.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.KernelLargeT
import ZetaGap.Paper1.Standing

open Filter Topology

namespace ZetaGap.Paper1

/-- L/ω² = σ^{−2} for σ = ω L^{−1/2} (line 693-694: "x := L^{1/2}/ω, so that σ^{−1} = x"). -/
theorem Lq_div_omega_sq {q : ℕ} (hq : 2 ≤ q) : Lq q / omega q ^ 2 = (sigma q)⁻¹ ^ 2 := by
  have hL := Lq_pos hq
  have hω := omega_pos q
  unfold sigma
  have h1 : (Lq q ^ (-(1 / 2 : ℝ)))⁻¹ = Lq q ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hL.le, inv_inv]
  have h2 : (Lq q ^ (1 / 2 : ℝ)) ^ 2 = Lq q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num
  rw [mul_inv, h1, mul_pow, h2, inv_pow]
  field_simp

/-- ω ≤ L^{1/4} for q large (line 352). -/
theorem eventually_omega_le : ∀ᶠ q : ℕ in atTop, omega q ≤ Lq q ^ (1 / 4 : ℝ) := by
  have h1 : ∀ᶠ y : ℝ in atTop, ‖Real.log y‖ ≤ 1 * ‖y ^ (1 / 4 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).def one_pos
  have h2 : ∀ᶠ y : ℝ in atTop, (3 : ℝ) ≤ y ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop 3
  have hL1 : ∀ᶠ q : ℕ in atTop, 1 ≤ Lq q := tendsto_Lq.eventually_ge_atTop 1
  filter_upwards [tendsto_Lq.eventually h1, tendsto_Lq.eventually h2, hL1] with q h1 h2 hL
  unfold omega
  apply max_le h2
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  calc Real.log (Lq q) ≤ |Real.log (Lq q)| := le_abs_self _
    _ ≤ |Lq q ^ (1 / 4 : ℝ)| := h1
    _ = Lq q ^ (1 / 4 : ℝ) := abs_of_nonneg (Real.rpow_nonneg (by linarith) _)

/-- σ(q)^{−1} → ∞: for every X₀, σ(q)^{−1} ≥ X₀ for q large. -/
theorem eventually_le_inv_sigma (X₀ : ℝ) : ∀ᶠ q : ℕ in atTop, X₀ ≤ (sigma q)⁻¹ := by
  have hq2 : ∀ᶠ q : ℕ in atTop, 2 ≤ q := eventually_ge_atTop 2
  have h1 : Tendsto sigma atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_sigma, hq2.mono fun q hq => sigma_pos hq⟩
  exact (tendsto_inv_nhdsGT_zero.comp h1).eventually_ge_atTop X₀

/-- **𝒦 ≤ q^{7/ω²} (lines 635-636), with a constant**: for A ≥ 0 and C > 0, for all q large
    enough (depending on A and C) and all 0 ≤ T ≤ L^A,
    C · 𝒦(σ(q), T) ≤ q^{7/ω(q)²}. -/
theorem Kcal_le_q_rpow_eventually {A : ℝ} (hA : 0 ≤ A) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ q : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → T ≤ Lq q ^ A →
      C * Kcal (sigma q) T ≤ (q : ℝ) ^ (7 / omega q ^ 2) := by
  set X₀ : ℝ := 4 / 3 * (16 * A + 7 / 2 + |Real.log (16 * C)|) + 1 with hX₀
  have hq2 : ∀ᶠ q : ℕ in atTop, 2 ≤ q := eventually_ge_atTop 2
  have hL1 : ∀ᶠ q : ℕ in atTop, 1 ≤ Lq q := tendsto_Lq.eventually_ge_atTop 1
  filter_upwards [hq2, hL1, eventually_omega_le, eventually_le_inv_sigma X₀] with q hq hL hω hx
  intro T hT0 hTL
  have hL0 : 0 < Lq q := by linarith
  have hσ0 : 0 < sigma q := sigma_pos hq
  set x : ℝ := (sigma q)⁻¹ with hxdef
  have hx0 : 0 < x := inv_pos.mpr hσ0
  have habs := abs_nonneg (Real.log (16 * C))
  have hx1 : 1 ≤ x := by rw [hX₀] at hx; nlinarith
  have hσ : sigma q = x⁻¹ := by rw [hxdef, inv_inv]
  -- L ≤ x⁴
  have hσle : sigma q ≤ Lq q ^ (-(1 / 4 : ℝ)) := by
    unfold sigma
    calc omega q * Lq q ^ (-(1 / 2 : ℝ)) ≤ Lq q ^ (1 / 4 : ℝ) * Lq q ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hω (Real.rpow_nonneg hL0.le _)
      _ = Lq q ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hL0]; norm_num
  have hxL : Lq q ^ (1 / 4 : ℝ) ≤ x := by
    have := inv_anti₀ hσ0 hσle
    rwa [Real.rpow_neg hL0.le, inv_inv] at this
  have hLx : Lq q ≤ x ^ 4 := by
    calc Lq q = (Lq q ^ (1 / 4 : ℝ)) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
      _ ≤ x ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hL0.le _) hxL 4
  -- (1+T)⁴ ≤ 16 x^{16A}
  have hLA : (1 : ℝ) ≤ Lq q ^ A := Real.one_le_rpow hL hA
  have hLA' : Lq q ^ A ≤ x ^ (4 * A) := by
    calc Lq q ^ A ≤ (x ^ 4) ^ A := Real.rpow_le_rpow hL0.le hLx hA
      _ = x ^ (4 * A) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hT1 : 1 + T ≤ 2 * x ^ (4 * A) := by linarith
  have hT4 : (1 + T) ^ 4 ≤ 16 * x ^ (16 * A) := by
    calc (1 + T) ^ 4 ≤ (2 * x ^ (4 * A)) ^ 4 := pow_le_pow_left₀ (by linarith) hT1 4
      _ = 16 * (x ^ (4 * A)) ^ 4 := by ring
      _ = 16 * x ^ (16 * A) := by
          rw [← Real.rpow_natCast (x ^ (4 * A)) 4, ← Real.rpow_mul hx0.le]
          congr 2; push_cast; ring
  -- x^{16A} ≤ e^{16Ax} and x ≤ e^x
  have hpow : x ^ (16 * A) ≤ Real.exp (16 * A * x) := by
    rw [Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    have := Real.log_le_sub_one_of_pos hx0
    nlinarith
  have hxe : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  -- 𝒦 in terms of x
  have hKx : Kcal (sigma q) T = (1 + T) ^ 4 * x * Real.exp (5 / 2 * x + 25 / 4 * x ^ 2) := by
    unfold Kcal
    rw [hσ, inv_inv]
    congr 2
    field_simp
  -- the right side: q^{7/ω²} = e^{7x²}
  have hR : (q : ℝ) ^ (7 / omega q ^ 2) = Real.exp (7 * x ^ 2) := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    rw [Real.rpow_def_of_pos hq0]
    congr 1
    have := Lq_div_omega_sq hq
    rw [hxdef, ← this]
    unfold Lq
    ring
  rw [hKx, hR]
  have h16 : 16 * C = Real.exp (Real.log (16 * C)) := (Real.exp_log (by positivity)).symm
  calc C * ((1 + T) ^ 4 * x * Real.exp (5 / 2 * x + 25 / 4 * x ^ 2))
      ≤ C * ((16 * Real.exp (16 * A * x)) * Real.exp x *
          Real.exp (5 / 2 * x + 25 / 4 * x ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul _ hxe hx0.le (by positivity)
        calc (1 + T) ^ 4 ≤ 16 * x ^ (16 * A) := hT4
          _ ≤ 16 * Real.exp (16 * A * x) := by linarith
    _ = Real.exp (Real.log (16 * C) + 16 * A * x + x + (5 / 2 * x + 25 / 4 * x ^ 2)) := by
        simp only [Real.exp_add]
        rw [← h16]; ring
    _ ≤ Real.exp (7 * x ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hlog := le_abs_self (Real.log (16 * C))
        rw [hX₀] at hx
        nlinarith [mul_le_mul_of_nonneg_left hx hx0.le,
          mul_nonneg habs (sub_nonneg.mpr hx1), mul_nonneg hA hx0.le]

/-- **𝒦 ≤ q^{7/ω²}** (lines 635-636) in the threshold form: for A ≥ 0 and C > 0 there is
    q₀ = q₀(A, C) such that for all q ≥ q₀ and 0 ≤ T ≤ L^A, C·𝒦(σ(q), T) ≤ q^{7/ω(q)²}. -/
theorem Kcal_le_q_rpow {A : ℝ} (hA : 0 ≤ A) {C : ℝ} (hC : 0 < C) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q → ∀ T : ℝ, 0 ≤ T → T ≤ Lq q ^ A →
      C * Kcal (sigma q) T ≤ (q : ℝ) ^ (7 / omega q ^ 2) :=
  eventually_atTop.mp (Kcal_le_q_rpow_eventually hA hC)

/-- 𝒦 ≤ q^{7/ω²} itself (C = 1). -/
theorem Kcal_le_q_rpow' {A : ℝ} (hA : 0 ≤ A) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q → ∀ T : ℝ, 0 ≤ T → T ≤ Lq q ^ A →
      Kcal (sigma q) T ≤ (q : ℝ) ^ (7 / omega q ^ 2) := by
  obtain ⟨Q₀, h⟩ := Kcal_le_q_rpow hA one_pos
  exact ⟨Q₀, fun q hq T hT0 hTL => by simpa using h q hq T hT0 hTL⟩

end ZetaGap.Paper1
