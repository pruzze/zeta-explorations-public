/-
  ZetaGap/Paper1/M8Dirichlet.lean -- elementary bounds for Dirichlet L-functions used in M8.

  * `dirS_M8` := Σ_{n≥1} n^{−5/4} (as Σ ‖term 1 (5/4) n‖), `one_le_dirS_M8`.
  * `LFunction_dirS_bounds_M8`: for every Dirichlet character χ (principal included; the
    character mod 1 gives ζ by `LFunction_modOne_eq`) and Re s ≥ 5/4: L(s,χ) ≠ 0,
    ‖L(s,χ)‖ ≤ S and ‖L(s,χ)⁻¹‖ ≤ S, the last from 1/L = Σ μ(n)χ(n)n^{−s}
    (Mathlib's `DirichletCharacter.LSeries.mul_mu_eq_one`).
  * `norm_LFunction_le_poly_M8`: for χ ≠ 1 and Re s > 0, ‖L(s,χ)‖ ≤ 1 + ‖s‖·2q/Re s
    (M5e's head/tail formula `LFunction_eq_head_add_tail_lp` with N = 1). This replaces the
    paper's |L(s,ψ)| ≤ 10(K(|t|+1))^{1/2}: any bound polynomial in K(|t|+3) suffices.
  Unconditional.
-/
import ZetaGap.Paper1.S5LPartial

open Complex Set MeasureTheory DirichletCharacter

namespace ZetaGap.Paper1

/-- The constant S = Σ_{n ≥ 1} n^{−5/4}, written as Σ ‖term 1 (5/4) n‖. -/
noncomputable def dirS_M8 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun _ => (1 : ℂ)) (5 / 4 : ℂ) n‖

theorem summable_dirS_M8 :
    Summable (fun n : ℕ => ‖LSeries.term (fun _ => (1 : ℂ)) (5 / 4 : ℂ) n‖) := by
  have h : LSeriesSummable (fun _ => (1 : ℂ)) (5 / 4 : ℂ) := by
    apply LSeriesSummable_of_le_const_mul_rpow (x := 1)
    · norm_num
    · exact ⟨1, fun n _ => by simp⟩
  exact h.norm

theorem one_le_dirS_M8 : 1 ≤ dirS_M8 := by
  have h := summable_dirS_M8.le_tsum 1 (fun n _ => norm_nonneg _)
  have h1 : ‖LSeries.term (fun _ => (1 : ℂ)) (5 / 4 : ℂ) 1‖ = 1 := by
    simp
  rw [h1] at h
  exact h

/-- ‖Σ f(n) n^{−s}‖ ≤ S for ‖f(n)‖ ≤ 1 and Re s ≥ 5/4. -/
theorem norm_LSeries_le_dirS_M8 {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ}
    (hs : 5 / 4 ≤ s.re) : ‖LSeries f s‖ ≤ dirS_M8 := by
  have hle : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤
      ‖LSeries.term (fun _ => (1 : ℂ)) (5 / 4 : ℂ) n‖ := by
    intro n
    refine (LSeries.norm_term_le_of_re_le_re f (s := (5 / 4 : ℂ)) (by simpa using hs) n).trans ?_
    exact LSeries.norm_term_le _ (by simpa using hf n)
  have hsum : Summable (fun n => ‖LSeries.term f s n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle summable_dirS_M8
  calc ‖LSeries f s‖ = ‖∑' n, LSeries.term f s n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ dirS_M8 := hsum.tsum_le_tsum hle summable_dirS_M8

/-- For any Dirichlet character χ (principal or not) and Re s ≥ 5/4:
    L(s,χ) ≠ 0, ‖L(s,χ)‖ ≤ S and ‖L(s,χ)⁻¹‖ ≤ S, S = Σ n^{−5/4}. -/
theorem LFunction_dirS_bounds_M8 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 5 / 4 ≤ s.re) :
    LFunction χ s ≠ 0 ∧ ‖LFunction χ s‖ ≤ dirS_M8 ∧ ‖(LFunction χ s)⁻¹‖ ≤ dirS_M8 := by
  have hs1 : 1 < s.re := by linarith
  rw [LFunction_eq_LSeries χ hs1]
  have hmu := DirichletCharacter.LSeries.mul_mu_eq_one χ hs1
  have hne : LSeries (fun n : ℕ => χ (n : ZMod N)) s ≠ 0 := by
    intro h; rw [h, zero_mul] at hmu; exact zero_ne_one hmu
  refine ⟨hne, norm_LSeries_le_dirS_M8 (fun n => χ.norm_le_one _) hs, ?_⟩
  have hinv := (eq_inv_of_mul_eq_one_right hmu).symm
  rw [hinv]
  apply norm_LSeries_le_dirS_M8 _ hs
  intro n
  simp only [Pi.mul_apply, norm_mul]
  have h1 := χ.norm_le_one (n : ZMod N)
  have h2 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc ‖χ (n : ZMod N)‖ * ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

section Poly

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- **Polynomial growth**: for χ ≠ 1 and Re s > 0, ‖L(s,χ)‖ ≤ 1 + ‖s‖·2q/Re s
    (the head/tail formula of S5LPartial with N = 1). -/
theorem norm_LFunction_le_poly_M8 (hχ : χ ≠ 1) {s : ℂ} (hs0 : 0 < s.re) :
    ‖LFunction χ s‖ ≤ 1 + ‖s‖ * (2 * q / s.re) := by
  rw [LFunction_eq_head_add_tail_lp hχ 1 hs0]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp
  · rw [norm_mul]
    gcongr
    have hsub : Set.Ioi ((1 : ℕ) : ℝ) ⊆ Set.Ioi 1 := by simp
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub]
    · have hN0 : (0 : ℝ) < ((1 : ℕ) : ℝ) := by norm_num
      have hmaj : IntegrableOn (fun t : ℝ => 2 * (q : ℝ) * t ^ (-(s.re + 1)))
          (Set.Ioi ((1 : ℕ) : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hN0).const_mul _
      calc ‖∫ t in Set.Ioi ((1 : ℕ) : ℝ),
            (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, tailCoef_lp χ 1 k) * (t : ℂ) ^ (-(s + 1))‖
          ≤ ∫ t in Set.Ioi ((1 : ℕ) : ℝ), 2 * (q : ℝ) * t ^ (-(s.re + 1)) := by
            apply norm_integral_le_of_norm_le hmaj
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := lt_trans hN0 ht
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
            have hre : (-(s + 1)).re = -(s.re + 1) := by simp
            rw [hre]
            exact mul_le_mul_of_nonneg_right (norm_sum_tailCoef_le_lp hχ 1 _) (by positivity)
        _ = 2 * (q : ℝ) * ∫ t in Set.Ioi ((1 : ℕ) : ℝ), t ^ (-(s.re + 1)) :=
            integral_const_mul _ _
        _ = 2 * q / s.re := by
            rw [integral_Ioi_rpow_of_lt (by linarith) hN0]
            have : -(s.re + 1) + 1 = -s.re := by ring
            rw [this]
            simp only [Nat.cast_one, Real.one_rpow]
            field_simp
    · intro t ht
      have htN : t ≤ ((1 : ℕ) : ℝ) := not_lt.mp ht.2
      rw [sum_tailCoef_eq_zero_lp (Nat.floor_le_of_le htN), zero_mul]

end Poly

end ZetaGap.Paper1
