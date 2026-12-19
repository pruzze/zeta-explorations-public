/-
  M7R1Series.lean -- (helper A) the Dirichlet series of L M, L' M, (L'/L) L' M on Re s > 1,
  the coefficient bounds, the parity-sum bound (Lemma lem:orth with b = 1), and the tail sum.
  The divisor bound τ(n) ≤ C n^ε is `exists_card_divisors_le` (S5Divisor.lean).
-/
import ZetaGap.Paper1.M7R1Defs
import ZetaGap.Paper1.S4Split
import ZetaGap.Paper1.S5Orth
import ZetaGap.Paper1.S5Divisor

open ArithmeticFunction DirichletCharacter Complex

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

open scoped LSeries.notation in
/-- Σ_n χ(n) n^{−s} restricted to n ≥ 1 through ζ: the twist of 1 = ζ is χ off n = 0. -/
private theorem m7A_LSeries_twist_zeta (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (↗χ * cplxAF (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) s ∧
      LSeries (↗χ * cplxAF (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) s =
        LFunction χ s := by
  have hcongr : ∀ {n : ℕ}, n ≠ 0 →
      (↗χ * cplxAF (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = ↗χ n := by
    intro n hn
    simp [cplxAF, ArithmeticFunction.zeta_apply, hn]
  refine ⟨(LSeriesSummable_congr s hcongr).mpr (LSeriesSummable_of_one_lt_re χ hs), ?_⟩
  rw [LSeries_congr hcongr, LFunction_eq_LSeries χ hs]

theorem LFunction_mul_M_eq_M7 (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    LFunction χ s * M θ P q χ s = Aser (fun n => ((beta0M7 θ P q n : ℝ) : ℂ)) χ s := by
  change _ = Aser (cplxAF (beta0M7 θ P q)) χ s
  obtain ⟨hz, hzeq⟩ := m7A_LSeries_twist_zeta χ hs
  rw [Aser_eq_LSeries _ (by simp [cplxAF]), beta0M7, cplx_mul, ← mul_convolution_distrib,
    LSeries_convolution' hz (LSeriesSummable_twist_b θ P χ s), hzeq, LSeries_twist_b_eq]

theorem deriv_LFunction_mul_M_eq_M7 (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    deriv (LFunction χ) s * M θ P q χ s = Aser (fun n => ((beta1M7 θ P q n : ℝ) : ℂ)) χ s := by
  change _ = Aser (cplxAF (beta1M7 θ P q)) χ s
  rw [Aser_eq_LSeries _ (by simp [cplxAF]), beta1M7, cplx_neg, cplx_mul, cplx_log, mul_neg,
    LSeries_neg, ← mul_convolution_distrib,
    LSeries_convolution' (LSeriesSummable_twist_log χ hs) (LSeriesSummable_twist_b θ P χ s),
    LSeries_twist_log_eq χ hs, LSeries_twist_b_eq]
  ring

theorem logDeriv_mul_deriv_mul_M_eq_M7 (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (LFunction χ) s * deriv (LFunction χ) s * M θ P q χ s =
      Aser (fun n => ((beta2M7 θ P q n : ℝ) : ℂ)) χ s := by
  change _ = Aser (cplxAF (beta2M7 θ P q)) χ s
  have h1 := (LSeriesSummable_twist_vonMangoldt χ hs).convolution (LSeriesSummable_twist_log χ hs)
  rw [mul_convolution_distrib] at h1
  have ha1 : LSeriesSummable ((fun n : ℕ => χ n) * cplxAF a1) s := by
    rw [a1, cplx_mul, cplx_vonMangoldt, cplx_log]; exact h1
  rw [Aser_eq_LSeries _ (by simp [cplxAF]), beta2M7, cplx_mul, ← mul_convolution_distrib,
    LSeries_convolution' ha1 (LSeriesSummable_twist_b θ P χ s),
    ← Aser_eq_LSeries _ (by simp [cplxAF]), LSeries_twist_b_eq]
  change _ = Aser (fun n => ((a1 n : ℝ) : ℂ)) χ s * _
  rw [Aser_a1_eq χ hs]

omit [NeZero q] in
theorem beta0M7_one (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : beta0M7 θ P q 1 = bcoef θ P q 1 := by
  simp [beta0M7, bArith_apply]

omit [NeZero q] in
theorem beta1M7_one (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : beta1M7 θ P q 1 = 0 := by
  simp [beta1M7]

omit [NeZero q] in
theorem beta2M7_one (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : beta2M7 θ P q 1 = 0 := by
  simp [beta2M7, a1]

/-- 1 ≤ (1 + log n)². -/
private theorem m7A_one_le_sq (n : ℕ) : 1 ≤ (1 + Real.log n) ^ 2 := by
  have := Real.log_natCast_nonneg n
  nlinarith

/-- log n ≤ (1 + log n)². -/
private theorem m7A_log_le_sq (n : ℕ) : Real.log n ≤ (1 + Real.log n) ^ 2 := by
  have := Real.log_natCast_nonneg n
  nlinarith

/-- (log n)² ≤ (1 + log n)². -/
private theorem m7A_log_sq_le_sq (n : ℕ) : (Real.log n) ^ 2 ≤ (1 + Real.log n) ^ 2 := by
  have := Real.log_natCast_nonneg n
  nlinarith

omit [NeZero q] in
theorem abs_beta0M7_le (θ : ℝ) (P : Polynomial ℝ) (q n : ℕ) :
    |beta0M7 θ P q n| ≤ Pbound P * (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2 := by
  have hP := Pbound_nonneg P
  refine (abs_mul_apply_le _ _ n).trans ?_
  calc ∑ d ∈ n.divisors, |(ArithmeticFunction.zeta : ArithmeticFunction ℝ) d| *
        |bArith θ P q (n / d)|
      ≤ ∑ d ∈ n.divisors, Pbound P := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ite_eq_right hd0,
          Nat.cast_one, abs_one, one_mul, bArith_apply]
        exact abs_bcoef_le θ P q _
    _ = Pbound P * (n.divisors.card : ℝ) * 1 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ Pbound P * (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2 :=
        mul_le_mul_of_nonneg_left (m7A_one_le_sq n) (by positivity)

omit [NeZero q] in
theorem abs_beta1M7_le (θ : ℝ) (P : Polynomial ℝ) (q n : ℕ) :
    |beta1M7 θ P q n| ≤ Pbound P * (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2 := by
  have hP := Pbound_nonneg P
  rw [beta1M7, neg_apply, abs_neg]
  exact (abs_log_mul_b_le θ P q n).trans
    (mul_le_mul_of_nonneg_left (m7A_log_le_sq n) (by positivity))

omit [NeZero q] in
theorem abs_beta2M7_le (θ : ℝ) (P : Polynomial ℝ) (q n : ℕ) :
    |beta2M7 θ P q n| ≤ Pbound P * (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2 := by
  have hP := Pbound_nonneg P
  refine (abs_mul_apply_le _ _ n).trans ?_
  calc ∑ d ∈ n.divisors, |a1 d| * |bArith θ P q (n / d)|
      ≤ ∑ d ∈ n.divisors, (1 + Real.log n) ^ 2 * Pbound P := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [bArith_apply]
        refine mul_le_mul ((abs_a1_le d).trans ?_) (abs_bcoef_le θ P q _) (abs_nonneg _)
          (by positivity)
        exact (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (log_divisor_le hd) 2).trans
          (m7A_log_sq_le_sq n)
    _ = Pbound P * (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- 1 + log x ≤ 17 x^{1/16} for x ≥ 1. -/
private theorem m7A_one_add_log_le {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 17 * x ^ (1 / 16 : ℝ) := by
  have h1 : Real.log x ≤ x ^ (1 / 16 : ℝ) / (1 / 16) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have h2 : 1 ≤ x ^ (1 / 16 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have h3 : x ^ (1 / 16 : ℝ) / (1 / 16) = 16 * x ^ (1 / 16 : ℝ) := by ring
  linarith

theorem summable_divisors_log_M7 :
    Summable fun n : ℕ => (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2 * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
  obtain ⟨C, hC1, hC⟩ := exists_card_divisors_le (1 / 16 : ℝ) (by norm_num)
  have hsum : Summable fun n : ℕ => (C * 17 * 17) * (n : ℝ) ^ (-(17 / 16 : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
  refine hsum.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hτ := hC n hn
    have hl := m7A_one_add_log_le hn1
    have hl0 : 0 ≤ 1 + Real.log n := by linarith [Real.log_natCast_nonneg n]
    have hr : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) *
        (n : ℝ) ^ (-(5 / 4 : ℝ)) = (n : ℝ) ^ (-(17 / 16 : ℝ)) := by
      rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos, ← Real.rpow_add hnpos]; norm_num
    have hp : 0 ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) := by positivity
    calc (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2 * (n : ℝ) ^ (-(5 / 4 : ℝ))
        ≤ (C * (n : ℝ) ^ (1 / 16 : ℝ)) * ((17 * (n : ℝ) ^ (1 / 16 : ℝ)) *
            (17 * (n : ℝ) ^ (1 / 16 : ℝ))) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [sq]
          gcongr
      _ = (C * 17 * 17) * (n : ℝ) ^ (-(17 / 16 : ℝ)) := by rw [← hr]; ring

/-- The norm of an indicator. -/
private theorem m7A_norm_ite (p : Prop) [Decidable p] :
    ‖(if p then (1 : ℂ) else 0)‖ = if p then 1 else 0 := by
  split_ifs <;> simp

theorem norm_paritySumM7_le (hq : q.Prime) (hq3 : 3 ≤ q) {κ : ℕ} (hκ : κ ≤ 1) {n : ℕ}
    (hn : 2 ≤ n) :
    ‖paritySumM7 q κ n‖ ≤ 1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0) := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hc0 : 0 ≤ ((q : ℝ) - 1) / 2 := by linarith
  have hI0 : (0 : ℝ) ≤ (if (q : ℝ) - 1 ≤ n then 1 else 0) := by split_ifs <;> norm_num
  by_cases hqn : q ∣ n
  · have h0 : paritySumM7 q κ n = 0 := by
      unfold paritySumM7
      refine Finset.sum_eq_zero fun χ _ => ?_
      have hz : ((n : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr hqn
      have : Fact (1 < q) := ⟨hq.one_lt⟩
      rw [hz, MulChar.map_zero]
    rw [h0, norm_zero]; positivity
  · have hcop : Nat.Coprime (n * 1) q := by
      rw [mul_one, Nat.coprime_comm]; exact (Nat.Prime.coprime_iff_not_dvd hq).mpr hqn
    have hS : paritySumM7 q κ n = ((q : ℂ) - 1) / 2 * ((if n ≡ 1 [MOD q] then 1 else 0) +
          (-1) ^ κ * (if q ∣ n + 1 then 1 else 0)) - (if κ = 0 then 1 else 0) := by
      rw [← orth_nat hq hκ hcop]
      unfold paritySumM7
      refine Finset.sum_congr rfl fun χ _ => ?_
      simp
    have hcC : ((q : ℂ) - 1) / 2 = ((((q : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    have hkey : ‖paritySumM7 q κ n‖ ≤ ((q : ℝ) - 1) / 2 *
        ((if n ≡ 1 [MOD q] then 1 else 0) + (if q ∣ n + 1 then 1 else 0)) + 1 := by
      rw [hS]
      refine (norm_sub_le _ _).trans ?_
      have hK : ‖(if κ = 0 then (1 : ℂ) else 0)‖ ≤ 1 := by
        rw [m7A_norm_ite]; split_ifs <;> norm_num
      refine add_le_add ?_ hK
      rw [norm_mul, hcC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, m7A_norm_ite, m7A_norm_ite]
    have hind : ((if n ≡ 1 [MOD q] then 1 else 0) + (if q ∣ n + 1 then 1 else 0) : ℝ) ≤
        (if (q : ℝ) - 1 ≤ n then 1 else 0) := by
      by_cases h1 : n ≡ 1 [MOD q]
      · have hmod : n % q = 1 := by
          have := h1; unfold Nat.ModEq at this; rw [this]; exact Nat.mod_eq_of_lt (by omega)
        have hge : q + 1 ≤ n := by
          have := Nat.div_add_mod n q
          rcases Nat.eq_zero_or_pos (n / q) with h | h
          · rw [h, hmod] at this; omega
          · nlinarith
        have h2 : ¬ q ∣ n + 1 := by
          intro h2
          have h3 := (Nat.dvd_iff_mod_eq_zero).mp h2
          rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : 1 < q),
            Nat.mod_eq_of_lt (by omega : 1 + 1 < q)] at h3
          omega
        have hle : (q : ℝ) - 1 ≤ n := by
          have : ((q + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hge
          push_cast at this; linarith
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left hle]; norm_num
      · by_cases h2 : q ∣ n + 1
        · have hge : q ≤ n + 1 := Nat.le_of_dvd (by omega) h2
          have hle : (q : ℝ) - 1 ≤ n := by
            have : (q : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hge
            push_cast at this; linarith
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hle]; norm_num
        · rw [ite_eq_right h1, ite_eq_right h2]; split_ifs <;> norm_num
    calc ‖paritySumM7 q κ n‖ ≤ ((q : ℝ) - 1) / 2 *
        ((if n ≡ 1 [MOD q] then 1 else 0) + (if q ∣ n + 1 then 1 else 0)) + 1 := hkey
      _ ≤ ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0) + 1 :=
          by linarith [mul_le_mul_of_nonneg_left hind hc0]
      _ = 1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0) := by ring

/-- The termwise bound of the tail sum: (1 + ((q−1)/2) 1_{q−1 ≤ n}) n^{−3/2} ≤ (1 + q^{3/4}) n^{−5/4}. -/
private theorem m7A_tail_term_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have h32 : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hsplit : (n : ℝ) ^ (-(3 / 2 : ℝ)) = (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_add hnpos]; norm_num
  have h54 : 0 ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) := by positivity
  have hq34 : 0 ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hc : ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0) *
      (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (q : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
    split_ifs with h
    · rw [mul_one, hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ h54
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have hA : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((q : ℝ) - 1) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hq1 h (by norm_num)
      have hB : ((q : ℝ) - 1) * ((q : ℝ) - 1) ^ (-(1 / 4 : ℝ)) = ((q : ℝ) - 1) ^ (3 / 4 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one ((q : ℝ) - 1)]
        rw [← Real.rpow_add hq1]; norm_num
      have hC : ((q : ℝ) - 1) ^ (3 / 4 : ℝ) ≤ (q : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow hq1.le (by linarith) (by norm_num)
      have hD : 0 ≤ ((q : ℝ) - 1) ^ (-(1 / 4 : ℝ)) := by positivity
      calc ((q : ℝ) - 1) / 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))
          ≤ ((q : ℝ) - 1) * ((q : ℝ) - 1) ^ (-(1 / 4 : ℝ)) := by
            have : ((q : ℝ) - 1) / 2 ≤ (q : ℝ) - 1 := by linarith
            exact mul_le_mul this hA (by positivity) hq1.le
        _ ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by rw [hB]; exact hC
    · rw [mul_zero, zero_mul]; positivity
  calc (1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0)) * (n : ℝ) ^ (-(3 / 2 : ℝ))
      = (n : ℝ) ^ (-(3 / 2 : ℝ)) + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0) *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) + (q : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
        add_le_add h32 hc
    _ = (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by ring

omit [NeZero q] in
theorem tail_sum_le_M7 {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hs : Summable fun n : ℕ => f n * (n : ℝ) ^ (-(5 / 4 : ℝ))) {q : ℕ} (hq : 2 ≤ q) :
    Summable (fun n : ℕ => f n * (1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0)) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      ∑' n : ℕ, f n * (1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0)) *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * ∑' n : ℕ, f n * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hle : ∀ n : ℕ, f n * (1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0)) *
      (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * (f n * (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
    intro n
    have := mul_le_mul_of_nonneg_left (m7A_tail_term_le hq n) (hf n)
    calc f n * (1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0)) *
          (n : ℝ) ^ (-(3 / 2 : ℝ))
        = f n * ((1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0)) *
          (n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ f n * ((1 + (q : ℝ) ^ (3 / 4 : ℝ)) * (n : ℝ) ^ (-(5 / 4 : ℝ))) := this
      _ = (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * (f n * (n : ℝ) ^ (-(5 / 4 : ℝ))) := by ring
  have hnn : ∀ n : ℕ, 0 ≤ f n * (1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0)) *
      (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro n
    have hI : (0 : ℝ) ≤ (if (q : ℝ) - 1 ≤ n then 1 else 0) := by split_ifs <;> norm_num
    have hc : (0 : ℝ) ≤ ((q : ℝ) - 1) / 2 := by linarith
    have := hf n
    positivity
  have hS := hs.mul_left (1 + (q : ℝ) ^ (3 / 4 : ℝ))
  have hT := hS.of_nonneg_of_le hnn hle
  refine ⟨hT, ?_⟩
  rw [← tsum_mul_left]
  exact hT.tsum_le_tsum hle hS

end ZetaGap.Paper1
