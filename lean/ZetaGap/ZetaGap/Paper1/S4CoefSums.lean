/-
  ZetaGap/Paper1/S4CoefSums.lean -- Lemma lem:coef, the sums (lines 821-823, proof 828-830;
  milestone M6a): for x ≥ 3,

      Σ_{n≤x} |a_ν(n)| n^{−1/2} ≤ 8 B_ν x^{1/2} (log x)^5,

  with B₁ = 1 and B₂ = B_P (the paper's ≪_P), from the pointwise bounds of `S4Coef.lean` and
  the elementary estimate Σ_{n≤N} τ₃(n) n^{−1/2} ≤ 2√N (1+log N)². The paper (line 828-830)
  quotes Σ_{n≤x} τ₃(n) ≤ x(1+log x)² and partial summation; here the weighted sum is bounded
  directly through the divisor-sum exchange Σ_{n≤N} Σ_{d∣n} F(d, n/d) = Σ_{d≤N} Σ_{m≤N/d} F(d,m)
  (twice), Σ_{m≤M} m^{−1/2} ≤ 2√M and Σ_{e≤N} 1/e ≤ 1 + log N (Mathlib's
  `harmonic_le_one_add_log`). The tail sum Σ_{n>x} |a_ν(n)| n^{−3/2} (line 823) is in
  `S4CoefTail.lean`.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Coef

open Finset

namespace ZetaGap.Paper1

/-! ## The divisor-sum exchange -/

/-- {n ≤ N : d ∣ n} = {d·m : 1 ≤ m ≤ N/d} for d ≥ 1. -/
theorem filter_dvd_Icc_eq_image {N d : ℕ} (hd : 0 < d) :
    (Icc 1 N).filter (fun n => d ∣ n) = (Icc 1 (N / d)).image (fun m => d * m) := by
  ext n
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, hN⟩, ⟨m, rfl⟩⟩
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at h1
      · exact hm
    · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith [mul_comm d m])
  · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d m⟩
    · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hd.ne' (by omega))
    · have := (Nat.le_div_iff_mul_le hd).mp hmN; linarith [mul_comm d m]

/-- **The divisor-sum exchange**: Σ_{n≤N} Σ_{d∣n} F(d, n/d) = Σ_{d≤N} Σ_{m≤N/d} F(d, m). -/
theorem sum_divisors_exchange (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, F d (n / d) = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), F d m := by
  rw [Finset.sum_comm' (t' := Icc 1 N) (s' := fun d => (Icc 1 N).filter (fun n => d ∣ n))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    rw [filter_dvd_Icc_eq_image hd0, Finset.sum_image (fun a _ b _ h => by
      exact Nat.eq_of_mul_eq_mul_left hd0 h)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.mul_div_cancel_left m hd0]
  · intro n d
    simp only [mem_Icc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨h1, hN⟩, hdn, -⟩
      exact ⟨⟨⟨h1, hN⟩, hdn⟩, Nat.pos_of_dvd_of_pos hdn (by omega), (Nat.le_of_dvd (by omega) hdn).trans hN⟩
    · rintro ⟨⟨⟨h1, hN⟩, hdn⟩, -, -⟩
      exact ⟨⟨h1, hN⟩, hdn, by omega⟩

/-! ## Σ_{m≤M} m^{−1/2} ≤ 2√M -/

theorem rpow_neg_half_eq_inv_sqrt {m : ℝ} (hm : 0 ≤ m) : m ^ (-(1 / 2 : ℝ)) = (Real.sqrt m)⁻¹ := by
  rw [Real.rpow_neg hm, Real.sqrt_eq_rpow]

theorem sum_rpow_neg_half_le (M : ℕ) :
    ∑ m ∈ Icc 1 M, (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hs0 : 0 < Real.sqrt ((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    set s := Real.sqrt ((M + 1 : ℕ) : ℝ) with hs
    set t := Real.sqrt (M : ℝ) with ht
    have hs2 : s ^ 2 = (M : ℝ) + 1 := by rw [hs, Real.sq_sqrt (by positivity)]; push_cast; ring
    have ht2 : t ^ 2 = (M : ℝ) := Real.sq_sqrt (by positivity)
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have hst : (s - t) * (s + t) = 1 := by nlinarith
    have hkey : ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (s - t) := by
      rw [rpow_neg_half_eq_inv_sqrt (by positivity), ← hs, inv_eq_one_div, div_le_iff₀ hs0]
      nlinarith [sq_nonneg (s - t)]
    calc ∑ k ∈ Icc 1 M, (k : ℝ) ^ (-(1 / 2 : ℝ)) + ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ 2 * t + 2 * (s - t) := add_le_add ih hkey
      _ = 2 * s := by ring

/-! ## Σ_{d≤N} τ(d)/d ≤ (1 + log N)² -/

theorem harmonic_real (N : ℕ) : ((harmonic N : ℚ) : ℝ) = ∑ i ∈ Icc 1 N, ((i : ℝ))⁻¹ := by
  rw [harmonic_eq_sum_Icc]; push_cast; rfl

theorem sum_inv_le (N : ℕ) : ∑ i ∈ Icc 1 N, ((i : ℝ))⁻¹ ≤ 1 + Real.log N := by
  rw [← harmonic_real]; exact harmonic_le_one_add_log N

theorem sum_card_divisors_div_le (N : ℕ) :
    ∑ d ∈ Icc 1 N, (d.divisors.card : ℝ) / d ≤ (1 + Real.log N) ^ 2 := by
  have h1 : ∀ d ∈ Icc 1 N, (d.divisors.card : ℝ) / d =
      ∑ e ∈ d.divisors, (((e : ℝ) * ((d / e : ℕ) : ℝ))⁻¹) := by
    intro d hd
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e he => ?_
    have := Nat.mul_div_cancel' (Nat.mem_divisors.mp he).1
    rw [← Nat.cast_mul, this]; push_cast; ring
  rw [Finset.sum_congr rfl h1, sum_divisors_exchange N (fun e f => ((e : ℝ) * f)⁻¹)]
  have hN : 0 ≤ 1 + Real.log N := by linarith [Real.log_natCast_nonneg N]
  calc ∑ e ∈ Icc 1 N, ∑ f ∈ Icc 1 (N / e), ((e : ℝ) * f)⁻¹
      ≤ ∑ e ∈ Icc 1 N, ∑ f ∈ Icc 1 N, ((e : ℝ) * f)⁻¹ := by
        refine Finset.sum_le_sum fun e _ => ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc le_rfl (Nat.div_le_self N e)) fun f _ _ => by positivity
    _ = (∑ e ∈ Icc 1 N, ((e : ℝ))⁻¹) * ∑ f ∈ Icc 1 N, ((f : ℝ))⁻¹ := by
        rw [Finset.sum_mul_sum]; simp_rw [mul_inv]
    _ ≤ (1 + Real.log N) * (1 + Real.log N) :=
        mul_le_mul (sum_inv_le N) (sum_inv_le N)
          (Finset.sum_nonneg fun f _ => by positivity) hN
    _ = (1 + Real.log N) ^ 2 := by ring

/-! ## Σ_{n≤N} τ₃(n) n^{−1/2} ≤ 2√N (1 + log N)² -/

theorem sum_tau3_rpow_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, (tau3 n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      2 * Real.sqrt N * (1 + Real.log N) ^ 2 := by
  have h1 : ∀ n ∈ Icc 1 N, (tau3 n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      ∑ d ∈ n.divisors, (d.divisors.card : ℝ) * (((d : ℝ) * ((n / d : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))) := by
    intro n _
    unfold tau3
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    rw [← Nat.cast_mul, this]
  rw [Finset.sum_congr rfl h1,
    sum_divisors_exchange N (fun d m => (d.divisors.card : ℝ) * (((d : ℝ) * m) ^ (-(1 / 2 : ℝ))))]
  have hN0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  calc ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), (d.divisors.card : ℝ) * (((d : ℝ) * m) ^ (-(1 / 2 : ℝ)))
      = ∑ d ∈ Icc 1 N, (d.divisors.card : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ m ∈ Icc 1 (N / d), (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    _ ≤ ∑ d ∈ Icc 1 N, (d.divisors.card : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
          (2 * Real.sqrt ((N : ℝ) / d)) := by
        refine Finset.sum_le_sum fun d _ => ?_
        refine mul_le_mul_of_nonneg_left ((sum_rpow_neg_half_le _).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_div_le)) (by norm_num)
    _ = 2 * Real.sqrt N * ∑ d ∈ Icc 1 N, (d.divisors.card : ℝ) / d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
        rw [rpow_neg_half_eq_inv_sqrt hd0.le, Real.sqrt_div' _ hd0.le]
        have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
        have hmul := Real.mul_self_sqrt hd0.le
        calc (d.divisors.card : ℝ) * (Real.sqrt d)⁻¹ * (2 * (Real.sqrt N / Real.sqrt d))
            = 2 * Real.sqrt N * ((d.divisors.card : ℝ) / (Real.sqrt d * Real.sqrt d)) := by
              field_simp
          _ = 2 * Real.sqrt N * ((d.divisors.card : ℝ) / d) := by rw [hmul]
    _ ≤ 2 * Real.sqrt N * (1 + Real.log N) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_card_divisors_div_le N) (by positivity)

/-! ## Lemma lem:coef, the sums over n ≤ x (line 822) -/

/-- log x ≥ 1 for x ≥ 3 (since e < 3). -/
theorem one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- The sum over n ≤ x of a bounded weight: Σ_{n≤x} c(n) n^{−1/2} with |c(n)| ≤ B τ₃(n) (log n)^3
    is at most 8 B x^{1/2} (log x)^5 for x ≥ 3. -/
theorem sum_weighted_le {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ n, |c n| ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3) {x : ℝ} (hx : 3 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, |c n| * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 8 * B * Real.sqrt x * (Real.log x) ^ 5 := by
  have hx0 : 0 ≤ x := by linarith
  have hlx := one_le_log_of_three_le hx
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hlogfl : Real.log ⌊x⌋₊ ≤ Real.log x := by
    have h3 : (3 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    exact Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)) hfl
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, |c n| * (n : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, B * (Real.log x) ^ 3 * ((tau3 n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hn).2) hfl
        have hlog : (Real.log n) ^ 3 ≤ (Real.log x) ^ 3 :=
          pow_le_pow_left₀ (Real.log_natCast_nonneg n) (Real.log_le_log (by linarith) hnx) 3
        have hnp : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        calc |c n| * (n : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (hc n) hnp
          _ ≤ B * (tau3 n : ℝ) * (Real.log x) ^ 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
          _ = B * (Real.log x) ^ 3 * ((tau3 n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
    _ = B * (Real.log x) ^ 3 * ∑ n ∈ Icc 1 ⌊x⌋₊, (tau3 n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ B * (Real.log x) ^ 3 * (2 * Real.sqrt ⌊x⌋₊ * (1 + Real.log ⌊x⌋₊) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_tau3_rpow_le _) (by positivity)
    _ ≤ B * (Real.log x) ^ 3 * (2 * Real.sqrt x * (2 * Real.log x) ^ 2) := by
        gcongr
        linarith
    _ = 8 * B * Real.sqrt x * (Real.log x) ^ 5 := by ring

/-- log² n ≤ τ₃(n) log³ n for every n (τ₃(n) log n ≥ 1 for n ≥ 2, and both sides vanish for
    n ≤ 1). -/
theorem log_sq_le_tau3_mul (n : ℕ) : (Real.log n) ^ 2 ≤ (tau3 n : ℝ) * (Real.log n) ^ 3 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hτ : (3 : ℝ) ≤ tau3 n := by
      have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
      have hn' : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
      have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
        intro d hd; simp only [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl <;> assumption
      have hcard : 1 + 2 ≤ ∑ d ∈ ({1, n} : Finset ℕ), d.divisors.card := by
        rw [Finset.sum_pair (by omega)]
        have : 2 ≤ n.divisors.card := by
          have : ({1, n} : Finset ℕ) ⊆ n.divisors := hsub
          have := Finset.card_le_card this
          rwa [Finset.card_pair (by omega)] at this
        simp; omega
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => d.divisors.card) hsub
        (fun _ _ _ => Nat.zero_le _)
      unfold tau3; exact_mod_cast hcard.trans this
    have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hprod : 1 ≤ (tau3 n : ℝ) * Real.log n := by nlinarith
    calc (Real.log n) ^ 2 = 1 * (Real.log n) ^ 2 := (one_mul _).symm
      _ ≤ ((tau3 n : ℝ) * Real.log n) * (Real.log n) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (tau3 n : ℝ) * (Real.log n) ^ 3 := by ring

/-- **Lemma lem:coef, the sum over n ≤ x for ν = 1** (line 822, with the constant 8):
    Σ_{n≤x} |a₁(n)| n^{−1/2} ≤ 8 x^{1/2} (log x)^5 for x ≥ 3. -/
theorem sum_abs_a1_rpow_le {x : ℝ} (hx : 3 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, |a1 n| * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 8 * Real.sqrt x * (Real.log x) ^ 5 := by
  have := sum_weighted_le (c := fun n => a1 n) (B := 1) zero_le_one
    (fun n => by rw [one_mul]; exact (abs_a1_le n).trans (log_sq_le_tau3_mul n)) hx
  simpa using this

/-- **Lemma lem:coef, the sum over n ≤ x for ν = 2** (line 822, with the constant 8 B_P for
    the paper's ≪_P): Σ_{n≤x} |a₂(n)| n^{−1/2} ≤ 8 B_P x^{1/2} (log x)^5 for x ≥ 3. -/
theorem sum_abs_a2_rpow_le (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {x : ℝ} (hx : 3 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, |a2 θ P q n| * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      8 * Pbound P * Real.sqrt x * (Real.log x) ^ 5 :=
  sum_weighted_le (Pbound_nonneg P) (abs_a2_le θ P q) hx

end ZetaGap.Paper1
