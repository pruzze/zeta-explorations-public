/-
  ZetaGap/Paper1/S5Divisor.lean -- the divisor bound τ_j(n) ≪_{j,ε} n^ε used in
  the proof of Lemma lem:G (line 1546 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:
  "Bound τ_j(a)τ_j(b) ≪ Z^ε"; milestone M5b). Not in Mathlib at this pin.

  τ_j is the j-fold divisor function, the Dirichlet power ζ^j (τ_j(n) is the number
  of ordered j-tuples of positive integers with product n); τ_2(n) = #divisors(n) = τ(n).
  The bound: τ(n) ≤ C(ε)n^ε from τ(n) = ∏_{p^a ∥ n}(a+1) (Mathlib's
  `Nat.card_divisors`), (a+1) ≤ p^{aε} for p^ε ≥ 2 and (a+1) ≤ max(1, 1/(ε log 2))p^{aε}
  for the finitely many smaller primes; and τ_j(n) ≤ τ(n)^{j−1}.
-/
import Mathlib
import ZetaGap.Prelude.RealIrreducible

open Finset

namespace ZetaGap.Paper1

/-- τ_j(n), the j-fold divisor function: the Dirichlet power ζ^j of the arithmetic
    function ζ (ζ(n) = 1 for n ≥ 1), i.e. the number of ordered j-tuples of positive
    integers with product n (τ_j(0) = 0). -/
def tauJ (j n : ℕ) : ℕ := ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n

theorem tauJ_succ (j n : ℕ) : tauJ (j + 1) n = ∑ d ∈ n.divisors, tauJ j d := by
  unfold tauJ
  rw [pow_succ]
  have := ArithmeticFunction.coe_mul_zeta_apply
    (f := (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) (x := n)
  rw [ArithmeticFunction.natCoe_nat] at this
  exact this

theorem tauJ_one (n : ℕ) : tauJ 1 n = if n = 0 then 0 else 1 := by
  unfold tauJ
  rw [pow_one, ArithmeticFunction.zeta_apply]

/-- τ_2 = τ, the number of divisors. -/
theorem tauJ_two (n : ℕ) : tauJ 2 n = n.divisors.card := by
  rw [tauJ_succ]
  have : ∀ d ∈ n.divisors, tauJ 1 d = 1 := by
    intro d hd
    rw [tauJ_one, ite_eq_right (Nat.pos_of_mem_divisors hd).ne']
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]

/-- τ_j(n) ≤ τ(n)^{j−1} for j ≥ 1. -/
theorem tauJ_le_card_pow (j n : ℕ) : tauJ (j + 1) n ≤ n.divisors.card ^ j := by
  induction j generalizing n with
  | zero =>
    rw [tauJ_one]; split_ifs <;> simp
  | succ j ih =>
    rw [tauJ_succ]
    calc ∑ d ∈ n.divisors, tauJ (j + 1) d ≤ ∑ d ∈ n.divisors, n.divisors.card ^ j := by
          apply Finset.sum_le_sum
          intro d hd
          refine (ih d).trans (Nat.pow_le_pow_left ?_ j)
          exact Finset.card_le_card (Nat.divisors_subset_of_dvd
            (Nat.ne_of_gt (Nat.pos_of_mem_divisors (Nat.mem_divisors.2
              ⟨dvd_refl n, (Nat.mem_divisors.1 hd).2⟩))) (Nat.dvd_of_mem_divisors hd))
      _ = n.divisors.card ^ (j + 1) := by
          rw [Finset.sum_const, smul_eq_mul, pow_succ, mul_comm]

/-- The one-prime inequality behind the divisor bound: for p ≥ 2, ε > 0 and a ∈ ℕ,
    a + 1 ≤ max(1, 1/(ε log 2)) · p^{aε}. -/
theorem succ_le_K_mul_rpow {p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) (a : ℕ) :
    (a : ℝ) + 1 ≤ max 1 (1 / (ε * Real.log 2)) * (p : ℝ) ^ ((a : ℝ) * ε) := by
  have hc : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos (by norm_num))
  set K := max 1 (1 / (ε * Real.log 2))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKc : 1 ≤ K * (ε * Real.log 2) := by
    have : 1 / (ε * Real.log 2) ≤ K := le_max_right _ _
    rw [div_le_iff₀ hc] at this
    linarith
  have h2 : (2 : ℝ) ^ ((a : ℝ) * ε) ≤ (p : ℝ) ^ ((a : ℝ) * ε) :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) (by positivity)
  have h3 : 1 + (a : ℝ) * (ε * Real.log 2) ≤ (2 : ℝ) ^ ((a : ℝ) * ε) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp (Real.log 2 * ((a : ℝ) * ε))
    nlinarith [this]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  calc (a : ℝ) + 1 ≤ K * (1 + (a : ℝ) * (ε * Real.log 2)) := by nlinarith
    _ ≤ K * (p : ℝ) ^ ((a : ℝ) * ε) := by
        apply mul_le_mul_of_nonneg_left (h3.trans h2) (by linarith)

/-- For p^ε ≥ 2: a + 1 ≤ p^{aε}. -/
theorem succ_le_rpow_of_two_le {p : ℝ} (hp : 0 < p) {ε : ℝ} (h2 : 2 ≤ p ^ ε) (a : ℕ) :
    (a : ℝ) + 1 ≤ p ^ ((a : ℝ) * ε) := by
  rw [mul_comm, Real.rpow_mul hp.le, Real.rpow_natCast]
  calc (a : ℝ) + 1 ≤ 2 ^ a := by
        have := Nat.lt_two_pow_self (n := a)
        exact_mod_cast this
    _ ≤ (p ^ ε) ^ a := pow_le_pow_left₀ (by norm_num) h2 a

/-- **The divisor bound**: for ε > 0 there is C ≥ 1 with τ(n) ≤ C n^ε for all n ≥ 1. -/
theorem exists_card_divisors_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℝ := max 1 (1 / (ε * Real.log 2)) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  set N : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ with hN
  refine ⟨K ^ N, one_le_pow₀ hK1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  -- the local factor bound
  set g : ℕ → ℝ := fun p => if p < N then K else 1 with hg
  have hloc : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤ g p * (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 := hpp.two_le
    push_cast
    by_cases hpN : p < N
    · simp only [hg, ite_eq_left hpN]
      exact succ_le_K_mul_rpow hp2 hε _
    · simp only [hg, ite_eq_right hpN, one_mul]
      apply succ_le_rpow_of_two_le (by positivity)
      have hNp : (N : ℝ) ≤ p := by exact_mod_cast (not_lt.1 hpN)
      have h1 : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans hNp
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h1 hε.le
  have hg0 : ∀ p, 0 ≤ g p := fun p => by simp only [hg]; split_ifs <;> linarith
  -- assemble
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0]; push_cast; rfl
  have hnprod : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod,
      ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hgprod : ∏ p ∈ n.primeFactors, g p ≤ K ^ N := by
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < N)]
    have e1 : ∏ p ∈ n.primeFactors.filter (fun p => p < N), g p
        = K ^ (n.primeFactors.filter (fun p => p < N)).card := by
      rw [Finset.prod_congr rfl (g := fun _ => K)
        (fun p hp => by simp only [hg, ite_eq_left (Finset.mem_filter.1 hp).2]), Finset.prod_const]
    have e2 : ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < N), g p = 1 := by
      exact Finset.prod_eq_one (fun p hp => by simp only [hg, ite_eq_right (Finset.mem_filter.1 hp).2])
    rw [e1, e2, mul_one]
    apply pow_le_pow_right₀ hK1
    calc (n.primeFactors.filter (fun p => p < N)).card ≤ (Finset.range N).card := by
          apply Finset.card_le_card
          intro p hp
          exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
      _ = N := Finset.card_range N
  rw [hcard, hnprod]
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ n.primeFactors, (g p * (p : ℝ) ^ ((n.factorization p : ℝ) * ε)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) hloc
    _ = (∏ p ∈ n.primeFactors, g p) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * ε) :=
        Finset.prod_mul_distrib
    _ ≤ K ^ N * ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * ε) :=
        mul_le_mul_of_nonneg_right hgprod (Finset.prod_nonneg fun p _ => by positivity)

/-- **τ_j(n) ≪_{j,ε} n^ε**: for j ≥ 1 and ε > 0 there is C ≥ 1 with τ_j(n) ≤ C n^ε
    for all n ≥ 1. -/
theorem exists_tauJ_le (j : ℕ) (hj : 1 ≤ j) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (tauJ j n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨C, hC1, hC⟩ := exists_card_divisors_le (ε / (k + 1)) (by positivity)
  refine ⟨C ^ k, one_le_pow₀ hC1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (tauJ (k + 1) n : ℝ) ≤ (n.divisors.card : ℝ) ^ k := by
        exact_mod_cast tauJ_le_card_pow k n
    _ ≤ (C * (n : ℝ) ^ (ε / (k + 1))) ^ k :=
        pow_le_pow_left₀ (by positivity) (hC n hn) k
    _ = C ^ k * (n : ℝ) ^ (ε / (k + 1) * k) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (ε / (k + 1))),
          ← Real.rpow_mul (by positivity)]
    _ ≤ C ^ k * (n : ℝ) ^ ε := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hn1
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

end ZetaGap.Paper1
