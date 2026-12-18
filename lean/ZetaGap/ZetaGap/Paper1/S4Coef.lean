/-
  ZetaGap/Paper1/S4Coef.lean -- the coefficients a_ν of paper 1 (line 379: a₁ := Λ*log,
  a₂ := −Λ*log*log*b, Dirichlet convolutions) and the pointwise bounds of Lemma lem:coef
  (lines 820-823, proof 826-830; milestone M6a):

      |a₁(n)| ≤ log² n,        |a₂(n)| ≤ B_P τ₃(n) log³ n,

  with B_P := Σ_i |coeff_i P| (an explicit constant depending only on P, in place of the
  paper's ≪_P) and τ₃ = 1*1*1 (τ₃(n) = Σ_{d∣n} τ(d)). The proofs are the paper's:
  a₁(n) = Σ_{d∣n} Λ(d) log(n/d) ≤ log n Σ_{d∣n} Λ(d) = log² n (Mathlib's `vonMangoldt_sum`),
  and |a₂(n)| ≤ Σ_{d∣n} Λ(d) |(log*(log*b))(n/d)| with |b| ≤ B_P, |(log*b)(m)| ≤ B_P τ(m) log m,
  |(log*(log*b))(m)| ≤ B_P τ₃(m) log² m, τ₃(n/d) ≤ τ₃(n). The sums over n ≤ x and n > x
  (the "Hence" of the lemma) are in `S4CoefSums.lean`.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.Defs

open ArithmeticFunction Finset

namespace ZetaGap.Paper1

/-! ## The coefficients (line 379) -/

/-- a₁ := Λ * log (line 379). -/
noncomputable def a1 : ArithmeticFunction ℝ := vonMangoldt * log

/-- The mollifier coefficients b(n) (line 225-226) as an arithmetic function; b(0) = 0 since
    μ(0) = 0. -/
noncomputable def bArith (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : ArithmeticFunction ℝ :=
  ⟨bcoef θ P q, by simp [bcoef]⟩

theorem bArith_apply (θ : ℝ) (P : Polynomial ℝ) (q n : ℕ) : bArith θ P q n = bcoef θ P q n := rfl

/-- a₂ := −Λ * log * log * b (line 379). -/
noncomputable def a2 (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : ArithmeticFunction ℝ :=
  -(vonMangoldt * log * log * bArith θ P q)

/-- τ₃(n) := Σ_{d∣n} τ(d) = (1*1*1)(n), the ternary divisor function (line 821). -/
def tau3 (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d.divisors.card

/-- B_P := Σ_i |coeff_i P|, a bound for |P| on [0,1]. -/
noncomputable def Pbound (P : Polynomial ℝ) : ℝ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|

theorem Pbound_nonneg (P : Polynomial ℝ) : 0 ≤ Pbound P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-! ## Elementary facts -/

/-- The convolution written as a sum over divisors d with the cofactor n/d. -/
theorem mul_apply_divisors (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  rw [ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)

theorem abs_mul_apply_le (f g : ArithmeticFunction ℝ) (n : ℕ) :
    |(f * g) n| ≤ ∑ d ∈ n.divisors, |f d| * |g (n / d)| := by
  rw [mul_apply_divisors]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp_rw [abs_mul]

/-- log d ≤ log n for d ∣ n (as reals, d a positive divisor). -/
theorem log_divisor_le {n d : ℕ} (hd : d ∈ n.divisors) : Real.log d ≤ Real.log n :=
  Real.log_le_log (by exact_mod_cast Nat.pos_of_mem_divisors hd) (by exact_mod_cast Nat.divisor_le hd)

/-- log(n/d) ≤ log n for d ∣ n. -/
theorem log_div_divisor_le {n d : ℕ} (hd : d ∈ n.divisors) :
    Real.log ((n / d : ℕ) : ℝ) ≤ Real.log n := by
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hpos : 0 < n / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
  exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.div_le_self n d)

theorem div_mem_divisors {n d : ℕ} (hd : d ∈ n.divisors) : n / d ∈ n.divisors := by
  rw [Nat.mem_divisors] at hd ⊢
  exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩

/-- τ₃ is monotone under divisibility. -/
theorem tau3_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) : tau3 m ≤ tau3 n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hn h) fun _ _ _ => Nat.zero_le _

theorem tau3_div_le {n d : ℕ} (hd : d ∈ n.divisors) : tau3 (n / d) ≤ tau3 n :=
  tau3_le_of_dvd (Nat.mem_divisors.mp hd).2 (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1)

/-- Σ_{d∣m} τ(m/d) = τ₃(m). -/
theorem sum_card_divisors_div (m : ℕ) : ∑ d ∈ m.divisors, ((m / d).divisors.card : ℝ) = tau3 m := by
  rw [Nat.sum_div_divisors m (fun d => ((d.divisors.card : ℕ) : ℝ))]
  unfold tau3; push_cast; rfl

/-! ## |b(n)| ≤ B_P (line 225-226: b(n) = μ(n) P(log(y/n)/log y) with the argument in [0,1]) -/

theorem abs_eval_le_Pbound (P : Polynomial ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |P.eval x| ≤ Pbound P := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0 hx1)

theorem abs_bcoef_le (θ : ℝ) (P : Polynomial ℝ) (q n : ℕ) : |bcoef θ P q n| ≤ Pbound P := by
  unfold bcoef
  split_ifs with h
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Pbound_nonneg P]
    · rw [abs_mul]
      have hμ : |(moebius n : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]; exact_mod_cast abs_moebius_le_one
      have hy : (1 : ℝ) ≤ ylen θ q := le_trans (by exact_mod_cast hn) h
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      -- 0 ≤ log(y/n) ≤ log y
      have hA0 : 0 ≤ Real.log (ylen θ q / n) :=
        Real.log_nonneg ((one_le_div (by linarith)).mpr h)
      have hAB : Real.log (ylen θ q / n) ≤ Real.log (ylen θ q) :=
        Real.log_le_log (by positivity) (div_le_self (by linarith) hnR)
      have hB0 : 0 ≤ Real.log (ylen θ q) := Real.log_nonneg hy
      have hx0 : 0 ≤ Real.log (ylen θ q / n) / Real.log (ylen θ q) := div_nonneg hA0 hB0
      have hx1 : Real.log (ylen θ q / n) / Real.log (ylen θ q) ≤ 1 := by
        rcases hB0.lt_or_eq with hB | hB
        · exact (div_le_one hB).mpr hAB
        · rw [← hB, div_zero]; exact zero_le_one
      calc |(moebius n : ℝ)| * |P.eval (Real.log (ylen θ q / n) / Real.log (ylen θ q))|
          ≤ 1 * Pbound P := mul_le_mul hμ (abs_eval_le_Pbound P hx0 hx1) (abs_nonneg _) zero_le_one
        _ = Pbound P := one_mul _
  · simp [Pbound_nonneg P]

/-! ## |a₁(n)| ≤ log² n (line 827) -/

theorem a1_apply (n : ℕ) : a1 n = ∑ d ∈ n.divisors, Λ d * Real.log ((n / d : ℕ) : ℝ) := by
  unfold a1
  rw [mul_apply_divisors]
  simp_rw [log_apply]

theorem a1_nonneg (n : ℕ) : 0 ≤ a1 n := by
  rw [a1_apply]
  exact Finset.sum_nonneg fun d _ => mul_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg _)

/-- **Lemma lem:coef, first clause** (line 821, proof line 827): a₁(n) ≤ log² n. -/
theorem a1_le (n : ℕ) : a1 n ≤ (Real.log n) ^ 2 := by
  rw [a1_apply]
  calc ∑ d ∈ n.divisors, Λ d * Real.log ((n / d : ℕ) : ℝ)
      ≤ ∑ d ∈ n.divisors, Λ d * Real.log n :=
        Finset.sum_le_sum fun d hd =>
          mul_le_mul_of_nonneg_left (log_div_divisor_le hd) vonMangoldt_nonneg
    _ = (Real.log n) ^ 2 := by rw [← Finset.sum_mul, vonMangoldt_sum]; ring

theorem abs_a1_le (n : ℕ) : |a1 n| ≤ (Real.log n) ^ 2 := by
  rw [abs_of_nonneg (a1_nonneg n)]; exact a1_le n

/-! ## |a₂(n)| ≤ B_P τ₃(n) log³ n (line 827-828) -/

/-- |(log*b)(m)| ≤ B_P τ(m) log m. -/
theorem abs_log_mul_b_le (θ : ℝ) (P : Polynomial ℝ) (q m : ℕ) :
    |(log * bArith θ P q) m| ≤ Pbound P * (m.divisors.card : ℝ) * Real.log m := by
  refine (abs_mul_apply_le _ _ m).trans ?_
  calc ∑ d ∈ m.divisors, |log d| * |bArith θ P q (m / d)|
      ≤ ∑ d ∈ m.divisors, Real.log m * Pbound P := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [log_apply, abs_of_nonneg (Real.log_natCast_nonneg d), bArith_apply]
        exact mul_le_mul (log_divisor_le hd) (abs_bcoef_le θ P q _) (abs_nonneg _)
          (Real.log_natCast_nonneg m)
    _ = Pbound P * (m.divisors.card : ℝ) * Real.log m := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- |(log*(log*b))(m)| ≤ B_P τ₃(m) log² m. -/
theorem abs_log_mul_log_mul_b_le (θ : ℝ) (P : Polynomial ℝ) (q m : ℕ) :
    |(log * (log * bArith θ P q)) m| ≤ Pbound P * (tau3 m : ℝ) * (Real.log m) ^ 2 := by
  refine (abs_mul_apply_le _ _ m).trans ?_
  have hP := Pbound_nonneg P
  have hlm := Real.log_natCast_nonneg m
  calc ∑ d ∈ m.divisors, |log d| * |(log * bArith θ P q) (m / d)|
      ≤ ∑ d ∈ m.divisors, Real.log m * (Pbound P * (((m / d).divisors.card : ℕ) : ℝ) * Real.log m) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [log_apply, abs_of_nonneg (Real.log_natCast_nonneg d)]
        refine mul_le_mul (log_divisor_le hd) ((abs_log_mul_b_le θ P q _).trans ?_) (abs_nonneg _)
          hlm
        exact mul_le_mul_of_nonneg_left (log_div_divisor_le hd) (by positivity)
    _ = Pbound P * (Real.log m) ^ 2 * ∑ d ∈ m.divisors, (((m / d).divisors.card : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_; ring
    _ = Pbound P * (tau3 m : ℝ) * (Real.log m) ^ 2 := by
        rw [sum_card_divisors_div]; ring

/-- a₂ = −Λ * (log * (log * b)) (associativity of the convolution). -/
theorem a2_eq (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) :
    a2 θ P q = -(vonMangoldt * (log * (log * bArith θ P q))) := by
  unfold a2; ring

/-- **Lemma lem:coef, second clause** (line 821, proof lines 827-828):
    |a₂(n)| ≤ B_P τ₃(n) log³ n, with the explicit B_P = Σ_i |coeff_i P| for the paper's ≪_P. -/
theorem abs_a2_le (θ : ℝ) (P : Polynomial ℝ) (q n : ℕ) :
    |a2 θ P q n| ≤ Pbound P * (tau3 n : ℝ) * (Real.log n) ^ 3 := by
  rw [a2_eq, ArithmeticFunction.neg_apply, abs_neg]
  refine (abs_mul_apply_le _ _ n).trans ?_
  have hP := Pbound_nonneg P
  have hln := Real.log_natCast_nonneg n
  calc ∑ d ∈ n.divisors, |Λ d| * |(log * (log * bArith θ P q)) (n / d)|
      ≤ ∑ d ∈ n.divisors, Λ d * (Pbound P * (tau3 n : ℝ) * (Real.log n) ^ 2) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [abs_of_nonneg vonMangoldt_nonneg]
        refine mul_le_mul_of_nonneg_left ((abs_log_mul_log_mul_b_le θ P q _).trans ?_)
          vonMangoldt_nonneg
        have h1 : ((tau3 (n / d) : ℕ) : ℝ) ≤ tau3 n := by exact_mod_cast tau3_div_le hd
        have h2 : (Real.log ((n / d : ℕ) : ℝ)) ^ 2 ≤ (Real.log n) ^ 2 :=
          pow_le_pow_left₀ (Real.log_natCast_nonneg _) (log_div_divisor_le hd) 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hP) h2 (by positivity) (by positivity)
    _ = Pbound P * (tau3 n : ℝ) * (Real.log n) ^ 3 := by
        rw [← Finset.sum_mul, vonMangoldt_sum]; ring

end ZetaGap.Paper1
