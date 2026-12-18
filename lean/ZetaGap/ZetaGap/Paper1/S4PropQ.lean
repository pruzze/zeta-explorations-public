/-
  ZetaGap/Paper1/S4PropQ.lean

  Proposition prop:Q of paper 1 (lines 1372-1419) for every admissible P:
  for P with P(0) = 0, P(1) = 1 and θ ≠ 0,

    Q₁^{(0)}(θ,P) = 1/2 − θ∫₀¹P,
    Q₂^{(0)}(θ,P) = 1/12 − (θ/2)∫₀¹P + (3θ/2)∫₀¹P² − (θ²/2)(∫₀¹P)² − (1/24θ)∫₀¹P'²,

  with Q₁, Q₂ the coefficient-extraction models of Residues.lean (lines
  1282-1287); and the coefficient identity of the proof of Theorem 7.2
  (lines 2095-2099), 1/2 + 3θ∫P² − 2Q₂^{(0)}(θ,P) = λ(θ,P), for every
  admissible P (Residues.lean has it at P = P_θ only).

  The route is the coefficient form of the paper's six-family computation.
  With p_i = [x^i]P, the (i', j) entry of Q₂^{(0)} is p_{i'} p_j times a sum
  over the expansion index n of products (θ^{j+n+k}/(j+n+k)!)(θ^{i'−n−l}/(i'−n−l)!),
  k ∈ {0,1,2}, l ∈ {0,1}. The alternating n-sums have the closed form

    Σ_{n=0}^{m} (−1)^n / ((m−n)!(b+1+n)!) = 1/(m! b! (b+1+m))      (`alt_factorial_sum`),

  the coefficient form of the paper's Beta integral j!/(j+n)! =
  ∫₀¹ t^j(1−t)^{n−1}dt/(n−1)!. This gives the entry as p_{i'} p_j c(i',j)
  for i', j ≥ 1 (`Q2_term`; p_0 = 0 kills the rest). The right side is
  the quadratic form Σ p_{i'} p_j d(i',j), using ∫P² = Σ p_i p_j/(i+j+1),
  ∫P'² = Σ ij p_i p_j/(i+j−1), and P(1) = Σ p_j = 1 to make the constant
  and the linear term quadratic. The kernels c and d differ by a function
  antisymmetric in (i', j) (`cQ2_sub_dQ2_antisymm`), whose quadratic form
  vanishes. P(1) = 1 is needed: the identity fails for P = 2x + x², θ = 1/3.
-/
import ZetaGap.Paper1.Residues

open Finset

namespace ZetaGap.Paper1

/-! ## The alternating factorial sum -/

/-- Σ_{n=0}^{m} (−1)^n/((m−n)!(b+1+n)!) = 1/(m! b! (b+1+m)): the partial
    alternating binomial sum Σ_{r≤m}(−1)^r C(N,r) = (−1)^m C(N−1,m), in
    factorial form. Induction on m, peeling off the term n = 0. -/
theorem alt_factorial_sum (m b : ℕ) :
    ∑ n ∈ range (m + 1), (-1 : ℝ) ^ n / (((m - n).factorial : ℝ) * ((b + 1 + n).factorial : ℝ))
      = 1 / ((m.factorial : ℝ) * (b.factorial : ℝ) * ((b + 1 + m : ℕ) : ℝ)) := by
  induction m generalizing b with
  | zero =>
    simp [Nat.factorial_succ]
    field_simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have h := ih (b + 1)
    have hs : ∑ n ∈ range (m + 1), (-1 : ℝ) ^ (n + 1) /
        (((m + 1 - (n + 1)).factorial : ℝ) * ((b + 1 + (n + 1)).factorial : ℝ))
        = -∑ n ∈ range (m + 1), (-1 : ℝ) ^ n /
          (((m - n).factorial : ℝ) * ((b + 1 + 1 + n).factorial : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show m + 1 - (n + 1) = m - n by omega, show b + 1 + (n + 1) = b + 1 + 1 + n by omega,
        pow_succ]
      ring
    rw [hs, h]
    simp only [Nat.sub_zero, add_zero, pow_zero]
    rw [Nat.factorial_succ m, Nat.factorial_succ b]
    push_cast
    have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (b.factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((b : ℝ) + 1 + 1 + m) ≠ 0 := by positivity
    have h4 : ((b : ℝ) + 1 + (m + 1)) ≠ 0 := by positivity
    field_simp
    ring

/-! ## The n-th term of Q₂^{(0)} -/

/-- H2res at i = 0, with the x-residues evaluated (1/6, 1, 1, 1/24, 1/3, 1/2
    after the monomial coefficients) and the w-, w'-residues left as
    coefficients of e^{θw}, e^{θw'}. -/
theorem H2res_zero_eq (θ : ℝ) (I J n : ℕ) : H2res θ 0 I J n =
    -(1 / 6) * expCoeff θ ((J : ℤ) + n) * expCoeff θ ((I : ℤ) - n)
    + expCoeff θ ((J : ℤ) + n + 1) * expCoeff θ ((I : ℤ) - n)
    - expCoeff θ ((J : ℤ) + n + 2) * expCoeff θ ((I : ℤ) - n)
    - (1 / 24) * expCoeff θ ((J : ℤ) + n) * expCoeff θ ((I : ℤ) - n - 1)
    + (1 / 3) * expCoeff θ ((J : ℤ) + n + 1) * expCoeff θ ((I : ℤ) - n - 1)
    - (1 / 2) * expCoeff θ ((J : ℤ) + n + 2) * expCoeff θ ((I : ℤ) - n - 1) := by
  simp only [H2res, res3, resExp]
  ring_nf
  simp only [expCoeff_one, expCoeff_two, expCoeff_three, expCoeff_four]
  ring_nf

/-- The closed form of the alternating n-sum of a product of two
    exponential coefficients, for first index a = b + 1 ≥ 1. -/
theorem sum_expCoeff_alt (θ : ℝ) (a b m : ℕ) (hab : a = b + 1) :
    ∑ n ∈ range (m + 1), (-1 : ℝ) ^ n * (expCoeff θ ((a : ℤ) + n) * expCoeff θ ((m : ℤ) - n))
      = θ ^ (a + m) / ((m.factorial : ℝ) * (b.factorial : ℝ) * ((a + m : ℕ) : ℝ)) := by
  subst hab
  have h : ∀ n ∈ range (m + 1), (-1 : ℝ) ^ n * (expCoeff θ (((b + 1 : ℕ) : ℤ) + n) *
      expCoeff θ ((m : ℤ) - n)) = θ ^ (b + 1 + m) * ((-1 : ℝ) ^ n /
        (((m - n).factorial : ℝ) * ((b + 1 + n).factorial : ℝ))) := by
    intro n hn
    have hn' : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [show (((b + 1 : ℕ) : ℤ) + n) = ((b + 1 + n : ℕ) : ℤ) by push_cast; ring,
      show ((m : ℤ) - n) = ((m - n : ℕ) : ℤ) by push_cast [hn']; ring,
      expCoeff_natCast, expCoeff_natCast]
    have e : θ ^ (b + 1 + m) = θ ^ (b + 1 + n) * θ ^ (m - n) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    have h1 : ((m - n).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((b + 1 + n).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, alt_factorial_sum]
  push_cast
  ring

/-- Variant with the second exponent shifted by one: the last term (n = m + 1) vanishes. -/
theorem sum_expCoeff_alt' (θ : ℝ) (a b m : ℕ) (hab : a = b + 1) :
    ∑ n ∈ range (m + 1 + 1), (-1 : ℝ) ^ n *
        (expCoeff θ ((a : ℤ) + n) * expCoeff θ (((m + 1 : ℕ) : ℤ) - n - 1))
      = θ ^ (a + m) / ((m.factorial : ℝ) * (b.factorial : ℝ) * ((a + m : ℕ) : ℝ)) := by
  rw [Finset.sum_range_succ, ← sum_expCoeff_alt θ a b m hab]
  have hl : expCoeff θ (((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) - 1) = 0 :=
    expCoeff_neg θ (by omega)
  rw [hl, mul_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 3
  push_cast
  ring

/-- The closed form of the (i', j) entry of Q₂^{(0)}, for i', j ≥ 1. -/
noncomputable def cQ2 (θ : ℝ) (I J : ℕ) : ℝ :=
  -(1 / 6) * ((J : ℝ) / ((I : ℝ) + J)) + θ / ((I : ℝ) + J + 1)
    - θ ^ 2 / (((J : ℝ) + 1) * ((I : ℝ) + J + 2))
    - 1 / (24 * θ) * ((I : ℝ) * J / ((I : ℝ) + J - 1))
    + 1 / 3 * ((I : ℝ) / ((I : ℝ) + J))
    - θ / 2 * ((I : ℝ) / (((J : ℝ) + 1) * ((I : ℝ) + J + 1)))

/-- The n-sum of Q₂^{(0)} at (i', j) = (I0 + 1, J0 + 1), split into the six
    monomial families of the paper's table (lines 1399-1410). -/
theorem sum_H2res_zero (θ : ℝ) (I0 J0 : ℕ) :
    ∑ n ∈ range (I0 + 1 + 1), (-1 : ℝ) ^ n * H2res θ 0 (I0 + 1) (J0 + 1) n =
      -(1 / 6) * ∑ n ∈ range (I0 + 1 + 1), (-1 : ℝ) ^ n *
          (expCoeff θ (((J0 + 1 : ℕ) : ℤ) + n) * expCoeff θ (((I0 + 1 : ℕ) : ℤ) - n))
      + ∑ n ∈ range (I0 + 1 + 1), (-1 : ℝ) ^ n *
          (expCoeff θ (((J0 + 2 : ℕ) : ℤ) + n) * expCoeff θ (((I0 + 1 : ℕ) : ℤ) - n))
      - ∑ n ∈ range (I0 + 1 + 1), (-1 : ℝ) ^ n *
          (expCoeff θ (((J0 + 3 : ℕ) : ℤ) + n) * expCoeff θ (((I0 + 1 : ℕ) : ℤ) - n))
      - 1 / 24 * ∑ n ∈ range (I0 + 1 + 1), (-1 : ℝ) ^ n *
          (expCoeff θ (((J0 + 1 : ℕ) : ℤ) + n) * expCoeff θ (((I0 + 1 : ℕ) : ℤ) - n - 1))
      + 1 / 3 * ∑ n ∈ range (I0 + 1 + 1), (-1 : ℝ) ^ n *
          (expCoeff θ (((J0 + 2 : ℕ) : ℤ) + n) * expCoeff θ (((I0 + 1 : ℕ) : ℤ) - n - 1))
      - 1 / 2 * ∑ n ∈ range (I0 + 1 + 1), (-1 : ℝ) ^ n *
          (expCoeff θ (((J0 + 3 : ℕ) : ℤ) + n) * expCoeff θ (((I0 + 1 : ℕ) : ℤ) - n - 1)) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [H2res_zero_eq]
  push_cast
  ring_nf

/-- The (i', j) entry of Q₂^{(0)} for i', j ≥ 1 is p_{i'} p_j cQ2 θ i' j. -/
theorem Q2_term (I0 J0 : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    ((I0 + 1).factorial : ℝ) * ((J0 + 1).factorial : ℝ) * (θ ^ (I0 + 1 + (J0 + 1)))⁻¹ *
      ∑ n ∈ range (I0 + 1 + 1), (-1 : ℝ) ^ n * H2res θ 0 (I0 + 1) (J0 + 1) n
      = cQ2 θ (I0 + 1) (J0 + 1) := by
  rw [sum_H2res_zero, sum_expCoeff_alt θ (J0 + 1) J0 (I0 + 1) rfl,
    sum_expCoeff_alt θ (J0 + 2) (J0 + 1) (I0 + 1) rfl,
    sum_expCoeff_alt θ (J0 + 3) (J0 + 2) (I0 + 1) rfl,
    sum_expCoeff_alt' θ (J0 + 1) J0 I0 rfl,
    sum_expCoeff_alt' θ (J0 + 2) (J0 + 1) I0 rfl,
    sum_expCoeff_alt' θ (J0 + 3) (J0 + 2) I0 rfl]
  have fI : ((I0 + 1).factorial : ℝ) = ((I0 : ℝ) + 1) * (I0.factorial : ℝ) := by
    push_cast [Nat.factorial_succ]; ring
  have fJ : ((J0 + 1).factorial : ℝ) = ((J0 : ℝ) + 1) * (J0.factorial : ℝ) := by
    push_cast [Nat.factorial_succ]; ring
  have fJ2 : ((J0 + 2).factorial : ℝ) = ((J0 : ℝ) + 2) * ((J0 : ℝ) + 1) * (J0.factorial : ℝ) := by
    rw [show J0 + 2 = (J0 + 1) + 1 by ring]
    push_cast [Nat.factorial_succ]; ring
  rw [fI, fJ, fJ2]
  unfold cQ2
  have h1 : (I0.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (J0.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  have h3 : (I0 : ℝ) + 1 + ((J0 : ℝ) + 1) - 1 ≠ 0 := by
    have := (Nat.cast_nonneg I0 : (0 : ℝ) ≤ I0)
    have := (Nat.cast_nonneg J0 : (0 : ℝ) ≤ J0)
    exact (show (0 : ℝ) < (I0 : ℝ) + 1 + ((J0 : ℝ) + 1) - 1 by linarith).ne'
  field_simp
  ring

/-! ## Double-sum forms of ∫P² and ∫P'² -/

/-- ∫₀¹ Σ_{i,j} c_{ij} x^{e_{ij}} dx = Σ_{i,j} c_{ij}/(e_{ij}+1). -/
theorem integral_double_sum_monomials (n : ℕ) (c : ℕ → ℕ → ℝ) (e : ℕ → ℕ → ℕ) :
    ∫ x in (0 : ℝ)..1, ∑ i ∈ range n, ∑ j ∈ range n, c i j * x ^ e i j
      = ∑ i ∈ range n, ∑ j ∈ range n, c i j / ((e i j : ℝ) + 1) := by
  rw [intervalIntegral.integral_finsetSum
    (fun i _ => by apply Continuous.intervalIntegrable; fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => by apply Continuous.intervalIntegrable; fun_prop)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero, mul_one_div]

/-- ∫₀¹ P² = Σ_{i,j} p_i p_j/(i+j+1). -/
theorem intPsq_eq_sum (P : Polynomial ℝ) :
    intPsq P = ∑ i ∈ range (P.natDegree + 1), ∑ j ∈ range (P.natDegree + 1),
      P.coeff i * P.coeff j / ((i : ℝ) + j + 1) := by
  unfold intPsq
  have h : ∀ x : ℝ, P.eval x ^ 2 = ∑ i ∈ range (P.natDegree + 1),
      ∑ j ∈ range (P.natDegree + 1), (P.coeff i * P.coeff j) * x ^ (i + j) := by
    intro x
    rw [Polynomial.eval_eq_sum_range, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [intervalIntegral.integral_congr (fun x _ => h x), integral_double_sum_monomials]
  push_cast
  rfl

/-- P'(x) = Σ_i p_i i x^{i−1}. -/
theorem derivative_eval_eq_sum (P : Polynomial ℝ) (x : ℝ) :
    P.derivative.eval x = ∑ i ∈ range (P.natDegree + 1), P.coeff i * (i : ℝ) * x ^ (i - 1) := by
  rw [Polynomial.derivative_eval, Polynomial.sum_over_range' P (fun n => by simp) _
    (Nat.lt_succ_self _)]

/-- ∫₀¹ P'² = Σ_{i,j} p_i p_j i j/((i−1)+(j−1)+1). -/
theorem intDerivSq_eq_sum (P : Polynomial ℝ) :
    intDerivSq P = ∑ i ∈ range (P.natDegree + 1), ∑ j ∈ range (P.natDegree + 1),
      P.coeff i * P.coeff j * ((i : ℝ) * j / (((i - 1 + (j - 1) : ℕ) : ℝ) + 1)) := by
  unfold intDerivSq
  have h : ∀ x : ℝ, P.derivative.eval x ^ 2 = ∑ i ∈ range (P.natDegree + 1),
      ∑ j ∈ range (P.natDegree + 1),
        (P.coeff i * P.coeff j * ((i : ℝ) * j)) * x ^ (i - 1 + (j - 1)) := by
    intro x
    rw [derivative_eval_eq_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => h x), integral_double_sum_monomials]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## Proposition prop:Q for Q₂, every admissible P -/

/-- The (i', j) entry of the right side of Proposition prop:Q, written as a
    quadratic form in the coefficients with 1 = P(1)² and θ∫P = θ∫P · P(1). -/
noncomputable def dQ2 (θ : ℝ) (I J : ℕ) : ℝ :=
  1 / 12 - θ / 2 * (1 / ((J : ℝ) + 1)) + 3 * θ / 2 * (1 / ((I : ℝ) + J + 1))
    - θ ^ 2 / 2 * (1 / ((I : ℝ) + 1) * (1 / ((J : ℝ) + 1)))
    - 1 / (24 * θ) * ((I : ℝ) * J / (((I - 1 + (J - 1) : ℕ) : ℝ) + 1))

/-- The difference of the two kernels is antisymmetric in (i', j) for i', j ≥ 1. -/
theorem cQ2_sub_dQ2_antisymm (I0 J0 : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    (cQ2 θ (I0 + 1) (J0 + 1) - dQ2 θ (I0 + 1) (J0 + 1))
      + (cQ2 θ (J0 + 1) (I0 + 1) - dQ2 θ (J0 + 1) (I0 + 1)) = 0 := by
  unfold cQ2 dQ2
  simp only [Nat.add_sub_cancel]
  push_cast
  have hI := (Nat.cast_nonneg I0 : (0 : ℝ) ≤ I0)
  have hJ := (Nat.cast_nonneg J0 : (0 : ℝ) ≤ J0)
  have h1 : (I0 : ℝ) + 1 + ((J0 : ℝ) + 1) - 1 ≠ 0 := by
    exact (show (0 : ℝ) < (I0 : ℝ) + 1 + ((J0 : ℝ) + 1) - 1 by linarith).ne'
  have h2 : (J0 : ℝ) + 1 + ((I0 : ℝ) + 1) - 1 ≠ 0 := by
    exact (show (0 : ℝ) < (J0 : ℝ) + 1 + ((I0 : ℝ) + 1) - 1 by linarith).ne'
  field_simp
  ring

/-- **Proposition prop:Q, Q₂** (lines 1376-1378), for every P with P(0) = 0, P(1) = 1. -/
theorem Q2_zero (P : Polynomial ℝ) (hP : AdmissibleP P) {θ : ℝ} (hθ : θ ≠ 0) :
    Q2 θ P 0 = 1 / 12 - θ / 2 * intP P + 3 * θ / 2 * intPsq P
      - θ ^ 2 / 2 * (intP P) ^ 2 - 1 / (24 * θ) * intDerivSq P := by
  set N := P.natDegree + 1 with hN
  have hp0 : P.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hP.1
  have hsum : ∑ j ∈ range N, P.coeff j = 1 := by rw [← eval_one_eq_sum]; exact hP.2
  -- Q₂^{(0)} as a quadratic form in the coefficients, with kernel cQ2.
  have hA : Q2 θ P 0 = ∑ i ∈ range N, ∑ j ∈ range N, P.coeff i * P.coeff j * cQ2 θ i j := by
    unfold Q2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases i with _ | i0
    · simp [hp0]
    rcases j with _ | j0
    · simp [hp0]
    rw [← Q2_term i0 j0 hθ]
    ring
  -- The right side as a quadratic form, with kernel dQ2.
  have hB : 1 / 12 - θ / 2 * intP P + 3 * θ / 2 * intPsq P
      - θ ^ 2 / 2 * (intP P) ^ 2 - 1 / (24 * θ) * intDerivSq P
      = ∑ i ∈ range N, ∑ j ∈ range N, P.coeff i * P.coeff j * dQ2 θ i j := by
    rw [intP_eq_sum, intPsq_eq_sum, intDerivSq_eq_sum, ← hN]
    calc _ = 1 / 12 * ((∑ i ∈ range N, P.coeff i) * (∑ j ∈ range N, P.coeff j))
          - θ / 2 * ((∑ i ∈ range N, P.coeff i) * (∑ j ∈ range N, P.coeff j / (j + 1)))
          + 3 * θ / 2 * (∑ i ∈ range N, ∑ j ∈ range N, P.coeff i * P.coeff j / ((i : ℝ) + j + 1))
          - θ ^ 2 / 2 * ((∑ i ∈ range N, P.coeff i / (i + 1)) *
              (∑ j ∈ range N, P.coeff j / (j + 1)))
          - 1 / (24 * θ) * (∑ i ∈ range N, ∑ j ∈ range N,
              P.coeff i * P.coeff j * ((i : ℝ) * j / (((i - 1 + (j - 1) : ℕ) : ℝ) + 1))) := by
            rw [hsum]; ring
      _ = _ := by
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            unfold dQ2
            ring
  -- The difference vanishes by antisymmetry.
  have hC : ∑ i ∈ range N, ∑ j ∈ range N,
      P.coeff i * P.coeff j * (cQ2 θ i j - dQ2 θ i j) = 0 := by
    set S := ∑ i ∈ range N, ∑ j ∈ range N, P.coeff i * P.coeff j * (cQ2 θ i j - dQ2 θ i j)
    have hS' : S = ∑ i ∈ range N, ∑ j ∈ range N,
        P.coeff i * P.coeff j * (cQ2 θ j i - dQ2 θ j i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have h2 : S + S = 0 := by
      nth_rewrite 2 [hS']
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases i with _ | i0
      · simp [hp0]
      rcases j with _ | j0
      · simp [hp0]
      rw [← mul_add, cQ2_sub_dQ2_antisymm i0 j0 hθ, mul_zero]
    linarith
  rw [hA, hB]
  have : ∑ i ∈ range N, ∑ j ∈ range N, P.coeff i * P.coeff j * cQ2 θ i j
      - ∑ i ∈ range N, ∑ j ∈ range N, P.coeff i * P.coeff j * dQ2 θ i j = 0 := by
    rw [← hC, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith

/-- **Proposition prop:Q, Q₁** (line 1375), in the paper's form for admissible P. -/
theorem Q1_zero_admissible (P : Polynomial ℝ) (hP : AdmissibleP P) {θ : ℝ} (hθ : θ ≠ 0) :
    Q1 θ P 0 = 1 / 2 - θ * intP P := by
  rw [Q1_zero P hθ, hP.2]

/-- The S₂ coefficient in the proof of Theorem 7.2 (lines 2097-2099), for every
    admissible P: "1/2 + 3θ∫P² − 2Q₂^{(0)}(θ,P) = λ(θ,P)". -/
theorem lam_eq_of_Q2 (P : Polynomial ℝ) (hP : AdmissibleP P) {θ : ℝ} (hθ : 0 < θ) :
    1 / 2 + 3 * θ * intPsq P - 2 * Q2 θ P 0 = lam θ P := by
  rw [Q2_zero P hP hθ.ne']
  unfold lam
  ring

end ZetaGap.Paper1
