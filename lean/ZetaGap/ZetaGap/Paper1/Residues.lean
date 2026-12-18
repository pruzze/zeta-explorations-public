/-
  ZetaGap/Paper1/Residues.lean

  Proposition 4.16 of paper 1 (lines 1372-1419): the values Q₁^{(0)}(θ,P)
  and Q₂^{(0)}(θ,P) of the iterated residues defined in lines 1282-1287,

    Q₁^{(0)} = 1/2 − θ∫₀¹P,
    Q₂^{(0)} = 1/12 − (θ/2)∫₀¹P + (3θ/2)∫₀¹P² − (θ²/2)(∫₀¹P)² − (1/24θ)∫₀¹P'²,

  for P with P(0) = 0, P(1) = 1.

  The model. The iterated residue at 0 of a Laurent monomial times
  exponentials is coefficient extraction: Res_{z=0} z^k e^{cz} = [z^{-1-k}] e^{cz}
  = c^{-1-k}/(-1-k)! (0 when −1−k < 0). Both generating functions of lines
  1282-1287 are finite sums of such monomials once H₁ = x^{-3} − x^{-2}w^{-1}
  and H₂ = −(x+w')(w−x)²/(x⁵w(w+w')), with 1/(w+w') expanded in powers of
  w'/w as the paper prescribes, are multiplied out; this is exactly the
  reasoning of the paper's proof (lines 1383-1393). `Q1`, `Q2` below are
  these finite sums, with the expansion of 1/(w(w+w')) = Σ_{n≥0}(−1)^n w'^n w^{-n-2}
  truncated at n = i' (all later terms vanish, `H2res_eq_zero_of_lt`).

  Proved: Q₁^{(0)} for every real polynomial P (as P(1)/2 − θ∫₀¹P), and
  Q₂^{(0)} at P = P_θ, the polynomial of Theorem 1.1 (Lemma 7.5), by
  explicit computation; together with the two coefficient identities of
  the proof of Theorem 7.2 (lines 2095-2099): 1 − Q₁^{(0)} = 1/2 + θ∫P and
  1/2 + 3θ∫P² − 2Q₂^{(0)} = λ(θ,P) at P_θ. Q₂^{(0)} for general admissible P
  (the paper's Beta-integral and Taylor-sum evaluation of the six monomial
  families) was not formalized in this file; it was later proved as `Q2_zero`
  (S4PropQ.lean, milestone M6d), and the coefficient identity for general
  admissible P, `lam_eq_of_Q2` (S4PropQ.lean), is consumed in the proof of
  Theorem 7.2 (M7Moments.lean). (Until the statement reviews of 17 December 2026
  this paragraph said that Q₂^{(0)} for general P is not formalized and that
  nothing in the chain to Theorem 1.1 consumes it.)
-/
import ZetaGap.Paper1.Proportion

open Finset

namespace ZetaGap.Paper1

/-! ## Coefficient extraction -/

/-- [z^a] e^{cz}: the coefficient of z^a in the Taylor series of e^{cz},
    i.e. c^a/a! for a ≥ 0 and 0 for a < 0. -/
noncomputable def expCoeff (c : ℝ) (a : ℤ) : ℝ :=
  if 0 ≤ a then c ^ a.toNat / (a.toNat.factorial : ℝ) else 0

theorem expCoeff_natCast (c : ℝ) (n : ℕ) : expCoeff c n = c ^ n / (n.factorial : ℝ) := by
  simp [expCoeff]

theorem expCoeff_neg (c : ℝ) {a : ℤ} (ha : a < 0) : expCoeff c a = 0 := by
  simp [expCoeff, not_le.mpr ha]

/-! Small values, for the explicit computation of Q₂ at P_θ. -/

theorem expCoeff_neg_one (c : ℝ) : expCoeff c (-1) = 0 := expCoeff_neg c (by norm_num)
theorem expCoeff_zero (c : ℝ) : expCoeff c 0 = 1 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by norm_num, expCoeff_natCast]; norm_num
theorem expCoeff_one (c : ℝ) : expCoeff c 1 = c := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, expCoeff_natCast]; norm_num
theorem expCoeff_two (c : ℝ) : expCoeff c 2 = c ^ 2 / 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, expCoeff_natCast]; norm_num [Nat.factorial]
theorem expCoeff_three (c : ℝ) : expCoeff c 3 = c ^ 3 / 6 := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, expCoeff_natCast]; norm_num [Nat.factorial]
theorem expCoeff_four (c : ℝ) : expCoeff c 4 = c ^ 4 / 24 := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, expCoeff_natCast]; norm_num [Nat.factorial]
theorem expCoeff_five (c : ℝ) : expCoeff c 5 = c ^ 5 / 120 := by
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by norm_num, expCoeff_natCast]; norm_num [Nat.factorial]
theorem expCoeff_six (c : ℝ) : expCoeff c 6 = c ^ 6 / 720 := by
  rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by norm_num, expCoeff_natCast]; norm_num [Nat.factorial]

/-- Res_{z=0} z^k e^{cz} = [z^{-1-k}] e^{cz}. -/
noncomputable def resExp (c : ℝ) (k : ℤ) : ℝ := expCoeff c (-1 - k)

/-- The iterated residue at 0, first in w and then in x, of
    x^i e^x e^{θw} w^{-j-1} · x^a w^b. -/
noncomputable def res2 (θ : ℝ) (i j : ℕ) (a b : ℤ) : ℝ :=
  resExp 1 (i + a) * resExp θ (-(j : ℤ) - 1 + b)

/-- The iterated residue at 0 in w', w, x of
    x^i e^x e^{θ(w+w')} w^{-j-1} w'^{-i'-1} · x^a w^b w'^{b'}. -/
noncomputable def res3 (θ : ℝ) (i i' j : ℕ) (a b b' : ℤ) : ℝ :=
  resExp 1 (i + a) * resExp θ (-(j : ℤ) - 1 + b) * resExp θ (-(i' : ℤ) - 1 + b')

/-! ## Q₁ (lines 1282-1284) -/

/-- Q₁^{(i)}(θ,P): "the iterated residue at 0, first in w and then in x, of
    Σ_j p_j j! θ^{-j} x^i e^x e^{θw} w^{-j-1} H₁", H₁ = x^{-3} − x^{-2}w^{-1}
    ((4.5), line 1277). -/
noncomputable def Q1 (θ : ℝ) (P : Polynomial ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (P.natDegree + 1),
    P.coeff j * (j.factorial : ℝ) * (θ ^ j)⁻¹ * (res2 θ i j (-3) 0 - res2 θ i j (-2) (-1))

/-! ## Q₂ (lines 1284-1287) -/

/-- The six monomials of −(x+w')(w−x)² = −xw² + 2x²w − x³ − w'w² + 2w'wx − w'x²,
    each multiplied by x^{-5} w^{-n-2} w'^{n} (the n-th term of
    1/(w(w+w')) = Σ_{n≥0} (−1)^n w'^n w^{-n-2}), and their iterated residues
    against x^i e^x e^{θ(w+w')} w^{-j-1} w'^{-i'-1}: the n-th term of the
    expansion of H₂ in Q₂^{(i)}. -/
noncomputable def H2res (θ : ℝ) (i i' j n : ℕ) : ℝ :=
  (-1) * res3 θ i i' j (1 - 5) (2 - n - 2) (0 + n) +
  2 * res3 θ i i' j (2 - 5) (1 - n - 2) (0 + n) +
  (-1) * res3 θ i i' j (3 - 5) (0 - n - 2) (0 + n) +
  (-1) * res3 θ i i' j (0 - 5) (2 - n - 2) (1 + n) +
  2 * res3 θ i i' j (1 - 5) (1 - n - 2) (1 + n) +
  (-1) * res3 θ i i' j (2 - 5) (0 - n - 2) (1 + n)

/-- For n > i' the n-th term vanishes: the residue in w' of
    w'^{n-i'-1} e^{θw'} or w'^{n-i'} e^{θw'} is 0. So the expansion of
    1/(w+w') may be truncated at n = i'. -/
theorem H2res_eq_zero_of_lt (θ : ℝ) (i i' j n : ℕ) (h : i' < n) : H2res θ i i' j n = 0 := by
  have h1 : resExp θ (-(i' : ℤ) - 1 + n) = 0 := by
    unfold resExp; apply expCoeff_neg; omega
  have h2 : resExp θ (-(i' : ℤ) - 1 + (1 + n)) = 0 := by
    unfold resExp; apply expCoeff_neg; omega
  simp [H2res, res3, h1, h2]

/-- Q₂^{(i)}(θ,P): "the iterated residue, in w', w, x, of
    Σ_{i',j} p_{i'} p_j i'! j! θ^{-i'-j} x^i e^x e^{θ(w+w')} w^{-j-1} w'^{-i'-1} H₂,
    with 1/(w+w') expanded in powers of w'/w" (lines 1285-1287),
    H₂ = −(x+w')(w−x)²/(x⁵w(w+w')) ((4.5), line 1279-1280). The expansion
    index n runs over 0 ≤ n ≤ i'; the terms with n > i' are 0. -/
noncomputable def Q2 (θ : ℝ) (P : Polynomial ℝ) (i : ℕ) : ℝ :=
  ∑ i' ∈ range (P.natDegree + 1), ∑ j ∈ range (P.natDegree + 1),
    P.coeff i' * P.coeff j * (i'.factorial : ℝ) * (j.factorial : ℝ) * (θ ^ (i' + j))⁻¹ *
      ∑ n ∈ range (i' + 1), (-1 : ℝ) ^ n * H2res θ i i' j n

/-- The truncation is exact: extending the n-sum beyond i' changes nothing. -/
theorem sum_H2res_extend (θ : ℝ) (i i' j k : ℕ) :
    ∑ n ∈ range (i' + 1 + k), (-1 : ℝ) ^ n * H2res θ i i' j n
      = ∑ n ∈ range (i' + 1), (-1 : ℝ) ^ n * H2res θ i i' j n := by
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_range] at hn ⊢
    omega
  · intro n hn hn'
    simp only [Finset.mem_range] at hn hn'
    rw [H2res_eq_zero_of_lt θ i i' j n (by omega), mul_zero]

/-! ## Proposition 4.16 for Q₁, every P -/

/-- ∫₀¹ P = Σ_j p_j/(j+1). -/
theorem intP_eq_sum (P : Polynomial ℝ) :
    intP P = ∑ j ∈ range (P.natDegree + 1), P.coeff j / (j + 1) := by
  unfold intP
  rw [intervalIntegral.integral_congr (fun x _ => Polynomial.eval_eq_sum_range x),
    integral_sum_monomials]

/-- P(1) = Σ_j p_j. -/
theorem eval_one_eq_sum (P : Polynomial ℝ) :
    P.eval 1 = ∑ j ∈ range (P.natDegree + 1), P.coeff j := by
  rw [Polynomial.eval_eq_sum_range]
  simp

/-- **Proposition 4.16, Q₁** (line 1375), for every real polynomial P and
    θ ≠ 0: Q₁^{(0)}(θ,P) = P(1)/2 − θ∫₀¹P. -/
theorem Q1_zero (P : Polynomial ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    Q1 θ P 0 = P.eval 1 / 2 - θ * intP P := by
  unfold Q1
  have hterm : ∀ j : ℕ, P.coeff j * (j.factorial : ℝ) * (θ ^ j)⁻¹ *
      (res2 θ 0 j (-3) 0 - res2 θ 0 j (-2) (-1)) = P.coeff j * (1 / 2 - θ / (j + 1)) := by
    intro j
    have e1 : res2 θ 0 j (-3) 0 = 1 / 2 * (θ ^ j / (j.factorial : ℝ)) := by
      unfold res2 resExp
      have a1 : (-1 - ((0 : ℕ) + (-3 : ℤ))) = ((2 : ℕ) : ℤ) := by norm_num
      have a2 : (-1 - (-(j : ℤ) - 1 + 0)) = (j : ℤ) := by ring
      rw [a1, a2, expCoeff_natCast, expCoeff_natCast]
      norm_num [Nat.factorial]
    have e2 : res2 θ 0 j (-2) (-1) = θ ^ (j + 1) / ((j + 1).factorial : ℝ) := by
      unfold res2 resExp
      have a1 : (-1 - ((0 : ℕ) + (-2 : ℤ))) = ((1 : ℕ) : ℤ) := by norm_num
      have a2 : (-1 - (-(j : ℤ) - 1 + (-1))) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [a1, a2, expCoeff_natCast, expCoeff_natCast]
      norm_num [Nat.factorial]
    rw [e1, e2, Nat.factorial_succ]
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hθj : θ ^ j ≠ 0 := pow_ne_zero _ hθ
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, eval_one_eq_sum, intP_eq_sum, Finset.mul_sum,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The S₁ coefficient in the proof of Theorem 7.2 (line 2096):
    "1 − (1/2 − θ∫P) = 1/2 + θ∫P" for admissible P. -/
theorem one_sub_Q1 (P : Polynomial ℝ) (hP : AdmissibleP P) {θ : ℝ} (hθ : θ ≠ 0) :
    1 - Q1 θ P 0 = 1 / 2 + θ * intP P := by
  rw [Q1_zero P hθ, hP.2]; ring

/-! ## Proposition 4.16 for Q₂ at P = P_θ -/

theorem natDegree_Ptheta {θ : ℝ} (hθ : θ ≠ 0) : (Ptheta θ).natDegree = 2 := by
  have : Ptheta θ = Polynomial.C (-θ) * Polynomial.X ^ 2 + Polynomial.C (1 + θ) * Polynomial.X
      + Polynomial.C 0 := by
    simp [Ptheta]
  rw [this]
  exact Polynomial.natDegree_quadratic (neg_ne_zero.mpr hθ)

theorem coeff_Ptheta_zero (θ : ℝ) : (Ptheta θ).coeff 0 = 0 := by
  simp [Ptheta, Polynomial.coeff_one, Polynomial.coeff_X_pow]

theorem coeff_Ptheta_one (θ : ℝ) : (Ptheta θ).coeff 1 = 1 + θ := by
  simp [Ptheta, Polynomial.coeff_one, Polynomial.coeff_X_pow]

theorem coeff_Ptheta_two (θ : ℝ) : (Ptheta θ).coeff 2 = -θ := by
  simp [Ptheta, Polynomial.coeff_one, Polynomial.coeff_X_pow]

/-- **Proposition 4.16, Q₂ at P_θ** (lines 1376-1378): for θ ≠ 0,
    Q₂^{(0)}(θ,P_θ) = 1/12 − (θ/2)∫P_θ + (3θ/2)∫P_θ² − (θ²/2)(∫P_θ)² − (1/24θ)∫P_θ'². -/
theorem Q2_zero_Ptheta {θ : ℝ} (hθ : θ ≠ 0) :
    Q2 θ (Ptheta θ) 0 = 1 / 12 - θ / 2 * intP (Ptheta θ) + 3 * θ / 2 * intPsq (Ptheta θ)
      - θ ^ 2 / 2 * (intP (Ptheta θ)) ^ 2 - 1 / (24 * θ) * intDerivSq (Ptheta θ) := by
  rw [intP_Ptheta, intPsq_Ptheta, intDerivSq_Ptheta]
  unfold Q2
  rw [natDegree_Ptheta hθ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_Ptheta_zero, coeff_Ptheta_one,
    coeff_Ptheta_two, H2res, res3, resExp]
  norm_num [Nat.factorial]
  simp only [expCoeff_neg_one, expCoeff_zero, expCoeff_one, expCoeff_two, expCoeff_three,
    expCoeff_four, expCoeff_five, expCoeff_six]
  field_simp
  ring

/-- The S₂ coefficient in the proof of Theorem 7.2 (lines 2097-2099), at P_θ:
    "1/2 + 3θ∫P² − 2Q₂^{(0)}(θ,P) = λ(θ,P)". -/
theorem lam_eq_of_Q2_Ptheta {θ : ℝ} (hθ : 0 < θ) :
    1 / 2 + 3 * θ * intPsq (Ptheta θ) - 2 * Q2 θ (Ptheta θ) 0 = lam θ (Ptheta θ) := by
  rw [Q2_zero_Ptheta hθ.ne', lam_eq_sq_add]
  ring

end ZetaGap.Paper1
