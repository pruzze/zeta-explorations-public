/-
  ZetaGap/Paper1/CharacterSums.lean

  The elementary character-sum lemmas of paper 1, fully proved:

  * Lemma 4.1 (lines 753-767): the average over the non-principal characters
    of τ(χ̄) χ(n) χ̄(k), with and without the factor χ(−1).
  * Lemma 4.2 (lines 769-776): e(n k̄/q) = e(−n q̄/k) e(n/kq) for (k,q) = 1.
  * Lemma 5.3 (lines 1522-1534): parity-resolved orthogonality over the
    non-principal characters.

  Conventions. q is prime, so ZMod q is a field and "q ∤ n" is n ≠ 0 in
  ZMod q. The paper's χ̄ is `χ⁻¹` (the values of a Dirichlet character are
  roots of unity or 0, so conjugation is inversion), and
  τ(χ̄) = Σ_a χ̄(a) e(a/q) is `gaussSum χ⁻¹ ZMod.stdAddChar`, with
  `ZMod.stdAddChar a = e(a/q)` (Mathlib's `ZMod.stdAddChar_coe`). The
  modular inverses k̄, q̄ of Lemmas 4.1 and 4.2 are k⁻¹ in ZMod q,
  respectively integers with k k̄ ≡ 1 (mod q), q q̄ ≡ 1 (mod k).
-/
import ZetaGap.Paper1.Defs
import ZetaGap.Lemma42

open DirichletCharacter Complex Finset

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-- The standard additive character mod q is not trivial for q > 1
    (it is primitive, `ZMod.isPrimitive_stdAddChar`). -/
theorem stdAddChar_ne_one (hq : 1 < q) : (ZMod.stdAddChar : AddChar (ZMod q) ℂ) ≠ 1 := by
  have hp := ZMod.isPrimitive_stdAddChar q
  intro h
  have h1 : (1 : ZMod q) ≠ 0 := by
    intro h1
    rw [ZMod.one_eq_zero_iff] at h1
    omega
  have := hp h1
  rw [AddChar.mulShift_one, h] at this
  exact this rfl

/-- τ(χ₀) = −1 for q > 1: the Gauss sum of the principal character is the
    sum of e(a/q) over the units, i.e. over a ≠ 0 (line 766). -/
theorem gaussSum_one_stdAddChar (hq : q.Prime) :
    gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar = -1 := by
  have := Fact.mk hq
  unfold gaussSum
  have hψ := AddChar.sum_eq_zero_of_ne_one (stdAddChar_ne_one hq.one_lt)
  have : ∀ a : ZMod q, (1 : DirichletCharacter ℂ q) a * ZMod.stdAddChar a
      = ZMod.stdAddChar a - if a = 0 then 1 else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      rw [MulChar.map_nonunit _ (by simp), AddChar.map_zero_eq_one]
      simp
    · rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr ha), ite_eq_right ha]
      ring
  rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_sub_distrib, hψ,
    Finset.sum_ite_eq' Finset.univ (0 : ZMod q) (fun _ => (1 : ℂ))]
  simp

/-- **Lemma 4.1, first identity** (line 757): for q ∤ n and q ∤ k,
    Σ_{χ≠χ₀} τ(χ̄) χ(n) χ̄(k) = (q−1) e(n k̄/q) + 1. -/
theorem sum_gaussSum_mul (hq : q.Prime) {n k : ZMod q} (hn : n ≠ 0) (hk : k ≠ 0) :
    ∑ χ ∈ nonprincipal q, gaussSum χ⁻¹ ZMod.stdAddChar * χ n * χ⁻¹ k
      = ((q : ℂ) - 1) * ZMod.stdAddChar (n * k⁻¹) + 1 := by
  classical
  have := Fact.mk hq
  -- the sum over all characters
  have hfull : ∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ ZMod.stdAddChar * χ n * χ⁻¹ k
      = (q.totient : ℂ) * ZMod.stdAddChar (n * k⁻¹) := by
    simp_rw [gaussSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ a : ZMod q,
        ∑ χ : DirichletCharacter ℂ q, χ⁻¹ a * ZMod.stdAddChar a * χ n * χ⁻¹ k
          = ZMod.stdAddChar a * (if a = n * k⁻¹ then (q.totient : ℂ) else 0) := by
      intro a
      by_cases ha : a = 0
      · subst ha
        have h0 : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ 0 = 0 :=
          fun χ => MulChar.map_nonunit _ (by simp)
        simp only [h0, zero_mul]
        rw [Finset.sum_const_zero, ite_eq_right (by
          intro h
          exact hn (by
            have := congrArg (· * k) h
            simpa [inv_mul_cancel_right₀ hk] using this.symm))]
        ring
      · have hak : IsUnit (a * k) := isUnit_iff_ne_zero.mpr (mul_ne_zero ha hk)
        have h1 : ∀ χ : DirichletCharacter ℂ q,
            χ⁻¹ a * ZMod.stdAddChar a * χ n * χ⁻¹ k
              = ZMod.stdAddChar a * (χ (a * k)⁻¹ * χ n) := by
          intro χ
          rw [MulChar.inv_apply', MulChar.inv_apply', mul_inv, map_mul]
          ring
        rw [Finset.sum_congr rfl fun χ _ => h1 χ, ← Finset.mul_sum,
          sum_char_inv_mul_char_eq ℂ hak n]
        congr 1
        have hiff : a * k = n ↔ a = n * k⁻¹ := (eq_mul_inv_iff_mul_eq₀ hk).symm
        by_cases h : a * k = n
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    rw [Finset.sum_congr rfl fun a _ => hterm a]
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (n * k⁻¹)]
    simp [mul_comm]
  -- remove the principal character
  have hset : nonprincipal q = (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 := by
    ext χ; simp [nonprincipal]
  rw [hset, Finset.sum_erase_eq_sub (Finset.mem_univ _), hfull, inv_one,
    gaussSum_one_stdAddChar hq, MulChar.one_apply (isUnit_iff_ne_zero.mpr hn),
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hk), Nat.totient_prime hq,
    Nat.cast_pred hq.pos]
  ring

/-- **Lemma 4.1, second identity** (line 758): with the extra factor χ(−1),
    Σ_{χ≠χ₀} τ(χ̄) χ(n) χ̄(k) χ(−1) = (q−1) e(−n k̄/q) + 1. -/
theorem sum_gaussSum_mul_neg (hq : q.Prime) {n k : ZMod q} (hn : n ≠ 0) (hk : k ≠ 0) :
    ∑ χ ∈ nonprincipal q, gaussSum χ⁻¹ ZMod.stdAddChar * χ n * χ⁻¹ k * χ (-1)
      = ((q : ℂ) - 1) * ZMod.stdAddChar (-(n * k⁻¹)) + 1 := by
  have h := sum_gaussSum_mul hq (neg_ne_zero.mpr hn) hk
  rw [neg_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [show (-n : ZMod q) = n * (-1) by ring, map_mul]
  ring

/-- **Lemma 4.1, the case q ∣ n** (line 760): both sums vanish, since χ(0) = 0. -/
theorem sum_gaussSum_mul_zero (hq : q.Prime) (k : ZMod q) :
    ∑ χ ∈ nonprincipal q, gaussSum χ⁻¹ ZMod.stdAddChar * χ 0 * χ⁻¹ k = 0 ∧
    ∑ χ ∈ nonprincipal q, gaussSum χ⁻¹ ZMod.stdAddChar * χ 0 * χ⁻¹ k * χ (-1) = 0 := by
  have := Fact.mk hq
  have h0 : ∀ χ : DirichletCharacter ℂ q, χ 0 = 0 := fun χ => MulChar.map_nonunit _ (by simp)
  simp [h0]

/-! ## Lemma 4.2 -/

/-- e(x) := e^{2πix} (line 182). -/
noncomputable def e (x : ℝ) : ℂ := exp (2 * Real.pi * I * x)

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_int (m : ℤ) : e m = 1 := by
  unfold e
  rw [← Complex.exp_int_mul_two_pi_mul_I m]
  congr 1
  push_cast
  ring

/-- **Lemma 4.2** (lines 769-776): "For k ≥ 1 with (k,q) = 1 and q q̄ ≡ 1
    (mod k), e(n k̄/q) = e(−n q̄/k) e(n/kq)", where k k̄ ≡ 1 (mod q). Proof:
    "k k̄ + q q̄ ≡ 1 modulo k and modulo q, hence modulo kq." -/
theorem e_mul_inv_eq {n kbar qbar : ℤ} {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (hcop : Nat.Coprime k q) (hkk : (k : ℤ) * kbar ≡ 1 [ZMOD q])
    (hqq : (q : ℤ) * qbar ≡ 1 [ZMOD k]) :
    e (n * kbar / q) = e (-n * qbar / k) * e (n / (k * q)) := by
  have hdq : (q : ℤ) ∣ (k : ℤ) * kbar + (q : ℤ) * qbar - 1 := by
    have h1 := hkk.dvd
    have h2 : (q : ℤ) ∣ (q : ℤ) * qbar := dvd_mul_right _ _
    have heq : (k : ℤ) * kbar + (q : ℤ) * qbar - 1
        = (q : ℤ) * qbar - (1 - (k : ℤ) * kbar) := by ring
    rw [heq]
    exact dvd_sub h2 h1
  have hdk : (k : ℤ) ∣ (k : ℤ) * kbar + (q : ℤ) * qbar - 1 := by
    have h1 := hqq.dvd
    have h2 : (k : ℤ) ∣ (k : ℤ) * kbar := dvd_mul_right _ _
    have heq : (k : ℤ) * kbar + (q : ℤ) * qbar - 1
        = (k : ℤ) * kbar - (1 - (q : ℤ) * qbar) := by ring
    rw [heq]
    exact dvd_sub h2 h1
  have hcop' : IsCoprime (k : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  obtain ⟨M, hM⟩ := hcop'.mul_dvd hdk hdq
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hMR : (k : ℝ) * kbar + (q : ℝ) * qbar - 1 = (k : ℝ) * q * M := by exact_mod_cast hM
  have hident : (n * kbar / q : ℝ) = (-n * qbar / k) + n / (k * q) + (n * M : ℤ) := by
    push_cast
    field_simp
    linear_combination (n : ℝ) * hMR
  rw [hident, e_add, e_add, e_int, mul_one]

/-! ## Lemma 5.3 -/

/-- **Lemma 5.3, even part** (κ = 0, line 1525-1527): for (ab,q) = 1,
    Σ_{χ≠χ₀, χ(−1)=1} χ(a) χ̄(b) = ((q−1)/2)(1_{a≡b} + 1_{a≡−b}) − 1. -/
theorem sum_even_nonprincipal_char_pairs (hq : q.Prime) {a b : ZMod q} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = 1), χ a * χ⁻¹ b
      = ((q : ℂ) - 1) / 2 * ((if a = b then 1 else 0) + (if a = -b then 1 else 0)) - 1 := by
  classical
  have := Fact.mk hq
  have hL := ZetaGap.sum_even_characters q (a * b⁻¹)
  have hterm : ∀ χ : DirichletCharacter ℂ q, χ (a * b⁻¹) = χ a * χ⁻¹ b := by
    intro χ; rw [map_mul, MulChar.inv_apply']
  simp_rw [hterm] at hL
  have h1 : (a * b⁻¹ = 1) ↔ (a = b) := mul_inv_eq_one₀ hb
  have h2 : (-(a * b⁻¹) = 1) ↔ (a = -b) := by
    rw [neg_eq_iff_eq_neg, mul_inv_eq_iff_eq_mul₀ hb, neg_one_mul]
  have hset : (nonprincipal q).filter (fun χ : DirichletCharacter ℂ q => χ (-1) = 1)
      = (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ (-1) = 1)).erase 1 := by
    ext χ; simp [nonprincipal]
  have hmem : (1 : DirichletCharacter ℂ q) ∈
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ (-1) = 1) := by
    simp [MulChar.one_apply (isUnit_one.neg)]
  rw [hset, Finset.sum_erase_eq_sub hmem, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha),
    inv_one, MulChar.one_apply (isUnit_iff_ne_zero.mpr hb), Nat.totient_prime hq,
    Nat.cast_pred hq.pos] at *
  have hsum : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ (-1) = 1),
      χ a * χ⁻¹ b
      = ((q : ℂ) - 1) / 2 * ((if a = b then 1 else 0) + (if a = -b then 1 else 0)) := by
    have hL' := hL
    simp only [h1, h2] at hL'
    have h3 : ((if a = b then ((q : ℂ) - 1) else 0) + (if a = -b then ((q : ℂ) - 1) else 0))
        = ((q : ℂ) - 1) * ((if a = b then 1 else 0) + (if a = -b then 1 else 0)) := by
      split_ifs <;> ring
    rw [h3] at hL'
    linear_combination hL' / 2
  rw [hsum]
  ring

/-- **Lemma 5.3, odd part** (κ = 1): for (ab,q) = 1,
    Σ_{χ≠χ₀, χ(−1)=−1} χ(a) χ̄(b) = ((q−1)/2)(1_{a≡b} − 1_{a≡−b}); the
    principal character is even, so no correction term appears. (The
    hypothesis q ∤ a is not needed: for a = 0 both sides vanish.) -/
theorem sum_odd_nonprincipal_char_pairs (hq : q.Prime) {a b : ZMod q} (hb : b ≠ 0) :
    ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = -1), χ a * χ⁻¹ b
      = ((q : ℂ) - 1) / 2 * ((if a = b then 1 else 0) - (if a = -b then 1 else 0)) := by
  classical
  have := Fact.mk hq
  have hL := ZetaGap.sum_odd_characters q (a * b⁻¹)
  have hterm : ∀ χ : DirichletCharacter ℂ q, χ (a * b⁻¹) = χ a * χ⁻¹ b := by
    intro χ; rw [map_mul, MulChar.inv_apply']
  simp_rw [hterm] at hL
  have h1 : (a * b⁻¹ = 1) ↔ (a = b) := mul_inv_eq_one₀ hb
  have h2 : (-(a * b⁻¹) = 1) ↔ (a = -b) := by
    rw [neg_eq_iff_eq_neg, mul_inv_eq_iff_eq_mul₀ hb, neg_one_mul]
  have hset : (nonprincipal q).filter (fun χ : DirichletCharacter ℂ q => χ (-1) = -1)
      = Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ (-1) = -1) := by
    ext χ
    simp only [Finset.mem_filter, nonprincipal, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      intro h1'
      rw [h1', MulChar.one_apply (isUnit_one.neg)] at h
      norm_num at h
  rw [hset, Nat.totient_prime hq, Nat.cast_pred hq.pos] at *
  simp only [h1, h2] at hL
  have h3 : ((if a = b then ((q : ℂ) - 1) else 0) - (if a = -b then ((q : ℂ) - 1) else 0))
      = ((q : ℂ) - 1) * ((if a = b then 1 else 0) - (if a = -b then 1 else 0)) := by
    split_ifs <;> ring
  rw [h3] at hL
  linear_combination hL / 2

end ZetaGap.Paper1
