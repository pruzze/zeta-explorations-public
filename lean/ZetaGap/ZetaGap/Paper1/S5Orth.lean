/-
  ZetaGap/Paper1/S5Orth.lean -- Lemma lem:orth, the orthogonality of the
  non-principal characters of a parity (lines 1522-1529; milestone M5a), in the
  paper's form with κ ∈ {0,1}: for (ab,q) = 1,
    Σ_{χ≠χ₀, χ(−1)=(−1)^κ} χ(a)χ̄(b)
      = ((q−1)/2)(1_{a≡b} + (−1)^κ 1_{a≡−b}) − 1_{κ=0}.
  The two parities were proved in M1 as `sum_even_nonprincipal_char_pairs`
  and `sum_odd_nonprincipal_char_pairs` (CharacterSums.lean, there called
  "Lemma 5.3" after the numbering of an earlier edition); this file only
  assembles them. χ̄ = χ⁻¹, q prime, a b ∈ ZMod q nonzero (= coprime to q).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.
-/
import ZetaGap.Paper1.CharacterSums

open DirichletCharacter Complex Finset

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- The parity condition χ(−1) = (−1)^κ for κ ∈ {0,1}, as the paper writes it. -/
theorem char_neg_one_eq_pow_iff {κ : ℕ} (hκ : κ ≤ 1) (χ : DirichletCharacter ℂ q) :
    (χ (-1) = (-1) ^ κ) ↔ (if κ = 0 then χ (-1) = 1 else χ (-1) = -1) := by
  interval_cases κ <;> simp

/-- **Lemma lem:orth** (lines 1522-1529): for q prime, κ ∈ {0,1} and a, b ∈ (ℤ/qℤ)^×,
    Σ_{χ≠χ₀, χ(−1)=(−1)^κ} χ(a)χ̄(b)
      = ((q−1)/2)(1_{a≡b} + (−1)^κ 1_{a≡−b}) − 1_{κ=0}. -/
theorem orth (hq : q.Prime) {κ : ℕ} (hκ : κ ≤ 1) {a b : ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ), χ a * χ⁻¹ b
      = ((q : ℂ) - 1) / 2 * ((if a = b then 1 else 0) + (-1) ^ κ * (if a = -b then 1 else 0))
        - (if κ = 0 then 1 else 0) := by
  interval_cases κ
  · simp only [pow_zero, one_mul, ite_true]
    rw [sum_even_nonprincipal_char_pairs hq ha hb]
  · simp only [pow_one, Nat.one_ne_zero, ite_false, sub_zero]
    rw [sum_odd_nonprincipal_char_pairs hq (a := a) hb]
    ring

/-- **Lemma lem:orth for natural numbers** (lines 1522-1529), with the paper's hypothesis
    (ab,q) = 1 and congruences: for q prime, κ ∈ {0,1} and a, b ∈ ℕ with (ab,q) = 1,
    Σ_{χ≠χ₀, χ(−1)=(−1)^κ} χ(a)χ̄(b)
      = ((q−1)/2)(1_{a≡b (q)} + (−1)^κ 1_{a≡−b (q)}) − 1_{κ=0},
    a ≡ −b (mod q) written q ∣ a + b. -/
theorem orth_nat (hq : q.Prime) {κ : ℕ} (hκ : κ ≤ 1) {a b : ℕ} (hab : Nat.Coprime (a * b) q) :
    ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ), χ a * χ⁻¹ b
      = ((q : ℂ) - 1) / 2 * ((if a ≡ b [MOD q] then 1 else 0) +
          (-1) ^ κ * (if q ∣ a + b then 1 else 0)) - (if κ = 0 then 1 else 0) := by
  have hq1 := hq.one_lt
  have hnd : ∀ n : ℕ, Nat.Coprime n q → (n : ZMod q) ≠ 0 := by
    intro n hn h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.Coprime.coprime_dvd_left h hn
    rw [Nat.coprime_self] at this
    omega
  have ha := hnd a (Nat.Coprime.coprime_mul_right hab)
  have hb := hnd b (Nat.Coprime.coprime_mul_left hab)
  rw [orth hq hκ ha hb]
  have e1 : ((a : ZMod q) = b) ↔ a ≡ b [MOD q] := ZMod.natCast_eq_natCast_iff a b q
  have e2 : ((a : ZMod q) = -b) ↔ q ∣ a + b := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  simp only [e1, e2]

end ZetaGap.Paper1
