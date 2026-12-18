/-
  ZetaGap/Lemma42.lean

  Lemma 4.2 of the family-averaged Theorem E draft: the character sums,
  in the subtracted-χ₀ form actually used in steps R1/R5 (the
  −1/(q−2)-corrections):

  * `sum_nonprincipal_characters` :
      ∑_{χ ≠ χ₀ mod q} χ(a) = φ(q)·1_{a=1} − 1     (a a unit)
  * `sum_nonprincipal_char_pairs` :
      ∑_{χ ≠ χ₀} χ(a)⁻¹-twisted pair version:
      ∑_{χ ≠ χ₀} χ(a⁻¹)·χ(b) = φ(q)·1_{a=b} − 1    (a a unit)

  Both are two-line consequences of Mathlib's
  `DirichletCharacter.sum_characters_eq` /
  `DirichletCharacter.sum_char_inv_mul_char_eq` (Orthogonality.lean).
  The parity-resolved and primitive/Möbius versions (needed for R6 and
  Appendix D) remain to be formalized.
-/
import ZetaGap.Lemma44

open DirichletCharacter Finset

namespace ZetaGap

variable (q : ℕ) [NeZero q]

/-- `∑_{χ ≠ χ₀ mod q} χ(a) = φ(q)·1_{a=1} − 1` for a unit `a`:
    the draft's Lemma 4.2, first identity, over ℂ. -/
theorem sum_nonprincipal_characters (a : ZMod q) (ha : IsUnit a) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1), χ a
      = (if a = 1 then (q.totient : ℂ) else 0) - 1 := by
  have hfull : ∑ χ : DirichletCharacter ℂ q, χ a
      = if a = 1 then (q.totient : ℂ) else 0 :=
    sum_characters_eq ℂ a
  have hprin : (1 : DirichletCharacter ℂ q) a = 1 := by
    simp [MulChar.one_apply ha]
  calc ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1), χ a
      = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, χ a := by
        rw [Finset.filter_ne']
    _ = (∑ χ : DirichletCharacter ℂ q, χ a)
          - (1 : DirichletCharacter ℂ q) a :=
        Finset.sum_erase_eq_sub (Finset.mem_univ _)
    _ = (if a = 1 then (q.totient : ℂ) else 0) - 1 := by
        rw [hfull, hprin]

/-- Pair version: `∑_{χ ≠ χ₀} χ(a⁻¹)·χ(b) = φ(q)·1_{a=b} − 1` for a unit
    `a` — the identity behind the m ≡ n (mod q) classes of R1/R5
    (with `χ(a⁻¹) = χ̄(a)` on units). -/
theorem sum_nonprincipal_char_pairs (a : ZMod q) (ha : IsUnit a) (b : ZMod q)
    (hb : IsUnit b) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        χ a⁻¹ * χ b
      = (if a = b then (q.totient : ℂ) else 0) - 1 := by
  have hfull : ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ b
      = if a = b then (q.totient : ℂ) else 0 :=
    sum_char_inv_mul_char_eq ℂ ha b
  have hprin : (1 : DirichletCharacter ℂ q) a⁻¹
      * (1 : DirichletCharacter ℂ q) b = 1 := by
    have ha' : IsUnit (a⁻¹ : ZMod q) := by
      obtain ⟨u, rfl⟩ := ha
      rw [ZMod.inv_coe_unit]
      exact (u⁻¹).isUnit
    simp [MulChar.one_apply ha', MulChar.one_apply hb]
  calc ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        χ a⁻¹ * χ b
      = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          χ a⁻¹ * χ b := by
        rw [Finset.filter_ne']
    _ = (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ b)
          - (1 : DirichletCharacter ℂ q) a⁻¹ * (1 : DirichletCharacter ℂ q) b :=
        Finset.sum_erase_eq_sub (Finset.mem_univ _)
    _ = (if a = b then (q.totient : ℂ) else 0) - 1 := by
        rw [hfull, hprin]

/-- Parity dichotomy: `χ(−1) = ±1` for every Dirichlet character. -/
theorem parity_dichotomy (χ : DirichletCharacter ℂ q) :
    χ (-1) = 1 ∨ χ (-1) = -1 := by
  have hsq : χ (-1) * χ (-1) = 1 := by
    have h1 : ((-1 : ZMod q)) * (-1) = 1 := by ring
    rw [← map_mul, h1, map_one]
  exact mul_self_eq_one_iff.mp hsq

/-- `χ(−a) = χ(−1)·χ(a)`. -/
theorem char_neg (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    χ (-a) = χ (-1) * χ a := by
  rw [← map_mul]
  congr 1
  ring

/-- Parity-resolved orthogonality, even part (the draft's Lemma 4.2,
    parity version; the ±1-class structure of R6, verified numerically
    at q = 43 via 128 = 2⁷ ≡ −1):
    `2·∑_{χ even} χ(a) = φ(q)(1_{a=1} + 1_{a=−1})`. -/
theorem sum_even_characters (a : ZMod q) :
    2 * ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ (-1) = 1), χ a
      = (if a = 1 then (q.totient : ℂ) else 0)
        + (if (-a : ZMod q) = 1 then (q.totient : ℂ) else 0) := by
  have hS1 := sum_characters_eq ℂ a
  have hS2 := sum_characters_eq ℂ (-a : ZMod q)
  have hsplit : ∑ χ : DirichletCharacter ℂ q, (χ a + χ (-a))
      = 2 * ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ (-1) = 1), χ a := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun χ : DirichletCharacter ℂ q => χ (-1) = 1)
      (fun χ => χ a + χ (-a))]
    have heven : ∀ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ (-1) = 1),
        χ a + χ (-a) = 2 * χ a := by
      intro χ hχ
      simp only [Finset.mem_filter] at hχ
      rw [char_neg, hχ.2]
      ring
    have hodd : ∀ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => ¬(χ (-1) = 1)),
        χ a + χ (-a) = 0 := by
      intro χ hχ
      simp only [Finset.mem_filter] at hχ
      have hm : χ (-1) = -1 := (parity_dichotomy q χ).resolve_left hχ.2
      rw [char_neg, hm]
      ring
    rw [Finset.sum_congr rfl heven, Finset.sum_congr rfl hodd]
    rw [Finset.sum_const_zero, add_zero, Finset.mul_sum]
  calc 2 * ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ (-1) = 1), χ a
      = ∑ χ : DirichletCharacter ℂ q, (χ a + χ (-a)) := hsplit.symm
    _ = (∑ χ : DirichletCharacter ℂ q, χ a)
          + ∑ χ : DirichletCharacter ℂ q, χ (-a) :=
        Finset.sum_add_distrib
    _ = (if a = 1 then (q.totient : ℂ) else 0)
          + (if (-a : ZMod q) = 1 then (q.totient : ℂ) else 0) := by
        rw [hS1, hS2]

/-- Parity-resolved orthogonality, odd part:
    `2·∑_{χ odd} χ(a) = φ(q)(1_{a=1} − 1_{a=−1})`. -/
theorem sum_odd_characters (a : ZMod q) :
    2 * ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ (-1) = -1), χ a
      = (if a = 1 then (q.totient : ℂ) else 0)
        - (if (-a : ZMod q) = 1 then (q.totient : ℂ) else 0) := by
  have hS1 := sum_characters_eq ℂ a
  have hS2 := sum_characters_eq ℂ (-a : ZMod q)
  have hsplit : ∑ χ : DirichletCharacter ℂ q, (χ a - χ (-a))
      = 2 * ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ (-1) = -1), χ a := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun χ : DirichletCharacter ℂ q => χ (-1) = -1)
      (fun χ => χ a - χ (-a))]
    have hodd : ∀ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ (-1) = -1),
        χ a - χ (-a) = 2 * χ a := by
      intro χ hχ
      simp only [Finset.mem_filter] at hχ
      rw [char_neg, hχ.2]
      ring
    have heven : ∀ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => ¬(χ (-1) = -1)),
        χ a - χ (-a) = 0 := by
      intro χ hχ
      simp only [Finset.mem_filter] at hχ
      have hm : χ (-1) = 1 := by
        rcases parity_dichotomy q χ with h | h
        · exact h
        · exact absurd h hχ.2
      rw [char_neg, hm]
      ring
    rw [Finset.sum_congr rfl hodd, Finset.sum_congr rfl heven]
    rw [Finset.sum_const_zero, add_zero, Finset.mul_sum]
  calc 2 * ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ (-1) = -1), χ a
      = ∑ χ : DirichletCharacter ℂ q, (χ a - χ (-a)) := hsplit.symm
    _ = (∑ χ : DirichletCharacter ℂ q, χ a)
          - ∑ χ : DirichletCharacter ℂ q, χ (-a) := by
        rw [Finset.sum_sub_distrib]
    _ = (if a = 1 then (q.totient : ℂ) else 0)
          - (if (-a : ZMod q) = 1 then (q.totient : ℂ) else 0) := by
        rw [hS1, hS2]

end ZetaGap
