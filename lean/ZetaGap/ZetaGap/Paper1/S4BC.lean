/-
  ZetaGap/Paper1/S4BC.lean -- Lemmas lem:B and lem:C of paper 1 (lines 753-776; milestone
  M6a), stated in the paper's own terms.

  Both lemmas were proved at milestone M1 (CharacterSums.lean, as "Lemma 4.1" and
  "Lemma 4.2"), with the conventions of that file: the arguments n, k of the characters are
  residues in ZMod q, χ̄ is the inverse character χ⁻¹, and the right side of Lemma 4.1 is the
  standard additive character e(a/q) at a = n k⁻¹ ∈ ZMod q. This file restates them as the
  paper states them and derives them from the M1 theorems:

  * Lemma lem:B (lines 753-761): n, k are integers with q ∤ k, and k̄ is any integer with
    k k̄ ≡ 1 (mod q); χ̄ is the conjugate character `star χ` (pointwise complex conjugation,
    Mathlib's `MulChar.starComp`), τ(χ̄) = Σ_a χ̄(a) e(a/q) is `gaussSum (star χ)
    ZMod.stdAddChar`, χ̄(k) is `(star χ) k`, and e(x) = e^{2πix} is M1's `e` (line 182). The
    conclusion for q ∤ n is the pair of identities with e(± n k̄/q) as a complex exponential
    of a real argument; for q ∣ n both sums vanish. The modulus q is prime (the paper's
    standing assumption, line 66).
  * Lemma lem:C (lines 769-776): for k ≥ 1 with (k,q) = 1, q q̄ ≡ 1 (mod k) and k k̄ ≡ 1
    (mod q), e(n k̄/q) = e(−n q̄/k) e(n/kq). The paper leaves the condition on k̄ implicit (it
    is the k̄ of Lemma lem:B, line 755); it is an explicit hypothesis here. The paper does not
    say what n is; here n is any integer.

  No junk values: the sums are finite, `e` is an exponential, and every division is by q,
  k ≥ 1 or kq ≥ 1 (q prime).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.CharacterSums

open DirichletCharacter Complex Finset

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- The conjugate character χ̄ = `star χ` is the inverse character (Mathlib's
    `MulChar.star_eq_inv`): the bridge from the paper's χ̄ to M1's χ⁻¹. -/
theorem star_dirichletCharacter_eq_inv (χ : DirichletCharacter ℂ q) : star χ = χ⁻¹ :=
  MulChar.star_eq_inv χ

omit [NeZero q] in
/-- χ̄(k) = conj χ(k): `star χ` is pointwise conjugation. -/
theorem star_dirichletCharacter_apply (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    (star χ) a = starRingEnd ℂ (χ a) :=
  rfl

/-- For q prime, q ∤ k and k k̄ ≡ 1 (mod q): the standard additive character at n k⁻¹ ∈ ZMod q
    is e(n k̄/q). -/
theorem stdAddChar_mul_inv_eq_e (hq : q.Prime) {n k kbar : ℤ} (hk : ¬ (q : ℤ) ∣ k)
    (hkk : k * kbar ≡ 1 [ZMOD q]) (sgn : ℤ) :
    ZMod.stdAddChar ((sgn : ZMod q) * ((n : ZMod q) * (k : ZMod q)⁻¹)) =
      e ((sgn : ℝ) * ((n : ℝ) * (kbar : ℝ)) / q) := by
  have := Fact.mk hq
  have hk0 : (k : ZMod q) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hinv : (k : ZMod q)⁻¹ = (kbar : ZMod q) := by
    have h1 : ((k * kbar : ℤ) : ZMod q) = ((1 : ℤ) : ZMod q) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hkk
    push_cast at h1
    exact inv_eq_of_mul_eq_one_right h1
  rw [hinv, show (sgn : ZMod q) * ((n : ZMod q) * (kbar : ZMod q)) =
      ((sgn * (n * kbar) : ℤ) : ZMod q) by push_cast; ring, ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

/-- **Lemma lem:B, the case q ∤ n** (lines 753-759): for q prime, integers n, k with q ∤ n,
    q ∤ k, and k k̄ ≡ 1 (mod q),
    Σ_{χ≠χ₀} τ(χ̄) χ(n) χ̄(k) = (q−1) e(n k̄/q) + 1 and
    Σ_{χ≠χ₀} τ(χ̄) χ(n) χ̄(k) χ(−1) = (q−1) e(−n k̄/q) + 1. -/
theorem lemB_of_not_dvd (hq : q.Prime) {n k kbar : ℤ} (hn : ¬ (q : ℤ) ∣ n)
    (hk : ¬ (q : ℤ) ∣ k) (hkk : k * kbar ≡ 1 [ZMOD q]) :
    ∑ χ ∈ nonprincipal q,
        gaussSum (star χ) ZMod.stdAddChar * χ (n : ZMod q) * (star χ) (k : ZMod q) =
      ((q : ℂ) - 1) * e ((n : ℝ) * (kbar : ℝ) / q) + 1 ∧
    ∑ χ ∈ nonprincipal q,
        gaussSum (star χ) ZMod.stdAddChar * χ (n : ZMod q) * (star χ) (k : ZMod q) * χ (-1) =
      ((q : ℂ) - 1) * e (-((n : ℝ) * (kbar : ℝ)) / q) + 1 := by
  have hn0 : (n : ZMod q) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hk0 : (k : ZMod q) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp_rw [star_dirichletCharacter_eq_inv]
  constructor
  · rw [sum_gaussSum_mul hq hn0 hk0]
    have := stdAddChar_mul_inv_eq_e hq (n := n) hk hkk 1
    simp only [Int.cast_one, one_mul] at this
    rw [this]
  · rw [sum_gaussSum_mul_neg hq hn0 hk0]
    have := stdAddChar_mul_inv_eq_e hq (n := n) hk hkk (-1)
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at this
    rw [this]

/-- **Lemma lem:B, the case q ∣ n** (line 760): both sums vanish (χ(n) = χ(0) = 0). -/
theorem lemB_of_dvd (hq : q.Prime) {n : ℤ} (hn : (q : ℤ) ∣ n) (k : ℤ) :
    ∑ χ ∈ nonprincipal q,
        gaussSum (star χ) ZMod.stdAddChar * χ (n : ZMod q) * (star χ) (k : ZMod q) = 0 ∧
    ∑ χ ∈ nonprincipal q,
        gaussSum (star χ) ZMod.stdAddChar * χ (n : ZMod q) * (star χ) (k : ZMod q) * χ (-1) =
      0 := by
  have hn0 : (n : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
  simp_rw [star_dirichletCharacter_eq_inv, hn0]
  exact sum_gaussSum_mul_zero hq (k : ZMod q)

/-- **Lemma lem:B** (lines 753-761), both cases in one statement: for q prime, integers n, k
    with q ∤ k and k k̄ ≡ 1 (mod q), the two sums are (q−1) e(± n k̄/q) + 1 if q ∤ n, and both
    vanish if q ∣ n. -/
theorem lemB (hq : q.Prime) {n k kbar : ℤ} (hk : ¬ (q : ℤ) ∣ k) (hkk : k * kbar ≡ 1 [ZMOD q]) :
    (¬ (q : ℤ) ∣ n →
      ∑ χ ∈ nonprincipal q,
          gaussSum (star χ) ZMod.stdAddChar * χ (n : ZMod q) * (star χ) (k : ZMod q) =
        ((q : ℂ) - 1) * e ((n : ℝ) * (kbar : ℝ) / q) + 1 ∧
      ∑ χ ∈ nonprincipal q,
          gaussSum (star χ) ZMod.stdAddChar * χ (n : ZMod q) * (star χ) (k : ZMod q) * χ (-1) =
        ((q : ℂ) - 1) * e (-((n : ℝ) * (kbar : ℝ)) / q) + 1) ∧
    ((q : ℤ) ∣ n →
      ∑ χ ∈ nonprincipal q,
          gaussSum (star χ) ZMod.stdAddChar * χ (n : ZMod q) * (star χ) (k : ZMod q) = 0 ∧
      ∑ χ ∈ nonprincipal q,
          gaussSum (star χ) ZMod.stdAddChar * χ (n : ZMod q) * (star χ) (k : ZMod q) * χ (-1) =
        0) :=
  ⟨fun hn => lemB_of_not_dvd hq hn hk hkk, fun hn => lemB_of_dvd hq hn k⟩

omit [NeZero q] in
/-- **Lemma lem:C** (lines 769-776): for q prime, k ≥ 1 with (k,q) = 1, q q̄ ≡ 1 (mod k) and
    k k̄ ≡ 1 (mod q) (the k̄ of Lemma lem:B), and every integer n,
    e(n k̄/q) = e(−n q̄/k) e(n/kq). This is M1's `e_mul_inv_eq` with the primality of q in
    place of 0 < q. -/
theorem lemC (hq : q.Prime) {k : ℕ} (hk : 1 ≤ k) (hcop : Nat.Coprime k q) {n kbar qbar : ℤ}
    (hkk : (k : ℤ) * kbar ≡ 1 [ZMOD q]) (hqq : (q : ℤ) * qbar ≡ 1 [ZMOD k]) :
    e ((n : ℝ) * (kbar : ℝ) / q) =
      e (-(n : ℝ) * (qbar : ℝ) / k) * e ((n : ℝ) / ((k : ℝ) * q)) :=
  e_mul_inv_eq (n := n) hk hq.pos hcop hkk hqq

end ZetaGap.Paper1
