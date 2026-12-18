/-
  ZetaGap/Paper1/GRHBridge.lean

  The three forms in which paper 1 uses its hypothesis (lines 88-94 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`):

    "The hypothesis is used in three forms: for the characters modulo q,
    that every zero is 1/2 + iγ with γ real (Lemma 7.3 and the proof of
    Theorem 7.6); for the primitive characters ψ of conductor K with
    1 < K ≤ q^θ, that L(s,ψ) ≠ 0 for Re s > 1/2 (Section 4.4); and the
    Riemann hypothesis (Sections 4.5 and 5)."

  Each is defined as a Prop and derived, with complete proofs, from the statement
  `DirichletLZerosOnLine` of the Lean development (the form Remark 9.1
  cites), using Mathlib's `LFunction_ne_zero_of_one_le_re` (no zeros on
  Re s ≥ 1 for χ ≠ 1 or s ≠ 1) and `LFunction_modOne_eq` (L(s,1) = ζ(s)
  for the character mod 1). The study's remark that the half-plane form
  `DirichletLNonvanishingRightOfHalf` alone would also suffice needs the
  functional equation (zeros at s and 1 − s̄); that direction is not
  formalized here, since the paper cites the on-the-line form.

  `dirichletLZerosOnLine_of_primitive` and `dirichletLZerosOnLine_iff_primitive` (added after
  the top-level statement review, 17 December 2026): `DirichletLZerosOnLine`, which quantifies
  over every character including the imprimitive and principal ones, is equivalent to
  `PrimitiveDirichletLZerosOnLine`, GRH for primitive characters (the Euler factors of an
  imprimitive character vanish only on Re s = 0). So the hypothesis of `Theorem11` is exactly
  GRH as usually stated.
-/
import ZetaGap.Paper1.GRHStatements

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-- Form (1), lines 88-91: "for the characters modulo q, that every zero is
    1/2 + iγ with γ real" — every zero of L(s,χ) in the open strip, for
    every character χ mod q, has real part 1/2 (zeros outside the strip are
    not "the zeros" of the paper, line 69-70). -/
def ZerosOnLineMod (q : ℕ) [NeZero q] : Prop :=
  ∀ (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → LFunction χ s = 0 → s.re = 1 / 2

/-- Form (2), lines 91-93: "for the primitive characters ψ of conductor K
    with 1 < K ≤ q^θ, that L(s,ψ) ≠ 0 for Re s > 1/2" — stated for one
    conductor K > 1; the range K ≤ q^θ is imposed where it is used. -/
def NonvanishingRightOfHalfPrimitive (K : ℕ) [NeZero K] : Prop :=
  ∀ ψ : DirichletCharacter ℂ K, ψ.IsPrimitive →
    ∀ s : ℂ, 1 / 2 < s.re → LFunction ψ s ≠ 0

/-- Form (3), lines 93-94: "the Riemann hypothesis" — every zero of ζ in
    the open strip has real part 1/2. (Section 4.5 uses it as the
    holomorphy of 1/ζ on Re s > 1/2, `riemannZeta_ne_zero_of_half_lt_re`
    below; Section 5 likewise.) -/
def RiemannHypothesisStrip : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

/-! ## The bridge -/

/-- Form (1) from the hypothesis: a direct instance (N := q). -/
theorem zerosOnLineMod_of_grh (h : DirichletLZerosOnLine) (q : ℕ) [NeZero q] :
    ZerosOnLineMod q :=
  fun χ s h0 h1 hz => h q χ s h0 h1 hz

/-- Form (2) from the hypothesis: for Re s < 1 a zero would lie on the
    line, contradicting Re s > 1/2; for Re s ≥ 1 Mathlib's
    `LFunction_ne_zero_of_one_le_re` applies, since a primitive character
    of conductor K > 1 is not the trivial character. -/
theorem nonvanishingRightOfHalfPrimitive_of_grh (h : DirichletLZerosOnLine)
    (K : ℕ) [NeZero K] (hK : 1 < K) : NonvanishingRightOfHalfPrimitive K := by
  intro ψ hψ s hs hzero
  have hψ1 : ψ ≠ 1 := by
    intro h1
    have : ψ.conductor = 1 := by rw [h1, conductor_one]
    rw [hψ] at this
    omega
  rcases lt_or_ge s.re 1 with hlt | hge
  · have := h K ψ s (by linarith) hlt hzero
    linarith
  · exact LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) hge hzero

/-- Form (3) from the hypothesis: the character mod 1 has L-function ζ
    (`LFunction_modOne_eq`). -/
theorem riemannHypothesisStrip_of_grh (h : DirichletLZerosOnLine) :
    RiemannHypothesisStrip := by
  intro s h0 h1 hz
  have := h 1 (1 : DirichletCharacter ℂ 1) s h0 h1
  rw [LFunction_modOne_eq] at this
  exact this hz

/-- The form in which Section 4.5 uses the Riemann hypothesis: ζ(s) ≠ 0 for
    Re s > 1/2 (1/ζ holomorphic on Re s > 1/2 away from s = 1, line 1316);
    for Re s ≥ 1 this is Mathlib's `riemannZeta_ne_zero_of_one_le_re`. -/
theorem riemannZeta_ne_zero_of_half_lt_re (h : RiemannHypothesisStrip) {s : ℂ}
    (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  intro hz
  rcases lt_or_ge s.re 1 with hlt | hge
  · have := h s (by linarith) hlt hz
    linarith
  · exact riemannZeta_ne_zero_of_one_le_re hge hz

/-- The half-plane form of grh-lean gives form (2) directly (recorded for
    the capstone; forms (1) and (3) from it would need the functional
    equation for the zeros with Re s < 1/2 and are not derived here). -/
theorem nonvanishingRightOfHalfPrimitive_of_nonvanishing
    (h : DirichletLNonvanishingRightOfHalf) (K : ℕ) [NeZero K] (hK : 1 < K) :
    NonvanishingRightOfHalfPrimitive K := by
  intro ψ hψ s hs
  have hψ1 : ψ ≠ 1 := by
    intro h1
    have : ψ.conductor = 1 := by rw [h1, conductor_one]
    rw [hψ] at this
    omega
  exact h K ψ s hs (Or.inl hψ1)

/-! ## GRH for primitive characters suffices -/

/-- **The hypothesis is GRH for primitive characters.** `DirichletLZerosOnLine`
    (every zero in the open strip 0 < Re s < 1 of every L(s,χ), χ any character of
    any modulus N ≥ 1, lies on Re s = 1/2) follows from
    `PrimitiveDirichletLZerosOnLine` (the same for primitive χ only; the character
    mod 1 is primitive, so this contains the Riemann hypothesis). For χ mod N
    induced from its primitive character ψ mod conductor(χ), Mathlib's
    `LFunction_changeLevel` gives L(s,χ) = L(s,ψ)·∏_{p ∣ N} (1 − ψ(p)p^{−s}) for
    s ≠ 1, and each Euler factor is non-zero for Re s > 0, since |ψ(p)| ≤ 1 and
    |p^{−s}| = p^{−Re s} < 1 for p ≥ 2. So a zero of L(s,χ) in the strip is a zero
    of L(s,ψ). Proof from the top-level statement review
    (PAPER1-TOP-HOSTILE-FABLE.md, documentation point D2). -/
theorem dirichletLZerosOnLine_of_primitive (h : PrimitiveDirichletLZerosOnLine) :
    DirichletLZerosOnLine := by
  intro N _ χ s h0 h1 hz
  have : NeZero χ.conductor := ⟨conductor_ne_zero χ⟩
  have hs1 : s ≠ 1 := fun e => by simp [e] at h1
  have hfac := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (Or.inr hs1)
  rw [changeLevel_primitiveCharacter] at hfac
  rw [hfac] at hz
  rcases mul_eq_zero.mp hz with hz | hz
  · exact h χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s h0 h1 hz
  · exfalso
    obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.mp hz
    have hp1 : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
    have h1' : χ.primitiveCharacter p * (p : ℂ) ^ (-s) = 1 := by linear_combination -hp0
    have hn : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ = 1 := by rw [h1', norm_one]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)] at hn
    have hψ : ‖χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one _ _
    have hp1' : (1 : ℝ) < p := by exact_mod_cast hp1
    have hre : (-s).re < 0 := by simp [h0]
    have hlt : (p : ℝ) ^ (-s).re < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1' hre
    have hpos : 0 < (p : ℝ) ^ (-s).re := Real.rpow_pos_of_pos (by linarith) _
    have := mul_le_mul_of_nonneg_right hψ hpos.le
    linarith

/-- `DirichletLZerosOnLine` is equivalent to GRH for primitive characters: the
    hypothesis of `Theorem11` asks exactly GRH as it is usually stated (primitive
    characters, the Riemann hypothesis included as the character mod 1) and
    nothing more. The forward direction is specialisation. -/
theorem dirichletLZerosOnLine_iff_primitive :
    DirichletLZerosOnLine ↔ PrimitiveDirichletLZerosOnLine :=
  ⟨fun h N _ χ _ s h0 h1 hz => h N χ s h0 h1 hz, dirichletLZerosOnLine_of_primitive⟩

end ZetaGap.Paper1
