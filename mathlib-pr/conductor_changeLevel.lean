/-
OBSOLETE (2026-08-15) — DO NOT SUBMIT. See README.md in this directory.

This lemma is already in Mathlib, more generally and without the
primitivity hypothesis, as

  DirichletCharacter.conductor_changeLevel {m : ℕ} [NeZero m] (hm : n ∣ m) :
      (changeLevel hm χ).conductor = χ.conductor

added by mathlib4#38339 (Xavier Roblot, merged 2026-06-08) in exactly the
target file and position named below. It is present in this project's own
pinned Mathlib (v4.33.0-rc2). Our statement is the one-line corollary

  rw [conductor_changeLevel, hψ]

since `IsPrimitive` unfolds to `ψ.conductor = c`. Everything below is kept
only as a record of the original (redundant) work.

-- ORIGINAL NOTES (superseded) --

Mathlib PR candidate: conductor invariance under induction.
Extracted from zeta-explorations/lean/ZetaGap/ZetaGap/FamilyTheorem.lean
(proved 2026-08-13). Target file:
Mathlib/NumberTheory/DirichletCharacter/Basic.lean, after
`mem_conductorSet_iff_conductor_dvd`.

Statement: for ψ primitive mod c and c ∣ q (q ≠ 0), the induced
character `changeLevel hcq ψ` mod q has conductor exactly c.

Proof: ≤ via membership of c in the conductor set; ≥ by factoring the
induced character through its own conductor e ∣ c, pulling back along
`changeLevel_injective`, and using primitivity of ψ at level c.

Mathlib style notes for the PR:
- rename to `conductor_changeLevel_of_isPrimitive` or (per reviewer
  taste) `IsPrimitive.conductor_changeLevel`
- generalize ℂ to an arbitrary `CommMonoidWithZero R` with the same
  hypotheses as the surrounding file (nothing ℂ-specific is used)
- the [NeZero q] hypothesis is necessary (q = 0 degenerates)

-- Proof as verified in our repo (compiles against Mathlib
-- toolchain leanprover/lean4:v4.33.0-rc2):

theorem conductor_changeLevel_of_isPrimitive {q : ℕ} [NeZero q] {c : ℕ}
    (hcq : c ∣ q) (ψ : DirichletCharacter ℂ c) (hψ : ψ.IsPrimitive) :
    (changeLevel hcq ψ).conductor = c := by
  have hc : NeZero c := ⟨fun h0 => (NeZero.ne q) (by
    subst h0; exact Nat.eq_zero_of_zero_dvd hcq)⟩
  have hmem : c ∈ (changeLevel hcq ψ).conductorSet := ⟨hcq, ψ, rfl⟩
  have hle : (changeLevel hcq ψ).conductor ∣ c :=
    conductor_dvd_of_mem_conductorSet _ hmem
  set e := (changeLevel hcq ψ).conductor with he
  have heq : c ∣ e := by
    have hfac := changeLevel_primitiveCharacter (changeLevel hcq ψ)
    have h1 : changeLevel hcq (changeLevel hle
        ((changeLevel hcq ψ).primitiveCharacter))
        = changeLevel hcq ψ := by
      rw [← changeLevel_trans _ hle hcq]
      exact hfac
    have h2 : ψ = changeLevel hle ((changeLevel hcq ψ).primitiveCharacter) :=
      changeLevel_injective hcq h1.symm
    have hmem2 : e ∈ ψ.conductorSet :=
      ⟨hle, (changeLevel hcq ψ).primitiveCharacter, h2⟩
    have := conductor_dvd_of_mem_conductorSet ψ hmem2
    rwa [hψ] at this
  exact Nat.dvd_antisymm hle heq
