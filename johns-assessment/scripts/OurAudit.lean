/-
Independent audit of the two headline theorems of
nic410/dirichlet-critical-zeros (commit 42c1fda), written for this
repository's assessment and not derived from that project's scripts/.

Run from the project's `lean/` directory after `lake build`:
  lake env lean /path/to/OurAudit.lean

Expected: both `example`s elaborate (the theorems have exactly the stated
types, with no hypotheses), and both `#print axioms` list only
propext, Classical.choice, Quot.sound.
-/
import Families
import FamiliesH

-- The headline of Theorem 1.1 has the pinned statement as its type.
example : Families.thmMain_Statement := Families.thmMain
-- The headline of Theorem 1.4(a).
example : Families.Hybrid.thmH_Statement := Families.Hybrid.thmH

#print axioms Families.thmMain
#print axioms Families.Hybrid.thmH

-- The statements, printed from the compiled environment (to compare by eye
-- with the paper's Theorem 1.1 and Theorem 1.4(a)).
set_option pp.unicode.fun true in
#print Families.thmMain_Statement
#print Families.ProportionsAtLeast
#print Families.famSum
#print Families.Weight.omega
#print Families.Ns0chi
#print Families.Nchi
#print Families.zerosI
#print Families.mult
#print Families.Lfun
#print Families.primChars
#print Families.pC
#print Families.Qf
#print Families.FC
#print Families.wSharpFun
#print Families.wSmoothFun
#print Families.Hybrid.thmH_Statement
#print Families.Hybrid.ProportionsAtLeastH

-- A direct consequence in the paper's ratio form, proved here from the
-- headline alone: if it elaborates, the statement is usable as printed.
example (a0 A0 ε : ℝ) (ha : 0 < a0) (hA : a0 < A0) (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ W : Families.Weight,
      W.w = Families.wSharpFun η →
        ∀ ε' : ℝ, 0 < ε' → ∃ Q₀ : ℝ, ∀ Q : ℝ, Q₀ ≤ Q →
          ∀ T ∈ Set.Icc (Real.log Q ^ a0) (Real.log Q ^ A0),
            (Families.pC 1 - ε - ε') * Families.Nfam W Q T ≤ Families.Ns0 W Q T := by
  obtain ⟨η₀, hη₀, h⟩ := Families.thmMain.1 a0 A0 ε ha hA hε
  refine ⟨η₀, hη₀, fun η hη hle W hW ε' hε' => ?_⟩
  obtain ⟨Q₀, hQ⟩ := h η hη hle W (Or.inl hW) ε' hε'
  exact ⟨Q₀, fun Q hQ' T hT => (hQ Q hQ' T hT).1⟩
