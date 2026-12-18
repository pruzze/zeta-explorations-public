/-
  ZetaGap/Paper1/M8Final.lean -- Theorem 1.1 of paper 1 with no hypothesis structure
  (milestone M8).

  `theorem11_of_RHbounds : ZetaRHBounds → LindelofBounds → Theorem11` (M7Final) has both
  inputs discharged in M8: `zetaRHBounds_of_GRH` (M8Zeta.lean; GRH contains RH for ζ through
  the character modulo 1) and `lindelofBounds_holds` (M8Lindelof.lean; unconditional, since
  the nonvanishing of L(s,ψ) on Re s > 1/2 is part of each clause of `LindelofBounds`).
  `Theorem11` is `DirichletLZerosOnLine → Theorem11Conclusion` (Statement.lean), so
  `theorem11_M8` is the statement "GRH implies the conclusion of Theorem 1.1".
  `momentsInput_holds` (added after the statement reviews, 17 December 2026) records that the
  M3c structure `MomentsInput` is provable with no hypothesis.
-/
import ZetaGap.Paper1.M7Final
import ZetaGap.Paper1.M8Zeta

namespace ZetaGap.Paper1

/-- **Theorem 1.1** (GRH ⇒ the conclusion of Theorem 1.1), with no hypothesis structure. -/
theorem theorem11_M8 : Theorem11 := fun h =>
  theorem11_of_RHbounds (zetaRHBounds_of_GRH h) lindelofBounds_holds h

/-- The same, as the M3c trust-boundary structure, from GRH. The hypothesis is not needed:
    `momentsInput_holds` below proves `MomentsInput` outright. -/
theorem momentsInput_of_GRH_M8 (h : DirichletLZerosOnLine) : MomentsInput :=
  momentsInput_of_RHbounds (zetaRHBounds_of_GRH h) lindelofBounds_holds

/-- **The M3c trust-boundary structure is a theorem**: `MomentsInput` holds with no
    hypothesis. Its single field assumes `RiemannHypothesisStrip` among its hypotheses. If RH
    in the strip holds, M7Final with `zetaRHBounds_of_RHStrip_M8` and `lindelofBounds_holds`
    gives the field; if it fails, every instance of the field is vacuous. (Observed in the
    Opus statement review of M8, PAPER1-G-HOSTILE-OPUS.md, and checked in Lean in
    REVIEW-COMPARISON-OPUS-FABLE.md.) Classical case split; `theorem11_M8` does not use it. -/
theorem momentsInput_holds : MomentsInput := by
  by_cases h : RiemannHypothesisStrip
  · exact momentsInput_of_RHbounds (zetaRHBounds_of_RHStrip_M8 h) lindelofBounds_holds
  · refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ => ⟨0, ?_⟩⟩
    intro q _ _ _ _ hR
    exact absurd hR h

end ZetaGap.Paper1
