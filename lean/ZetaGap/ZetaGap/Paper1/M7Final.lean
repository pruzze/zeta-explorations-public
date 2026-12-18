/-
  ZetaGap/Paper1/M7Final.lean -- Theorem 1.1 from the two hypothesis structures.

  `theorem11_of_bounds` (M7Moments) derives `Theorem11` from `ZetaRHBounds`, `LindelofBounds`
  and the conclusion of Lemma lem:scaling; `scalingConclusion_holds` (S4ScalingFinal, M6f)
  proves that conclusion from `ZetaRHBounds`. Composing the two leaves the two structures of
  Titchmarsh §14.2 type as the only inputs beyond the GRH hypothesis inside `Theorem11`.
-/
import ZetaGap.Paper1.M7Moments
import ZetaGap.Paper1.S4ScalingFinal

namespace ZetaGap.Paper1

/-- **Theorem 1.1 from the Titchmarsh-type inputs**: `ZetaRHBounds` (Lemma lem:zetaRH) and
    `LindelofBounds` (the literature part of Lemma lem:lindelof) imply `Theorem11`, that is,
    GRH ⇒ the conclusion of Theorem 1.1. -/
theorem theorem11_of_RHbounds (hZ : ZetaRHBounds) (hL : LindelofBounds) : Theorem11 :=
  theorem11_of_bounds hZ hL fun _θ _P hθ _ hP => scalingConclusion_holds hZ hθ hP.1

/-- The same, as the M3c trust-boundary structure. -/
theorem momentsInput_of_RHbounds (hZ : ZetaRHBounds) (hL : LindelofBounds) : MomentsInput :=
  momentsInput_of_bounds hZ hL fun _θ _P hθ _ hP => scalingConclusion_holds hZ hθ hP.1

end ZetaGap.Paper1
