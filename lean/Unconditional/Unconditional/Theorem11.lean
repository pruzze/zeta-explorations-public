/-
Theorem 1.1 of paper 1 without hypotheses.

`ZetaGap.Paper1.theorem11_M8 : Theorem11` proves Theorem 1.1 from
`ZetaGap.Paper1.DirichletLZerosOnLine` (GRH for Dirichlet L-functions, in the
wording of grh-lean's `Statements.lean`, copied verbatim). grh-lean's compact
edition (github.com/lsernau/grh-lean, subdirectory grh-compact, Apache-2.0,
commit 72fead10; the proof is Levent Alpöge's, with Claude) proves its own
top-level copy of the same Prop as `LFunction_eq_zero_re`. The two Props have
byte-identical defining text over the same Mathlib commit (56a0058), so the
term below type-checks by unfolding both definitions.
-/
import ZetaGap
import Main

namespace Unconditional

/-- grh-lean's GRH statement is our hypothesis `DirichletLZerosOnLine`. -/
theorem dirichletLZerosOnLine : ZetaGap.Paper1.DirichletLZerosOnLine :=
  LFunction_eq_zero_re

/-- Theorem 1.1 of paper 1, unconditionally. -/
theorem theorem11 : ZetaGap.Paper1.Theorem11Conclusion :=
  ZetaGap.Paper1.theorem11_M8 dirichletLZerosOnLine

end Unconditional
