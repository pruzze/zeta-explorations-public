/-
Theorem 1.1 of paper 1 without hypotheses.

`ZetaGap.Paper1.theorem11_M8 : Theorem11` proves Theorem 1.1 from
`ZetaGap.Paper1.DirichletLZerosOnLine` (GRH for Dirichlet L-functions, in the
wording of the GRH proof's `Statements.lean`, copied verbatim). The Lean
community's maintained edition of that proof
(github.com/leanprover-community/riemann-hypothesis, Apache-2.0, commit
7debf309, the readable edition of lsernau/grh-lean commit 72fead10; the proof
is Levent Alpöge's, with Claude; until 18 December 2026 this project required
grh-lean's compact edition at 72fead10 instead) proves its own top-level copy
of the same Prop as `LFunction_eq_zero_re`. The two Props have byte-identical
defining text over the same Mathlib commit (b19a33db), so the term below
type-checks by unfolding both definitions; `Statements.lean` is a `module`
file whose definitions are `@[expose]`d, so the unfolding is available here.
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
