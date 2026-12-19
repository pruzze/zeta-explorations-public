/-
  ZetaGap/Paper1/GRHStatements.lean

  The hypothesis of paper 1 (`after-grh/paper1-arxiv/cgg-family-arxiv.tex`,
  Theorem 1.1 and Remark 9.1): the Prop-valued statements of the Lean 4
  proof of the generalised Riemann hypothesis, as Alpöge's development
  states them.

  Copied from https://github.com/lsernau/grh-lean, commit 72fead10
  (Luke Sernau, 25 November 2026), file `grh-compact/src/Statements.lean`.
  Copyright 2026 Anthropic, PBC; Apache License, Version 2.0
  (http://www.apache.org/licenses/LICENSE-2.0). See the NOTICE file at the
  root of this repository. grh-lean's NOTICE states that it "is a rewriting
  of Levent Alpöge's Lean proof" and that "src/Statements.lean ... [is]
  taken from that proof unchanged": the statements are Alpöge's, and this
  copy was taken from grh-lean, which distributes them under Apache 2.0.
  The file is byte-identical to `src/Statements.lean` of the original
  archive (https://alpo.ge/lean.tar.gz.part01-14).

  Local modifications: the four definitions are enclosed in
  `namespace ZetaGap.Paper1` (so that a capstone file importing both this
  module and grh-lean's `Statements` has no name clash), and this header
  and the section comments were added. The text of each `def` is unchanged,
  so each is definitionally equal to its original: a capstone on grh-lean
  can prove `ZetaGap.Paper1.DirichletLZerosOnLine` by
  `LFunction_eq_zero_re` without unfolding anything by hand.

  Since 17 December 2026 this project sits on the pins of the Lean proof of
  GRH (first grh-lean's, Lean v4.35.0 / Mathlib 56a00585; since 19 December
  2026 those of leanprover-community/riemann-hypothesis at commit 7debf309,
  Lean v4.37.0 / Mathlib b19a33db, whose `src/Statements.lean` has the same
  four definitions, byte-identical), and `../Unconditional` type-checks this
  copy against the original (`Unconditional.dirichletLZerosOnLine :=
  LFunction_eq_zero_re`).
-/
import Mathlib

namespace ZetaGap.Paper1

/-! The theorems of grh-lean's `Main.lean` proving these statements are
`riemannZeta_eq_zero_re : RiemannZetaZerosOnLine`,
`LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf`,
`LFunction_eq_zero_re : DirichletLZerosOnLine` (the theorem cited in
Remark 9.1 of the paper) and
`LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine`.
The fifth theorem, `riemannHypothesis : RiemannHypothesis`, uses Mathlib's
own `RiemannHypothesis` and needs no copy. -/

def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

end ZetaGap.Paper1
