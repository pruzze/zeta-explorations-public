/-
  ZetaGap/Prelude/RealIrreducible.lean

  Restores, for this project, the irreducibility of definitions that Mathlib
  now hides through the module system instead of `irreducible_def`.

  Up to Mathlib 56a0058 (Lean v4.35.0), the operations of `ℝ` (`Real.add`,
  `Real.mul`, ...), the Bochner integral, `fderiv`, `nhds`, `Asymptotics.IsBigO`,
  `Complex.exp`, `Module.rank` and about 110 other definitions were
  `irreducible_def`s, so `whnf` and `isDefEq` stopped at them instead of
  unfolding, say, `x * y : ℝ` into the Cauchy-sequence quotient underneath. At
  Mathlib b19a33d (Lean v4.37.0) the library has two `irreducible_def`s left;
  the others are `@[no_expose] def`s (those of `ℝ` also `private`) in `module`
  files, whose bodies the module system hides from importers. A file that does
  not itself start with `module` (every file of this project) imports Mathlib
  at the "private" level and sees the bodies, so that `whnf ((2 : ℝ) * 3)`
  reduces to `{ cauchy := ↑2 * ↑3 }` and `rw [← integral_conj]` unfolds the
  Bochner integral. The consequences at the bump to v4.37.0 were deterministic
  timeouts in `whnf`/`isDefEq` and `linarith`/`norm_num` goals about
  `Real.ofCauchy` structures, in files that elaborated instantly before.

  This file marks `[irreducible]` the ten private definitions of `ℝ` and the
  formerly `irreducible_def` definitions of analysis, measure theory, topology
  and linear algebra that this project's import closure uses (the rest of the
  ~120, in category theory, probability, manifolds, `RatFunc`, the continuous
  functional calculus and so on, are not imported here). Reducibility is an
  elaboration hint only: it changes which unfoldings `isDefEq` and `whnf` try,
  never what the kernel accepts, so no statement or proof term depends on it.
  The option `allowUnsafeReducibility` is needed because the declarations are
  defined in other modules (the "hazard" the option names concerns
  `[reducible]`, which affects `simp` and instance indices; `[irreducible]`
  does not). The list is the old `irreducible_def`s, compared mechanically
  between the two Mathlib checkouts on 19 December 2026.

  Imported by every root module of the project (the files whose imports are
  Mathlib's alone), so that it is in scope everywhere; the attribute persists
  to importers. The `open private` command is Batteries'.
  `ZetaGap/Paper1/GRHStatements.lean` (four definitions, no proofs) is the
  one root that does not import it, so that its text stays as copied;
  `ZetaGap/Upstream/FromPNTPlus/EulerMaclaurin.lean` is a `module` file and
  needs nothing (it cannot import a non-module file).
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Batteries.Tactic.OpenPrivate

/-! The arithmetic and order of `ℝ` (`private` in `Mathlib.Basic.Real.Basic`). -/
open private zero one add neg mul inv' lt le sup inf from Mathlib.Basic.Real.Basic

set_option allowUnsafeReducibility true in
attribute [irreducible] zero one add neg mul inv' lt le sup inf

/-! Formerly `irreducible_def`, now `@[no_expose] def` or a plain `def` in a `module` file. -/
set_option allowUnsafeReducibility true in
attribute [irreducible]
  nhds tprod Metric.hausdorffEDist
  Asymptotics.IsBigOWith Asymptotics.IsBigO Asymptotics.IsLittleO
  fderivWithin fderiv tangentConeAt
  Complex.exp
  stdOrthonormalBasis LinearMap.IsSymmetric.eigenvalues LinearMap.IsSymmetric.eigenvectorBasis
  MeasureTheory.toMeasurable MeasureTheory.Measure.map MeasureTheory.Measure.prod
  MeasureTheory.Measure.pi StieltjesFunction.measure
  MeasureTheory.Measure.rnDeriv MeasureTheory.Measure.singularPart
  MeasureTheory.lintegral MeasureTheory.L1.integral MeasureTheory.integral
  Module.rank LinearMap.detAux LinearMap.det
  finprod finsum Polynomial.eval₂
