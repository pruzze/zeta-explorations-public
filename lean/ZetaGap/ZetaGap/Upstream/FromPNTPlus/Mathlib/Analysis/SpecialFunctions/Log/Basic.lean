/-
Vendored from https://github.com/anthropics/zeta-23-lean
at tag v1.0 (commit 3635e74826a4c1fcece7d1cd2b6fa75e43a00510), file Zeta23/FromPNTPlus/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean.
Copyright the PrimeNumberTheoremAnd contributors, modified 2026 by
Anthropic, PBC (see the ported-from header below for the full chain);
Apache License 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
See the NOTICE file at the root of this repository.
Local modifications: module imports renamed from `Zeta23.*` to `ZetaGap.Upstream.*`;
no other changes besides this header.
Modified 2026-12 for Lean v4.37.0 / Mathlib b19a33d (proof-level changes only: proof repairs, renames of deprecated names, the import of ZetaGap.Prelude.RealIrreducible; no statement changed).
-/
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 10e1218932db7e2432aa5881d750acb819e91f19, file
PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint
tooling (import Architect, blueprint_comment blocks, @[blueprint ...] attributes),
redirected intra-project imports to Zeta23.FromPNTPlus.*.  Mathematical content unchanged.
Modified 2026 by Anthropic PBC.
-/
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import ZetaGap.Prelude.RealIrreducible

open Filter Real

/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith
