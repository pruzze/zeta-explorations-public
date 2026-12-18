/-
  ZetaGap/Paper1/ZetaRH.lean -- Lemma lem:zetaRH of paper 1 (lines 1082-1100 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`) as a hypothesis structure
  (milestone M5b). Section-neutral: it imports no Section 4 or Section 5 file,
  so that both sections can import it.

  The lemma (lines 1082-1091):

    Assume the Riemann hypothesis and let 0 < ε ≤ 1/16. For σ ≥ 1/2+ε and
    |t| ≥ 2, |ζ(s)|^{±1} ≤ C(ε)(|t|+3)^ε; for σ ≥ 1/2+2ε and |t| ≥ 2,
    |ζ^{(j)}(s)| and |(1/ζ)^{(j)}(s)| (j ≤ 3) are at most C(ε)(|t|+3)^ε and
    |(ζ'/ζ)(s)| is at most C(ε)(|t|+3)^{2ε}; the same functions are bounded by
    C(ε) on {1/2+2ε ≤ σ ≤ 2, |t| ≤ 2, |s−1| ≥ 1/4}, and 1/ζ is bounded on
    {σ ≥ 1/2+ε, |t| ≤ 2}.

  Its proof (lines 1093-1098) cites Titchmarsh, The Theory of the Riemann
  Zeta-Function, §14.2, Theorem 14.2 and (14.2.5)-(14.2.6), with the
  derivatives from Cauchy's formula, and continuity for the bounded region.
  This is literature input conditional on RH; it is carried as the fields of
  `ZetaRHBounds` below and is not proved in this file. (Milestone M8 proves it:
  `zetaRHBounds_of_GRH`, `zetaRHBounds_of_riemannHypothesis_M8` in M8Zeta.lean.)

  How the Riemann hypothesis enters. The paper assumes RH for ζ. In Lean the
  hypothesis is Mathlib's `RiemannHypothesis` (equivalently, for the zeros in
  the open strip, the project's `RiemannHypothesisStrip`, GRHBridge.lean,
  which follows from `DirichletLZerosOnLine` by `riemannHypothesisStrip_of_grh`;
  grh-lean proves Mathlib's `RiemannHypothesis` as `riemannHypothesis`). Every
  consumer of Lemma lem:zetaRH in Sections 4 and 5 takes `(hZ : ZetaRHBounds)` as
  an explicit hypothesis. The step RH ⇒ `ZetaRHBounds` (Titchmarsh's theorem) is
  proved in milestone M8 (M8Zeta.lean): `zetaRHBounds_of_RHStrip_M8`,
  `zetaRHBounds_of_GRH` (the route of `theorem11_M8`) and
  `zetaRHBounds_of_riemannHypothesis_M8`. Conversely `ZetaRHBounds` implies
  `RiemannHypothesisStrip` (zeros with Re s > 1/2 by `ZetaRHBounds.riemannZeta_ne_zero`
  below, zeros with Re s < 1/2 by the functional equation `riemannZeta_one_sub`;
  checked in scratch in the statement review of M8, 17 December 2026, not stated
  here), so the structure is equivalent to RH in the strip.

  Junk values and how the statement avoids them.
  * `riemannZeta 1` is a junk finite value in Mathlib (ζ has a pole there).
    Every region below excludes s = 1: the regions with |t| ≥ 2 trivially,
    the compact region by |s − 1| ≥ 1/4, and the region of the last clause
    by the explicit hypothesis s ≠ 1 (the paper's 1/ζ is the holomorphic
    function with value 0 at s = 1; Mathlib's `(riemannZeta 1)⁻¹` is the
    inverse of the junk value, so the clause is stated off s = 1).
  * `x⁻¹ = 0` at x = 0 in Lean. Wherever 1/ζ or ζ'/ζ is bounded, the field
    also asserts `riemannZeta s ≠ 0`, so that a bound for `(riemannZeta s)⁻¹`
    or `deriv riemannZeta s / riemannZeta s` is never satisfied by a junk 0.
  * `iteratedDeriv j f s` is the genuine j-th complex derivative when f is
    holomorphic on a neighbourhood of s. ζ is holomorphic on ℂ ∖ {1}
    (`differentiableAt_riemannZeta`), and under RH 1/ζ is holomorphic on
    {Re s > 1/2} ∖ {1}; every region below lies in that open set, so the
    derivatives in the fields are the paper's.

  Uniformity: one constant C(ε) for each ε ∈ (0, 1/16], depending on ε only,
  as in the paper; each field has its own existential C (equivalent to one
  common C, the maximum).

  Truth of the fields under RH (so that the structure is not vacuous): this
  is the content of Titchmarsh §14.2 (|ζ(s)|^{±1} = exp(o(log t)) uniformly
  in σ ≥ 1/2+ε under RH), Cauchy's formula on discs of radius ε, and the
  continuity of ζ^{(j)}, (1/ζ)^{(j)}, ζ'/ζ on compact subsets of
  {Re s > 1/2} ∖ {1} where ζ has no zero (RH; for Re s ≥ 1,
  `riemannZeta_ne_zero_of_one_le_re`); on Re s ≥ 2, |1/ζ| ≤ ζ(2).
-/
import ZetaGap.Paper1.GRHBridge

open Complex

namespace ZetaGap.Paper1

/-- **Lemma lem:zetaRH** (lines 1082-1091) as hypotheses: the consequences of the
    Riemann hypothesis for ζ (Titchmarsh §14.2) used in Sections 4 and 5. Not
    proved in this file; proved from RH in M8Zeta.lean (`zetaRHBounds_of_RHStrip_M8`,
    `zetaRHBounds_of_GRH`); see the file header for the relation to `RiemannHypothesis`.
    `s.re` is σ, `s.im` is t. -/
structure ZetaRHBounds : Prop where
  /-- For σ ≥ 1/2+ε and |t| ≥ 2: ζ(s) ≠ 0 and |ζ(s)|^{±1} ≤ C(ε)(|t|+3)^ε
      (lines 1084-1085). -/
  zeta_pm : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ C : ℝ, ∀ s : ℂ,
    1 / 2 + ε ≤ s.re → 2 ≤ |s.im| →
      riemannZeta s ≠ 0 ∧
      ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ ε ∧
      ‖(riemannZeta s)⁻¹‖ ≤ C * (|s.im| + 3) ^ ε
  /-- For σ ≥ 1/2+2ε, |t| ≥ 2 and j ≤ 3: |ζ^{(j)}(s)| ≤ C(ε)(|t|+3)^ε and
      |(1/ζ)^{(j)}(s)| ≤ C(ε)(|t|+3)^ε (lines 1085-1087). -/
  deriv_bounds : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ C : ℝ, ∀ s : ℂ,
    1 / 2 + 2 * ε ≤ s.re → 2 ≤ |s.im| → ∀ j : ℕ, j ≤ 3 →
      ‖iteratedDeriv j riemannZeta s‖ ≤ C * (|s.im| + 3) ^ ε ∧
      ‖iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s‖ ≤ C * (|s.im| + 3) ^ ε
  /-- For σ ≥ 1/2+2ε and |t| ≥ 2: ζ(s) ≠ 0 and |(ζ'/ζ)(s)| ≤ C(ε)(|t|+3)^{2ε}
      (lines 1087-1088). -/
  logDeriv_bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ C : ℝ, ∀ s : ℂ,
    1 / 2 + 2 * ε ≤ s.re → 2 ≤ |s.im| →
      riemannZeta s ≠ 0 ∧
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * (|s.im| + 3) ^ (2 * ε)
  /-- "The same functions are bounded by C(ε) on {1/2+2ε ≤ σ ≤ 2, |t| ≤ 2,
      |s−1| ≥ 1/4}" (lines 1088-1090): ζ ≠ 0 there, and ζ^{(j)}, (1/ζ)^{(j)}
      (j ≤ 3, so j = 0 includes ζ and 1/ζ themselves) and ζ'/ζ are bounded by C(ε). -/
  compact_bounds : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ C : ℝ, ∀ s : ℂ,
    1 / 2 + 2 * ε ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 → 1 / 4 ≤ ‖s - 1‖ →
      riemannZeta s ≠ 0 ∧
      (∀ j : ℕ, j ≤ 3 →
        ‖iteratedDeriv j riemannZeta s‖ ≤ C ∧
        ‖iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s‖ ≤ C) ∧
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C
  /-- "1/ζ is bounded on {σ ≥ 1/2+ε, |t| ≤ 2}" (lines 1090-1091), stated off
      the pole s = 1 (see the header): ζ(s) ≠ 0 and |1/ζ(s)| ≤ C(ε). -/
  inv_bounded_low : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ C : ℝ, ∀ s : ℂ,
    1 / 2 + ε ≤ s.re → |s.im| ≤ 2 → s ≠ 1 →
      riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ C

/-- The nonvanishing contained in `ZetaRHBounds`: ζ(s) ≠ 0 for Re s > 1/2, s ≠ 1
    (any such s lies in the region of `zeta_pm` or of `inv_bounded_low` for a
    suitable ε ≤ 1/16). A sanity check that the structure carries RH on the
    half-plane Re s > 1/2. -/
theorem ZetaRHBounds.riemannZeta_ne_zero (hZ : ZetaRHBounds) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  set ε : ℝ := min (1 / 16) (s.re - 1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε ≤ 1 / 16 := min_le_left _ _
  have hεs : 1 / 2 + ε ≤ s.re := by have := min_le_right (1 / 16 : ℝ) (s.re - 1 / 2); linarith
  rcases le_or_gt 2 |s.im| with h2 | h2
  · obtain ⟨C, hC⟩ := hZ.zeta_pm ε hε0 hε1
    exact (hC s hεs h2).1
  · obtain ⟨C, hC⟩ := hZ.inv_bounded_low ε hε0 hε1
    exact (hC s hεs h2.le hs1).1

end ZetaGap.Paper1
