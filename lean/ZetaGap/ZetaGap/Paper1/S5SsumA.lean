/-
  ZetaGap/Paper1/S5SsumA.lean -- **Lemma lem:Ssum(a)** of paper 1 (milestone M5e), lines
  1563-1573 and 1576-1632 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:

      Assume the Riemann hypothesis. Let C₁ ≥ 1. Uniformly for |ξ|, |η| ≤ C₁/log y,
      S(ξ,η) = (log y)^{−1} ∫_0^1 (ξ log y P(x) + P'(x))(η log y P(x) + P'(x)) dx
               + O_{P,C₁}((log y)^{−2}),
      and the error term is holomorphic in (ξ,η).

  Assembly (S5SsumAPrep.lean, `lemSsum_a_of_parts_ssa`): S as a double Mellin integral
  (S5SsumDouble.lean), the Euler product F = ζ(1+z+w)A/(ζ(1+ξ+z)ζ(1+η+w)) (S5SsumEuler.lean),
  ζ(1+z+w) = 1/(z+w) + ζ_reg(z+w); the 1/(z+w) part gives the main term (S5SsumAP1.lean),
  the ζ_reg part is O((log y)^{−2}) (S5SsumAP2.lean); both by the double line shift
  (S5SsumShift.lean) with A = Afun (`aprops_Afun`). For log y below the level where the
  contour argument applies, trivial bounds.

  Deviations: C₁ is any real number (the paper's C₁ ≥ 1 is not needed); q ≥ 2 (not
  necessarily prime); the holomorphy of the error term is stated in each variable separately
  (`differentiable_Ssum_sub_SsumMain_fst_ssa`, `_snd_ssa`; S and the main term are entire).
-/
import ZetaGap.Paper1.S5SsumAPrep
import ZetaGap.Paper1.S5SsumAP1
import ZetaGap.Paper1.S5SsumAP2

open Complex

namespace ZetaGap.Paper1

/-- **Lemma lem:Ssum(a)** (lines 1564-1569): under `ZetaRHBounds`, for θ > 0, P(0) = 0 and
    C₁ ∈ ℝ there is K with
    ‖S(ξ,η) − (log y)^{−1}∫_0^1 (ξ log y P + P')(η log y P + P')‖ ≤ K/(log y)²
    for all q ≥ 2 and ‖ξ‖, ‖η‖ ≤ C₁/log y (y = q^θ). -/
theorem lemSsum_a (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (C₁ : ℝ) :
    ∃ K : ℝ, ∀ q : ℕ, 2 ≤ q → ∀ ξ η : ℂ,
      ‖ξ‖ ≤ C₁ / Real.log (ylen θ q) → ‖η‖ ≤ C₁ / Real.log (ylen θ q) →
        ‖Ssum θ P q ξ η - SsumMain θ P q ξ η‖ ≤ K / Real.log (ylen θ q) ^ 2 :=
  lemSsum_a_of_parts_ssa hθ hP0 C₁ (lineInt_div_sub_main_sp1 hZ hP0 aprops_Afun C₁)
    (lineInt_zetaReg_le_sp2 hZ hP0 aprops_Afun C₁)

end ZetaGap.Paper1
