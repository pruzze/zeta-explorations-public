/-
  ZetaGap/Paper1/S4ScalingFinal.lean -- Lemma lem:scaling of paper 1 (lines 1289-1295) proved
  under RH (`scalingConclusion_holds`: `ScalingConclusion θ P` from `ZetaRHBounds`, θ > 0,
  P(0) = 0) and Theorem thm:principal (lines 1421-1432) carrying only `ZetaRHBounds`
  (`thmPrincipal_RH`); milestone M6f.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingMain2

open Complex

namespace ZetaGap.Paper1

/-! ## Lemma lem:scaling and Theorem thm:principal under RH alone -/

/-- Merging two bounds of the shape C₁ q L^a + C₂ q Y L^{C₃} into one with common constants. -/
theorem scaling_merge {X q La Y L A1 A2 A3 B1 B2 B3 : ℝ} (hq : 0 ≤ q) (hLa : 0 ≤ La)
    (hY : 0 ≤ Y) (hL : 1 ≤ L) (h : X ≤ A1 * q * La + A2 * q * Y * L ^ A3) :
    X ≤ max (max A1 B1) 0 * q * La + max (max A2 B2) 0 * q * Y * L ^ (max A3 B3) := by
  have hL0 : 0 < L := by linarith
  have e1 : A1 * q * La ≤ max (max A1 B1) 0 * q * La := by
    have : A1 ≤ max (max A1 B1) 0 := (le_max_left _ _).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hq) hLa
  have e2 : A2 * q * Y * L ^ A3 ≤ max (max A2 B2) 0 * q * Y * L ^ (max A3 B3) := by
    have hA : A2 ≤ max (max A2 B2) 0 := (le_max_left _ _).trans (le_max_left _ _)
    have hpow : L ^ A3 ≤ L ^ (max A3 B3) := Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)
    have hp0 : 0 ≤ L ^ A3 := Real.rpow_nonneg hL0.le _
    have hm0 : 0 ≤ max (max A2 B2) 0 := le_max_right _ _
    calc A2 * q * Y * L ^ A3 ≤ max (max A2 B2) 0 * q * Y * L ^ A3 := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hA hq) hY) hp0
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith

/-- **Lemma lem:scaling** (lines 1289-1295), proved under RH: `ScalingConclusion θ P` holds for
    every θ > 0 and every P with P(0) = 0, given `ZetaRHBounds`. -/
theorem scalingConclusion_holds (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) : ScalingConclusion θ P := by
  intro i
  obtain ⟨A1, A2, A3, hA⟩ := scaling_nu1 hZ hθ hP0 i
  obtain ⟨B1, B2, B3, hB⟩ := scaling_nu2 hZ hθ hP0 i
  refine ⟨max (max A1 B1) 0, max (max A2 B2) 0, max A3 B3,
    fun q hq hL40 hy2 hyq r hr hr2 => ⟨?_, ?_⟩⟩
  · exact scaling_merge (Nat.cast_nonneg q) (zpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (ylen_nonneg θ q) _) (by linarith) (hA q hq hL40 hy2 hyq r hr hr2)
  · have h := scaling_merge (B1 := A1) (B2 := A2) (B3 := A3) (Nat.cast_nonneg (α := ℝ) q)
      (zpow_nonneg (by linarith : (0 : ℝ) ≤ Lq q) ((2 : ℤ) - i))
      (Real.rpow_nonneg (ylen_nonneg θ q) (-(1 / 20 : ℝ))) (by linarith)
      (hB q hq hL40 hy2 hyq r hr hr2)
    rwa [max_comm B1 A1, max_comm B2 A2, max_comm B3 A3] at h

/-- **Theorem thm:principal** (lines 1421-1432) under RH alone: `thmPrincipal` with its
    hypothesis `ScalingConclusion θ P` discharged by `scalingConclusion_holds`. -/
theorem thmPrincipal_RH (hZ : ZetaRHBounds) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {P : Polynomial ℝ} (hP : AdmissibleP P) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ → ℝ, (∀ ε, 0 ≤ C₂ ε) ∧ ∀ A : ℝ, ∃ q₀ : ℕ,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 →
      ∀ (q : ℕ) [NeZero q], q.Prime → q₀ ≤ q → ∀ σ T : ℝ, 0 < σ → 0 < T → Admissible σ T →
        T ≤ Lq q ^ A →
        ‖MainNu θ P q σ T (cplxAF a1) - ((((q : ℝ) - 1) * mw σ T *
            (Lq q ^ 2 / 2 - Lq q * Real.log (ylen θ q) * intP P) : ℝ) : ℂ)‖ ≤
          C₁ * q * mw σ T * Lq q * Real.log (T + Real.exp 4) +
            C₂ ε * Kcal σ T * (q : ℝ) ^ (1 / 2 + ε) ∧
        ‖MainNu θ P q σ T (cplxAF (a2 θ P q)) -
            ((((q : ℝ) - 1) * mw σ T * Lq q ^ 3 * Q2 θ P 0 : ℝ) : ℂ)‖ ≤
          C₁ * q * mw σ T * Lq q ^ 2 * Real.log (T + Real.exp 4) +
            C₂ ε * Kcal σ T * (q : ℝ) ^ (1 / 2 + ε) :=
  thmPrincipal hZ hθ0 hθ1 hP (scalingConclusion_holds hZ hθ0 hP.1)

end ZetaGap.Paper1
