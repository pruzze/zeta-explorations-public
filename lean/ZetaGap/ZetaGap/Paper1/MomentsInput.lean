/-
  ZetaGap/Paper1/MomentsInput.lean -- the capstone of milestone M3c: the
  trust boundary of paper 1 reduced to the single field `moments`
  (Theorem 7.2).

  `Paper1InputsRest3` (Rest3.lean, the M3a/M3b trust boundary) is kept
  unchanged. Two of its three fields are now theorems:

    moments_summable -- `moments_summable_holds` (MomentsSummable.lean):
                        Section 2.3, lines 371-376
    simple_form      -- `simple_form_holds` (SimpleForm.lean):
                        Lemma 7.3, lines 2116-2118 and 2127-2129

  `MomentsInput` carries the remaining field verbatim (the text of the
  field, docstring included, is byte-identical to Rest3.lean's), and
  `theorem11_of_moments` derives Theorem 1.1 from it alone, through
  `theorem11_of_rest3'` (ExplicitFormulaProof.lean). No field was
  weakened: both closed fields were proved with exactly their types.
-/
import ZetaGap.Paper1.SimpleForm
import ZetaGap.Paper1.MomentsSummable
import ZetaGap.Paper1.ExplicitFormulaProof

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-- **The analytic input of paper 1 not yet proved after M3c**: Theorem 7.2,
    with the same statement as the field `moments` of Inputs.lean / Rest.lean /
    Rest3.lean (see Inputs.lean for the full docstring). After milestone M8 the structure
    is a theorem with no hypothesis, `momentsInput_holds` (M8Final.lean): the field assumes
    `RiemannHypothesisStrip`, so it is vacuous if RH fails and is proved by M7/M8 if RH
    holds. -/
structure MomentsInput : Prop where
  /-- Theorem 7.2, lines 2070-2086: the two moments. -/
  moments : ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∀ P : Polynomial ℝ, AdmissibleP P →
    ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∀ ε > (0 : ℝ), ∃ Q₀ : ℕ,
      ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q →
        (∀ (K : ℕ) [NeZero K], 1 < K → (K : ℝ) ≤ (q : ℝ) ^ θ →
          NonvanishingRightOfHalfPrimitive K) →
        RiemannHypothesisStrip →
        ∀ T : ℝ, InWindow A T₀ q T →
          ‖(∑ χ ∈ nonprincipal q, S1 θ P q χ T) -
              (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 2 * (1 / 2 + θ * intP P) : ℝ)‖
            ≤ ε * (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 2) ∧
          ‖(∑ χ ∈ nonprincipal q, S2 θ P q χ T) -
              (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 3 * lam θ P : ℝ)‖
            ≤ ε * (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 3)

/-- The M3a bundle from the M3c one: the two proved fields are filled in. -/
theorem rest3_of_moments (H : MomentsInput) : Paper1InputsRest3 where
  moments_summable := moments_summable_holds
  moments := H.moments
  simple_form := simple_form_holds

/-- The forgetful direction. -/
theorem moments_of_rest3 (H : Paper1InputsRest3) : MomentsInput where
  moments := H.moments

/-- **Theorem 1.1 after M3c**: Theorem 7.2 alone (`MomentsInput`) implies
    `Theorem11` (GRH ⇒ the conclusion of Theorem 1.1). -/
theorem theorem11_of_moments (H : MomentsInput) : Theorem11 :=
  theorem11_of_rest3' (rest3_of_moments H)

end ZetaGap.Paper1
