/-
  ZetaGap/Paper1/Rest3.lean -- the assembly of paper 1 over the inputs that
  remain after milestone M3a.

  `Paper1InputsRest` (Rest.lean, the M2 trust boundary) is kept unchanged.
  Two of its fields are now theorems:

    weight_le  -- `weight_le_holds` (WeightBounds.lean): Lemma 2.3(c)
    mw_asymp   -- `mw_asymp_holds` (WeightBounds.lean): Lemma 2.3(d), asymptotic clause

  `Paper1InputsRest3` carries the other three fields verbatim (same
  statements as in Rest.lean / Inputs.lean), and `theorem11_of_rest3`
  derives Theorem 1.1 from `ExplicitFormulaInputs` and `Paper1InputsRest3`.
-/
import ZetaGap.Paper1.Section6Proofs
import ZetaGap.Paper1.WeightBounds

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-- **The analytic inputs of paper 1 not yet proved after M3a**: the fields of
    `Paper1InputsRest` other than `weight_le` and `mw_asymp`, with the same
    statements (see Inputs.lean for the full docstrings). -/
structure Paper1InputsRest3 : Prop where
  /-- Section 2.3, lines 371-376: the series S₁(χ), S₂(χ) converge absolutely. -/
  moments_summable : ∀ (q : ℕ) [NeZero q], q.Prime → ∀ (θ : ℝ) (P : Polynomial ℝ) (T : ℝ),
    ∀ χ ∈ nonprincipal q,
      Summable (fun ρ : zerosStrip χ =>
        (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ) ∧
      Summable (fun ρ : zerosStrip χ =>
        (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ * LpM θ P q χ⁻¹ (1 - ρ))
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
  /-- Lemma 7.3, lines 2116-2118 and 2127-2129: the simple-zero forms of S₁(χ), S₂(χ). -/
  simple_form : ∀ (q : ℕ) [NeZero q], q.Prime → ZerosOnLineMod q →
    ∀ (θ : ℝ) (P : Polynomial ℝ) (T : ℝ), ∀ χ ∈ nonprincipal q,
      Summable (fun ρ : simpleZeros χ => (wR (sigma q) T ρ.1.im : ℂ) * LpM θ P q χ ρ) ∧
      Summable (fun ρ : simpleZeros χ => wR (sigma q) T ρ.1.im * ‖LpM θ P q χ ρ‖ ^ 2) ∧
      Summable (fun ρ : simpleZeros χ => wR (sigma q) T ρ.1.im) ∧
      S1 θ P q χ T = S1simple θ P q χ T ∧
      S2 θ P q χ T = (S2simple θ P q χ T : ℂ)

/-- The M2 input bundle from the M3a one: the two proved fields are filled in. -/
theorem rest_of_rest3 (H : Paper1InputsRest3) : Paper1InputsRest where
  weight_le := weight_le_holds
  mw_asymp := mw_asymp_holds
  moments_summable := H.moments_summable
  moments := H.moments
  simple_form := H.simple_form

/-- The forgetful direction. -/
theorem rest3_of_rest (H : Paper1InputsRest) : Paper1InputsRest3 where
  moments_summable := H.moments_summable
  moments := H.moments
  simple_form := H.simple_form

/-- **Theorem 1.1 after M3a**: `ExplicitFormulaInputs` and `Paper1InputsRest3`
    imply `Theorem11` (GRH ⇒ the conclusion of Theorem 1.1). -/
theorem theorem11_of_rest3 (HEF : ExplicitFormulaInputs) (H : Paper1InputsRest3) : Theorem11 :=
  theorem11_of_rest6 HEF (rest_of_rest3 H)

end ZetaGap.Paper1
