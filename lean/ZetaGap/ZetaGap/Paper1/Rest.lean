/-
  ZetaGap/Paper1/Rest.lean -- the assembly of paper 1 over the inputs that
  remain after milestone M2.

  `Paper1Inputs` (Inputs.lean, the M1 trust boundary) is kept unchanged,
  as is `theorem11_of_inputs`. Three of its fields are now theorems:

    weight_pos   -- `wR_pos` (Section6Defs.lean): Lemma 2.3(a), positivity
    tail         -- `tail_holds` (ZeroCounts.lean), from `Section6Inputs`
    count_upper  -- `count_upper_holds` (ZeroCounts.lean), from `Section6Inputs`

  `Paper1InputsRest` carries the other five fields verbatim (same
  docstrings as in Inputs.lean, abbreviated), and `theorem11_of_rest`
  derives Theorem 1.1 from `Section6Inputs` and `Paper1InputsRest`. The
  trust boundary is now the union of the two structures.
-/
import ZetaGap.Paper1.Assembly
import ZetaGap.Paper1.ZeroCounts

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-- **The analytic inputs of paper 1 not yet proved after M2**: the fields of
    `Paper1Inputs` other than `weight_pos`, `tail` and `count_upper`, with
    the same statements (see Inputs.lean for the full docstrings). -/
structure Paper1InputsRest : Prop where
  /-- Lemma 2.3(c), line 262: w ≤ 1 + c₂σ on ℝ. -/
  weight_le : ∃ c₂ : ℝ, 0 ≤ c₂ ∧
    ∀ σ T : ℝ, 0 < σ → σ ≤ 1 → 0 < T → ∀ t : ℝ, wR σ T t ≤ 1 + c₂ * σ
  /-- Lemma 2.3(d), lines 264-265: 𝔪(w) = (T/π)(1 + O(σ + σ/T)). -/
  mw_asymp : ∃ C : ℝ, 0 ≤ C ∧ ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∃ Q₀ : ℕ,
    ∀ q : ℕ, q.Prime → Q₀ ≤ q → ∀ T : ℝ, InWindow A T₀ q T →
      |mw (sigma q) T - T / Real.pi| ≤ C * (sigma q + sigma q / T) * (T / Real.pi)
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

/-- Lemma 2.3(a) in the shape of the field `Paper1Inputs.weight_pos`. -/
theorem weight_pos_holds : ∀ σ T : ℝ, 0 < σ → σ ≤ 1 → 0 < T → ∀ t : ℝ, 0 < wR σ T t :=
  fun _σ _T hσ _ hT t => wR_pos hσ hT t

/-- The M1 input bundle from the M2 one: the three proved fields are filled in. -/
theorem inputs_of_rest (H6 : Section6Inputs) (H : Paper1InputsRest) : Paper1Inputs where
  weight_pos := weight_pos_holds
  weight_le := H.weight_le
  mw_asymp := H.mw_asymp
  moments_summable := H.moments_summable
  moments := H.moments
  simple_form := H.simple_form
  tail := tail_holds H6
  count_upper := count_upper_holds H6

/-- The forgetful direction: an M1 bundle contains an M2 bundle. -/
theorem rest_of_inputs (H : Paper1Inputs) : Paper1InputsRest where
  weight_le := H.weight_le
  mw_asymp := H.mw_asymp
  moments_summable := H.moments_summable
  moments := H.moments
  simple_form := H.simple_form

/-- **Theorem 1.1 after M2**: `Section6Inputs` and `Paper1InputsRest` imply
    `Theorem11` (GRH ⇒ the conclusion of Theorem 1.1). -/
theorem theorem11_of_rest (H6 : Section6Inputs) (H : Paper1InputsRest) : Theorem11 :=
  theorem11_of_inputs (inputs_of_rest H6 H)

end ZetaGap.Paper1
