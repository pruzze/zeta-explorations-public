/-
  ZetaGap/Paper1/CauchySchwarz.lean

  Lemma 7.3 of paper 1 (lines 2115-2133), the inequality part:

    "apply Cauchy's inequality over the pairs (χ,ρ) with ρ simple and
    weights w(γ)^{1/2}, which are real and positive by Lemma 2.3(a)",

  giving Σ_χ Σ_{ρ simple} w(γ) ≥ |S₁(w)|² / S₂(w) when S₂(w) > 0, where
  S₁(w) = Σ_χ Σ_{ρ simple} w(γ) a_{χ,ρ} and S₂(w) = Σ_χ Σ_{ρ simple} w(γ) |a_{χ,ρ}|²
  with a_{χ,ρ} = L'(ρ,χ)M(ρ,χ).

  Stated abstractly: for a finite family of index types (the characters)
  and, for each, a weighted series over an arbitrary index type (the simple
  zeros of that character), with nonnegative real weights and complex
  values. The infinite sums are `tsum`s; summability is a hypothesis, as the
  paper asserts absolute convergence (line 371). The two sentences of Lemma
  7.3 that precede the inequality (the form of S₁, S₂ under the hypothesis
  that all zeros lie on the line) are analytic and are a field of
  `Paper1Inputs` (Inputs.lean, `simple_form`).
-/
import Mathlib
import ZetaGap.Prelude.RealIrreducible

open Filter Topology

namespace ZetaGap.Paper1

/-- Finite weighted Cauchy–Schwarz, complex values: for w ≥ 0,
    ‖Σ w_i a_i‖² ≤ (Σ w_i)(Σ w_i ‖a_i‖²). -/
theorem norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (a : ι → ℂ) :
    ‖∑ i ∈ s, (w i : ℂ) * a i‖ ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖a i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, (w i : ℂ) * a i‖ ≤ ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * ‖a i‖) := by
    refine (norm_sum_le s _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi),
      ← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * ‖a i‖)
  have h3 : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have h4 : ∑ i ∈ s, (Real.sqrt (w i) * ‖a i‖) ^ 2 = ∑ i ∈ s, w i * ‖a i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [h3, h4] at h2
  calc ‖∑ i ∈ s, (w i : ℂ) * a i‖ ^ 2
      ≤ (∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * ‖a i‖)) ^ 2 := by
        gcongr
    _ ≤ _ := h2

/-- Weighted Cauchy–Schwarz for series: with w ≥ 0 and all three series
    summable, ‖Σ' w_i a_i‖² ≤ (Σ' w_i)(Σ' w_i ‖a_i‖²). Proved from the
    finite case by passing to the limit along the finite partial sums. -/
theorem norm_tsum_mul_sq_le {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ι → ℂ)
    (hwa : Summable fun i => (w i : ℂ) * a i) (hws : Summable w)
    (hw2 : Summable fun i => w i * ‖a i‖ ^ 2) :
    ‖∑' i, (w i : ℂ) * a i‖ ^ 2 ≤ (∑' i, w i) * ∑' i, w i * ‖a i‖ ^ 2 := by
  have hT1 : Tendsto (fun s : Finset ι => ∑ i ∈ s, (w i : ℂ) * a i)
      (SummationFilter.unconditional ι).filter (𝓝 (∑' i, (w i : ℂ) * a i)) := hwa.hasSum
  have hT2 : Tendsto (fun s : Finset ι => ∑ i ∈ s, w i)
      (SummationFilter.unconditional ι).filter (𝓝 (∑' i, w i)) := hws.hasSum
  have hT3 : Tendsto (fun s : Finset ι => ∑ i ∈ s, w i * ‖a i‖ ^ 2)
      (SummationFilter.unconditional ι).filter (𝓝 (∑' i, w i * ‖a i‖ ^ 2)) := hw2.hasSum
  have hL : Tendsto (fun s : Finset ι => ‖∑ i ∈ s, (w i : ℂ) * a i‖ ^ 2)
      (SummationFilter.unconditional ι).filter (𝓝 (‖∑' i, (w i : ℂ) * a i‖ ^ 2)) :=
    hT1.norm.pow 2
  have hR : Tendsto (fun s : Finset ι => (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖a i‖ ^ 2)
      (SummationFilter.unconditional ι).filter
      (𝓝 ((∑' i, w i) * ∑' i, w i * ‖a i‖ ^ 2)) :=
    hT2.mul hT3
  exact le_of_tendsto_of_tendsto' hL hR fun s => norm_sum_mul_sq_le s w (fun i _ => hw i) a

/-- The inequality of Lemma 7.3 for one character: if S₂ > 0 then
    Σ' w ≥ ‖S₁‖² / S₂. -/
theorem tsum_weight_ge_div {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ι → ℂ)
    (hwa : Summable fun i => (w i : ℂ) * a i) (hws : Summable w)
    (hw2 : Summable fun i => w i * ‖a i‖ ^ 2)
    (hpos : 0 < ∑' i, w i * ‖a i‖ ^ 2) :
    ‖∑' i, (w i : ℂ) * a i‖ ^ 2 / (∑' i, w i * ‖a i‖ ^ 2) ≤ ∑' i, w i := by
  rw [div_le_iff₀ hpos]
  exact norm_tsum_mul_sq_le w hw a hwa hws hw2

/-- The second stage of the Cauchy–Schwarz argument: summing over the
    characters. If for each χ in a finite set ‖x_χ‖² ≤ W_χ · V_χ with
    W_χ, V_χ ≥ 0, then ‖Σ_χ x_χ‖² ≤ (Σ_χ W_χ)(Σ_χ V_χ). -/
theorem norm_sum_sq_le_of_sq_le {κ : Type*} (s : Finset κ) (x : κ → ℂ) (W V : κ → ℝ)
    (hW : ∀ χ ∈ s, 0 ≤ W χ) (hV : ∀ χ ∈ s, 0 ≤ V χ)
    (h : ∀ χ ∈ s, ‖x χ‖ ^ 2 ≤ W χ * V χ) :
    ‖∑ χ ∈ s, x χ‖ ^ 2 ≤ (∑ χ ∈ s, W χ) * ∑ χ ∈ s, V χ := by
  have h1 : ‖∑ χ ∈ s, x χ‖ ≤ ∑ χ ∈ s, Real.sqrt (W χ) * Real.sqrt (V χ) := by
    refine (norm_sum_le s _).trans (Finset.sum_le_sum fun χ hχ => ?_)
    rw [← Real.sqrt_mul (hW χ hχ)]
    refine Real.le_sqrt_of_sq_le ?_
    exact h χ hχ
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun χ => Real.sqrt (W χ)) (fun χ => Real.sqrt (V χ))
  have h3 : ∑ χ ∈ s, Real.sqrt (W χ) ^ 2 = ∑ χ ∈ s, W χ :=
    Finset.sum_congr rfl fun χ hχ => Real.sq_sqrt (hW χ hχ)
  have h4 : ∑ χ ∈ s, Real.sqrt (V χ) ^ 2 = ∑ χ ∈ s, V χ :=
    Finset.sum_congr rfl fun χ hχ => Real.sq_sqrt (hV χ hχ)
  rw [h3, h4] at h2
  calc ‖∑ χ ∈ s, x χ‖ ^ 2 ≤ (∑ χ ∈ s, Real.sqrt (W χ) * Real.sqrt (V χ)) ^ 2 := by
        gcongr
    _ ≤ _ := h2

end ZetaGap.Paper1
