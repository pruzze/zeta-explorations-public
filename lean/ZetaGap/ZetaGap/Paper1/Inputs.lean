/-
  ZetaGap/Paper1/Inputs.lean -- the hypothesis boundary of the paper 1
  formalization (milestone M1).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  PRINCIPLE (the `PaperInputs` pattern of zeta-23, Upstream/Hypotheses.lean):
  every analytic input that the derivation of Theorem 1.1 from Theorem 7.6
  consumes, and that is not yet proved in Lean, is a field of the
  Prop-valued structure `Paper1Inputs`. There are NO Lean `axiom`
  declarations; the headline theorems of Assembly.lean take
  `(H : Paper1Inputs)` explicitly, so `#print axioms` stays at
  {propext, Classical.choice, Quot.sound} and the trust boundary is exactly
  this file. Later milestones discharge fields one by one (M2: `tail`,
  `count_upper`; the rest with Sections 2-5).

  Every field: docstring = paper label + the paper's statement + the shape
  of the formal rendering and any deviation from the paper's text. Fields
  are stated as the paper states them where that is cheap, and otherwise
  in the uniform o(1) form that the proof of Theorem 7.6 (lines 2244-2249)
  itself reduces them to; each such reduction is recorded in the docstring.
  No field is stronger than what the paper proves.
-/
import ZetaGap.Paper1.Defs
import ZetaGap.Paper1.GRHBridge

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-- **The analytic inputs of paper 1 consumed by Section 7.** -/
structure Paper1Inputs : Prop where
  /-- **Lemma 2.3(a)** (line 256): "w is entire, even, and real and positive
      on ℝ" — the positivity on ℝ, for 0 < σ ≤ 1 and T > 0 (the lemma's
      hypotheses, line 252), for the real-valued restriction `wR`. -/
  weight_pos : ∀ σ T : ℝ, 0 < σ → σ ≤ 1 → 0 < T → ∀ t : ℝ, 0 < wR σ T t
  /-- **Lemma 2.3(c)** (line 262): "w ≤ 1 + c₂σ on ℝ", with c₂ the constant
      of Definition 2.2 (lines 238-239), finite by lines 247-249.
      ∃-form for c₂; c₂ ≥ 0 is added (the paper's c₂ is a supremum of
      nonnegative integrals, so this is no restriction). -/
  weight_le : ∃ c₂ : ℝ, 0 ≤ c₂ ∧
    ∀ σ T : ℝ, 0 < σ → σ ≤ 1 → 0 < T → ∀ t : ℝ, wR σ T t ≤ 1 + c₂ * σ
  /-- **Lemma 2.3(d)** (lines 264-265): "If σ is admissible for T, then
      𝔪(w) = (T/π)(1 + O(σ + σ/T))", under the standing assumptions
      (lines 346-361: σ = σ(q) is admissible for T once q ≥ q₀(A,T₀), line
      355). ∃-form for the implied constant C ≥ 0 and the threshold Q₀,
      which may depend on A and T₀ only. -/
  mw_asymp : ∃ C : ℝ, 0 ≤ C ∧ ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∃ Q₀ : ℕ,
    ∀ q : ℕ, q.Prime → Q₀ ≤ q → ∀ T : ℝ, InWindow A T₀ q T →
      |mw (sigma q) T - T / Real.pi| ≤ C * (sigma q + sigma q / T) * (T / Real.pi)
  /-- **Section 2.3, lines 371-376**: "The series converge absolutely" — the
      series defining S₁(χ) and S₂(χ) are summable (Davenport, Chapter 16,
      and Lemma 2.3(a),(b)); no hypothesis on the zeros. Stated for every
      θ, P, T and every non-principal χ to a prime modulus. -/
  moments_summable : ∀ (q : ℕ) [NeZero q], q.Prime → ∀ (θ : ℝ) (P : Polynomial ℝ) (T : ℝ),
    ∀ χ ∈ nonprincipal q,
      Summable (fun ρ : zerosStrip χ =>
        (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ) ∧
      Summable (fun ρ : zerosStrip χ =>
        (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ * LpM θ P q χ⁻¹ (1 - ρ))
  /-- **Theorem 7.2** (lines 2070-2086): "Assume that L(s,ψ) ≠ 0 for Re s > 1/2
      for every primitive character ψ of conductor K with 1 < K ≤ q^θ, and
      the Riemann hypothesis. ... Under the standing assumptions, as
      q → ∞, uniformly in T, with S_ν(w) := Σ_{χ≠χ₀} S_ν(χ),
        S₁(w) = (q−2) 𝔪(w) L² (1/2 + θ∫₀¹P + O(log(T+2)/L) + o(1)),
        S₂(w) = (q−2) 𝔪(w) L³ (λ(θ,P) + O(log(T+2)/L) + o(1))."
      Shape: the two hypotheses are forms (2) and (3) of GRHBridge.lean,
      taken for the modulus q at hand; the relative error
      O(log(T+2)/L) + o(1) is rendered as ε, which is what it is uniformly
      for T ≤ L^A (line 2246: "log(T+2)/L ≪ A log L/L"); the threshold Q₀
      depends on θ, P, A, T₀ and ε. The S_ν(w) are complex numbers here;
      the paper's equalities are read in ℂ with the right side real. -/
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
  /-- **Lemma 7.3, first two sentences and the first sentence of its proof**
      (lines 2116-2118, 2127-2129): "Suppose that every zero of every
      L(s,χ), χ ≠ χ₀, in 0 < Re s < 1 has real part 1/2, and write
      ρ = 1/2 + iγ. Then S₂(w) = Σ_χ Σ_ρ w(γ)|L'(ρ,χ)M(ρ,χ)|²" and "Every
      term of S₁(w) and S₂(w) vanishes at a multiple zero" (because
      1 − ρ = ρ̄, w̃(ρ) = w(γ), L'(1−ρ,χ̄)M(1−ρ,χ̄) = conj(L'(ρ,χ)M(ρ,χ)) as
      the b(n) are real, and L'(ρ,χ) = 0 at a multiple zero).
      Shape: per character, S₁(χ) and S₂(χ) equal their simple-zero forms
      `S1simple`, `S2simple`, and the three simple-zero series are summable
      (the summability is part of the package, as `tsum` of a
      non-summable series is 0). The hypothesis is form (1) of
      GRHBridge.lean. -/
  simple_form : ∀ (q : ℕ) [NeZero q], q.Prime → ZerosOnLineMod q →
    ∀ (θ : ℝ) (P : Polynomial ℝ) (T : ℝ), ∀ χ ∈ nonprincipal q,
      Summable (fun ρ : simpleZeros χ => (wR (sigma q) T ρ.1.im : ℂ) * LpM θ P q χ ρ) ∧
      Summable (fun ρ : simpleZeros χ => wR (sigma q) T ρ.1.im * ‖LpM θ P q χ ρ‖ ^ 2) ∧
      Summable (fun ρ : simpleZeros χ => wR (sigma q) T ρ.1.im) ∧
      S1 θ P q χ T = S1simple θ P q χ T ∧
      S2 θ P q χ T = (S2simple θ P q χ T : ℂ)
  /-- **(7.4)** (lines 2224-2227), the zeros outside [−T,T]:
      "Σ_χ Σ_{|γ|>T} w(γ) ≤ (b'σ/π)(q−2)(L + log(T+3) + 8) + O(σ q^{1/(16ω²)} L²)",
      from Lemma 2.3(b) and Corollary 6.3(b); together with the
      convergence of the series Σ_{|γ|>T} w(γ) (line 371-376).
      Shape: the uniform o(1) form in which the proof of Theorem 7.6 uses it
      (lines 2247-2249: "the additive errors of (7.4) and (7.5) divided by
      qTL ... ≪ q^{−1+1/(4ω²)} L(1+T)/T", and the main term divided by
      (q−2)TL is ≪ σ(1 + (log(T+3)+8)/L)/T₀ → 0): for every ε > 0, for
      q ≥ Q₀(A,T₀,ε), Σ_χ Σ_{|γ|>T} w(γ) ≤ ε (q−2) T L. This is weaker than
      the paper's displayed bound. The hypothesis `ZerosOnLineMod q` is
      required: the paper derives (7.4) from Corollary 6.3 only because
      every zero is 1/2 + iγ, so that W̃(ρ) = W(γ) ≥ 0 (lines 2199-2202);
      added after the hostile statement review (PAPER1-M1-HOSTILE.md). -/
  tail : ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∀ ε > (0 : ℝ), ∃ Q₀ : ℕ,
    ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ZerosOnLineMod q →
      ∀ T : ℝ, InWindow A T₀ q T →
      (∀ χ ∈ nonprincipal q, Summable (fun ρ : tailZeros χ T => wR (sigma q) T ρ.1.im)) ∧
      ∑ χ ∈ nonprincipal q, Wtail q χ T ≤ ε * (((q : ℝ) - 2) * T * Lq q)
  /-- **(7.5)** (lines 2232-2235), the denominator, from Corollary 6.3(a):
      "Σ_χ N(T,χ) ≤ (q−2)(T/π)L(1 + O(δ_σ/T₀ + σ + log(T+2)/L)) + O((1+T)q^{1/(4ω²)}L²)".
      Shape: the uniform o(1) form of lines 2244-2249 (the relative error
      is ≪ ω L^{−1/2}(log L)^{1/2}(1 + 1/T₀) + A log L/L + q^{−1+1/(4ω²)}L(1+T)/T,
      which → 0 uniformly in the window): for every ε > 0, for
      q ≥ Q₀(A,T₀,ε), Σ_χ N(T,χ) ≤ (1+ε)(q−2)(T/π)L. Weaker than the
      paper's displayed bound. Requires `ZerosOnLineMod q` for the same
      reason as `tail` (lines 2229-2231). -/
  count_upper : ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∀ ε > (0 : ℝ), ∃ Q₀ : ℕ,
    ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ZerosOnLineMod q →
      ∀ T : ℝ, InWindow A T₀ q T →
      ∑ χ ∈ nonprincipal q, (N χ T : ℝ) ≤ (1 + ε) * (((q : ℝ) - 2) * (T / Real.pi) * Lq q)

end ZetaGap.Paper1
