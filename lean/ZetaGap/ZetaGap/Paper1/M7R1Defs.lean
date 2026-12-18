/-
  ZetaGap/Paper1/M7R1Defs.lean -- the coefficients of the proof of Lemma lem:R1 of paper 1
  (milestone M7), lines 2037-2042 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:

      β₀ := 1 * b,  β₁ := −log * b,  β₂ := Λ * log * b,

  the coefficients of the Dirichlet series of L M, L' M and (L'/L) L' M on Re s > 1, and the
  parity sums Σ_{χ≠χ₀, χ(−1)=(−1)^κ} χ(n) of Lemma lem:orth with b = 1.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Coef
import ZetaGap.Paper1.S4Exact

open ArithmeticFunction DirichletCharacter Complex

namespace ZetaGap.Paper1

/-- β₀ := 1 * b (line 2040), the coefficients of L(s,χ) M(s,χ). -/
noncomputable def beta0M7 (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * bArith θ P q

/-- β₁ := −log * b (line 2040), the coefficients of L'(s,χ) M(s,χ). -/
noncomputable def beta1M7 (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : ArithmeticFunction ℝ :=
  -(ArithmeticFunction.log * bArith θ P q)

/-- β₂ := Λ * log * b (line 2041), the coefficients of (L'/L)(s,χ) L'(s,χ) M(s,χ);
    a₁ = Λ * log (S4Coef). -/
noncomputable def beta2M7 (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : ArithmeticFunction ℝ :=
  a1 * bArith θ P q

/-- The parity sum Σ_{χ≠χ₀, χ(−1)=(−1)^κ} χ(n) (Lemma lem:orth with b = 1, line 2045). -/
noncomputable def paritySumM7 (q : ℕ) [NeZero q] (κ : ℕ) (n : ℕ) : ℂ :=
  ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ), χ n

end ZetaGap.Paper1
