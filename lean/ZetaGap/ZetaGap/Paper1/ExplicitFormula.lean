/-
  ZetaGap/Paper1/ExplicitFormula.lean -- the explicit formula of Section 6
  (Proposition 6.1) as the single input of milestone M2b.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  PRINCIPLE (as for `Paper1Inputs` and `Section6Inputs`): no Lean `axiom`.
  The theorems of milestone M2b that discharge the two fields of
  `Section6Inputs` take `(HEF : ExplicitFormulaInputs)` explicitly. The one
  field quotes its source and is no stronger than that source.

  Objects defined here (lines 180-193, 266, 1869-1877):

    κ(χ) ∈ {0,1} with χ(−1) = (−1)^κ;
    ℓ_κ(1/2+it) = log(q/π) + (1/2)ψ((1/2−it+κ)/2) + (1/2)ψ((1/2+it+κ)/2)
                = log(q/π) + Re ψ(1/4 + κ/2 + it/2)
      (the two digamma values are complex conjugates; Appendix B, lines
      2534-2538, uses exactly this real form: "this part equals
      (2π)^{-1}∫(log(q/π) + Re ψ(1/4 + κ/2 + it/2)) w(t) dt, which is the
      first term of (6.1) by the definition of ℓ_κ");
    ŵ(u) := (2π)^{-1} ∫_ℝ w(τ) e^{-iτu} dτ (Lemma 2.3(e), line 266);
    condition (H) (lines 1872-1875);
    "w an entire function, even and real on ℝ" (lines 1869-1870).
-/
import ZetaGap.Paper1.Section6Defs
import ZetaGap.Paper1.GRHBridge

open DirichletCharacter Complex MeasureTheory

namespace ZetaGap.Paper1

/-- κ ∈ {0,1} given by χ(−1) = (−1)^κ (line 180-181): κ = 0 for even χ. -/
noncomputable def kappa {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℕ :=
  if χ (-1) = 1 then 0 else 1

theorem kappa_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : kappa χ ≤ 1 := by
  unfold kappa; split_ifs <;> omega

/-- ℓ_κ(1/2+it) = log(q/π) + Re ψ(1/4 + κ/2 + it/2) (lines 189-192; Appendix B,
    lines 2534-2538), as a real number. -/
noncomputable def ellHalf (κ q : ℕ) (t : ℝ) : ℝ :=
  Real.log (q / Real.pi) + (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * t / 2)).re

/-- ŵ(u) := (2π)^{-1} ∫_ℝ w(τ) e^{-iτu} dτ (Lemma 2.3(e), line 266), for the
    restriction to ℝ of F : ℂ → ℂ. -/
noncomputable def fourierHat (F : ℂ → ℂ) (u : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ * ∫ τ : ℝ, F τ * exp (-(I * τ * u))

/-- **Condition (H)** (lines 1872-1875): "there are h ≥ 0, c_w > 0, X_w ≥ 0 and
    σ₁ ∈ (0,1] with |w(x+iy)| ≤ c_w (1+|x|)^h exp(−(|x|−X_w)₊²/σ₁²) for real x
    and |y| ≤ 3/2". -/
def CondH (F : ℂ → ℂ) : Prop :=
  ∃ h c X σ₁ : ℝ, 0 ≤ h ∧ 0 < c ∧ 0 ≤ X ∧ 0 < σ₁ ∧ σ₁ ≤ 1 ∧
    ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2)

/-- "Let w be an entire function, even and real on ℝ" (lines 1869-1870). -/
def EntireEvenReal (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ (∀ z : ℂ, F (-z) = F z) ∧ ∀ t : ℝ, (F t).im = 0

/-- **The explicit formula consumed by milestone M2b.** -/
structure ExplicitFormulaInputs : Prop where
  /-- **Proposition 6.1 (explicit formula)**, lines 1881-1891, proved in
      Appendix B (lines 2503-2546): "Let w satisfy (H) and let χ be
      non-principal modulo q with parity κ. With ρ running over the zeros of
      L(s,χ) in 0 < Re s < 1, with multiplicity,
        Σ_ρ w̃(ρ) = (2π)^{-1} ∫_ℝ ℓ_κ(1/2+it) w(t) dt
                   − Σ_{n≥2} Λ(n) n^{-1/2} (χ(n) + χ̄(n)) ŵ(log n),
      both sides converging absolutely", where w̃(s) = w((s−1/2)/i) (line
      1870) and q is prime (line 66: "Let q ≥ 3 be a prime", so that every
      non-principal χ is primitive). Literature: this is the explicit formula
      of Hughes–Rudnick, Q. J. Math. 54 (2003), (2.1) (with the archimedean
      term written as ℓ_κ, see the footnote at lines 1893-1899), extended to
      ŵ without compact support; cf. Iwaniec–Kowalski, Analytic Number
      Theory, Theorem 5.12. Here w is the restriction of F to ℝ, the terms
      n = 0, 1 of the sum over ℕ vanish (Λ(0) = Λ(1) = 0), χ̄(n) is the
      complex conjugate of χ(n), and absolute convergence is `Summable` in ℂ.
      Not stronger than the source: same hypotheses ((H), entire, even, real
      on ℝ, χ ≠ 1, q prime), same conclusion. -/
  explicit_formula : ∀ (q : ℕ) [NeZero q], q.Prime →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ F : ℂ → ℂ, EntireEvenReal F → CondH F →
        Summable (fun ρ : zerosStrip χ => (mult χ ρ : ℂ) * F ((ρ.1 - 1 / 2) / I)) ∧
        Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) / Real.sqrt n *
            (χ n + (starRingEnd ℂ) (χ n)) * fourierHat F (Real.log n)) ∧
        ∑' ρ : zerosStrip χ, (mult χ ρ : ℂ) * F ((ρ.1 - 1 / 2) / I)
          = (2 * Real.pi)⁻¹ * (∫ t : ℝ, (ellHalf (kappa χ) q t : ℂ) * F t)
            - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / Real.sqrt n *
                (χ n + (starRingEnd ℂ) (χ n)) * fourierHat F (Real.log n)

end ZetaGap.Paper1
