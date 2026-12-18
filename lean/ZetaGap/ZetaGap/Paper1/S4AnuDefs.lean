/-
  ZetaGap/Paper1/S4AnuDefs.lean -- the continuations of Proposition prop:Anu of paper 1
  (Section 4.4, lines 992-1034 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6c),
  defined by the closed forms of the factors (lines 1012-1024):

    A₂(s,ψ,d) = −Σ_{d₁d₂d₃d₄=d} F₁(s;d₁)F₂(s;d₁;d₂)F₂(s;d₁d₂;d₃)B(s,ψ,d₁d₂d₃,d₄),
    A₁(s,ψ,d) = Σ_{d₁d₂=d} F₁(s;d₁)F₂(s;d₁;d₂),

  with F₁(s;1) = −(L'/L)(s,ψ), F₁(s;p^a) = log p/(1 − ψ(p)p^{−s}) (a ≥ 1), F₁(s;d₁) = 0
  otherwise, and F₂(s;g;d₂) = log(d₂)L(s,ψ)Φ(s,ψ,g) − ∂_s(L(s,ψ)Φ(s,ψ,g)). "Each factor is
  holomorphic on Re s > 1/2" (line 1025) when ψ ≠ 1 and L(s,ψ) ≠ 0 there; on Re s > 1 the
  closed forms are the Dirichlet series `F1ser`, `F2ser` (S4Shift.lean), so `A1cont`, `A2cont`
  are the continuations of A_ν (`Apsi_a1_eq`, `Apsi_a2_eq`).

  Junk values: `deriv (LFunction ψ) s / LFunction ψ s` is the genuine L'/L wherever it is used
  (Re s > 1/2 with L(s,ψ) ≠ 0 assumed); `IsPrimePow d₁` gives d₁ = p^a with p = minFac d₁ prime,
  and 1 − ψ(p)p^{−s} ≠ 0 for Re s > 0. `LFunction ψ` is entire for ψ ≠ 1.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Shift

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-- The closed form of F₁(s;d₁) (lines 1016-1018). -/
noncomputable def F1c {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) (d1 : ℕ) (s : ℂ) : ℂ :=
  if d1 = 1 then -(deriv (LFunction ψ) s / LFunction ψ s)
  else if IsPrimePow d1 then
    (Real.log d1.minFac : ℂ) / (1 - ψ (d1.minFac : ZMod K) * (d1.minFac : ℂ) ^ (-s))
  else 0

/-- The closed form of F₂(s;g;d₂) (lines 1019-1023). -/
noncomputable def F2c {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) (g d2 : ℕ) (s : ℂ) : ℂ :=
  (Real.log d2 : ℂ) * (LFunction ψ s * PhiE ψ g s) -
    deriv (fun u => LFunction ψ u * PhiE ψ g u) s

/-- The continuation of A₁(s,ψ,d) (line 1024: "the same holds for A₁ with two factors"). -/
noncomputable def A1cont {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) (d : ℕ) (s : ℂ) : ℂ :=
  ∑ x ∈ d.divisorsAntidiagonal, F1c ψ x.1 s * F2c ψ x.1 x.2 s

/-- The continuation of A₂(s,ψ,d) (lines 1012-1015). -/
noncomputable def A2cont (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {K : ℕ} [NeZero K]
    (ψ : DirichletCharacter ℂ K) (d : ℕ) (s : ℂ) : ℂ :=
  -∑ x ∈ d.divisorsAntidiagonal, ∑ x' ∈ x.2.divisorsAntidiagonal,
    ∑ x'' ∈ x'.2.divisorsAntidiagonal,
      F1c ψ x.1 s * F2c ψ x.1 x'.1 s * F2c ψ (x.1 * x'.1) x''.1 s *
        Bsum P (ylen θ q) ψ (x.1 * x'.1 * x''.1) x''.2 s

end ZetaGap.Paper1
