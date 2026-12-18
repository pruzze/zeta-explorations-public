/-
  ZetaGap/Paper1/S4NPDefs.lean -- the definitions of Section 4.4 of paper 1, "The non-principal
  characters" (lines 924-1070 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6c),
  shared by S4Lindelof, S4Mollsum, S4Shift, S4Anu and S4Nonprincipal:

  * Φ(u,ψ,h) := ∏_{p∣h} (1 − ψ(p) p^{−u}) and κ(h) := ∏_{p∣h} (1 − p^{−1/2})^{−1}
    (lines 926-928);
  * b(n) for a general length y (line 225-226 with y free), so that Theorem thm:mollsum can be
    stated "for all y ≥ 2" (line 964); `bcoef θ P q = bY P (ylen θ q)` (`bcoef_eq_bY`);
  * B(s,ψ,d,e) := Σ_{(m,d)=1, m≤y/e} b(me) ψ(m) m^{−s} (line 957);
  * F₁(s;d₁) := Σ_m Λ(md₁) ψ(m) m^{−s} and F₂(s;g;d₂) := Σ_{(m,g)=1} log(md₂) ψ(m) m^{−s}
    (lines 1016-1023), as Dirichlet series (meaningful for Re s > 1).

  Junk values: `bY` divides by log y and by n only inside `Real.log (y / n) / Real.log y`, which
  is the paper's expression; every statement about it assumes y ≥ 2 (log y > 0) and n ≥ 1. The
  sum `Bsum` is finite. The series `F1ser`, `F2ser` are `tsum`s; every statement about them
  assumes Re s > 1 and proves their summability. The m = 0 terms vanish (Λ(0) = 0; log 0 = 0
  in Lean, and 0^{−s} = 0 for s ≠ 0).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Coef

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-- Φ(u,ψ,h) := ∏_{p∣h} (1 − ψ(p) p^{−u}) (line 926). -/
noncomputable def PhiE {K : ℕ} (ψ : DirichletCharacter ℂ K) (h : ℕ) (u : ℂ) : ℂ :=
  ∏ p ∈ h.primeFactors, (1 - ψ (p : ZMod K) * (p : ℂ) ^ (-u))

/-- κ(h) := ∏_{p∣h} (1 − p^{−1/2})^{−1} (line 927). -/
noncomputable def kappaH (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹

/-- b(n) for a general length y: μ(n) P(log(y/n)/log y) for n ≤ y, 0 otherwise (line 225-226;
    the paper's y = q^θ is `ylen θ q`). -/
noncomputable def bY (P : Polynomial ℝ) (y : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) ≤ y then
    (ArithmeticFunction.moebius n : ℝ) * P.eval (Real.log (y / n) / Real.log y)
  else 0

theorem bcoef_eq_bY (θ : ℝ) (P : Polynomial ℝ) (q n : ℕ) :
    bcoef θ P q n = bY P (ylen θ q) n := rfl

/-- B(s,ψ,d,e) := Σ_{(m,d)=1, m ≤ y/e} b(me) ψ(m) m^{−s} (line 957), m ≥ 1. -/
noncomputable def Bsum (P : Polynomial ℝ) (y : ℝ) {K : ℕ} (ψ : DirichletCharacter ℂ K)
    (d e : ℕ) (s : ℂ) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 ⌊y / e⌋₊).filter (fun m => Nat.Coprime m d),
    (bY P y (m * e) : ℂ) * ψ (m : ZMod K) * (m : ℂ) ^ (-s)

/-- F₁(s;d₁) := Σ_m Λ(md₁) ψ(m) m^{−s} (line 1016), as a Dirichlet series. -/
noncomputable def F1ser {K : ℕ} (ψ : DirichletCharacter ℂ K) (d1 : ℕ) (s : ℂ) : ℂ :=
  ∑' m : ℕ, (ArithmeticFunction.vonMangoldt (m * d1) : ℂ) * ψ (m : ZMod K) * (m : ℂ) ^ (-s)

/-- F₂(s;g;d₂) := Σ_{(m,g)=1} log(md₂) ψ(m) m^{−s} (line 1021), as a Dirichlet series. -/
noncomputable def F2ser {K : ℕ} (ψ : DirichletCharacter ℂ K) (g d2 : ℕ) (s : ℂ) : ℂ :=
  ∑' m : ℕ, if Nat.Coprime m g then
    ((Real.log ((m : ℝ) * d2) : ℝ) : ℂ) * ψ (m : ZMod K) * (m : ℂ) ^ (-s) else 0

end ZetaGap.Paper1
