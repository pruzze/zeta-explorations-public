/-
  ZetaGap/Paper1/S4ScalingDefs.lean -- the objects of (eq:D1int), (eq:D2int) and of the proof of
  Lemma lem:scaling of paper 1 (Section 4.5, lines 1256-1370 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6f). Definitions only.

  * `ccSc ρ f` := (2πi)⁻¹ ∮_{|z|=ρ} f(z) z⁻² dz, the Cauchy integral for f'(0) on the circle of
    radius ρ ("write the α,β,γ-derivatives as Cauchy integrals on circles of radius r₄",
    line 1298).
  * `Z1tSc x w α β`: Z^{(1)} (lines 1199-1200) as a function of x = s − 1, with every
    reciprocal 1/ζ(z) written as M6d's `zetaInvReg z` = (z − 1)/((z − 1)ζ(z)) (the continuation
    of 1/ζ, holomorphic on Re z > 1/2 under RH, 0 at z = 1; Lean's `riemannZeta 1` is a junk
    value and is never used through it). It equals `Z1Eu (1 + x) w α β` where no argument of a
    reciprocal is 1 (`Z1tSc_eq_Z1Eu`).
  * `Y2tSc x w w' α β γ`: (w + w') Z^{(2)} (lines 1201-1203), with ζ(1+w+w')(w+w') written as
    `zetaReg (1 + w + w')` and the reciprocals as `zetaInvReg`; Z^{(2)} = Y2tSc/(w + w').
  * `Phi1Sc q ρ s w` := ∂_β∂_α[Z^{(1)}A^{(1)}]_{α=β=0} as the iterated Cauchy integral (inner α,
    outer β, the order of `eqH1`); `Psi2Sc q ρ s w w'` the same for (w+w')Z^{(2)}A^{(2)} with
    three integrals (inner α, then β, outer γ, the order of `eqH2`), and
    `Phi2Sc` := `Psi2Sc`/(w + w').

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Principal
import ZetaGap.Paper1.S4Euler
import ZetaGap.Paper1.S4ScalingRes
import ZetaGap.Paper1.S4ZetaStrip
import ZetaGap.Paper1.S4DnuBound

open Complex

namespace ZetaGap.Paper1

/-- The Cauchy integral for the derivative at 0: (2πi)⁻¹ ∮_{|z|=ρ} f(z)/z² dz. -/
noncomputable def ccSc (ρ : ℝ) (f : ℂ → ℂ) : ℂ := resCirc (fun z => f z / z ^ 2) 0 ρ

/-- Z^{(1)} (lines 1199-1200) in the variable x = s − 1, reciprocals as `zetaInvReg`:
    ζ(1+x+α)ζ(1+x+β)ζ(1+w−x)ζ(1+w) · ζ(1+x)⁻¹ζ(1+w+α)⁻¹ζ(1+w+β)⁻¹. -/
noncomputable def Z1tSc (x w α β : ℂ) : ℂ :=
  riemannZeta (1 + x + α) * riemannZeta (1 + x + β) * riemannZeta (1 + w - x) *
    riemannZeta (1 + w) *
    (zetaInvReg (1 + x) * zetaInvReg (1 + w + α) * zetaInvReg (1 + w + β))

/-- (w + w') Z^{(2)} (lines 1201-1203) in the variable x = s − 1:
    ζ(1+x+α)ζ(1+x+β)ζ(1+x+γ)ζ(1+w−x)ζ(1+w) · (w+w')ζ(1+w+w') ·
    ζ(1+x)⁻¹ζ(1+x+w')⁻¹ζ(1+w+α)⁻¹ζ(1+w+β)⁻¹ζ(1+w+γ)⁻¹. -/
noncomputable def Y2tSc (x w w' α β γ : ℂ) : ℂ :=
  riemannZeta (1 + x + α) * riemannZeta (1 + x + β) * riemannZeta (1 + x + γ) *
    riemannZeta (1 + w - x) * riemannZeta (1 + w) * zetaReg (1 + w + w') *
    (zetaInvReg (1 + x) * zetaInvReg (1 + x + w') * zetaInvReg (1 + w + α) *
      zetaInvReg (1 + w + β) * zetaInvReg (1 + w + γ))

/-- ∂_β∂_α[Z^{(1)}A^{(1)}]_{α=β=0} as iterated Cauchy integrals on circles of radius ρ. -/
noncomputable def Phi1Sc (q : ℕ) (ρ : ℝ) (s w : ℂ) : ℂ :=
  ccSc ρ (fun β => ccSc ρ (fun α => Z1tSc (s - 1) w α β * A1Eu q s w α β))

/-- ∂_γ∂_β∂_α[(w+w')Z^{(2)}A^{(2)}]_{α=β=γ=0} as iterated Cauchy integrals. -/
noncomputable def Psi2Sc (q : ℕ) (ρ : ℝ) (s w w' : ℂ) : ℂ :=
  ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α =>
    Y2tSc (s - 1) w w' α β γ * A2Eu q s w w' α β γ)))

/-- ∂_γ∂_β∂_α[Z^{(2)}A^{(2)}]_{α=β=γ=0} = `Psi2Sc`/(w + w'). -/
noncomputable def Phi2Sc (q : ℕ) (ρ : ℝ) (s w w' : ℂ) : ℂ := Psi2Sc q ρ s w w' / (w + w')

end ZetaGap.Paper1
