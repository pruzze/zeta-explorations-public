/-
  ZetaGap/Paper1/S5MstarDefs.lean -- the limit function 𝓜*(a,b) of paper 1 (milestone M5e),
  lines 1732-1750 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:

      𝓜*(a,b) := (f(a,b) − e^{−(a+b)} f(−a,−b)) / (θ(a+b)),
      f(a,b) := ∫_0^1 (aθP(x) + P'(x))(bθP(x) + P'(x)) dx,

  "Since f(a,−a) = f(−a,a), 𝓜* is entire"; with I₂ = ∫P², J = ∫P'², ∫PP' = 1/2,
      𝓜*(a,b) = ab θ I₂ φ(ς) + ½(1 + e^{−ς}) + (J/θ) φ(ς),  ς = a+b, φ(ς) = (1 − e^{−ς})/ς.

  The Lean definition `Mstar` is this closed form, with φ(ς) := ∫_0^1 e^{−ςx} dx (entire,
  φ(0) = 1); `fMstar` is the paper's f. The identification with the paper's quotient for
  a + b ≠ 0 (which uses P(0) = 0, P(1) = 1 through ∫PP' = 1/2) is `Mstar_eq_div_smd`.
-/
import ZetaGap.Paper1.Defs

open Complex

namespace ZetaGap.Paper1

/-- f(a,b) := ∫_0^1 (aθP(x) + P'(x))(bθP(x) + P'(x)) dx (line 1735). -/
noncomputable def fMstar (θ : ℝ) (P : Polynomial ℝ) (a b : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (a * θ * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ)) *
    (b * θ * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ))

/-- φ(ς) := ∫_0^1 e^{−ςx} dx = (1 − e^{−ς})/ς (ς ≠ 0), φ(0) = 1. -/
noncomputable def phiMstar (ς : ℂ) : ℂ := ∫ x in (0 : ℝ)..1, cexp (-(ς * x))

/-- I₂ := ∫_0^1 P². -/
noncomputable def I2Mstar (P : Polynomial ℝ) : ℝ := ∫ x in (0 : ℝ)..1, P.eval x ^ 2

/-- J := ∫_0^1 P'². -/
noncomputable def JMstar (P : Polynomial ℝ) : ℝ := ∫ x in (0 : ℝ)..1, P.derivative.eval x ^ 2

/-- **𝓜*(a,b)** (lines 1732-1745), by its closed form
    ab θ I₂ φ(a+b) + ½(1 + e^{−(a+b)}) + (J/θ) φ(a+b). -/
noncomputable def Mstar (θ : ℝ) (P : Polynomial ℝ) (a b : ℂ) : ℂ :=
  a * b * θ * I2Mstar P * phiMstar (a + b) + (1 + cexp (-(a + b))) / 2 +
    JMstar P / θ * phiMstar (a + b)

end ZetaGap.Paper1
