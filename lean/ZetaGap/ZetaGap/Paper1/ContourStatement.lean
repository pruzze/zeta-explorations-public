/-
  ZetaGap/Paper1/ContourStatement.lean -- the quantities R₁, I_ν, M₁, M₂ of
  Section 2.3 of paper 1 and the statement of Proposition 2.4 as a `Prop`
  (milestone M3a). Nothing here is assumed: `ContourIdentityProp` is a
  definition, not a field of any input structure; what is proved of it is the
  residue theorem on finite rectangles (ContourIdentity.lean). See
  PAPER1-M3a.md for what remains.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  Lines 381-392: with A₁ = (L'/L)L' and A₂ = (L'/L)L'²M on Re s = 3/2 (the
  Dirichlet series A_ν(s,χ) of line 381-382 are these functions there),
    R₁(χ) := (1/2πi)∫_{(3/2)} [ℓ_κ²L + 2ℓ_κL' + (L'/L)L'](s,χ) M(s,χ) w̃(s) ds,
    I_ν(χ) := (1/2πi)∫_{(3/2)} X(1−s,χ̄) A_ν(s,χ) M(1−s,χ̄) w̃(s) ds,
    M₁(χ) := −(1/2π)∫_ℝ ℓ_κ(1/2+it)³ |LM(1/2+it,χ)|² w(t) dt,
    M₂(χ) := (3/2π)∫_ℝ ℓ_κ(1/2+it) |L'M(1/2+it,χ)|² w(t) dt.
  Here (1/2πi)∫_{(c)} f(s) ds = (2π)⁻¹ ∫_ℝ f(c+it) dt (ds = i dt), ℓ_κ(1/2+it) is
  the real number `ellHalf κ q t` (`ell_half`), and X(1−s,χ̄) = `Xbar χ s`.
-/
import ZetaGap.Paper1.ContourIdentity

open DirichletCharacter Complex MeasureTheory

namespace ZetaGap.Paper1

/-- (1/2πi) ∫_{(c)} f(s) ds := (2π)⁻¹ ∫_ℝ f(c + it) dt. -/
noncomputable def lineInt (f : ℂ → ℂ) (c : ℝ) : ℂ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, f (c + t * I)

section Quantities

variable (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ)

/-- S₁(χ) with a general σ (line 365-367); `S1 θ P q χ T = S1w θ P q χ (sigma q) T` by `rfl`. -/
noncomputable def S1w : ℂ :=
  ∑' ρ : zerosStrip χ, (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ

/-- S₂(χ) with a general σ (line 368-369). -/
noncomputable def S2w : ℂ :=
  ∑' ρ : zerosStrip χ, (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ * LpM θ P q χ⁻¹ (1 - ρ)

theorem S1_eq_S1w : S1 θ P q χ T = S1w θ P q χ (sigma q) T := rfl

theorem S2_eq_S2w : S2 θ P q χ T = S2w θ P q χ (sigma q) T := rfl

/-- R₁(χ) (lines 383-384); its integrand is `G1`. -/
noncomputable def R1 : ℂ := lineInt (G1 θ P q χ σ T) (3 / 2)

/-- I₁(χ) (lines 385-386, ν = 1): the integrand is X(1−s,χ̄)(L'/L)(s,χ)L'(s,χ)M(1−s,χ̄)w̃(s). -/
noncomputable def I1 : ℂ :=
  lineInt (fun s => Xbar χ s * (logDeriv (LFunction χ) s * deriv (LFunction χ) s) *
    M θ P q χ⁻¹ (1 - s) * wtilde σ T s) (3 / 2)

/-- I₂(χ) (lines 385-386, ν = 2); its integrand is `G2`. -/
noncomputable def I2 : ℂ := lineInt (G2 θ P q χ σ T) (3 / 2)

/-- M₁(χ) (lines 387-388). -/
noncomputable def M1 : ℝ :=
  -(2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf (kappa χ) q t ^ 3 *
    ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 * wR σ T t

/-- M₂(χ) (lines 389-390). -/
noncomputable def M2 : ℝ :=
  3 * (2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf (kappa χ) q t *
    ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 * wR σ T t

end Quantities

/-- **Proposition 2.4** (lines 395-401), as a `Prop`: "Let 0 < σ ≤ 1, T > 0 and y < q.
    For every non-principal χ modulo q, without hypothesis on the zeros,
    S₁(χ) = R₁(χ) − I₁(χ̄), S₂(χ) = M₁(χ) + M₂(χ) − 2 Re I₂(χ)", with q prime (line 66)
    and χ̄ = χ⁻¹. Not proved in M3a; see `rect_identity_G1`, `rect_identity_G2` for the
    residue theorem on finite rectangles. -/
def ContourIdentityProp : Prop :=
  ∀ (q : ℕ) [NeZero q], q.Prime → ∀ (θ : ℝ) (P : Polynomial ℝ) (σ T : ℝ),
    0 < σ → σ ≤ 1 → 0 < T → ylen θ q < q →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      S1w θ P q χ σ T = R1 θ P q χ σ T - I1 θ P q χ⁻¹ σ T ∧
      S2w θ P q χ σ T = ((M1 θ P q χ σ T + M2 θ P q χ σ T : ℝ) : ℂ) - 2 * ((I2 θ P q χ σ T).re : ℂ)

end ZetaGap.Paper1
