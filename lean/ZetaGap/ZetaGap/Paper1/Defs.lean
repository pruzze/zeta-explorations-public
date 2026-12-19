/-
  ZetaGap/Paper1/Defs.lean

  Definitions for the formal statement of paper 1
  (`after-grh/paper1-arxiv/cgg-family-arxiv.tex`, arXiv edition; line
  numbers below refer to that file).

  Everything here is a definition against Mathlib's
  `DirichletCharacter.LFunction` (the analytic continuation of L(s,χ)).
  No property is claimed in this file; the properties the paper proves are
  either proved in the sibling files or carried as fields of
  `ZetaGap.Paper1.Paper1Inputs` (Inputs.lean), which is the trust boundary.
-/
import Mathlib
import ZetaGap.Prelude.RealIrreducible

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-! ## The zero counts of Section 1 (lines 66-71) -/

/-- "the zeros ρ = β + iγ of L(s,χ) with 0 < β < 1" (line 69-70):
    a zero of the analytically continued L-function in the open strip. -/
def IsZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : Prop :=
  LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- The zeros of L(s,χ) in the open strip with |γ| ≤ T (line 70). -/
def zerosUpTo {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | IsZero χ ρ ∧ |ρ.im| ≤ T}

/-- Multiplicity of ρ as a zero of L(·,χ): the analytic order. For χ ≠ 1 and
    a zero ρ this is ≥ 1 (`one_le_mult_of_isZero`, Statement.lean); the
    junk values of `analyticOrderNatAt` (0 when L ≡ 0 near ρ, or when L is
    not analytic at ρ) do not occur for χ ≠ 1. -/
noncomputable def mult {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt (LFunction χ) ρ

/-- N(T,χ): "the number of zeros ρ = β+iγ of L(s,χ) with 0<β<1 and |γ| ≤ T,
    counted with multiplicity" (lines 68-71). A finite sum over the zero set
    when that set is finite; `∑ᶠ` of an infinite support is 0, which is why
    `Theorem11Conclusion` asserts the finiteness of `zerosUpTo` alongside the
    inequality (finiteness is also proved unconditionally, `zerosUpTo_finite`). -/
noncomputable def N {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ zerosUpTo χ T, mult χ ρ

/-- The simple zeros among those counted by N(T,χ). -/
def simpleZerosUpTo {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ ∈ zerosUpTo χ T | mult χ ρ = 1}

/-- N_s(T,χ): "the number of those that are simple" (line 71). `Set.ncard`
    of an infinite set is 0, so a junk value can only make the paper's
    inequality harder, never easier. -/
noncomputable def Ns {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℕ :=
  (simpleZerosUpTo χ T).ncard

open Classical in
/-- "χ runs over the q − 2 non-principal characters modulo q" (line 67-68):
    the Dirichlet characters mod q other than the principal character `1`.
    For q prime there are q − 2 of them (`card_nonprincipal`, Statement.lean). -/
noncomputable def nonprincipal (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  Finset.univ.filter (· ≠ 1)

/-! ## Standing assumptions (lines 346-351): L, ω, σ -/

/-- L := log q (line 180). -/
noncomputable def Lq (q : ℕ) : ℝ := Real.log q

/-- ω := max(3, log L) (line 349). -/
noncomputable def omega (q : ℕ) : ℝ := max 3 (Real.log (Lq q))

/-- σ := ω L^{-1/2} (line 349), the width of the Gaussian in the weight. -/
noncomputable def sigma (q : ℕ) : ℝ := omega q * (Lq q) ^ (-(1 / 2 : ℝ))

/-- The height window T₀ ≤ T ≤ L^A = (log q)^A of Theorem 1.1 (line 80, 350). -/
def InWindow (A T₀ : ℝ) (q : ℕ) (T : ℝ) : Prop :=
  T₀ ≤ T ∧ T ≤ Real.log q ^ A

/-! ## The weight (Definition 2.2, lines 229-242) -/

/-- G_σ(u) := (σ√π)^{-1} e^{-u²/σ²} (line 231), for complex u. -/
noncomputable def Gauss (σ : ℝ) (u : ℂ) : ℂ :=
  ((σ : ℂ) * (Real.sqrt Real.pi : ℂ))⁻¹ * exp (-(u ^ 2) / (σ : ℂ) ^ 2)

/-- w(z) := (1/4 + z²)² ∫_{-T}^{T} G_σ(z − u) (1/4 + u²)^{-2} du (line 234), z ∈ ℂ. -/
noncomputable def w (σ T : ℝ) (z : ℂ) : ℂ :=
  (1 / 4 + z ^ 2) ^ 2 *
    ∫ u in (-T)..T, Gauss σ (z - (u : ℂ)) * ((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹

/-- w̃(s) := w((s − 1/2)/i) (line 235). -/
noncomputable def wtilde (σ T : ℝ) (s : ℂ) : ℂ := w σ T ((s - 1 / 2) / I)

/-- The weight on the real line, as a real number: w is real on ℝ
    (Lemma 2.3(a), line 256), so this is the paper's w(t) for real t.
    Only this real-valued restriction enters the counting argument of
    Section 7 (w(γ) with γ real). -/
noncomputable def wR (σ T : ℝ) (t : ℝ) : ℝ := (w σ T (t : ℂ)).re

/-- 𝔪(w) := (2π)^{-1} ∫_ℝ w(t) dt (line 237). -/
noncomputable def mw (σ T : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, wR σ T t

/-! ## Mollifier (lines 224-226) -/

/-- y := q^θ (line 225), the length of the mollifier. -/
noncomputable def ylen (θ : ℝ) (q : ℕ) : ℝ := (q : ℝ) ^ θ

/-- b(n) := μ(n) P(log(y/n)/log y) for n ≤ y, b(n) := 0 for n > y (line 225-226). -/
noncomputable def bcoef (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (n : ℕ) : ℝ :=
  if (n : ℝ) ≤ ylen θ q then
    (ArithmeticFunction.moebius n : ℝ) *
      P.eval (Real.log (ylen θ q / n) / Real.log (ylen θ q))
  else 0

/-- M(s,χ) := Σ_n b(n) χ(n) n^{-s} (line 226); the sum is over 1 ≤ n ≤ y. -/
noncomputable def M (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (bcoef θ P q n : ℂ) * χ n * (n : ℂ) ^ (-s)

/-- The admissible mollifier polynomials: "a real polynomial P with P(0) = 0
    and P(1) = 1" (line 224). -/
def AdmissibleP (P : Polynomial ℝ) : Prop := P.eval 0 = 0 ∧ P.eval 1 = 1

/-- P_θ(x) := −θx² + (1+θ)x (Lemma 7.5, line 2156). -/
noncomputable def Ptheta (θ : ℝ) : Polynomial ℝ :=
  Polynomial.C (-θ) * Polynomial.X ^ 2 + Polynomial.C (1 + θ) * Polynomial.X

/-! ## The constants of Section 7 -/

/-- ∫₀¹ P. -/
noncomputable def intP (P : Polynomial ℝ) : ℝ := ∫ x in (0 : ℝ)..1, P.eval x

/-- ∫₀¹ P². -/
noncomputable def intPsq (P : Polynomial ℝ) : ℝ := ∫ x in (0 : ℝ)..1, (P.eval x) ^ 2

/-- ∫₀¹ P'². -/
noncomputable def intDerivSq (P : Polynomial ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (P.derivative.eval x) ^ 2

/-- λ(θ,P) := 1/3 + θ∫₀¹P + θ²(∫₀¹P)² + (1/12θ)∫₀¹P'² (Theorem 7.2, lines 2075-2076). -/
noncomputable def lam (θ : ℝ) (P : Polynomial ℝ) : ℝ :=
  1 / 3 + θ * intP P + θ ^ 2 * (intP P) ^ 2 + 1 / (12 * θ) * intDerivSq P

/-- C_s(θ,P) := (1/2 + θ∫₀¹P)² / λ(θ,P) ((7.1), line 2137). -/
noncomputable def Cs (θ : ℝ) (P : Polynomial ℝ) : ℝ :=
  (1 / 2 + θ * intP P) ^ 2 / lam θ P

/-! ## The sums over zeros of Section 2.3 and Lemma 7.3 -/

/-- All zeros of L(s,χ) in the open strip (the index set of S₁(χ), S₂(χ), line 364-365). -/
def zerosStrip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Set ℂ := {ρ | IsZero χ ρ}

/-- The simple zeros of L(s,χ) in the open strip. -/
def simpleZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Set ℂ :=
  {ρ | IsZero χ ρ ∧ mult χ ρ = 1}

/-- The zeros of L(s,χ) in the open strip with |γ| > T ("the zeros outside
    [−T,T]", line 2209-2214). -/
def tailZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | IsZero χ ρ ∧ T < |ρ.im|}

/-- L'(ρ,χ) M(ρ,χ): the quantity whose weighted first and second moments
    over the zeros are S₁ and S₂ (lines 367-369). -/
noncomputable def LpM (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℂ :=
  deriv (LFunction χ) ρ * M θ P q χ ρ

/-- S₁(χ) := Σ_ρ w̃(ρ) L'(ρ,χ) M(ρ,χ), over the zeros in the strip with
    multiplicity (line 367). Here χ̄ = χ⁻¹ (the values of χ are roots of
    unity or 0), so L(s,χ̄) is `LFunction χ⁻¹ s`. -/
noncomputable def S1 (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) : ℂ :=
  ∑' ρ : zerosStrip χ, (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ

/-- S₂(χ) := Σ_ρ w̃(ρ) L'(ρ,χ) M(ρ,χ) L'(1−ρ,χ̄) M(1−ρ,χ̄), over the zeros in
    the strip with multiplicity (lines 368-369), with χ̄ = χ⁻¹. -/
noncomputable def S2 (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) : ℂ :=
  ∑' ρ : zerosStrip χ, (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ *
    LpM θ P q χ⁻¹ (1 - ρ)

/-- Σ_{ρ simple} w(γ) L'(ρ,χ) M(ρ,χ): S₁(χ) in the form of Lemma 7.3
    (zeros on the line, ρ = 1/2 + iγ, w̃(ρ) = w(γ); multiple zeros contribute 0). -/
noncomputable def S1simple (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) : ℂ :=
  ∑' ρ : simpleZeros χ, (wR (sigma q) T ρ.1.im : ℂ) * LpM θ P q χ ρ

/-- Σ_{ρ simple} w(γ) |L'(ρ,χ) M(ρ,χ)|²: S₂(χ) in the form of Lemma 7.3 (line 2118). -/
noncomputable def S2simple (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  ∑' ρ : simpleZeros χ, wR (sigma q) T ρ.1.im * ‖LpM θ P q χ ρ‖ ^ 2

/-- Σ_{ρ simple} w(γ): the weighted count of simple zeros (line 2121). -/
noncomputable def Wsimple (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  ∑' ρ : simpleZeros χ, wR (sigma q) T ρ.1.im

/-- Σ_{|γ|>T} w(γ) over all zeros outside [−T,T] (line 2209, 2212). -/
noncomputable def Wtail (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  ∑' ρ : tailZeros χ T, wR (sigma q) T ρ.1.im

end ZetaGap.Paper1
