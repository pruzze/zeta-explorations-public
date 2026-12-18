/-
  ZetaGap/Paper1/S5SsumADefs.lean -- definitions for Lemma lem:Ssum(a) of paper 1
  (milestone M5e), lines 1563-1632 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:

      S(ξ,η) = (log y)^{−1} ∫_0^1 (ξ log y P(x) + P'(x))(η log y P(x) + P'(x)) dx
               + O((log y)^{−2})       uniformly for |ξ|, |η| ≤ C₁/log y.

  * `Hser ξ η z w` := Σ_d J_{1+ξ+η}(d) μ(d)² d^{−(1+ξ+z)} d^{−(1+η+w)} E_d(1+ξ+z)^{−1}
    E_d(1+η+w)^{−1}, the d-series to which the double Dirichlet series F(z,w) of the paper
    (line 1581) reduces after the decomposition over common divisors (M5c): on
    Re z = Re w = 1, F(z,w) = ζ(1+ξ+z)^{−1} ζ(1+η+w)^{−1} H(ξ,η,z,w);
  * `Aloc p ξ η z w`, `Afun` := ∏_p Aloc p: the Euler product A of the paper (lines 1584-1587),
    with local factor (1 + p^{−s}λ_p)(1 − p^{−s}), s = 1+z+w,
    λ_p = (1 − p^{−c})/((1 − p^{−a})(1 − p^{−b})), a = 1+ξ+z, b = 1+η+w, c = 1+ξ+η.
    This is exactly the paper's local factor (1 − X − Y + W)(1 − W)/((1 − X)(1 − Y)),
    X = p^{−a}, Y = p^{−b}, W = p^{−s}: (1 − X)(1 − Y) + W(1 − p^{−c}) = 1 − X − Y + W since
    XY = W p^{−c}. The form with λ_p comes from J_c (for squarefree d,
    J_c(d) d^{−a} d^{−b} = d^{−s} E_d(c));
  * `AProps A`: the analytic properties of A that the contour argument uses (holomorphy in
    z and in w separately, joint continuity, boundedness, A − 1 = O(|ξ|+|η|+|z|+|w|) near 0);
  * `zetaRegS5 s` := ζ(1+s) − 1/s, an entire function (the slope of s ↦ Z(1+s) at 0);
  * `SmainLy P Ly ξ η` := Ly^{−1} ∫_0^1 (ξ Ly P(x) + P'(x))(η Ly P(x) + P'(x)) dx, and
    `SsumMain θ P q` the same with Ly = log y.
-/
import ZetaGap.Paper1.S5SsumBound
import ZetaGap.Paper1.S5DShift
import ZetaGap.Paper1.S4Residue

open Complex

namespace ZetaGap.Paper1

/-- The d-series H(ξ,η,z,w) := Σ_{d ≥ 1} J_{1+ξ+η}(d) · μ(d) d^{−(1+ξ+z)} E_d(1+ξ+z)^{−1} ·
    μ(d) d^{−(1+η+w)} E_d(1+η+w)^{−1} (the d = 0 term is 0: J_c(0) = 0). -/
noncomputable def Hser (ξ η z w : ℂ) : ℂ :=
  ∑' d : ℕ, Jfun (1 + ξ + η) d *
    ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + ξ + z)) * (Efac d (1 + ξ + z))⁻¹) *
    ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + η + w)) * (Efac d (1 + η + w))⁻¹)

/-- The local factor of A at p: (1 + p^{−s} λ_p)(1 − p^{−s}) with s = 1+z+w and
    λ_p = (1 − p^{−(1+ξ+η)}) / ((1 − p^{−(1+ξ+z)})(1 − p^{−(1+η+w)})). -/
noncomputable def Aloc (p : ℕ) (ξ η z w : ℂ) : ℂ :=
  (1 + (p : ℂ) ^ (-(1 + z + w)) *
      ((1 - (p : ℂ) ^ (-(1 + ξ + η))) /
        ((1 - (p : ℂ) ^ (-(1 + ξ + z))) * (1 - (p : ℂ) ^ (-(1 + η + w)))))) *
    (1 - (p : ℂ) ^ (-(1 + z + w)))

/-- A(ξ,η,z,w) := ∏_p Aloc p (line 1584), the Euler product over the primes. -/
noncomputable def Afun (ξ η z w : ℂ) : ℂ := ∏' p : Nat.Primes, Aloc p ξ η z w

/-- The region where A is holomorphic (open): ‖ξ‖, ‖η‖ ≤ 1/8 fixed, and
    Re(ξ+z), Re(η+w), Re(z+w) > −7/16. -/
def AOpen (ξ η z w : ℂ) : Prop :=
  -7 / 16 < (ξ + z).re ∧ -7 / 16 < (η + w).re ∧ -7 / 16 < (z + w).re

/-- The closed region where A is bounded: Re(ξ+z), Re(η+w), Re(z+w) ≥ −3/8. -/
def AClosed (ξ η z w : ℂ) : Prop :=
  -3 / 8 ≤ (ξ + z).re ∧ -3 / 8 ≤ (η + w).re ∧ -3 / 8 ≤ (z + w).re

/-- **The analytic properties of A used by the contour argument** (line 1584-1588 and the
    proof of (a)): holomorphic in z and in w separately on `AOpen`, jointly continuous in
    (z,w) there, bounded on `AClosed`, and A − 1 = O(|ξ|+|η|+|z|+|w|) near 0 (A(0,0,0,0) = 1),
    all for ‖ξ‖, ‖η‖ ≤ 1/8. -/
structure AProps (A : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop where
  diff_z : ∀ ξ η z w : ℂ, ‖ξ‖ ≤ 1 / 8 → ‖η‖ ≤ 1 / 8 → AOpen ξ η z w →
    DifferentiableAt ℂ (fun z' => A ξ η z' w) z
  diff_w : ∀ ξ η z w : ℂ, ‖ξ‖ ≤ 1 / 8 → ‖η‖ ≤ 1 / 8 → AOpen ξ η z w →
    DifferentiableAt ℂ (fun w' => A ξ η z w') w
  cont : ∀ ξ η : ℂ, ‖ξ‖ ≤ 1 / 8 → ‖η‖ ≤ 1 / 8 →
    ContinuousOn (fun p : ℂ × ℂ => A ξ η p.1 p.2) {p | AOpen ξ η p.1 p.2}
  bound : ∃ K : ℝ, ∀ ξ η z w : ℂ, ‖ξ‖ ≤ 1 / 8 → ‖η‖ ≤ 1 / 8 → AClosed ξ η z w →
    ‖A ξ η z w‖ ≤ K
  lip : ∃ K : ℝ, ∀ ξ η z w : ℂ, ‖ξ‖ ≤ 1 / 16 → ‖η‖ ≤ 1 / 16 → ‖z‖ ≤ 1 / 16 → ‖w‖ ≤ 1 / 16 →
    ‖A ξ η z w - 1‖ ≤ K * (‖ξ‖ + ‖η‖ + ‖z‖ + ‖w‖)

/-- ζ(1+s) − 1/s, an entire function: the slope at 0 of s ↦ Z(1+s), Z(s) = (s−1)ζ(s). -/
noncomputable def zetaRegS5 (s : ℂ) : ℂ := dslope (fun s => Zfun (1 + s)) 0 s

/-- The main term with a free parameter Ly:
    Ly^{−1} ∫_0^1 (ξ Ly P(x) + P'(x)) (η Ly P(x) + P'(x)) dx. -/
noncomputable def SmainLy (P : Polynomial ℝ) (Ly : ℝ) (ξ η : ℂ) : ℂ :=
  (1 / (Ly : ℂ)) * ∫ x in (0 : ℝ)..1,
    (ξ * Ly * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ)) *
      (η * Ly * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ))

/-- **The main term of Lemma lem:Ssum(a)** (line 1566):
    (log y)^{−1} ∫_0^1 (ξ log y P(x) + P'(x))(η log y P(x) + P'(x)) dx, y = q^θ. -/
noncomputable def SsumMain (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (ξ η : ℂ) : ℂ :=
  SmainLy P (Real.log (ylen θ q)) ξ η

/-- The integrand of the double Mellin integral for S (lines 1577-1581), with F(z,w)
    written as ζ(1+ξ+z)^{−1} ζ(1+η+w)^{−1} H(ξ,η,z,w):
    y^z y^w P̂(z) P̂(w) ζ(1+ξ+z)^{−1} ζ(1+η+w)^{−1} H(ξ,η,z,w). -/
noncomputable def SsumKer (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (ξ η z w : ℂ) : ℂ :=
  ((ylen θ q : ℝ) : ℂ) ^ z * ((ylen θ q : ℝ) : ℂ) ^ w *
    Phat P (Real.log (ylen θ q)) z * Phat P (Real.log (ylen θ q)) w *
    zetaInv (1 + ξ + z) * zetaInv (1 + η + w) * Hser ξ η z w

end ZetaGap.Paper1
