/-
  ZetaGap/Paper1/S4EulerDefs.lean -- the objects of Proposition prop:euler of paper 1
  (Section 4.5, lines 1165-1209 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6e).

  Definitions only. Variables s, w, w', α, β, γ ∈ ℂ and x := s − 1 (line 1189).

  * `eAFEu α` = e_α, e_α(n) = n^{−α} (line 1165); `cAFEu α` = c_α := e_α * μ (line 1165);
    `muEEu w'` = μ e_{w'} (line 1176);
  * `f1AFEu α β` = f^{(1)} := c_α * e_β, `f2AFEu w' α β γ` = f^{(2)} := c_α * e_β * e_γ * (μ e_{w'})
    (lines 1176-1177);
  * `zlocEu p z` = (1 − p^{−z})^{−1}, the local factor of ζ(z) at p;
  * `fp1Eu p s α β`, `fp2Eu p s w' α β γ`: the local factors f^{(ν)}_p (lines 1179-1182). The paper
    writes (1−u)/((1−p^{−α}u)(1−p^{−β}u)) with u = p^{−s}; here p^{−α}u is written p^{−(s+α)}
    (equal for p ≥ 1 by `cpow_add`);
  * `fval1Eu p α β`, `fval2Eu p w' α β γ`: the values f^{(ν)}(p) at a prime (the coefficient of u in
    f^{(ν)}_p);
  * `GfEu f q s w` = 𝒢_f(s,w) (lines 1183-1185), with the inner m-sum written as M6d's
    `Dser f l (k*q) s` = Σ_{m≥1, (m,kq)=1} f(lm) m^{−s};
  * `EpEu p fp s w` = E_p (p ≠ q) and `EqEu q fq s w` = E_q (lines 1193-1196), as functions of the
    local factor f_p resp. the value f(q); `EfacEu f q p s w` the factor of 𝒢_f at p;
  * `Z1Eu`, `Z2Eu` = Z^{(1)}, Z^{(2)} (lines 1198-1203); `Zp1Eu`, `Zp2Eu` their local factors at p;
  * `Ap1Eu`, `Ap2Eu` = A_p := E_p/Z_p for p ≠ q, `Aq1Eu`, `Aq2Eu` = A_q, `Aloc1Eu`, `Aloc2Eu` the factor at
    any prime p, `A1Eu`, `A2Eu` = A^{(ν)} := ∏_p A_p (lines 1204-1206, 1219);
  * `InR1Eu`, `InR2Eu`: the region ℛ (lines 1189-1191) for ν = 1 (variables s, w, α, β) and ν = 2;
    `InR1oEu`, `InR2oEu` its interior (strict inequalities).

  Junk values: `zlocEu p z` is (1 − p^{−z})⁻¹, Lean's 0⁻¹ = 0 where p^{−z} = 1; on ℛ every z
  that occurs has Re z ≥ 4/5, so |p^{−z}| ≤ 2^{−4/5} < 1. `Ap1Eu` etc. divide by `Zp1Eu`, which is
  nonzero on ℛ. `Z1Eu`, `Z2Eu` contain `riemannZeta` at points that may be 1 and inverses of ζ;
  they are only used where all arguments have real part > 1 (prop:euler) or off the poles.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4DnuDefs

open Complex

namespace ZetaGap.Paper1

/-! ## The arithmetic functions (lines 1165-1177) -/

/-- e_α(n) := n^{−α} (n ≥ 1), e_α(0) := 0 (line 1165). -/
noncomputable def eAFEu (α : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (n : ℂ) ^ (-α), by simp⟩

/-- c_α := e_α * μ (line 1165), the coefficients of ζ(s+α)/ζ(s). -/
noncomputable def cAFEu (α : ℂ) : ArithmeticFunction ℂ :=
  eAFEu α * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)

/-- μ e_{w'}: n ↦ μ(n) n^{−w'} (line 1176). -/
noncomputable def muEEu (w' : ℂ) : ArithmeticFunction ℂ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℂ).pmul (eAFEu w')

/-- f^{(1)} := c_α * e_β (line 1176). -/
noncomputable def f1AFEu (α β : ℂ) : ArithmeticFunction ℂ := cAFEu α * eAFEu β

/-- f^{(2)} := c_α * e_β * e_γ * (μ e_{w'}) (lines 1176-1177). -/
noncomputable def f2AFEu (w' α β γ : ℂ) : ArithmeticFunction ℂ := cAFEu α * eAFEu β * eAFEu γ * muEEu w'

/-! ## Local factors (lines 1178-1182) -/

/-- The local factor of ζ(z) at p: (1 − p^{−z})^{−1}. -/
noncomputable def zlocEu (p : ℕ) (z : ℂ) : ℂ := (1 - (p : ℂ) ^ (-z))⁻¹

/-- f^{(1)}_p = (1−u)/((1−p^{−α}u)(1−p^{−β}u)), u = p^{−s} (line 1180), with p^{−α}u written
    p^{−(s+α)}. -/
noncomputable def fp1Eu (p : ℕ) (s α β : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-s)) * zlocEu p (s + α) * zlocEu p (s + β)

/-- f^{(2)}_p = (1−u)(1−p^{−w'}u)/((1−p^{−α}u)(1−p^{−β}u)(1−p^{−γ}u)) (lines 1180-1181). -/
noncomputable def fp2Eu (p : ℕ) (s w' α β γ : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-(s + w'))) * zlocEu p (s + α) * zlocEu p (s + β) *
    zlocEu p (s + γ)

/-- f^{(1)}(p) = p^{−α} + p^{−β} − 1 for a prime p. -/
noncomputable def fval1Eu (p : ℕ) (α β : ℂ) : ℂ := (p : ℂ) ^ (-α) + (p : ℂ) ^ (-β) - 1

/-- f^{(2)}(p) = p^{−α} + p^{−β} + p^{−γ} − 1 − p^{−w'} for a prime p. -/
noncomputable def fval2Eu (p : ℕ) (w' α β γ : ℂ) : ℂ :=
  (p : ℂ) ^ (-α) + (p : ℂ) ^ (-β) + (p : ℂ) ^ (-γ) - 1 - (p : ℂ) ^ (-w')

/-! ## 𝒢_f and its Euler factors (lines 1183-1196) -/

/-- 𝒢_f(s,w) := Σ_{k,l} μ(l) k^{s−1−w} φ(k)^{−1} l^{−1−w} Σ_{(m,kq)=1} f(ml) m^{−s}, over
    coprime squarefree k, l ≥ 1 (lines 1183-1185). -/
noncomputable def GfEu (f : ℕ → ℂ) (q : ℕ) (s w : ℂ) : ℂ :=
  ∑' k : ℕ, ∑' l : ℕ,
    if 1 ≤ k ∧ 1 ≤ l ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l then
      ((ArithmeticFunction.moebius l : ℤ) : ℂ) * (k : ℂ) ^ (s - 1 - w) / ((Nat.totient k : ℕ) : ℂ) *
        (l : ℂ) ^ (-1 - w) * Dser f l (k * q) s
    else 0

/-- E_p := f_p(s)(1 − p^{x−w}) + p^{x−w} p/(p−1) for p ≠ q (line 1194), x = s − 1. -/
noncomputable def EpEu (p : ℕ) (fp s w : ℂ) : ℂ :=
  fp * (1 - (p : ℂ) ^ (s - 1 - w)) + (p : ℂ) ^ (s - 1 - w) * ((p : ℂ) / ((p : ℂ) - 1))

/-- E_q := 1 + q^{x−w}/(q−1) − q^{−1−w} f(q) (line 1195). -/
noncomputable def EqEu (q : ℕ) (fq s w : ℂ) : ℂ :=
  1 + (q : ℂ) ^ (s - 1 - w) / ((q : ℂ) - 1) - (q : ℂ) ^ (-1 - w) * fq

/-- The Euler factor of 𝒢_f at a prime p: E_q for p = q, and E_p with
    f_p(s) = Σ_{a≥0} f(p^a) p^{−as} otherwise. -/
noncomputable def EfacEu (f : ℕ → ℂ) (q p : ℕ) (s w : ℂ) : ℂ :=
  if p = q then EqEu q (f q) s w
  else EpEu p (∑' a : ℕ, f (p ^ a) * ((p : ℂ) ^ (-s)) ^ a) s w

/-! ## Z^{(ν)} and its local factors (lines 1198-1203) -/

/-- Z^{(1)} = ζ(s+α)ζ(s+β)ζ(1+w−x)ζ(1+w) / (ζ(s)ζ(1+w+α)ζ(1+w+β)) (lines 1199-1200). -/
noncomputable def Z1Eu (s w α β : ℂ) : ℂ :=
  riemannZeta (s + α) * riemannZeta (s + β) * riemannZeta (1 + w - (s - 1)) * riemannZeta (1 + w) /
    (riemannZeta s * riemannZeta (1 + w + α) * riemannZeta (1 + w + β))

/-- Z^{(2)} = ζ(s+α)ζ(s+β)ζ(s+γ)ζ(1+w−x)ζ(1+w)ζ(1+w+w') /
    (ζ(s)ζ(s+w')ζ(1+w+α)ζ(1+w+β)ζ(1+w+γ)) (lines 1201-1203). -/
noncomputable def Z2Eu (s w w' α β γ : ℂ) : ℂ :=
  riemannZeta (s + α) * riemannZeta (s + β) * riemannZeta (s + γ) *
      riemannZeta (1 + w - (s - 1)) * riemannZeta (1 + w) * riemannZeta (1 + w + w') /
    (riemannZeta s * riemannZeta (s + w') * riemannZeta (1 + w + α) * riemannZeta (1 + w + β) *
      riemannZeta (1 + w + γ))

/-- The local factor of Z^{(1)} at p (each ζ(z) replaced by (1 − p^{−z})^{−1}). -/
noncomputable def Zp1Eu (p : ℕ) (s w α β : ℂ) : ℂ :=
  zlocEu p (s + α) * zlocEu p (s + β) * zlocEu p (1 + w - (s - 1)) * zlocEu p (1 + w) *
    ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-(1 + w + α))) * (1 - (p : ℂ) ^ (-(1 + w + β))))

/-- The local factor of Z^{(2)} at p. -/
noncomputable def Zp2Eu (p : ℕ) (s w w' α β γ : ℂ) : ℂ :=
  zlocEu p (s + α) * zlocEu p (s + β) * zlocEu p (s + γ) * zlocEu p (1 + w - (s - 1)) * zlocEu p (1 + w) *
      zlocEu p (1 + w + w') *
    ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-(s + w'))) * (1 - (p : ℂ) ^ (-(1 + w + α))) *
      (1 - (p : ℂ) ^ (-(1 + w + β))) * (1 - (p : ℂ) ^ (-(1 + w + γ))))

/-! ## A^{(ν)} (lines 1204-1206, 1219) -/

/-- A_p := E_p/Z_p for p ≠ q, ν = 1. -/
noncomputable def Ap1Eu (p : ℕ) (s w α β : ℂ) : ℂ := EpEu p (fp1Eu p s α β) s w / Zp1Eu p s w α β

/-- A_p := E_p/Z_p for p ≠ q, ν = 2. -/
noncomputable def Ap2Eu (p : ℕ) (s w w' α β γ : ℂ) : ℂ :=
  EpEu p (fp2Eu p s w' α β γ) s w / Zp2Eu p s w w' α β γ

/-- A_q := E_q/Z_q, ν = 1. -/
noncomputable def Aq1Eu (q : ℕ) (s w α β : ℂ) : ℂ := EqEu q (fval1Eu q α β) s w / Zp1Eu q s w α β

/-- A_q := E_q/Z_q, ν = 2. -/
noncomputable def Aq2Eu (q : ℕ) (s w w' α β γ : ℂ) : ℂ :=
  EqEu q (fval2Eu q w' α β γ) s w / Zp2Eu q s w w' α β γ

/-- The factor of A^{(1)} at a prime p. -/
noncomputable def Aloc1Eu (q p : ℕ) (s w α β : ℂ) : ℂ :=
  if p = q then Aq1Eu q s w α β else Ap1Eu p s w α β

/-- The factor of A^{(2)} at a prime p. -/
noncomputable def Aloc2Eu (q p : ℕ) (s w w' α β γ : ℂ) : ℂ :=
  if p = q then Aq2Eu q s w w' α β γ else Ap2Eu p s w w' α β γ

/-- A^{(1)} := ∏_p A_p (line 1204). -/
noncomputable def A1Eu (q : ℕ) (s w α β : ℂ) : ℂ := ∏' p : Nat.Primes, Aloc1Eu q p s w α β

/-- A^{(2)} := ∏_p A_p (line 1204). -/
noncomputable def A2Eu (q : ℕ) (s w w' α β γ : ℂ) : ℂ := ∏' p : Nat.Primes, Aloc2Eu q p s w w' α β γ

/-! ## The region ℛ (lines 1189-1191) -/

/-- ℛ for ν = 1: Re s ≥ 9/10, Re w ≥ −1/10, Re(x − w) ≤ 1/5, |Re α|, |Re β| ≤ 1/10. -/
def InR1Eu (s w α β : ℂ) : Prop :=
  9 / 10 ≤ s.re ∧ -(1 / 10) ≤ w.re ∧ (s - 1 - w).re ≤ 1 / 5 ∧ |α.re| ≤ 1 / 10 ∧ |β.re| ≤ 1 / 10

/-- ℛ for ν = 2: in addition Re w' ≥ −1/10 and |Re γ| ≤ 1/10. -/
def InR2Eu (s w w' α β γ : ℂ) : Prop :=
  InR1Eu s w α β ∧ -(1 / 10) ≤ w'.re ∧ |γ.re| ≤ 1 / 10

/-- The interior of ℛ for ν = 1 (strict inequalities). -/
def InR1oEu (s w α β : ℂ) : Prop :=
  9 / 10 < s.re ∧ -(1 / 10) < w.re ∧ (s - 1 - w).re < 1 / 5 ∧ |α.re| < 1 / 10 ∧ |β.re| < 1 / 10

/-- The interior of ℛ for ν = 2. -/
def InR2oEu (s w w' α β γ : ℂ) : Prop :=
  InR1oEu s w α β ∧ -(1 / 10) < w'.re ∧ |γ.re| < 1 / 10

theorem InR1oEu.inR1 {s w α β : ℂ} (h : InR1oEu s w α β) : InR1Eu s w α β :=
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩

theorem InR2oEu.inR2 {s w w' α β γ : ℂ} (h : InR2oEu s w w' α β γ) : InR2Eu s w w' α β γ :=
  ⟨h.1.inR1, h.2.1.le, h.2.2.le⟩

end ZetaGap.Paper1
