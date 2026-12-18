/-
  ZetaGap/Paper1/ContourDefs.lean -- the objects of Section 2 of paper 1 that
  Proposition 2.4 (the contour identity) is about (milestone M3a, pace test):
  the factor X of the functional equation (eq:X), ℓ_κ, (eq:FEdiff), Lemma 2.1,
  and the quantities R₁, I_ν, M₁, M₂.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  The functional equation is taken from Mathlib
  (`DirichletCharacter.IsPrimitive.completedLFunction_one_sub`, through the
  vendored `Zeta23.ThmE.completedLSym_one_sub`): for primitive χ mod q,
    Λ_sym(1−s, χ) = ε(χ) Λ_sym(s, χ⁻¹),   Λ_sym(s,χ) := q^{s/2} Γ_ℝ(s+κ) L(s,χ)
  (Γ_ℝ(s) = π^{-s/2} Γ(s/2)). Dividing out the Gamma factors gives
  L(1−s, χ̄) = X(1−s, χ̄) L(s, χ) with

    X(1−s, χ̄) = ε(χ̄) q^{s−1/2} Γ_ℝ(s+κ) / Γ_ℝ(1−s+κ),          (`Xbar χ s`)

  which is (eq:X), lines 185-188, in Gamma-quotient form (the paper's form
  with Γ(s)(e^{-πis/2} + χ(−1)e^{πis/2}) is Legendre's duplication formula
  plus the reflection formula applied to this quotient; Mathlib's
  `Gammaℝ_div_Gammaℝ_one_sub` is that computation for even χ). Here χ̄ = χ⁻¹
  as everywhere in the development (Defs.lean). Then

    ℓ_κ(s) = −(X'/X)(s,χ) = log(q/π) + ½ψ((1−s+κ)/2) + ½ψ((s+κ)/2)   (line 191-192)

  is the logarithmic derivative of s ↦ X(1−s, χ̄) (`logDeriv_Xbar`), and
  differentiating the functional equation gives (eq:FEdiff), lines 197-200.

  Junk values. Mathlib's Γ vanishes at the poles (`Gamma_neg_nat_eq_zero`),
  so `Xbar χ s` is 0 at the poles of the true X(1−s,χ̄) (s = 0 for even χ)
  and `Xbar χ⁻¹ (1−s)` (the paper's X(s,χ)) is 0 where the true function has
  a pole (s = 1 for even χ). Every statement below carries the hypotheses
  Γ_ℝ(s+κ) ≠ 0, Γ_ℝ(1−s+κ) ≠ 0 that exclude these points; on the strip
  −1/2 ≤ Re s ≤ 3/2 they fail only at s = 0, 1 for even χ (Lemma 2.1).
-/
import ZetaGap.Paper1.ExplicitFormula
import ZetaGap.Upstream.ThmE.CountByIntegralChi
import ZetaGap.Upstream.ThmE.SeamL
import ZetaGap.Upstream.ThmE.FoldChi
import ZetaGap.Upstream.GammaFacts

open DirichletCharacter Complex MeasureTheory

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## Primitivity and parity -/

/-- For q prime every non-principal χ mod q is primitive (line 67-68). -/
theorem isPrimitive_of_prime (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    χ.IsPrimitive := by
  rw [isPrimitive_def]
  rcases (Nat.dvd_prime hq).mp (conductor_dvd_level χ) with h | h
  · exact absurd (eq_one_iff_conductor_eq_one.mpr h) hχ
  · exact h

omit [NeZero q] in
theorem one_lt_of_prime (hq : q.Prime) : 1 < q := hq.one_lt

omit [NeZero q] in
theorem inv_apply_neg_one (χ : DirichletCharacter ℂ q) : χ⁻¹ (-1) = χ (-1) := by
  rw [MulChar.inv_apply_eq_inv']
  have h : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  exact inv_eq_of_mul_eq_one_right h

/-- The Gamma factor of Mathlib is Γ_ℝ(s + κ) with the κ of line 180-181. -/
theorem gammaFactor_eq (χ : DirichletCharacter ℂ q) (s : ℂ) :
    gammaFactor χ s = Gammaℝ (s + kappa χ) := by
  unfold gammaFactor kappa
  by_cases h : χ (-1) = 1
  · have he : χ.Even := h
    simp [he, h]
  · have ho : ¬ χ.Even := h
    simp [ho, h]

theorem kappa_inv (χ : DirichletCharacter ℂ q) : kappa χ⁻¹ = kappa χ := by
  unfold kappa; rw [inv_apply_neg_one]

/-! ## X(1−s, χ̄) and the functional equation -/

/-- X(1−s, χ̄) of (eq:X), lines 185-188, in Gamma-quotient form:
    ε(χ̄) q^{s−1/2} Γ_ℝ(s+κ)/Γ_ℝ(1−s+κ), with χ̄ = χ⁻¹ and ε = `rootNumber`. -/
noncomputable def Xbar (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  rootNumber χ⁻¹ * (q : ℂ) ^ (s - 1 / 2) * Gammaℝ (s + kappa χ) / Gammaℝ (1 - s + kappa χ)

theorem q_ne_zero_C : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q

theorem qpow_ne_zero (s : ℂ) : (q : ℂ) ^ s ≠ 0 := by
  rw [Ne, cpow_eq_zero_iff]; exact fun h => q_ne_zero_C h.1

/-- Λ_sym(s,χ) = q^{s/2} Γ_ℝ(s+κ) L(s,χ) wherever Γ_ℝ(s+κ) ≠ 0 (q > 1). -/
theorem completedLSym_eq (hq : 1 < q) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hγ : Gammaℝ (s + kappa χ) ≠ 0) :
    Zeta23.ThmE.completedLSym χ s = (q : ℂ) ^ (s / 2) * Gammaℝ (s + kappa χ) * LFunction χ s := by
  unfold Zeta23.ThmE.completedLSym
  rw [LFunction_eq_completed_div_gammaFactor χ s (Or.inr (by omega)), gammaFactor_eq]
  field_simp

/-- **The functional equation** (line 183-184): L(1−s, χ̄) = X(1−s, χ̄) L(s, χ)
    for primitive χ mod q > 1 and Γ_ℝ(s+κ) ≠ 0. -/
theorem LFunction_one_sub_eq (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    {s : ℂ} (hγ : Gammaℝ (s + kappa χ) ≠ 0) :
    LFunction χ⁻¹ (1 - s) = Xbar χ s * LFunction χ s := by
  have hprim' : (χ⁻¹).IsPrimitive := by
    rw [isPrimitive_def, conductor_inv]; exact hprim
  have hFE := Zeta23.ThmE.completedLSym_one_sub hprim' s
  rw [inv_inv, completedLSym_eq hq χ hγ] at hFE
  have hL : LFunction χ⁻¹ (1 - s) =
      Zeta23.ThmE.completedLSym χ⁻¹ (1 - s) /
        ((q : ℂ) ^ ((1 - s) / 2) * Gammaℝ (1 - s + kappa χ)) := by
    unfold Zeta23.ThmE.completedLSym
    rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr (by omega)), gammaFactor_eq,
      kappa_inv]
    have := qpow_ne_zero (q := q) ((1 - s) / 2)
    field_simp
  rw [hL, hFE]
  unfold Xbar
  have hq0 := q_ne_zero_C (q := q)
  have hpow : (q : ℂ) ^ (s / 2) / (q : ℂ) ^ ((1 - s) / 2) = (q : ℂ) ^ (s - 1 / 2) := by
    rw [← cpow_sub _ _ hq0]; congr 1; ring
  have hp1 : (q : ℂ) ^ ((1 - s) / 2) ≠ 0 := qpow_ne_zero _
  rw [← hpow]
  field_simp

/-- ε(χ) ε(χ̄) = 1 for primitive χ mod q > 1 (from the functional equation applied twice). -/
theorem rootNumber_mul_rootNumber_inv (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) : rootNumber χ * rootNumber χ⁻¹ = 1 := by
  have hprim' : (χ⁻¹).IsPrimitive := by
    rw [isPrimitive_def, conductor_inv]; exact hprim
  have hχ1 := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have h1 := Zeta23.ThmE.completedLSym_one_sub hprim (1 - (2 : ℂ))
  have h2 := Zeta23.ThmE.completedLSym_one_sub hprim' (2 : ℂ)
  rw [inv_inv] at h2
  rw [h2, show (1 : ℂ) - (1 - 2) = 2 by ring] at h1
  have hne : Zeta23.ThmE.completedLSym χ 2 ≠ 0 := by
    unfold Zeta23.ThmE.completedLSym
    exact mul_ne_zero (qpow_ne_zero _)
      (Zeta23.ThmE.completedLFunction_ne_zero_of_one_le_re hq hχ1 (by norm_num))
  have : (rootNumber χ * rootNumber χ⁻¹ - 1) * Zeta23.ThmE.completedLSym χ 2 = 0 := by
    linear_combination -h1
  rcases mul_eq_zero.mp this with h | h
  · linear_combination h
  · exact absurd h hne

theorem rootNumber_ne_zero (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    rootNumber χ ≠ 0 :=
  left_ne_zero_of_mul_eq_one (rootNumber_mul_rootNumber_inv hq hprim)

theorem rootNumber_inv_ne_zero (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    rootNumber χ⁻¹ ≠ 0 :=
  right_ne_zero_of_mul_eq_one (rootNumber_mul_rootNumber_inv hq hprim)

theorem Xbar_ne_zero (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) {s : ℂ}
    (hγ : Gammaℝ (s + kappa χ) ≠ 0) (hγ' : Gammaℝ (1 - s + kappa χ) ≠ 0) : Xbar χ s ≠ 0 := by
  unfold Xbar
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (rootNumber_inv_ne_zero hq hprim)
    (qpow_ne_zero _)) hγ) hγ'

/-- X(s,χ) X(1−s,χ̄) = 1 (line 184): with X(s,χ) = `Xbar χ⁻¹ (1−s)`. -/
theorem Xbar_mul_Xbar_inv (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    {s : ℂ} (hγ : Gammaℝ (s + kappa χ) ≠ 0) (hγ' : Gammaℝ (1 - s + kappa χ) ≠ 0) :
    Xbar χ s * Xbar χ⁻¹ (1 - s) = 1 := by
  unfold Xbar
  rw [inv_inv, kappa_inv, show (1 : ℂ) - (1 - s) = s by ring]
  have hq0 := q_ne_zero_C (q := q)
  have hpow : (q : ℂ) ^ (s - 1 / 2) * (q : ℂ) ^ (1 - s - 1 / 2) = 1 := by
    rw [← cpow_add _ _ hq0, show s - 1 / 2 + (1 - s - 1 / 2) = 0 by ring, cpow_zero]
  have hε := rootNumber_mul_rootNumber_inv hq hprim
  calc rootNumber χ⁻¹ * (q : ℂ) ^ (s - 1 / 2) * Gammaℝ (s + kappa χ) / Gammaℝ (1 - s + kappa χ) *
        (rootNumber χ * (q : ℂ) ^ (1 - s - 1 / 2) * Gammaℝ (1 - s + kappa χ) / Gammaℝ (s + kappa χ))
      = (rootNumber χ * rootNumber χ⁻¹) * ((q : ℂ) ^ (s - 1 / 2) * (q : ℂ) ^ (1 - s - 1 / 2)) *
          ((Gammaℝ (s + kappa χ) * Gammaℝ (1 - s + kappa χ)) /
            (Gammaℝ (s + kappa χ) * Gammaℝ (1 - s + kappa χ))) := by ring
    _ = 1 := by rw [hε, hpow, div_self (mul_ne_zero hγ hγ')]; ring

/-! ## Derivatives: Γ_ℝ, ℓ_κ, (eq:FEdiff) -/

theorem differentiableAt_Gammaℝ_of_ne_zero {z : ℂ} (hz : Gammaℝ z ≠ 0) :
    DifferentiableAt ℂ Gammaℝ z := by
  have hΓ : Gamma (z / 2) ≠ 0 := by
    intro h; apply hz; rw [Gammaℝ_def, h, mul_zero]
  have hm : ∀ m : ℕ, z / 2 ≠ -m := fun m hm => hΓ (by rw [hm]; exact Gamma_neg_nat_eq_zero m)
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) z :=
    (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hπ)
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Gamma (s / 2)) z :=
    (differentiableAt_Gamma _ hm).comp z (differentiableAt_id.div_const 2)
  exact (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => Gammaℝ_def s)

/-- logDeriv Γ_ℝ(z) = −(log π)/2 + ½ψ(z/2) wherever Γ_ℝ(z) ≠ 0 (the vendored
    `logDeriv_Gammaℝ` has the hypothesis Re z > 0). -/
theorem logDeriv_Gammaℝ_of_ne_zero {z : ℂ} (hz : Gammaℝ z ≠ 0) :
    logDeriv Gammaℝ z = -(Real.log Real.pi : ℂ) / 2 + (1 / 2) * digamma (z / 2) := by
  have hΓ : Gamma (z / 2) ≠ 0 := by
    intro h; apply hz; rw [Gammaℝ_def, h, mul_zero]
  have hm : ∀ m : ℕ, z / 2 ≠ -m := fun m hm => hΓ (by rw [hm]; exact Gamma_neg_nat_eq_zero m)
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpow : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hπ h.1
  have hG : Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) := by
    funext s; exact Gammaℝ_def s
  have hd1 : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
      ((Real.pi : ℂ) ^ (-z / 2) * Real.log Real.pi * (-1 / 2)) z := by
    have := ((hasDerivAt_id z).neg.div_const 2).const_cpow (c := (Real.pi : ℂ)) (Or.inl hπ)
    simpa [Complex.ofReal_log Real.pi_pos.le] using this
  have hd2 : HasDerivAt (fun s : ℂ => Gamma (s / 2)) (deriv Gamma (z / 2) * (1 / 2)) z := by
    have := ((differentiableAt_Gamma _ hm).hasDerivAt).comp z ((hasDerivAt_id z).div_const 2)
    exact this
  rw [hG]
  show logDeriv ((fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) * fun s : ℂ => Gamma (s / 2)) z = _
  rw [logDeriv_mul z hpow hΓ hd1.differentiableAt hd2.differentiableAt,
    logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv, digamma_def, logDeriv_apply]
  field_simp

/-- ℓ_κ(s) := log(q/π) + ½ψ((1−s+κ)/2) + ½ψ((s+κ)/2) (lines 189-192). -/
noncomputable def ell (κ q : ℕ) (s : ℂ) : ℂ :=
  (Real.log (q / Real.pi) : ℂ) + (1 / 2) * digamma ((1 - s + κ) / 2) +
    (1 / 2) * digamma ((s + κ) / 2)

/-- ℓ_κ(1/2 + it) = `ellHalf κ q t` (the real form of ExplicitFormula.lean), for κ ≤ 1. -/
theorem ell_half (κ q : ℕ) (hκ : κ ≤ 1) (t : ℝ) :
    ell κ q (1 / 2 + t * I) = (ellHalf κ q t : ℂ) := by
  unfold ell ellHalf
  have h1 : ((1 : ℂ) - (1 / 2 + t * I) + κ) / 2 =
      starRingEnd ℂ (1 / 4 + (κ : ℂ) / 2 + I * t / 2) := by
    simp only [map_add, map_div₀, map_one, map_ofNat, map_natCast, map_mul, conj_I, conj_ofReal]
    ring
  have h2 : ((1 / 2 : ℂ) + t * I + κ) / 2 = 1 / 4 + (κ : ℂ) / 2 + I * t / 2 := by ring
  have hmem : (1 / 4 + (κ : ℂ) / 2 + I * t / 2) ∈ Complex.integerComplement := by
    intro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.intCast_re] at hre
    -- 1/4 + κ/2 ∈ {1/4, 3/4} is not an integer
    interval_cases κ
    · norm_num at hre
      have : (n : ℝ) * 4 = 1 := by linarith
      have hz : (n * 4 : ℤ) = 1 := by exact_mod_cast this
      omega
    · norm_num at hre
      have : (n : ℝ) * 4 = 3 := by linarith
      have hz : (n * 4 : ℤ) = 3 := by exact_mod_cast this
      omega
  rw [h1, h2, Zeta23.digamma_conj _]
  apply Complex.ext
  · simp; ring
  · simp

/-- The logarithmic derivative of s ↦ X(1−s, χ̄) is ℓ_κ(s) (line 195:
    "(X'/X)(1−s,χ) = −ℓ_κ(s)"), where both Gamma factors are finite and nonzero. -/
theorem logDeriv_Xbar (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) {s : ℂ}
    (hγ : Gammaℝ (s + kappa χ) ≠ 0) (hγ' : Gammaℝ (1 - s + kappa χ) ≠ 0) :
    logDeriv (Xbar χ) s = ell (kappa χ) q s := by
  have hq0 := q_ne_zero_C (q := q)
  have hε := rootNumber_inv_ne_zero hq hprim
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hX : Xbar χ = fun s => (rootNumber χ⁻¹ * (q : ℂ) ^ (s - 1 / 2) * Gammaℝ (s + kappa χ)) /
      Gammaℝ (1 - s + kappa χ) := rfl
  have hd1 : HasDerivAt (fun s : ℂ => (q : ℂ) ^ (s - 1 / 2))
      ((q : ℂ) ^ (s - 1 / 2) * Real.log q) s := by
    have := ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).const_cpow (c := (q : ℂ)) (Or.inl hq0)
    simpa [Complex.ofReal_log hqpos.le] using this
  have hd2 : HasDerivAt (fun s : ℂ => Gammaℝ (s + kappa χ)) (deriv Gammaℝ (s + kappa χ)) s := by
    have := (differentiableAt_Gammaℝ_of_ne_zero hγ).hasDerivAt.comp s
      ((hasDerivAt_id s).add_const (kappa χ : ℂ))
    exact this.congr_deriv (by simp)
  have hd3 : HasDerivAt (fun s : ℂ => Gammaℝ (1 - s + kappa χ))
      (-deriv Gammaℝ (1 - s + kappa χ)) s := by
    have := (differentiableAt_Gammaℝ_of_ne_zero hγ').hasDerivAt.comp s
      (((hasDerivAt_id s).const_sub 1).add_const (kappa χ : ℂ))
    exact this.congr_deriv (by simp)
  have hpow : (q : ℂ) ^ (s - 1 / 2) ≠ 0 := qpow_ne_zero _
  rw [hX]
  show logDeriv ((fun s => rootNumber χ⁻¹ * (q : ℂ) ^ (s - 1 / 2) * Gammaℝ (s + kappa χ))
    / fun s => Gammaℝ (1 - s + kappa χ)) s = _
  rw [logDeriv_div (f := fun s => rootNumber χ⁻¹ * (q : ℂ) ^ (s - 1 / 2) * Gammaℝ (s + kappa χ))
    (g := fun s => Gammaℝ (1 - s + kappa χ)) s (mul_ne_zero (mul_ne_zero hε hpow) hγ) hγ'
    ((hd1.differentiableAt.const_mul _).mul hd2.differentiableAt) hd3.differentiableAt]
  rw [show (fun s : ℂ => rootNumber χ⁻¹ * (q : ℂ) ^ (s - 1 / 2) * Gammaℝ (s + kappa χ))
      = (fun s : ℂ => rootNumber χ⁻¹ * (q : ℂ) ^ (s - 1 / 2)) * fun s : ℂ => Gammaℝ (s + kappa χ)
      from rfl,
    logDeriv_mul (f := fun s => rootNumber χ⁻¹ * (q : ℂ) ^ (s - 1 / 2))
    (g := fun s => Gammaℝ (s + kappa χ)) s (mul_ne_zero hε hpow) hγ
    (hd1.differentiableAt.const_mul _) hd2.differentiableAt,
    logDeriv_const_mul (f := fun s => (q : ℂ) ^ (s - 1 / 2)) s _ hε]
  rw [logDeriv_apply, hd1.deriv, logDeriv_apply (fun s => Gammaℝ (s + kappa χ)), hd2.deriv,
    logDeriv_apply (fun s => Gammaℝ (1 - s + kappa χ)), hd3.deriv]
  have e1 : deriv Gammaℝ (s + kappa χ) / Gammaℝ (s + kappa χ) = logDeriv Gammaℝ (s + kappa χ) := rfl
  have e2 : deriv Gammaℝ (1 - s + kappa χ) / Gammaℝ (1 - s + kappa χ) =
      logDeriv Gammaℝ (1 - s + kappa χ) := rfl
  rw [neg_div, e1, e2, logDeriv_Gammaℝ_of_ne_zero hγ, logDeriv_Gammaℝ_of_ne_zero hγ',
    mul_div_cancel_left₀ _ hpow]
  unfold ell
  rw [Real.log_div hqpos.ne' Real.pi_pos.ne']
  push_cast
  ring

/-- X'(1−s,χ̄) as a function of s: the derivative of `Xbar χ` is ℓ_κ · Xbar. -/
theorem hasDerivAt_Xbar (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) {s : ℂ}
    (hγ : Gammaℝ (s + kappa χ) ≠ 0) (hγ' : Gammaℝ (1 - s + kappa χ) ≠ 0) :
    HasDerivAt (Xbar χ) (ell (kappa χ) q s * Xbar χ s) s := by
  have hq0 := q_ne_zero_C (q := q)
  have hdiff : DifferentiableAt ℂ (Xbar χ) s := by
    have hd1 : DifferentiableAt ℂ (fun s : ℂ => (q : ℂ) ^ (s - 1 / 2)) s :=
      (differentiableAt_id.sub_const _).const_cpow (Or.inl hq0)
    have hd2 : DifferentiableAt ℂ (fun s : ℂ => Gammaℝ (s + kappa χ)) s :=
      (differentiableAt_Gammaℝ_of_ne_zero hγ).comp s (differentiableAt_id.add_const _)
    have hd3 : DifferentiableAt ℂ (fun s : ℂ => Gammaℝ (1 - s + kappa χ)) s :=
      (differentiableAt_Gammaℝ_of_ne_zero hγ').comp s
        ((differentiableAt_id.const_sub _).add_const _)
    exact ((hd1.const_mul _).mul hd2).div hd3 hγ'
  have h := hdiff.hasDerivAt
  have hlog := logDeriv_Xbar hq hprim hγ hγ'
  rw [logDeriv_apply, div_eq_iff (Xbar_ne_zero hq hprim hγ hγ')] at hlog
  rwa [hlog] at h

/-- **(eq:FEdiff)**, lines 197-200, with χ and χ̄ exchanged as in the paper's last
    sentence: L'(1−s, χ̄) = −X(1−s, χ̄) [L'(s, χ) + ℓ_κ(s) L(s, χ)], for primitive
    χ mod q > 1 and both Gamma factors nonzero at s. -/
theorem deriv_LFunction_one_sub (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    {s : ℂ} (hγ : Gammaℝ (s + kappa χ) ≠ 0) (hγ' : Gammaℝ (1 - s + kappa χ) ≠ 0) :
    deriv (LFunction χ⁻¹) (1 - s) =
      -Xbar χ s * (deriv (LFunction χ) s + ell (kappa χ) q s * LFunction χ s) := by
  have hχ1 := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hχ1' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ1
  -- the functional equation near s
  have hev : ∀ᶠ z in nhds s, LFunction χ⁻¹ (1 - z) = Xbar χ z * LFunction χ z := by
    have hf : ContinuousAt (fun z : ℂ => z + (kappa χ : ℂ)) s :=
      (by fun_prop : Continuous fun z : ℂ => z + (kappa χ : ℂ)).continuousAt
    have hc : ContinuousAt (fun z : ℂ => Gammaℝ (z + kappa χ)) s :=
      ContinuousAt.comp (f := fun z : ℂ => z + (kappa χ : ℂ))
        (differentiableAt_Gammaℝ_of_ne_zero hγ).continuousAt hf
    filter_upwards [hc.eventually_ne hγ] with z hz
    exact LFunction_one_sub_eq hq hprim hz
  have hev' : (fun z : ℂ => Xbar χ z * LFunction χ z) =ᶠ[nhds s]
      fun z => LFunction χ⁻¹ (1 - z) := by
    filter_upwards [hev] with z hz
    exact hz.symm
  have hL : HasDerivAt (fun z : ℂ => LFunction χ⁻¹ (1 - z)) (-deriv (LFunction χ⁻¹) (1 - s)) s := by
    have := ((differentiable_LFunction hχ1') (1 - s)).hasDerivAt.comp s
      ((hasDerivAt_id s).const_sub 1)
    exact this.congr_deriv (by simp)
  have hR : HasDerivAt (fun z : ℂ => Xbar χ z * LFunction χ z)
      (ell (kappa χ) q s * Xbar χ s * LFunction χ s + Xbar χ s * deriv (LFunction χ) s) s :=
    (hasDerivAt_Xbar hq hprim hγ hγ').mul ((differentiable_LFunction hχ1) s).hasDerivAt
  have := (hL.congr_of_eventuallyEq hev').unique hR
  linear_combination -this

/-! ## Lemma 2.1(a): the zeros of L in the strip -/

/-- Γ_ℝ(z) ≠ 0 when Re z is not an even non-positive integer; the two cases needed. -/
theorem Gammaℝ_ne_zero_of_re_eq {z : ℂ} {x : ℝ} (hz : z.re = x)
    (hx : ∀ n : ℕ, x ≠ -(2 * n)) : Gammaℝ z ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  apply hx n
  rw [← hz, hn]
  simp

/-- L(s,χ) ≠ 0 for Re s ≤ 0 and Γ_ℝ(s+κ) ≠ 0 (Lemma 2.1(a), lines 206-208; Appendix A
    lines 2457-2461), q > 1, χ primitive. -/
theorem LFunction_ne_zero_of_re_nonpos (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) {s : ℂ} (hs : s.re ≤ 0) (hγ : Gammaℝ (s + kappa χ) ≠ 0) :
    LFunction χ s ≠ 0 := by
  rw [LFunction_eq_completed_div_gammaFactor χ s (Or.inr (by omega)), gammaFactor_eq]
  exact div_ne_zero (Zeta23.ThmE.completedLFunction_ne_zero_of_re_nonpos hq hprim hs) hγ

/-- The zeros of L(s,χ) with −1/2 ≤ Re s lie in 0 < Re s < 1, except s = 0
    (Lemma 2.1(a), lines 206-208), for primitive χ mod q > 1. -/
theorem isZero_of_LFunction_eq_zero (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) {s : ℂ} (h0 : LFunction χ s = 0) (hre : -1 / 2 ≤ s.re) (hs : s ≠ 0) :
    IsZero χ s := by
  have hχ1 := Zeta23.ThmE.ne_one_of_primitive hq hprim
  refine ⟨h0, ?_, ?_⟩
  · by_contra hre0
    have hre0' : s.re ≤ 0 := not_lt.mp hre0
    refine LFunction_ne_zero_of_re_nonpos hq hprim hre0' ?_ h0
    intro hγ
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hγ
    have hre' : s.re + (kappa χ : ℝ) = -(2 * n) := by
      have := congrArg Complex.re hn
      simpa using this
    have hκ := kappa_le_one χ
    have hn0 : (n : ℝ) = 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (0 : ℝ) ≤ (kappa χ : ℝ) := Nat.cast_nonneg _
      by_contra hne
      have : (1 : ℝ) ≤ n := by
        have : (n : ℝ) ≠ 0 := hne
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this)
      linarith
    have hκ0 : (kappa χ : ℝ) = 0 := by
      have : (0 : ℝ) ≤ (kappa χ : ℝ) := Nat.cast_nonneg _
      have h1 : (kappa χ : ℝ) ≤ 1 := by exact_mod_cast hκ
      by_contra hne
      have : (1 : ℝ) ≤ kappa χ := by
        have : (kappa χ : ℝ) ≠ 0 := hne
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this)
      linarith
    have hn0' : n = 0 := by exact_mod_cast hn0
    have hκ0' : kappa χ = 0 := by exact_mod_cast hκ0
    rw [hn0', hκ0'] at hn
    apply hs
    simpa using hn
  · by_contra hre1
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp hre1) h0

end ZetaGap.Paper1
