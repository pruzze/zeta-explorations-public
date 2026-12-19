/-
  ZetaGap/Paper1/ContourLines.lean -- the integrands of Proposition 2.4 on the lines
  Re s = 3/2 and Re s = −1/2 and on the horizontal segments (milestone M4a;
  lines 432-479 of the proof):

  * `G0`, the integrand of I₁(χ) (lines 385-386), and `Hfun`, the function H of
    lines 473-475 (with w̃(1−s) = w̃(s));
  * the reflection s ↦ 1−s of the left line (lines 451-472): on Re s = 3/2,
    G₁(1−s) is the integrand of I₁(χ̄) (`G1_one_sub`) and G₂(1−s) = −J(s) + H(s)
    with J the integrand of I₂(χ̄) (`G2_one_sub`), both from (eq:FEdiff);
  * I₂(χ̄) = conj I₂(χ) pointwise: G₂[χ̄](s) = conj G₂[χ](s̄) on Re s = 3/2
    (`G2_inv_conj`), from Schwarz reflection for L, M and w (lines 476-477);
  * the bounds ‖G‖ ≤ hmaj(Im s) e^{9|Im s|} C⁵ (3 + ‖(L'/L)(s)‖) on the strip for
    G ∈ {G₁, G₂, G₀} (lines 437-439), the continuity on Re s = 3/2, the
    integrability of the line integrands (lines 392-393), and the horizontal
    segments at the good heights tending to 0 (lines 434-443).
-/
import ZetaGap.Paper1.StripBounds
import ZetaGap.Paper1.ContourMajorant
import ZetaGap.Paper1.LConj

open DirichletCharacter Complex Set MeasureTheory Filter Topology
open ComplexConjugate

namespace ZetaGap.Paper1

/-! ## The two further integrands -/

section Defs

variable (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ)

/-- The integrand of I₁(χ) (lines 385-386, ν = 1): X(1−s,χ̄)(L'/L)(s,χ)L'(s,χ)M(1−s,χ̄)w̃(s). -/
noncomputable def G0 (s : ℂ) : ℂ :=
  Xbar χ s * (logDeriv (LFunction χ) s * deriv (LFunction χ) s) * M θ P q χ⁻¹ (1 - s) *
    wtilde σ T s

theorem I1_eq_lineInt : I1 θ P q χ σ T = lineInt (G0 θ P q χ σ T) (3 / 2) := rfl

/-- The function H of lines 473-475, with w̃(1−s) = w̃(s):
    H(s) = [3ℓ(s)L'(s,χ̄)L'(1−s,χ) − ℓ(s)³L(s,χ̄)L(1−s,χ)] M(s,χ̄) M(1−s,χ) w̃(s). -/
noncomputable def Hfun (s : ℂ) : ℂ :=
  (3 * ell (kappa χ) q s * deriv (LFunction χ⁻¹) s * deriv (LFunction χ) (1 - s) -
    ell (kappa χ) q s ^ 3 * LFunction χ⁻¹ s * LFunction χ (1 - s)) *
    M θ P q χ⁻¹ s * M θ P q χ (1 - s) * wtilde σ T s

end Defs

variable {q : ℕ} [NeZero q]

/-! ## Facts on the line Re s = 3/2 -/

/-- Both Gamma factors of (eq:FEdiff) are nonzero on Re s = 3/2. -/
theorem Gammaℝ_pair_three_half (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 3 / 2) :
    Gammaℝ (s + kappa χ) ≠ 0 ∧ Gammaℝ (1 - s + kappa χ) ≠ 0 := by
  have hκ0 : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
  constructor
  · apply Gammaℝ_ne_zero_of_re_pos
    rw [Complex.add_re, Complex.natCast_re, hs]; linarith
  · apply Gammaℝ_ne_zero_of_re_eq (x := -1 / 2 + kappa χ)
    · rw [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re, hs]; ring
    · intro n hn
      have hκ := kappa_le_one χ
      interval_cases hk : kappa χ
      · norm_num at hn
        have : (n : ℝ) * 4 = 1 := by linarith
        have hz : (n * 4 : ℤ) = 1 := by exact_mod_cast this
        omega
      · norm_num at hn
        have : (n : ℝ) * 4 = -1 := by linarith
        have hz : (n * 4 : ℤ) = -1 := by exact_mod_cast this
        omega

theorem LFunction_ne_zero_of_re_three_half {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hs : s.re = 3 / 2) : LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [hs]; norm_num)

/-- ℓ_κ(1−s) = ℓ_κ(s) (the formula of line 191-192 is symmetric). -/
theorem ell_one_sub (κ q : ℕ) (s : ℂ) : ell κ q (1 - s) = ell κ q s := by
  unfold ell; rw [sub_sub_cancel]; ring

omit [NeZero q] in
theorem isPrimitive_inv {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    (χ⁻¹).IsPrimitive := by
  rw [isPrimitive_def, conductor_inv]; exact hprim

/-! ## The reflection s ↦ 1−s (lines 451-475) -/

section Reflect

variable {θ : ℝ} {P : Polynomial ℝ} {χ : DirichletCharacter ℂ q} {σ T : ℝ}

/-- **First identity, the left line** (lines 451-456): on Re s = 3/2,
    G₁(1−s) = X(1−s,χ)(L'/L)(s,χ̄)L'(s,χ̄)M(1−s,χ)w̃(s), the integrand of I₁(χ̄). -/
theorem G1_one_sub (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ} (hs : s.re = 3 / 2) :
    G1 θ P q χ σ T (1 - s) = G0 θ P q χ⁻¹ σ T s := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hprim' := isPrimitive_inv hprim
  obtain ⟨hγ, hγ'⟩ := Gammaℝ_pair_three_half χ⁻¹ hs
  have hB : LFunction χ⁻¹ s ≠ 0 := LFunction_ne_zero_of_re_three_half hχ' hs
  have hX : Xbar χ⁻¹ s ≠ 0 := Xbar_ne_zero hq hprim' hγ hγ'
  have hFE : LFunction χ (1 - s) = Xbar χ⁻¹ s * LFunction χ⁻¹ s := by
    have := LFunction_one_sub_eq hq hprim' hγ; rwa [inv_inv] at this
  have hD : deriv (LFunction χ) (1 - s) =
      -Xbar χ⁻¹ s * (deriv (LFunction χ⁻¹) s + ell (kappa χ) q s * LFunction χ⁻¹ s) := by
    have := deriv_LFunction_one_sub hq hprim' hγ hγ'; rwa [inv_inv, kappa_inv] at this
  unfold G1 G0
  rw [wtilde_one_sub, ell_one_sub, logDeriv_apply, logDeriv_apply, hFE, hD, inv_inv]
  field_simp
  ring

/-- **Second identity, the left line** (lines 458-475): on Re s = 3/2,
    G₂(1−s) = −G₂[χ̄](s) + H(s). -/
theorem G2_one_sub (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ} (hs : s.re = 3 / 2) :
    G2 θ P q χ σ T (1 - s) = -G2 θ P q χ⁻¹ σ T s + Hfun θ P q χ σ T s := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hprim' := isPrimitive_inv hprim
  obtain ⟨hγ, hγ'⟩ := Gammaℝ_pair_three_half χ⁻¹ hs
  have hB : LFunction χ⁻¹ s ≠ 0 := LFunction_ne_zero_of_re_three_half hχ' hs
  have hX : Xbar χ⁻¹ s ≠ 0 := Xbar_ne_zero hq hprim' hγ hγ'
  have hFE : LFunction χ (1 - s) = Xbar χ⁻¹ s * LFunction χ⁻¹ s := by
    have := LFunction_one_sub_eq hq hprim' hγ; rwa [inv_inv] at this
  have hD : deriv (LFunction χ) (1 - s) =
      -Xbar χ⁻¹ s * (deriv (LFunction χ⁻¹) s + ell (kappa χ) q s * LFunction χ⁻¹ s) := by
    have := deriv_LFunction_one_sub hq hprim' hγ hγ'; rwa [inv_inv, kappa_inv] at this
  have hXinv : Xbar χ (1 - s) = (Xbar χ⁻¹ s)⁻¹ := by
    have := Xbar_mul_Xbar_inv hq hprim' hγ hγ'
    rw [inv_inv] at this
    exact eq_inv_of_mul_eq_one_right this
  unfold G2 Hfun
  rw [wtilde_one_sub, sub_sub_cancel, logDeriv_apply, logDeriv_apply, hFE, hD, hXinv, inv_inv]
  field_simp
  ring

end Reflect

/-! ## Schwarz reflection for w and w̃, and I₂(χ̄) = conj I₂(χ) (lines 476-477) -/

theorem Gauss_conj (σ : ℝ) (v : ℂ) : Gauss σ (conj v) = conj (Gauss σ v) := by
  unfold Gauss
  rw [map_mul, map_inv₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj,
    map_div₀, map_neg, map_pow, map_pow, Complex.conj_ofReal]

theorem intervalIntegral_conj {f : ℝ → ℂ} {a b : ℝ} :
    ∫ u in a..b, conj (f u) = conj (∫ u in a..b, f u) := by
  unfold intervalIntegral
  rw [integral_conj, integral_conj, map_sub]

theorem hw_conj (σ T : ℝ) (z : ℂ) : hw σ T (conj z) = conj (hw σ T z) := by
  unfold hw
  rw [← intervalIntegral_conj]
  congr 1; funext u
  have h1 : conj (((1 / 4 : ℂ) + (u : ℂ) ^ 2) ^ 2)⁻¹ = (((1 / 4 : ℂ) + (u : ℂ) ^ 2) ^ 2)⁻¹ := by
    rw [map_inv₀, map_pow, map_add, map_pow, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
  rw [map_mul, h1, ← Gauss_conj, map_sub, Complex.conj_ofReal]

/-- Schwarz reflection for the weight: w(z̄) = conj w(z) (w is real on ℝ). -/
theorem w_conj (σ T : ℝ) (z : ℂ) : w σ T (conj z) = conj (w σ T z) := by
  rw [w_eq_hw, w_eq_hw, hw_conj, map_mul]
  congr 1
  rw [map_pow, map_add, map_pow, map_div₀, map_one, map_ofNat]

/-- w̃(s̄) = conj w̃(s). -/
theorem wtilde_conj (σ T : ℝ) (s : ℂ) : wtilde σ T (conj s) = conj (wtilde σ T s) := by
  unfold wtilde
  rw [← w_conj, ← w_neg]
  congr 1
  rw [map_div₀, map_sub, Complex.conj_I, map_div₀, map_one, map_ofNat, div_neg]

/-- conj X(1−s̄,χ̄) = X(1−s,χ) on Re s = 3/2 (through the functional equation on both sides). -/
theorem Xbar_conj_eq (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) {s : ℂ}
    (hs : s.re = 3 / 2) : conj (Xbar χ (conj s)) = Xbar χ⁻¹ s := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hprim' := isPrimitive_inv hprim
  have hs' : (conj s).re = 3 / 2 := by rw [Complex.conj_re]; exact hs
  obtain ⟨hγ, -⟩ := Gammaℝ_pair_three_half χ hs'
  obtain ⟨hγ2, -⟩ := Gammaℝ_pair_three_half χ⁻¹ hs
  have hL1 : LFunction χ (conj s) ≠ 0 := LFunction_ne_zero_of_re_three_half hχ hs'
  have hL2 : LFunction χ⁻¹ s ≠ 0 := LFunction_ne_zero_of_re_three_half hχ' hs
  have hFE1 := LFunction_one_sub_eq hq hprim hγ
  have hFE2 : LFunction χ (1 - s) = Xbar χ⁻¹ s * LFunction χ⁻¹ s := by
    have := LFunction_one_sub_eq hq hprim' hγ2; rwa [inv_inv] at this
  have h1 : Xbar χ (conj s) = LFunction χ⁻¹ (1 - conj s) / LFunction χ (conj s) := by
    rw [hFE1]; field_simp
  rw [h1, map_div₀]
  have e1 : conj (LFunction χ⁻¹ (1 - conj s)) = LFunction χ (1 - s) := by
    have := LFunction_inv_conj hχ' (1 - conj s)
    rw [inv_inv, map_sub, map_one, Complex.conj_conj] at this
    exact this.symm
  have e2 : conj (LFunction χ (conj s)) = LFunction χ⁻¹ s := by
    have := LFunction_inv_conj hχ (conj s)
    rw [Complex.conj_conj] at this; exact this.symm
  rw [e1, e2, hFE2]; field_simp

/-- **I₂(χ̄) = conj I₂(χ), pointwise** (lines 476-477: "since w is real on ℝ and even and the
    b(n) are real"): G₂[χ̄](s) = conj G₂[χ](s̄) on Re s = 3/2. -/
theorem G2_inv_conj (θ : ℝ) (P : Polynomial ℝ) (σ T : ℝ) (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) {s : ℂ} (hs : s.re = 3 / 2) :
    G2 θ P q χ⁻¹ σ T s = conj (G2 θ P q χ σ T (conj s)) := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have e1 : conj (deriv (LFunction χ) (conj s)) = deriv (LFunction χ⁻¹) s := by
    have := deriv_LFunction_inv_conj hχ (conj s)
    rw [Complex.conj_conj] at this; exact this.symm
  have e2 : conj (LFunction χ (conj s)) = LFunction χ⁻¹ s := by
    have := LFunction_inv_conj hχ (conj s)
    rw [Complex.conj_conj] at this; exact this.symm
  have e3 : conj (M θ P q χ (conj s)) = M θ P q χ⁻¹ s := by
    have := M_inv_conj θ P χ (conj s)
    rw [Complex.conj_conj] at this; exact this.symm
  have e4 : conj (M θ P q χ⁻¹ (1 - conj s)) = M θ P q χ (1 - s) := by
    have := M_inv_conj θ P χ⁻¹ (1 - conj s)
    rw [inv_inv, map_sub, map_one, Complex.conj_conj] at this; exact this.symm
  have e5 : conj (wtilde σ T (conj s)) = wtilde σ T s := by
    rw [← wtilde_conj, Complex.conj_conj]
  unfold G2
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, Xbar_conj_eq hq hprim hs,
    logDeriv_apply, logDeriv_apply, map_div₀, e1, e2, e3, e4, e5, inv_inv]

/-! ## The bounds on the strip (lines 437-439) -/

section Bounds

variable {θ : ℝ} {P : Polynomial ℝ} {χ : DirichletCharacter ℂ q} {σ T : ℝ}

theorem exp_three_pow_three (y : ℝ) : Real.exp (3 * |y|) ^ 3 = Real.exp (9 * |y|) := by
  rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

/-- ‖G₁(s)‖ ≤ hmaj(Im s) e^{9|Im s|} C⁵ (3 + ‖(L'/L)(s)‖) on −1/2 ≤ Re s ≤ 3/2, |Im s| ≥ 1. -/
theorem norm_G1_le (hσ : 0 < σ) {C : ℝ} (hSB : StripBound θ P χ C) {s : ℂ} (h1 : -1 / 2 ≤ s.re)
    (h2 : s.re ≤ 3 / 2) (him : 1 ≤ |s.im|) :
    ‖G1 θ P q χ σ T s‖ ≤ hmaj 4 (wC σ T) |T| σ s.im * Real.exp (9 * |s.im|) *
      (C ^ 5 * (3 + ‖logDeriv (LFunction χ) s‖)) := by
  obtain ⟨hC1, hM, hC⟩ := hSB
  obtain ⟨hL, hL', hℓ, -⟩ := hC s h1 h2 him
  set E := Real.exp (3 * |s.im|) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE9 : E ^ 3 = Real.exp (9 * |s.im|) := exp_three_pow_three s.im
  have hw := norm_wtilde_le hσ T (ρ := s) (by linarith) (by linarith)
  have hMs := (norm_M_le2 θ P χ h1).trans hM
  set Λ := ‖logDeriv (LFunction χ) s‖ with hΛ
  have hΛ0 : 0 ≤ Λ := norm_nonneg _
  have hx1 : 1 ≤ C * E := one_le_mul_of_one_le_of_one_le hC1 hE1
  have hx2 : (C * E) ^ 2 ≤ (C * E) ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
  have hx3 : C * E ≤ (C * E) ^ 3 := by
    have := pow_le_pow_right₀ hx1 (by norm_num : 1 ≤ 3); rwa [pow_one] at this
  have hbr : ‖ell (kappa χ) q s ^ 2 * LFunction χ s +
      2 * ell (kappa χ) q s * deriv (LFunction χ) s +
      logDeriv (LFunction χ) s * deriv (LFunction χ) s‖ ≤ (C * E) ^ 3 * (3 + Λ) := by
    calc _ ≤ ‖ell (kappa χ) q s ^ 2 * LFunction χ s‖ +
          ‖2 * ell (kappa χ) q s * deriv (LFunction χ) s‖
          + ‖logDeriv (LFunction χ) s * deriv (LFunction χ) s‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖ell (kappa χ) q s‖ ^ 2 * ‖LFunction χ s‖ +
          2 * ‖ell (kappa χ) q s‖ * ‖deriv (LFunction χ) s‖ + Λ * ‖deriv (LFunction χ) s‖ := by
          rw [norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, norm_mul]
      _ ≤ (C * E) ^ 2 * (C * E) + 2 * (C * E) * (C * E) + Λ * (C * E) := by gcongr
      _ = (C * E) ^ 3 + 2 * (C * E) ^ 2 + Λ * (C * E) := by ring
      _ ≤ (C * E) ^ 3 + 2 * (C * E) ^ 3 + Λ * (C * E) ^ 3 := by
          gcongr
      _ = (C * E) ^ 3 * (3 + Λ) := by ring
  have hC5 : C ^ 3 * C ≤ C ^ 5 := by
    have : C ^ 4 ≤ C ^ 5 := pow_le_pow_right₀ hC1 (by norm_num)
    nlinarith
  have hhm : 0 ≤ hmaj 4 (wC σ T) |T| σ s.im := hmaj_nonneg (wC_nonneg hσ T) _
  unfold G1
  rw [norm_mul, norm_mul]
  calc _ ≤ (C * E) ^ 3 * (3 + Λ) * C * hmaj 4 (wC σ T) |T| σ s.im := by
        gcongr
    _ = hmaj 4 (wC σ T) |T| σ s.im * E ^ 3 * (C ^ 3 * C * (3 + Λ)) := by ring
    _ ≤ hmaj 4 (wC σ T) |T| σ s.im * E ^ 3 * (C ^ 5 * (3 + Λ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC5 (by linarith))
          (mul_nonneg hhm (by positivity))
    _ = _ := by rw [hE9]

/-- ‖G₂(s)‖ ≤ hmaj(Im s) e^{9|Im s|} C⁵ (3 + ‖(L'/L)(s)‖) on −1/2 ≤ Re s ≤ 3/2, |Im s| ≥ 1. -/
theorem norm_G2_le (hσ : 0 < σ) {C : ℝ} (hSB : StripBound θ P χ C) {s : ℂ} (h1 : -1 / 2 ≤ s.re)
    (h2 : s.re ≤ 3 / 2) (him : 1 ≤ |s.im|) :
    ‖G2 θ P q χ σ T s‖ ≤ hmaj 4 (wC σ T) |T| σ s.im * Real.exp (9 * |s.im|) *
      (C ^ 5 * (3 + ‖logDeriv (LFunction χ) s‖)) := by
  obtain ⟨hC1, hM, hC⟩ := hSB
  obtain ⟨-, hL', -, hX⟩ := hC s h1 h2 him
  set E := Real.exp (3 * |s.im|) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE9 : E ^ 3 = Real.exp (9 * |s.im|) := exp_three_pow_three s.im
  have hw := norm_wtilde_le hσ T (ρ := s) (by linarith) (by linarith)
  have hMs := (norm_M_le2 θ P χ h1).trans hM
  have hMs' : ‖M θ P q χ⁻¹ (1 - s)‖ ≤ C := by
    refine (norm_M_le2 θ P χ⁻¹ ?_).trans hM
    rw [Complex.sub_re, Complex.one_re]; linarith
  set Λ := ‖logDeriv (LFunction χ) s‖ with hΛ
  have hΛ0 : 0 ≤ Λ := norm_nonneg _
  have hhm : 0 ≤ hmaj 4 (wC σ T) |T| σ s.im := hmaj_nonneg (wC_nonneg hσ T) _
  unfold G2
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
  calc _ ≤ (C * E) * Λ * (C * E) ^ 2 * C * C * hmaj 4 (wC σ T) |T| σ s.im := by gcongr
    _ = hmaj 4 (wC σ T) |T| σ s.im * E ^ 3 * (C ^ 5 * Λ) := by ring
    _ ≤ hmaj 4 (wC σ T) |T| σ s.im * E ^ 3 * (C ^ 5 * (3 + Λ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (mul_nonneg hhm (by positivity))
    _ = _ := by rw [hE9]

/-- ‖G₀(s)‖ ≤ hmaj(Im s) e^{9|Im s|} C⁵ (3 + ‖(L'/L)(s)‖) on −1/2 ≤ Re s ≤ 3/2, |Im s| ≥ 1. -/
theorem norm_G0_le (hσ : 0 < σ) {C : ℝ} (hSB : StripBound θ P χ C) {s : ℂ} (h1 : -1 / 2 ≤ s.re)
    (h2 : s.re ≤ 3 / 2) (him : 1 ≤ |s.im|) :
    ‖G0 θ P q χ σ T s‖ ≤ hmaj 4 (wC σ T) |T| σ s.im * Real.exp (9 * |s.im|) *
      (C ^ 5 * (3 + ‖logDeriv (LFunction χ) s‖)) := by
  obtain ⟨hC1, hM, hC⟩ := hSB
  obtain ⟨-, hL', -, hX⟩ := hC s h1 h2 him
  set E := Real.exp (3 * |s.im|) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE9 : E ^ 3 = Real.exp (9 * |s.im|) := exp_three_pow_three s.im
  have hw := norm_wtilde_le hσ T (ρ := s) (by linarith) (by linarith)
  have hMs' : ‖M θ P q χ⁻¹ (1 - s)‖ ≤ C := by
    refine (norm_M_le2 θ P χ⁻¹ ?_).trans hM
    rw [Complex.sub_re, Complex.one_re]; linarith
  set Λ := ‖logDeriv (LFunction χ) s‖ with hΛ
  have hΛ0 : 0 ≤ Λ := norm_nonneg _
  have hhm : 0 ≤ hmaj 4 (wC σ T) |T| σ s.im := hmaj_nonneg (wC_nonneg hσ T) _
  have hE2 : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE1 (by norm_num)
  have hC3 : C ^ 3 ≤ C ^ 5 := pow_le_pow_right₀ hC1 (by norm_num)
  unfold G0
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  calc _ ≤ (C * E) * (Λ * (C * E)) * C * hmaj 4 (wC σ T) |T| σ s.im := by gcongr
    _ = hmaj 4 (wC σ T) |T| σ s.im * E ^ 2 * (C ^ 3 * Λ) := by ring
    _ ≤ hmaj 4 (wC σ T) |T| σ s.im * E ^ 3 * (C ^ 5 * (3 + Λ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hE2 hhm) _ (by positivity)
          (mul_nonneg hhm (by positivity))
        exact mul_le_mul hC3 (by linarith) hΛ0 (by positivity)
    _ = _ := by rw [hE9]

end Bounds

/-! ## Continuity on the line Re s = 3/2 -/

section Continuity

variable {θ : ℝ} {P : Polynomial ℝ} {χ : DirichletCharacter ℂ q} {σ T : ℝ}

theorem continuousAt_ell_of_re (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ} (h1 : -1 < s.re)
    (h2 : s.re < 2) (hs0 : s ≠ 0) (hs1 : s ≠ 1) : ContinuousAt (ell (kappa χ) q) s :=
  (continuousOn_ell hq hprim).continuousAt
    (isOpen_Omega01.mem_nhds (mem_Omega01.mpr ⟨⟨h1, h2⟩, hs0, hs1⟩))

theorem continuousAt_logDeriv_LFunction {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hL : LFunction χ s ≠ 0) : ContinuousAt (logDeriv (LFunction χ)) s := by
  change ContinuousAt (fun z => deriv (LFunction χ) z / LFunction χ z) s
  exact ((differentiable_deriv_LFunction hχ).continuous.continuousAt).div
    (differentiable_LFunction hχ).continuous.continuousAt hL

theorem ne_zero_one_of_re_three_half {s : ℂ} (hs : s.re = 3 / 2) : s ≠ 0 ∧ s ≠ 1 := by
  constructor
  · intro h; rw [h, Complex.zero_re] at hs; norm_num at hs
  · intro h; rw [h, Complex.one_re] at hs; norm_num at hs

theorem continuousAt_G1 (hq : 1 < q) (hprim : χ.IsPrimitive) (hσ : 0 < σ) {s : ℂ}
    (hs : s.re = 3 / 2) : ContinuousAt (G1 θ P q χ σ T) s := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  obtain ⟨hs0, hs1⟩ := ne_zero_one_of_re_three_half hs
  have hℓ := continuousAt_ell_of_re hq hprim (by rw [hs]; norm_num) (by rw [hs]; norm_num) hs0 hs1
  have hL := (differentiable_LFunction hχ).continuous.continuousAt (x := s)
  have hL' := (differentiable_deriv_LFunction hχ).continuous.continuousAt (x := s)
  have hlog := continuousAt_logDeriv_LFunction hχ (LFunction_ne_zero_of_re_three_half hχ hs)
  have hM := (differentiable_M θ P q χ).continuous.continuousAt (x := s)
  have hw := (differentiable_wtilde hσ T).continuous.continuousAt (x := s)
  unfold G1
  exact (((((hℓ.pow 2).mul hL).add ((continuousAt_const.mul hℓ).mul hL')).add
    (hlog.mul hL')).mul hM).mul hw

theorem continuousAt_Xbar_three_half (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ}
    (hs : s.re = 3 / 2) : ContinuousAt (Xbar χ) s := by
  obtain ⟨hγ, hγ'⟩ := Gammaℝ_pair_three_half χ hs
  exact (hasDerivAt_Xbar hq hprim hγ hγ').continuousAt

theorem continuousAt_M_one_sub (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    ContinuousAt (fun z => M θ P q χ (1 - z)) s :=
  ((differentiable_M θ P q χ).continuous.comp (continuous_const.sub continuous_id)).continuousAt

theorem continuousAt_G2 (hq : 1 < q) (hprim : χ.IsPrimitive) (hσ : 0 < σ) {s : ℂ}
    (hs : s.re = 3 / 2) : ContinuousAt (G2 θ P q χ σ T) s := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hX := continuousAt_Xbar_three_half hq hprim hs
  have hL' := (differentiable_deriv_LFunction hχ).continuous.continuousAt (x := s)
  have hlog := continuousAt_logDeriv_LFunction hχ (LFunction_ne_zero_of_re_three_half hχ hs)
  have hM := (differentiable_M θ P q χ).continuous.continuousAt (x := s)
  have hM' := continuousAt_M_one_sub θ P χ⁻¹ s
  have hw := (differentiable_wtilde hσ T).continuous.continuousAt (x := s)
  unfold G2
  exact ((((hX.mul hlog).mul (hL'.pow 2)).mul hM).mul hM').mul hw

theorem continuousAt_G0 (hq : 1 < q) (hprim : χ.IsPrimitive) (hσ : 0 < σ) {s : ℂ}
    (hs : s.re = 3 / 2) : ContinuousAt (G0 θ P q χ σ T) s := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hX := continuousAt_Xbar_three_half hq hprim hs
  have hL' := (differentiable_deriv_LFunction hχ).continuous.continuousAt (x := s)
  have hlog := continuousAt_logDeriv_LFunction hχ (LFunction_ne_zero_of_re_three_half hχ hs)
  have hM' := continuousAt_M_one_sub θ P χ⁻¹ s
  have hw := (differentiable_wtilde hσ T).continuous.continuousAt (x := s)
  unfold G0
  exact (((hX.mul (hlog.mul hL')).mul hM').mul hw)

end Continuity

/-! ## Integrability on the line Re s = 3/2 (lines 392-393) -/

/-- An integrand continuous on the line Re s = 3/2 and bounded there for |Im s| ≥ 1 by
    hmaj(Im s) e^{a|Im s|} A is integrable along the line. -/
theorem integrable_line_three_half {F : ℂ → ℂ}
    (hcont : ∀ s : ℂ, s.re = 3 / 2 → ContinuousAt F s) {σ T : ℝ} (hσ : 0 < σ) {a A : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hb : ∀ y : ℝ, 1 ≤ |y| → ‖F (3 / 2 + y * I)‖ ≤
      hmaj 4 (wC σ T) |T| σ y * Real.exp (a * |y|) * A) :
    Integrable fun y : ℝ => F (3 / 2 + y * I) := by
  have hc := wC_nonneg hσ T
  set K : ℝ := wC σ T * Real.exp ((4 + a + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2) * A with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨hg0, hgint, -, -⟩ := gaussTail_props (K := K) (σ₁ := σ) hK0 hσ
  have hcontOn : ContinuousOn F {s : ℂ | 3 / 2 ≤ s.re ∧ s.re ≤ 3 / 2} :=
    fun s hs => (hcont s (le_antisymm hs.2 hs.1)).continuousWithinAt
  have hg : ∀ x y : ℝ, 3 / 2 ≤ x → x ≤ 3 / 2 → 1 ≤ |y| →
      ‖F (x + y * I)‖ ≤ K * Real.exp (-y ^ 2 / (4 * σ ^ 2)) := by
    intro x y hx1 hx2 hy
    have hx : x = 3 / 2 := le_antisymm hx2 hx1
    subst hx
    have h32 : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; ring
    rw [h32]
    refine (hb y hy).trans ?_
    have := hmaj_mul_exp_le (h := 4) (c := wC σ T) (X := |T|) (σ₁ := σ) (by norm_num) hc
      (abs_nonneg T) hσ ha y
    rw [hK]
    calc hmaj 4 (wC σ T) |T| σ y * Real.exp (a * |y|) * A
        ≤ wC σ T * Real.exp ((4 + a + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2) *
            Real.exp (-y ^ 2 / (4 * σ ^ 2)) * A := mul_le_mul_of_nonneg_right this hA
      _ = _ := by ring
  obtain ⟨Kc, hKc0, hKc⟩ := exists_tailMaj_bound hcontOn hg0 hg
  have hline : Continuous fun y : ℝ => F (3 / 2 + y * I) := by
    refine hcontOn.comp_continuous (by fun_prop) fun y => ?_
    simp
  have h32 : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; ring
  have hline' : Continuous fun y : ℝ => F (((3 / 2 : ℝ) : ℂ) + y * I) := by
    rw [h32]; exact hline
  have hint := integrable_line_of_le (x := 3 / 2) hline' (integrable_tailMaj Kc hgint)
    (fun y => hKc (3 / 2) y le_rfl le_rfl)
  rwa [h32] at hint

section LineIntegrable

variable {θ : ℝ} {P : Polynomial ℝ} {χ : DirichletCharacter ℂ q} {σ T : ℝ}

theorem re_add_mul_I (x y : ℝ) : ((x : ℂ) + y * I).re = x := by simp
theorem im_add_mul_I (x y : ℝ) : ((x : ℂ) + y * I).im = y := by simp

/-- The strip bound specialised to the line Re s = 3/2, with ‖(L'/L)(3/2+iy)‖ ≤ lamBd. -/
theorem line_bound_of_strip {F : ℂ → ℂ} {C : ℝ} (hσ : 0 < σ)
    (hb : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 → 1 ≤ |s.im| → ‖F s‖ ≤
      hmaj 4 (wC σ T) |T| σ s.im * Real.exp (9 * |s.im|) *
        (C ^ 5 * (3 + ‖logDeriv (LFunction χ) s‖)))
    (hC0 : 0 ≤ C) (y : ℝ) (hy : 1 ≤ |y|) :
    ‖F (3 / 2 + y * I)‖ ≤
      hmaj 4 (wC σ T) |T| σ y * Real.exp (9 * |y|) * (C ^ 5 * (3 + lamBd)) := by
  have h := hb (3 / 2 + y * I) (by rw [re_three_half]; norm_num) (by rw [re_three_half])
    (by rw [im_three_half]; exact hy)
  simp only [im_three_half] at h
  refine h.trans ?_
  have hΛ := norm_logDeriv_LFunction_le χ (s := 3 / 2 + y * I) (re_three_half y)
  have hhm : 0 ≤ hmaj 4 (wC σ T) |T| σ y * Real.exp (9 * |y|) :=
    mul_nonneg (hmaj_nonneg (wC_nonneg hσ T) y) (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ hhm
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem integrable_G1_line (hq : q.Prime) (hχ : χ ≠ 1) (hσ : 0 < σ) (θ : ℝ) (P : Polynomial ℝ)
    (T : ℝ) : Integrable fun y : ℝ => G1 θ P q χ σ T (3 / 2 + y * I) := by
  obtain ⟨C, hSB⟩ := exists_stripBound hq hχ θ P
  have hprim := isPrimitive_of_prime hq hχ
  have hC0 : 0 ≤ C := by linarith [hSB.1]
  refine integrable_line_three_half (fun s hs => continuousAt_G1 hq.one_lt hprim hσ hs) hσ
    (T := T) (a := 9) (A := C ^ 5 * (3 + lamBd)) (by norm_num)
    (mul_nonneg (by positivity) (by linarith [lamBd_nonneg])) ?_
  exact line_bound_of_strip hσ (fun s h1 h2 him => norm_G1_le hσ hSB h1 h2 him) hC0

theorem integrable_G2_line (hq : q.Prime) (hχ : χ ≠ 1) (hσ : 0 < σ) (θ : ℝ) (P : Polynomial ℝ)
    (T : ℝ) : Integrable fun y : ℝ => G2 θ P q χ σ T (3 / 2 + y * I) := by
  obtain ⟨C, hSB⟩ := exists_stripBound hq hχ θ P
  have hprim := isPrimitive_of_prime hq hχ
  have hC0 : 0 ≤ C := by linarith [hSB.1]
  refine integrable_line_three_half (fun s hs => continuousAt_G2 hq.one_lt hprim hσ hs) hσ
    (T := T) (a := 9) (A := C ^ 5 * (3 + lamBd)) (by norm_num)
    (mul_nonneg (by positivity) (by linarith [lamBd_nonneg])) ?_
  exact line_bound_of_strip hσ (fun s h1 h2 him => norm_G2_le hσ hSB h1 h2 him) hC0

theorem integrable_G0_line (hq : q.Prime) (hχ : χ ≠ 1) (hσ : 0 < σ) (θ : ℝ) (P : Polynomial ℝ)
    (T : ℝ) : Integrable fun y : ℝ => G0 θ P q χ σ T (3 / 2 + y * I) := by
  obtain ⟨C, hSB⟩ := exists_stripBound hq hχ θ P
  have hprim := isPrimitive_of_prime hq hχ
  have hC0 : 0 ≤ C := by linarith [hSB.1]
  refine integrable_line_three_half (fun s hs => continuousAt_G0 hq.one_lt hprim hσ hs) hσ
    (T := T) (a := 9) (A := C ^ 5 * (3 + lamBd)) (by norm_num)
    (mul_nonneg (by positivity) (by linarith [lamBd_nonneg])) ?_
  exact line_bound_of_strip hσ (fun s h1 h2 him => norm_G0_le hσ hSB h1 h2 him) hC0

end LineIntegrable

/-! ## The horizontal segments at the good heights (lines 434-443) -/

section Horizontal

variable {θ : ℝ} {P : Polynomial ℝ} {χ : DirichletCharacter ℂ q} {σ T : ℝ}

/-- An integrand with the strip bound, along heights V_j with |V_j| ≥ j + 2 on which
    ‖(L'/L)(x + iV_j)‖ ≤ C_g log²(q(j+8)): the horizontal integrals tend to 0. -/
theorem tendsto_HIntegral_of_logDeriv_bound {F : ℂ → ℂ} (hq : 1 < q) (hσ : 0 < σ) {C Cg : ℝ}
    (hC0 : 0 ≤ C) (hCg : 0 ≤ Cg) {V : ℕ → ℝ} (hV1 : ∀ j : ℕ, (j : ℝ) + 2 ≤ |V j|)
    (hLb : ∀ j : ℕ, ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
      ‖logDeriv (LFunction χ) (x + V j * I)‖ ≤ Cg * Real.log (q * ((j : ℝ) + 2 + 6)) ^ 2)
    (hb : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 → 1 ≤ |s.im| → ‖F s‖ ≤
      hmaj 4 (wC σ T) |T| σ s.im * Real.exp (9 * |s.im|) *
        (C ^ 5 * (3 + ‖logDeriv (LFunction χ) s‖))) :
    Tendsto (fun j : ℕ => HIntegral F (-1 / 2) (3 / 2) (V j)) atTop (𝓝 0) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine tendsto_HIntegral_zero_of_bound (h := 4) (c := wC σ T) (X := |T|) (σ₁ := σ) (a := 9)
    (A := C ^ 5 * (3 + 64 * Cg * q ^ 2)) (by norm_num) (wC_nonneg hσ T) (abs_nonneg T) hσ
    (by norm_num) (by positivity) hV1 ?_
  intro j x hx1 hx2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hVj : 1 ≤ |V j| := by linarith [hV1 j]
  have h := hb (x + V j * I) (by rw [re_add_mul_I]; exact hx1) (by rw [re_add_mul_I]; exact hx2)
    (by rw [im_add_mul_I]; exact hVj)
  simp only [im_add_mul_I] at h
  refine h.trans ?_
  set L := Real.log (q * ((j : ℝ) + 2 + 6)) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have hLle : L ≤ 8 * q * ((j : ℝ) + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < q * ((j : ℝ) + 2 + 6))
    nlinarith
  have hL2 : L ^ 2 ≤ 64 * q ^ 2 * ((j : ℝ) + 1) ^ 2 := by
    calc L ^ 2 ≤ (8 * q * ((j : ℝ) + 1)) ^ 2 := by gcongr
      _ = _ := by ring
  have hΛ := hLb j x hx1 hx2
  have h3 : 3 + ‖logDeriv (LFunction χ) (x + V j * I)‖ ≤
      (3 + 64 * Cg * q ^ 2) * ((j : ℝ) + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
    have : Cg * L ^ 2 ≤ Cg * (64 * q ^ 2 * ((j : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left hL2 hCg
    nlinarith
  have hhm : 0 ≤ hmaj 4 (wC σ T) |T| σ (V j) * Real.exp (9 * |V j|) :=
    mul_nonneg (hmaj_nonneg (wC_nonneg hσ T) _) (Real.exp_pos _).le
  calc _ ≤ hmaj 4 (wC σ T) |T| σ (V j) * Real.exp (9 * |V j|) *
        (C ^ 5 * ((3 + 64 * Cg * q ^ 2) * ((j : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hhm
    _ = _ := by ring

theorem tendsto_HIntegral_G1 (hq : q.Prime) (hχ : χ ≠ 1) (hσ : 0 < σ) (θ : ℝ) (P : Polynomial ℝ)
    (T : ℝ) {Cg : ℝ} (hCg : 0 ≤ Cg) {V : ℕ → ℝ} (hV1 : ∀ j : ℕ, (j : ℝ) + 2 ≤ |V j|)
    (hLb : ∀ j : ℕ, ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
      ‖logDeriv (LFunction χ) (x + V j * I)‖ ≤ Cg * Real.log (q * ((j : ℝ) + 2 + 6)) ^ 2) :
    Tendsto (fun j : ℕ => HIntegral (G1 θ P q χ σ T) (-1 / 2) (3 / 2) (V j)) atTop (𝓝 0) := by
  obtain ⟨C, hSB⟩ := exists_stripBound hq hχ θ P
  exact tendsto_HIntegral_of_logDeriv_bound hq.one_lt hσ (by linarith [hSB.1]) hCg hV1 hLb
    (fun s h1 h2 him => norm_G1_le hσ hSB h1 h2 him)

theorem tendsto_HIntegral_G2 (hq : q.Prime) (hχ : χ ≠ 1) (hσ : 0 < σ) (θ : ℝ) (P : Polynomial ℝ)
    (T : ℝ) {Cg : ℝ} (hCg : 0 ≤ Cg) {V : ℕ → ℝ} (hV1 : ∀ j : ℕ, (j : ℝ) + 2 ≤ |V j|)
    (hLb : ∀ j : ℕ, ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
      ‖logDeriv (LFunction χ) (x + V j * I)‖ ≤ Cg * Real.log (q * ((j : ℝ) + 2 + 6)) ^ 2) :
    Tendsto (fun j : ℕ => HIntegral (G2 θ P q χ σ T) (-1 / 2) (3 / 2) (V j)) atTop (𝓝 0) := by
  obtain ⟨C, hSB⟩ := exists_stripBound hq hχ θ P
  exact tendsto_HIntegral_of_logDeriv_bound hq.one_lt hσ (by linarith [hSB.1]) hCg hV1 hLb
    (fun s h1 h2 him => norm_G2_le hσ hSB h1 h2 him)

end Horizontal

end ZetaGap.Paper1
