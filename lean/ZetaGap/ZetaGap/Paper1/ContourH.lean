/-
  ZetaGap/Paper1/ContourH.lean -- the function H of the proof of Proposition 2.4
  (lines 473-486, milestone M4a): its regularisation at s = 1 for even χ, the shift
  of its line of integration from Re s = 3/2 to Re s = 1/2, and the identification
  of the result with M₁(χ) + M₂(χ).

  Paper (lines 479-486): "The function H is holomorphic on 1/2 ≤ Re s ≤ 3/2: its only
  possible pole there is s = 1 for even χ, where ℓ₀³L(1−s,χ) has a pole of order at
  most 2 (L(0,χ) = 0), ℓ₀L'(1−s,χ) a simple one, and w̃(1−s) a zero of order 2. As H
  decays like w̃, the line moves to Re s = 1/2. There 1−s = s̄, ℓ(s) is real, and
  L(1−s,χ) = conj L(s,χ̄), likewise for L' and M; after t ↦ −t the integral on
  Re s = 1/2 is M₁(χ) + M₂(χ)."

  Formalisation of the regularisation: with Preg = ℓ·s(1−s) (M3a) and, for even χ,
  the difference quotient L(1−s,χ)/(1−s) written as Mathlib's `dslope (LFunction χ) 0`
  (holomorphic because L(0,χ) = 0 — Mathlib's `LFunction_eq_completed_div_gammaFactor`
  gives this through Γ_ℝ(0) = 0), the product Preg(s) L(1−s,χ)/(1−s) is `PL χ s`,
  holomorphic on −1 < Re s < 2 for both parities, and
    H(s) = [3 Preg s(1−s) L'(s,χ̄)L'(1−s,χ) − Preg² PL(s) L(s,χ̄)/s] hw((s−1/2)/i) M(s,χ̄) M(1−s,χ)
  (`Hreg`) off s = 0, 1. The caution of PAPER1-M3a-HOSTILE.md applies: `Hfun` itself
  takes the junk value 0 at s = 1 (w̃(1) = 0), so holomorphy is stated for `Hreg`.
-/
import ZetaGap.Paper1.ContourLines
import ZetaGap.Paper1.SimpleForm
import ZetaGap.Paper1.WeightTail

open DirichletCharacter Complex Set MeasureTheory Filter Topology
open ComplexConjugate

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## L(0,χ) = 0 for even χ and the difference quotient -/

/-- L(0,χ) = 0 for even χ ≠ 1 (Lemma 2.1(a), line 207-208; in Mathlib through the junk
    value Γ_ℝ(0) = 0 of the Gamma factor). -/
theorem LFunction_zero_eq_zero (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hκ : kappa χ = 0) :
    LFunction χ 0 = 0 := by
  rw [LFunction_eq_completed_div_gammaFactor χ 0 (Or.inr (by omega)), gammaFactor_eq, hκ]
  have : Gammaℝ ((0 : ℂ) + ((0 : ℕ) : ℂ)) = 0 := by
    rw [Gammaℝ_eq_zero_iff]; exact ⟨0, by simp⟩
  rw [this, div_zero]

/-- The difference quotient L(z,χ)/z, as `dslope (LFunction χ) 0 z`, for even χ ≠ 1 and z ≠ 0. -/
theorem dslope_LFunction_eq (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hκ : kappa χ = 0) {z : ℂ}
    (hz : z ≠ 0) : dslope (LFunction χ) 0 z = LFunction χ z / z := by
  rw [dslope_of_ne _ hz, slope_def_field, LFunction_zero_eq_zero hq χ hκ, sub_zero, sub_zero]

theorem differentiable_dslope_LFunction {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Differentiable ℂ (dslope (LFunction χ) 0) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (f := LFunction χ) (c := 0) univ_mem).mpr
    (differentiable_LFunction hχ).differentiableOn

/-! ## The regularised H -/

section Defs

variable (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ)

/-- PL(s) := Preg(s) · L(1−s,χ)/(1−s), written holomorphically for both parities:
    for even χ with the difference quotient at 0, for odd χ as ℓ_reg(s) s L(1−s,χ)
    (Preg = ℓ_reg · s(1−s) when κ = 1). -/
noncomputable def PL (s : ℂ) : ℂ :=
  if kappa χ = 0 then Preg q χ s * dslope (LFunction χ) 0 (1 - s)
  else ellReg χ s * s * LFunction χ (1 - s)

/-- The regularised H: H(s) = Hreg(s) off s = 0, 1 (`Hreg_eq_Hfun`). -/
noncomputable def Hreg (s : ℂ) : ℂ :=
  (3 * Preg q χ s * (s * (1 - s)) * deriv (LFunction χ⁻¹) s * deriv (LFunction χ) (1 - s) -
    Preg q χ s ^ 2 * PL q χ s * (LFunction χ⁻¹ s / s)) *
    hw σ T ((s - 1 / 2) / I) * M θ P q χ⁻¹ s * M θ P q χ (1 - s)

/-- The real integrand on Re s = 1/2 (lines 387-390): [3ℓ|L'M|² − ℓ³|LM|²](1/2+it) w(t). -/
noncomputable def Freal (t : ℝ) : ℝ :=
  (3 * ellHalf (kappa χ) q t *
      ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 -
    ellHalf (kappa χ) q t ^ 3 * ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2) *
    wR σ T t

end Defs

section H

variable {θ : ℝ} {P : Polynomial ℝ} {χ : DirichletCharacter ℂ q} {σ T : ℝ}

theorem PL_mul (hq : 1 < q) (χ : DirichletCharacter ℂ q) {s : ℂ} (hs1 : s ≠ 1) :
    PL q χ s * (1 - s) = Preg q χ s * LFunction χ (1 - s) := by
  have hs1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  unfold PL
  have hκ := kappa_le_one χ
  interval_cases hk : kappa χ
  · simp only [ite_true]
    rw [dslope_LFunction_eq hq χ hk hs1']
    field_simp
  · simp only [one_ne_zero, ite_false]
    unfold Preg
    rw [hk]
    push_cast
    ring

theorem differentiableOn_Preg (hq : 1 < q) (hprim : χ.IsPrimitive) :
    DifferentiableOn ℂ (Preg q χ) Omega := by
  have : Preg q χ = fun s => ellReg χ s * (s * (1 - s)) - (1 - kappa χ) := rfl
  rw [this]
  exact ((differentiableOn_ellReg hq hprim).mul
    (differentiableOn_id.mul (differentiableOn_id.const_sub _))).sub (differentiableOn_const _)

theorem differentiableOn_PL (hq : 1 < q) (hprim : χ.IsPrimitive) :
    DifferentiableOn ℂ (PL q χ) Omega := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  unfold PL
  split_ifs with hk
  · exact (differentiableOn_Preg hq hprim).mul
      ((differentiable_dslope_LFunction hχ).comp (differentiable_id.const_sub _)).differentiableOn
  · exact ((differentiableOn_ellReg hq hprim).mul differentiableOn_id).mul
      ((differentiable_LFunction hχ).comp (differentiable_id.const_sub _)).differentiableOn

/-- The open set −1 < Re s < 2, s ≠ 0, on which Hreg is holomorphic. -/
def Omega0 : Set ℂ := Omega ∩ {s | s ≠ 0}

theorem isOpen_Omega0 : IsOpen Omega0 := isOpen_Omega.inter isOpen_ne

theorem mem_Omega0 {s : ℂ} : s ∈ Omega0 ↔ s ∈ Omega ∧ s ≠ 0 := Iff.rfl

theorem strip_subset_Omega0 : {s : ℂ | 1 / 2 ≤ s.re ∧ s.re ≤ 3 / 2} ⊆ Omega0 := by
  intro s hs
  obtain ⟨h1, h2⟩ := hs
  refine ⟨⟨by linarith, by linarith⟩, fun h => ?_⟩
  rw [h, Complex.zero_re] at h1; linarith

/-- **H is holomorphic on 1/2 ≤ Re s ≤ 3/2** (lines 479-482), in its regularised form, on
    the open set −1 < Re s < 2, s ≠ 0. -/
theorem differentiableOn_Hreg (hq : 1 < q) (hprim : χ.IsPrimitive) (hσ : 0 < σ) :
    DifferentiableOn ℂ (Hreg θ P q χ σ T) Omega0 := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hsub : Omega0 ⊆ Omega := fun s hs => hs.1
  have hP : DifferentiableOn ℂ (Preg q χ) Omega0 := (differentiableOn_Preg hq hprim).mono hsub
  have hPL : DifferentiableOn ℂ (PL q χ) Omega0 := (differentiableOn_PL hq hprim).mono hsub
  have hL' : DifferentiableOn ℂ (deriv (LFunction χ⁻¹)) Omega0 :=
    (differentiable_deriv_LFunction hχ').differentiableOn
  have hL'' : DifferentiableOn ℂ (fun s => deriv (LFunction χ) (1 - s)) Omega0 :=
    ((differentiable_deriv_LFunction hχ).comp (differentiable_id.const_sub _)).differentiableOn
  have hLq : DifferentiableOn ℂ (fun s => LFunction χ⁻¹ s / s) Omega0 :=
    (differentiable_LFunction hχ').differentiableOn.div differentiableOn_id fun s hs => hs.2
  have hh : DifferentiableOn ℂ (fun s : ℂ => hw σ T ((s - 1 / 2) / I)) Omega0 :=
    (differentiable_hw_shift hσ T).differentiableOn
  have hM : DifferentiableOn ℂ (M θ P q χ⁻¹) Omega0 := (differentiable_M θ P q χ⁻¹).differentiableOn
  have hM' : DifferentiableOn ℂ (fun s => M θ P q χ (1 - s)) Omega0 :=
    ((differentiable_M θ P q χ).comp (differentiable_id.const_sub _)).differentiableOn
  have : Hreg θ P q χ σ T = fun s =>
      (3 * Preg q χ s * (s * (1 - s)) * deriv (LFunction χ⁻¹) s * deriv (LFunction χ) (1 - s) -
        Preg q χ s ^ 2 * PL q χ s * (LFunction χ⁻¹ s / s)) *
        hw σ T ((s - 1 / 2) / I) * M θ P q χ⁻¹ s * M θ P q χ (1 - s) := rfl
  rw [this]
  exact ((((((hP.const_mul 3).mul (differentiableOn_id.mul (differentiableOn_id.const_sub _))).mul
    hL').mul hL'').sub (((hP.pow 2).mul hPL).mul hLq)).mul hh).mul hM |>.mul hM'

/-- Hreg = H off s = 0, 1. -/
theorem Hreg_eq_Hfun (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ} (hs : s ∈ Omega) (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) : Hreg θ P q χ σ T s = Hfun θ P q χ σ T s := by
  have hs1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hℓ : ell (kappa χ) q s = Preg q χ s / (s * (1 - s)) := by
    rw [eq_div_iff (mul_ne_zero hs0 hs1')]; exact ell_mul_eq_Preg hq hprim hs hs0 hs1
  have hPL : PL q χ s = Preg q χ s * LFunction χ (1 - s) / (1 - s) := by
    rw [eq_div_iff hs1']; exact PL_mul hq χ hs1
  unfold Hreg Hfun
  rw [wtilde_eq, hℓ, hPL]
  field_simp

/-! ## The bound for H on the strip and the shift of the line (lines 482-483) -/

/-- ‖H(s)‖ ≤ hmaj(Im s) e^{15|Im s|} 4C⁷ for 1/2 ≤ Re s ≤ 3/2, |Im s| ≥ 1, when C is a strip
    bound for both χ and χ̄. -/
theorem norm_Hfun_le (hσ : 0 < σ) {C : ℝ} (hSB : StripBound θ P χ C) (hSB' : StripBound θ P χ⁻¹ C)
    {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 3 / 2) (him : 1 ≤ |s.im|) :
    ‖Hfun θ P q χ σ T s‖ ≤ hmaj 4 (wC σ T) |T| σ s.im * Real.exp (15 * |s.im|) * (4 * C ^ 7) := by
  obtain ⟨hC1, hM, hC⟩ := hSB
  obtain ⟨-, -, hC'⟩ := hSB'
  have h1s : (1 - s).re = 1 - s.re := by rw [Complex.sub_re, Complex.one_re]
  have h1s' : |(1 - s).im| = |s.im| := by rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]
  obtain ⟨hL, hL', hℓ, -⟩ := hC (1 - s) (by rw [h1s]; linarith) (by rw [h1s]; linarith)
    (by rw [h1s']; exact him)
  obtain ⟨hB, hA, -, -⟩ := hC' s (by linarith) h2 him
  rw [h1s'] at hL hL' hℓ
  have hℓs : ‖ell (kappa χ) q s‖ ≤ C * Real.exp (3 * |s.im|) := by
    rw [← ell_one_sub]; exact hℓ
  set E := Real.exp (3 * |s.im|) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE15 : E ^ 5 = Real.exp (15 * |s.im|) := by
    rw [hE, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hw := norm_wtilde_le hσ T (ρ := s) (by linarith) (by linarith)
  have hMs : ‖M θ P q χ⁻¹ s‖ ≤ C := (norm_M_le2 θ P χ⁻¹ (by linarith)).trans hM
  have hMs' : ‖M θ P q χ (1 - s)‖ ≤ C := (norm_M_le2 θ P χ (by rw [h1s]; linarith)).trans hM
  have hx1 : 1 ≤ C * E := one_le_mul_of_one_le_of_one_le hC1 hE1
  have hx3 : (C * E) ^ 3 ≤ (C * E) ^ 5 := pow_le_pow_right₀ hx1 (by norm_num)
  have hhm : 0 ≤ hmaj 4 (wC σ T) |T| σ s.im := hmaj_nonneg (wC_nonneg hσ T) _
  have hbr : ‖3 * ell (kappa χ) q s * deriv (LFunction χ⁻¹) s * deriv (LFunction χ) (1 - s) -
      ell (kappa χ) q s ^ 3 * LFunction χ⁻¹ s * LFunction χ (1 - s)‖ ≤ 4 * (C * E) ^ 5 := by
    calc _ ≤ ‖3 * ell (kappa χ) q s * deriv (LFunction χ⁻¹) s * deriv (LFunction χ) (1 - s)‖ +
          ‖ell (kappa χ) q s ^ 3 * LFunction χ⁻¹ s * LFunction χ (1 - s)‖ := norm_sub_le _ _
      _ = 3 * ‖ell (kappa χ) q s‖ * ‖deriv (LFunction χ⁻¹) s‖ * ‖deriv (LFunction χ) (1 - s)‖ +
          ‖ell (kappa χ) q s‖ ^ 3 * ‖LFunction χ⁻¹ s‖ * ‖LFunction χ (1 - s)‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_mul, norm_mul, norm_pow]
      _ ≤ 3 * (C * E) * (C * E) * (C * E) + (C * E) ^ 3 * (C * E) * (C * E) := by gcongr
      _ = 3 * (C * E) ^ 3 + (C * E) ^ 5 := by ring
      _ ≤ 3 * (C * E) ^ 5 + (C * E) ^ 5 := by gcongr
      _ = 4 * (C * E) ^ 5 := by ring
  unfold Hfun
  rw [norm_mul, norm_mul, norm_mul]
  calc _ ≤ 4 * (C * E) ^ 5 * C * C * hmaj 4 (wC σ T) |T| σ s.im := by gcongr
    _ = hmaj 4 (wC σ T) |T| σ s.im * E ^ 5 * (4 * C ^ 7) := by ring
    _ = _ := by rw [hE15]

/-- The Gaussian majorant of H on the strip: K e^{−y²/(4σ²)} with
    K = 4C⁷ wC e^{(19 + 2|T|/σ²)²σ²}. -/
theorem norm_Hfun_le_gauss (hσ : 0 < σ) {C : ℝ} (hSB : StripBound θ P χ C)
    (hSB' : StripBound θ P χ⁻¹ C) {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 3 / 2)
    (him : 1 ≤ |s.im|) :
    ‖Hfun θ P q χ σ T s‖ ≤
      4 * C ^ 7 * (wC σ T * Real.exp ((4 + 15 + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2)) *
        Real.exp (-s.im ^ 2 / (4 * σ ^ 2)) := by
  refine (norm_Hfun_le hσ hSB hSB' h1 h2 him).trans ?_
  have := hmaj_mul_exp_le (h := 4) (c := wC σ T) (X := |T|) (σ₁ := σ) (a := 15) (by norm_num)
    (wC_nonneg hσ T) (abs_nonneg T) hσ (by norm_num) s.im
  have hC0 : 0 ≤ C := by linarith [hSB.1]
  calc hmaj 4 (wC σ T) |T| σ s.im * Real.exp (15 * |s.im|) * (4 * C ^ 7)
      ≤ wC σ T * Real.exp ((4 + 15 + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2) *
          Real.exp (-s.im ^ 2 / (4 * σ ^ 2)) * (4 * C ^ 7) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

/-- **The shift of H from Re s = 3/2 to Re s = 1/2** (lines 482-483), together with the
    integrability of H on both lines. -/
theorem integral_Hfun_shift (hq : q.Prime) (hχ : χ ≠ 1) (hσ : 0 < σ) (θ : ℝ) (P : Polynomial ℝ)
    (T : ℝ) :
    Integrable (fun y : ℝ => Hfun θ P q χ σ T (3 / 2 + y * I)) ∧
    Integrable (fun y : ℝ => Hfun θ P q χ σ T (1 / 2 + y * I)) ∧
    ∫ y : ℝ, Hfun θ P q χ σ T (3 / 2 + y * I) = ∫ y : ℝ, Hfun θ P q χ σ T (1 / 2 + y * I) := by
  have hq1 := hq.one_lt
  have hprim := isPrimitive_of_prime hq hχ
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  obtain ⟨C₁, hSB₁⟩ := exists_stripBound hq hχ θ P
  obtain ⟨C₂, hSB₂⟩ := exists_stripBound hq hχ' θ P
  have hC₁0 : 0 ≤ C₁ := by linarith [hSB₁.1]
  have hC₂0 : 0 ≤ C₂ := by linarith [hSB₂.1]
  set C := C₁ + C₂ with hC
  have hSB : StripBound θ P χ C := hSB₁.mono (by rw [hC]; linarith)
  have hSB' : StripBound θ P χ⁻¹ C := hSB₂.mono (by rw [hC]; linarith)
  have hC0 : 0 ≤ C := by linarith
  set K : ℝ := 4 * C ^ 7 * (wC σ T * Real.exp ((4 + 15 + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; have := wC_nonneg hσ T; positivity
  obtain ⟨hg0, hgint, hgtop, hgbot⟩ := gaussTail_props (K := K) (σ₁ := σ) hK0 hσ
  -- Hreg is continuous on the closed strip and equals Hfun there
  have hstrip : {s : ℂ | 1 / 2 ≤ s.re ∧ s.re ≤ 3 / 2} ⊆ Omega0 := strip_subset_Omega0
  have hcont : ContinuousOn (Hreg θ P q χ σ T) {s : ℂ | 1 / 2 ≤ s.re ∧ s.re ≤ 3 / 2} :=
    ((differentiableOn_Hreg hq1 hprim hσ).continuousOn).mono hstrip
  have heq : ∀ x y : ℝ, 1 / 2 ≤ x → x ≤ 3 / 2 → 1 ≤ |y| →
      Hreg θ P q χ σ T (x + y * I) = Hfun θ P q χ σ T (x + y * I) := by
    intro x y hx1 hx2 hy
    have hy0 : y ≠ 0 := by intro h; rw [h, abs_zero] at hy; norm_num at hy
    refine Hreg_eq_Hfun hq1 hprim ⟨?_, ?_⟩ ?_ ?_
    · rw [re_add_mul_I]; linarith
    · rw [re_add_mul_I]; linarith
    · intro h; have := congrArg Complex.im h; rw [im_add_mul_I, Complex.zero_im] at this
      exact hy0 this
    · intro h; have := congrArg Complex.im h; rw [im_add_mul_I, Complex.one_im] at this
      exact hy0 this
  have hg : ∀ x y : ℝ, 1 / 2 ≤ x → x ≤ 3 / 2 → 1 ≤ |y| →
      ‖Hreg θ P q χ σ T (x + y * I)‖ ≤ K * Real.exp (-y ^ 2 / (4 * σ ^ 2)) := by
    intro x y hx1 hx2 hy
    rw [heq x y hx1 hx2 hy]
    have := norm_Hfun_le_gauss (T := T) hσ hSB hSB' (s := x + y * I)
      (by rw [re_add_mul_I]; exact hx1) (by rw [re_add_mul_I]; exact hx2)
      (by rw [im_add_mul_I]; exact hy)
    rwa [im_add_mul_I] at this
  obtain ⟨Kc, hKc0, hKc⟩ := exists_tailMaj_bound hcont hg0 hg
  -- the shift for Hreg
  have hshift := lineIntegral_shift (G := Hreg θ P q χ σ T) (a := 1 / 2) (b := 3 / 2) (by norm_num)
    (U := Omega0) (differentiableOn_Hreg hq1 hprim hσ) (fun s h1 h2 => hstrip ⟨h1, h2⟩)
    (B := tailMaj Kc (fun y => K * Real.exp (-y ^ 2 / (4 * σ ^ 2)))) hKc
    (integrable_tailMaj Kc hgint) (tendsto_tailMaj_atTop Kc hgtop) (tendsto_tailMaj_atBot Kc hgbot)
  have h32 : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; ring
  have h12 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  rw [h32, h12] at hshift
  -- Hreg = Hfun on the two lines (both avoid 0 and 1)
  have hline : ∀ x : ℝ, x ≠ 0 → x ≠ 1 → -1 < x → x < 2 → ∀ y : ℝ,
      Hreg θ P q χ σ T (x + y * I) = Hfun θ P q χ σ T (x + y * I) := by
    intro x hx0 hx1 hx2 hx3 y
    refine Hreg_eq_Hfun hq1 hprim ⟨?_, ?_⟩ ?_ ?_
    · rw [re_add_mul_I]; exact hx2
    · rw [re_add_mul_I]; exact hx3
    · intro h; have := congrArg Complex.re h; rw [re_add_mul_I, Complex.zero_re] at this
      exact hx0 this
    · intro h; have := congrArg Complex.re h; rw [re_add_mul_I, Complex.one_re] at this
      exact hx1 this
  have e32 : ∀ y : ℝ, Hreg θ P q χ σ T (3 / 2 + y * I) = Hfun θ P q χ σ T (3 / 2 + y * I) := by
    intro y; have := hline (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) y
    rwa [h32] at this
  have e12 : ∀ y : ℝ, Hreg θ P q χ σ T (1 / 2 + y * I) = Hfun θ P q χ σ T (1 / 2 + y * I) := by
    intro y; have := hline (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) y
    rwa [h12] at this
  -- integrability on the two lines
  have hint : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 3 / 2 →
      Integrable (fun y : ℝ => Hreg θ P q χ σ T (x + y * I)) := by
    intro x hx1 hx2
    refine integrable_line_of_le ?_ (integrable_tailMaj Kc hgint) (fun y => hKc x y hx1 hx2)
    refine hcont.comp_continuous (by fun_prop) fun y => ?_
    change 1 / 2 ≤ ((x : ℂ) + y * I).re ∧ ((x : ℂ) + y * I).re ≤ 3 / 2
    rw [re_add_mul_I]; exact ⟨hx1, hx2⟩
  have hA := hint (3 / 2) (by norm_num) le_rfl
  have hB := hint (1 / 2) le_rfl (by norm_num)
  rw [h32] at hA
  rw [h12] at hB
  simp_rw [e32] at hA hshift
  simp_rw [e12] at hB hshift
  exact ⟨hA, hB, hshift.symm⟩

/-! ## The line Re s = 1/2: the real form (lines 483-486) -/

theorem ellHalf_neg (κ q : ℕ) (t : ℝ) : ellHalf κ q (-t) = ellHalf κ q t := by
  unfold ellHalf
  have : (1 / 4 + (κ : ℂ) / 2 + I * ((-t : ℝ) : ℂ) / 2) =
      conj (1 / 4 + (κ : ℂ) / 2 + I * t / 2) := by
    simp only [map_add, map_div₀, map_mul, map_one, map_ofNat, map_natCast, Complex.conj_I,
      Complex.conj_ofReal]
    push_cast; ring
  rw [this, Zeta23.digamma_conj, Complex.conj_re]

theorem wR_neg (σ T t : ℝ) : wR σ T (-t) = wR σ T t := by
  unfold wR; rw [Complex.ofReal_neg, w_neg]

/-- **H on Re s = 1/2** (lines 483-486): H(1/2 + it) = Freal(−t), where 1 − s = s̄,
    L(1−s,χ) = conj L(s,χ̄), likewise for L' and M, ℓ(s) = ℓ_κ(1/2+it) real and w̃(s) = w(t). -/
theorem Hfun_half (hχ : χ ≠ 1) (σ T : ℝ) (t : ℝ) :
    Hfun θ P q χ σ T (1 / 2 + t * I) = ((Freal θ P q χ σ T (-t) : ℝ) : ℂ) := by
  set s : ℂ := 1 / 2 + t * I with hs
  have hsre : s.re = 1 / 2 := re_half t
  have hsim : s.im = t := im_half t
  have hconj : conj s = 1 / 2 + ((-t : ℝ) : ℂ) * I := by
    rw [hs]; apply Complex.ext <;> simp
  have h1s : (1 : ℂ) - s = 1 / 2 + ((-t : ℝ) : ℂ) * I := by rw [hs]; push_cast; ring
  have eA : deriv (LFunction χ⁻¹) s = conj (deriv (LFunction χ) (1 / 2 + ((-t : ℝ) : ℂ) * I)) := by
    rw [← hconj]
    have := deriv_LFunction_inv_conj hχ (conj s)
    rwa [Complex.conj_conj] at this
  have eB : LFunction χ⁻¹ s = conj (LFunction χ (1 / 2 + ((-t : ℝ) : ℂ) * I)) := by
    rw [← hconj]
    have := LFunction_inv_conj hχ (conj s)
    rwa [Complex.conj_conj] at this
  have eM : M θ P q χ⁻¹ s = conj (M θ P q χ (1 / 2 + ((-t : ℝ) : ℂ) * I)) := by
    rw [← hconj]
    have := M_inv_conj θ P χ (conj s)
    rwa [Complex.conj_conj] at this
  have eℓ : ell (kappa χ) q s = (ellHalf (kappa χ) q (-t) : ℂ) := by
    rw [hs, ell_half _ _ (kappa_le_one χ), ellHalf_neg]
  have ew : wtilde σ T s = (wR σ T (-t) : ℂ) := by
    rw [wtilde_eq_wR σ T hsre, hsim, wR_neg]
  unfold Hfun Freal
  rw [h1s, eA, eB, eM, eℓ, ew]
  set B' := deriv (LFunction χ) (1 / 2 + ((-t : ℝ) : ℂ) * I) with hB'
  set B := LFunction χ (1 / 2 + ((-t : ℝ) : ℂ) * I) with hB
  set Mv := M θ P q χ (1 / 2 + ((-t : ℝ) : ℂ) * I) with hMv
  push_cast
  rw [← Complex.conj_mul' (B' * Mv), ← Complex.conj_mul' (B * Mv), map_mul, map_mul]
  ring

/-- The two real integrands of M₁, M₂ are integrable (lines 391-393 for the line Re s = 1/2). -/
theorem integrable_M12_integrands (hq : q.Prime) (hχ : χ ≠ 1) (hσ : 0 < σ) (θ : ℝ)
    (P : Polynomial ℝ) (T : ℝ) :
    Integrable (fun t : ℝ => ellHalf (kappa χ) q t ^ 3 *
      ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 * wR σ T t) ∧
    Integrable (fun t : ℝ => ellHalf (kappa χ) q t *
      ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 * wR σ T t) := by
  obtain ⟨C, hC1, hM, hC⟩ := exists_stripBound hq hχ θ P
  have hC0 : 0 ≤ C := by linarith
  have hc := wC_nonneg hσ T
  set K : ℝ := C ^ 7 * (wC σ T * Real.exp ((4 + 15 + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨hg0, hgint, -, -⟩ := gaussTail_props (K := K) (σ₁ := σ) hK0 hσ
  have hcL : Continuous fun t : ℝ => LFunction χ (1 / 2 + t * I) :=
    (differentiable_LFunction hχ).continuous.comp (by fun_prop)
  have hcL' : Continuous fun t : ℝ => deriv (LFunction χ) (1 / 2 + t * I) :=
    (differentiable_deriv_LFunction hχ).continuous.comp (by fun_prop)
  have hcM : Continuous fun t : ℝ => M θ P q χ (1 / 2 + t * I) :=
    (differentiable_M θ P q χ).continuous.comp (by fun_prop)
  have hcℓ := continuous_ellHalf (kappa χ) q
  have hcw := continuous_wR σ T
  -- the pointwise tail bounds
  have hpt : ∀ t : ℝ, 1 ≤ |t| →
      |ellHalf (kappa χ) q t| ≤ C * Real.exp (3 * |t|) ∧
      ‖LFunction χ (1 / 2 + t * I)‖ ≤ C * Real.exp (3 * |t|) ∧
      ‖deriv (LFunction χ) (1 / 2 + t * I)‖ ≤ C * Real.exp (3 * |t|) ∧
      ‖M θ P q χ (1 / 2 + t * I)‖ ≤ C ∧ |wR σ T t| ≤ hmaj 4 (wC σ T) |T| σ t := by
    intro t ht
    obtain ⟨hL, hL', hℓ, -⟩ := hC (1 / 2 + t * I) (by rw [re_half]; norm_num)
      (by rw [re_half]; norm_num) (by rw [im_half]; exact ht)
    rw [im_half] at hL hL' hℓ
    rw [ell_half _ _ (kappa_le_one χ), Complex.norm_real, Real.norm_eq_abs] at hℓ
    have hMb := (norm_M_le2 θ P χ (s := 1 / 2 + t * I) (by rw [re_half]; norm_num)).trans hM
    have hw := abs_wR_le hσ T (ρ := 1 / 2 + t * I) (re_half t)
    rw [im_half] at hw
    exact ⟨hℓ, hL, hL', hMb, hw⟩
  have hgauss : ∀ t : ℝ, hmaj 4 (wC σ T) |T| σ t * Real.exp (15 * |t|) * C ^ 7 ≤
      K * Real.exp (-t ^ 2 / (4 * σ ^ 2)) := by
    intro t
    have := hmaj_mul_exp_le (h := 4) (c := wC σ T) (X := |T|) (σ₁ := σ) (a := 15) (by norm_num) hc
      (abs_nonneg T) hσ (by norm_num) t
    rw [hK]
    calc hmaj 4 (wC σ T) |T| σ t * Real.exp (15 * |t|) * C ^ 7
        ≤ wC σ T * Real.exp ((4 + 15 + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2) *
            Real.exp (-t ^ 2 / (4 * σ ^ 2)) * C ^ 7 :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have hE : ∀ t : ℝ, Real.exp (3 * |t|) ^ 5 = Real.exp (15 * |t|) := by
    intro t; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  constructor
  · refine integrable_of_tail_real ((hcℓ.pow 3).mul ((hcL.mul hcM).norm.pow 2) |>.mul hcw) hg0
      hgint fun t ht => ?_
    obtain ⟨hℓ, hL, -, hMb, hw⟩ := hpt t ht
    set E := Real.exp (3 * |t|) with hEdef
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have hx1 : 1 ≤ C * E := one_le_mul_of_one_le_of_one_le hC1 hE1
    have hhm : 0 ≤ hmaj 4 (wC σ T) |T| σ t := hmaj_nonneg hc t
    refine le_trans ?_ (hgauss t)
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_norm, norm_mul]
    calc |ellHalf (kappa χ) q t| ^ 3 *
          (‖LFunction χ (1 / 2 + t * I)‖ * ‖M θ P q χ (1 / 2 + t * I)‖) ^ 2 * |wR σ T t|
        ≤ (C * E) ^ 3 * (C * E * C) ^ 2 * hmaj 4 (wC σ T) |T| σ t := by gcongr
      _ = hmaj 4 (wC σ T) |T| σ t * E ^ 5 * C ^ 7 := by ring
      _ = _ := by rw [hE]
  · refine integrable_of_tail_real (hcℓ.mul ((hcL'.mul hcM).norm.pow 2) |>.mul hcw) hg0
      hgint fun t ht => ?_
    obtain ⟨hℓ, -, hL', hMb, hw⟩ := hpt t ht
    set E := Real.exp (3 * |t|) with hEdef
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have hx1 : 1 ≤ C * E := one_le_mul_of_one_le_of_one_le hC1 hE1
    have hhm : 0 ≤ hmaj 4 (wC σ T) |T| σ t := hmaj_nonneg hc t
    refine le_trans ?_ (hgauss t)
    rw [abs_mul, abs_mul, abs_pow, abs_norm, norm_mul]
    calc |ellHalf (kappa χ) q t| *
          (‖deriv (LFunction χ) (1 / 2 + t * I)‖ * ‖M θ P q χ (1 / 2 + t * I)‖) ^ 2 * |wR σ T t|
        ≤ (C * E) * (C * E * C) ^ 2 * hmaj 4 (wC σ T) |T| σ t := by gcongr
      _ = hmaj 4 (wC σ T) |T| σ t * E ^ 3 * C ^ 5 := by ring
      _ ≤ hmaj 4 (wC σ T) |T| σ t * E ^ 5 * C ^ 7 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE1 (by norm_num)) hhm)
            (pow_le_pow_right₀ hC1 (by norm_num)) (by positivity) (by positivity)
      _ = _ := by rw [hE]

end H

end ZetaGap.Paper1
