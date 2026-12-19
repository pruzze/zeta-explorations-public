/-
  ZetaGap/Paper1/ExplicitFormulaProof.lean -- **Proposition 6.1 (the explicit formula)**,
  lines 1881-1891, proved along Appendix B (lines 2503-2546): the residue theorem on the
  rectangles −1/2 ≤ Re s ≤ 3/2, −U_j ≤ Im s ≤ U_j for Ξ'/Ξ · w̃ (`rect_identity_Xi`),
  the limit j → ∞ (horizontal segments → 0 by the good-height bound for L'/L and the
  Gaussian decay of w̃; vertical segments → the line integrals; partial zero sums → the
  absolutely convergent zero sum), the reflection of the line Re s = −1/2 onto
  Re s = 3/2 for χ̄, the archimedean term moved to Re s = 1/2 in the real form of ℓ_κ,
  and the Dirichlet series integrated termwise with the Fourier line shift.

  The field `ExplicitFormulaInputs.explicit_formula` of milestone M2b is proved here
  with exactly its type (`explicit_formula_holds`), giving
  `explicitFormulaInputs_holds : ExplicitFormulaInputs` and the assembly
  `theorem11_of_rest3' : Paper1InputsRest3 → Theorem11`.
-/
import ZetaGap.Paper1.EFLines
import ZetaGap.Paper1.Rest3

open DirichletCharacter Complex Set MeasureTheory Filter Topology ArithmeticFunction

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## The horizontal segments tend to zero -/

/-- The horizontal integral of w̃ · Ξ'/Ξ at height V_j tends to 0 along a sequence with
    j + 2 ≤ |V_j| ≤ j + 3, L(x + iV_j, χ) ≠ 0 on the segment, and
    ‖(L'/L)(x + iV_j)‖ ≤ C log²(q(j+8)). -/
theorem tendsto_HIntegral_zero (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {F : ℂ → ℂ} {h c X σ₁ : ℝ} (hh : 0 ≤ h) (hc : 0 < c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    {C : ℝ} (hC : 0 ≤ C) {V : ℕ → ℝ} (hV1 : ∀ j : ℕ, (j : ℝ) + 2 ≤ |V j|)
    (hV2 : ∀ j : ℕ, |V j| ≤ (j : ℝ) + 3)
    (hL : ∀ j : ℕ, ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 → LFunction χ (x + V j * I) ≠ 0)
    (hLb : ∀ j : ℕ, ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
      ‖logDeriv (LFunction χ) (x + V j * I)‖ ≤ C * Real.log (q * ((j : ℝ) + 2 + 6)) ^ 2) :
    Tendsto (fun j : ℕ => HIntegral (fun s => Ft F s * logDeriv (Xi χ) s) (-1 / 2) (3 / 2) (V j))
      atTop (𝓝 0) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set K : ℝ := c * Real.exp ((h + 1 + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set r : ℝ := Real.exp (-(1 / (4 * σ₁ ^ 2))) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    have : Real.exp (-(1 / (4 * σ₁ ^ 2))) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by linarith [show (0 : ℝ) < 1 / (4 * σ₁ ^ 2) by positivity])
    rwa [Real.exp_zero] at this
  set Kfin : ℝ := 128 * K * (21 + C) * q ^ 2 * r with hKfin
  -- the pointwise bound on the segment
  have hpt : ∀ j : ℕ, ∀ x ∈ Set.uIoc (-1 / 2 : ℝ) (3 / 2),
      ‖Ft F (x + V j * I) * logDeriv (Xi χ) (x + V j * I)‖ ≤
        Kfin / 2 * (((j : ℝ) + 1) ^ 2 * r ^ (j + 1)) := by
    intro j x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hx1 : -1 / 2 ≤ x := hx.1.le
    have hx2 : x ≤ 3 / 2 := hx.2
    have hVj1 : 1 ≤ |V j| := by linarith [hV1 j, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hb := norm_horizontal_le hq hχ hH hx1 hx2 hVj1 (hL j x hx1 hx2)
    set L : ℝ := Real.log (q * ((j : ℝ) + 2 + 6)) with hLdef
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hL1 : 1 ≤ L := by
      rw [hLdef, ← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos 1)
      have := Real.exp_one_lt_d9
      nlinarith
    have hLq : Real.log q ≤ L := Real.log_le_log (by linarith) (by nlinarith)
    have hLq0 : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
    have hLV0 : 0 ≤ Real.log (|V j| + 4) := Real.log_nonneg (by linarith [abs_nonneg (V j)])
    have hLV : Real.log (|V j| + 4) ≤ L := by
      apply Real.log_le_log (by linarith [abs_nonneg (V j)])
      have := hV2 j
      nlinarith
    have hLle : L ≤ 8 * q * ((j : ℝ) + 1) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < q * ((j : ℝ) + 2 + 6))
      nlinarith
    have hL2 : L ^ 2 ≤ 64 * q ^ 2 * ((j : ℝ) + 1) ^ 2 := by
      have h0 : 0 ≤ L := by linarith
      calc L ^ 2 ≤ (8 * q * ((j : ℝ) + 1)) ^ 2 := by gcongr
        _ = 64 * q ^ 2 * ((j : ℝ) + 1) ^ 2 := by ring
    -- hmaj(V j) ≤ K r^{j+2}
    have hmajV : hmaj h c X σ₁ (V j) ≤ K * r ^ (j + 2) := by
      refine (hmaj_le_Bmaj hh hc.le hX hσ (V j)).trans ?_
      unfold Bmaj
      rw [← hK]
      apply mul_le_mul_of_nonneg_left _ hK0
      rw [hr, ← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      have hV := hV1 j
      have hsq : ((j : ℝ) + 2) ^ 2 ≤ (V j) ^ 2 := by
        rw [← sq_abs (V j)]; gcongr
      have hlin : ((j : ℝ) + 2) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith
      have e : ((j + 2 : ℕ) : ℝ) * -(1 / (4 * σ₁ ^ 2)) = -((j : ℝ) + 2) / (4 * σ₁ ^ 2) := by
        push_cast; ring
      rw [e]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have hbnd : Real.log q + Real.log (|V j| + 4) + 19 +
        ‖logDeriv (LFunction χ) (x + V j * I)‖ ≤ (21 + C) * L ^ 2 := by
      have := hLb j x hx1 hx2
      rw [← hLdef] at this
      have h19 : 19 ≤ 19 * L := by linarith
      have hLL : L ≤ L ^ 2 := by nlinarith
      nlinarith
    have hmaj0 : 0 ≤ hmaj h c X σ₁ (V j) := hmaj_nonneg hc.le _
    calc ‖Ft F (x + V j * I) * logDeriv (Xi χ) (x + V j * I)‖
        ≤ hmaj h c X σ₁ (V j) * (Real.log q + Real.log (|V j| + 4) + 19 +
            ‖logDeriv (LFunction χ) (x + V j * I)‖) := hb
      _ ≤ (K * r ^ (j + 2)) * ((21 + C) * L ^ 2) :=
          mul_le_mul hmajV hbnd
            (add_nonneg (add_nonneg (add_nonneg hLq0 hLV0) (by norm_num)) (norm_nonneg _))
            (by positivity)
      _ ≤ (K * r ^ (j + 2)) * ((21 + C) * (64 * q ^ 2 * ((j : ℝ) + 1) ^ 2)) := by
          gcongr
      _ = Kfin / 2 * (((j : ℝ) + 1) ^ 2 * r ^ (j + 1)) := by
          rw [hKfin]; ring
  have hbound : ∀ j : ℕ,
      ‖HIntegral (fun s => Ft F s * logDeriv (Xi χ) s) (-1 / 2) (3 / 2) (V j)‖ ≤
        Kfin * (((j : ℝ) + 1) ^ 2 * r ^ (j + 1)) := by
    intro j
    unfold HIntegral
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (hpt j)).trans (le_of_eq ?_)
    rw [show |(3 / 2 : ℝ) - -1 / 2| = 2 by norm_num]
    ring
  have hlim : Tendsto (fun j : ℕ => Kfin * (((j : ℝ) + 1) ^ 2 * r ^ (j + 1))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := r)
      (by rw [abs_of_pos hr0]; exact hr1)).comp (tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul Kfin
    rw [mul_zero] at h2
    refine h2.congr fun j => ?_
    simp only [Function.comp]
    push_cast
    ring
  exact squeeze_zero_norm hbound hlim

/-! ## The limit of the rectangle identities -/

/-- The explicit formula as a consequence of the limit of the rectangle identities, before
    the identification of the right-hand side (line 2515-2520):
      Σ_ρ m_ρ w̃(ρ) = (2π)^{-1} [∫ w̃(3/2+iy)(Ξ'/Ξ)(3/2+iy) dy − ∫ w̃(−1/2+iy)(Ξ'/Ξ)(−1/2+iy) dy]. -/
theorem zeroSum_eq_lines (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {F : ℂ → ℂ} (hFd : Differentiable ℂ F) (hFe : ∀ z, F (-z) = F z) {h c X σ₁ M : ℝ}
    (hh : 0 ≤ h) (hc : 0 < c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (hM : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖archim χ s‖ ≤ M * (1 + |s.im|)) :
    ∑' ρ : zerosStrip χ, (mult χ ρ : ℂ) * Ft F ρ.1 =
      (2 * Real.pi)⁻¹ * ((∫ y : ℝ, Ft F (3 / 2 + y * I) * logDeriv (Xi χ) (3 / 2 + y * I)) -
        ∫ y : ℝ, Ft F (-1 / 2 + y * I) * logDeriv (Xi χ) (-1 / 2 + y * I)) := by
  have hq1 := hq.one_lt
  have hprim := isPrimitive_of_prime hq hχ
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hM' : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖archim χ⁻¹ s‖ ≤ M * (1 + |s.im|) := by
    intro s h1 h2; rw [archim_inv]; exact hM s h1 h2
  set g : ℂ → ℂ := fun s => Ft F s * logDeriv (Xi χ) s with hg
  -- the summability of the zero sum
  have hS1 : Summable (fun ρ : zerosStrip χ => (mult χ ρ : ℂ) * Ft F ρ.1) :=
    summable_zeroSum hq1 hprim hh hc.le hX hσ hH
  -- the good heights
  obtain ⟨C, hC0, hgood⟩ := exists_good_height
  have hex : ∀ j : ℕ, ∃ U : ℝ, ((j : ℝ) + 2 ≤ U ∧ U ≤ (j : ℝ) + 2 + 1) ∧
      GoodHeight χ U ∧ GoodHeight χ (-U) ∧
      ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
        ‖logDeriv (LFunction χ) (x + U * I)‖ ≤ C * Real.log (q * ((j : ℝ) + 2 + 6)) ^ 2 ∧
        ‖logDeriv (LFunction χ) (x - U * I)‖ ≤ C * Real.log (q * ((j : ℝ) + 2 + 6)) ^ 2 := by
    intro j
    obtain ⟨U, h1, h2, h3, h4, -, -, h5⟩ := hgood q χ hq hχ ((j : ℝ) + 2)
      (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    exact ⟨U, ⟨h1, h2⟩, h3, h4, h5⟩
  choose U hU using hex
  have hUpos : ∀ j : ℕ, 0 < U j := fun j => by
    linarith [(hU j).1.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hUj : ∀ j : ℕ, (j : ℝ) ≤ U j := fun j => by linarith [(hU j).1.1]
  -- the rectangle identities
  have hrect : ∀ j : ℕ, RectangleIntegral' g (cornerL (-U j)) (cornerR (U j)) =
      ∑ ρ ∈ (zerosRect_finite hχ (-U j) (U j)).toFinset, (mult χ ρ : ℂ) * Ft F ρ :=
    fun j => rect_identity_Xi hq hχ hFd (hUpos j) (hU j).2.2.1 (hU j).2.1
  -- the limit of the right-hand sides
  have hlimR : Tendsto (fun j : ℕ => RectangleIntegral' g (cornerL (-U j)) (cornerR (U j)))
      atTop (𝓝 (∑' ρ : zerosStrip χ, (mult χ ρ : ℂ) * Ft F ρ.1)) := by
    have := tendsto_sum_zerosRect hχ hUj (f := fun ρ => (mult χ ρ : ℂ) * Ft F ρ) hS1
    exact this.congr fun j => (hrect j).symm
  -- the limit of the left-hand sides
  have hunfold : ∀ j : ℕ, RectangleIntegral' g (cornerL (-U j)) (cornerR (U j)) =
      (1 / (2 * Real.pi * I)) * (HIntegral g (-1 / 2) (3 / 2) (-U j) -
        HIntegral g (-1 / 2) (3 / 2) (U j) + VIntegral g (3 / 2) (-U j) (U j) -
        VIntegral g (-1 / 2) (-U j) (U j)) := by
    intro j
    simp only [RectangleIntegral', RectangleIntegral, cornerL, cornerR, smul_eq_mul]
  -- horizontal pieces
  have hV1 : ∀ j : ℕ, (j : ℝ) + 2 ≤ |U j| := fun j => by
    rw [abs_of_pos (hUpos j)]; exact (hU j).1.1
  have hV2 : ∀ j : ℕ, |U j| ≤ (j : ℝ) + 3 := fun j => by
    rw [abs_of_pos (hUpos j)]; linarith [(hU j).1.2]
  have hV1' : ∀ j : ℕ, (j : ℝ) + 2 ≤ |-U j| := fun j => by rw [abs_neg]; exact hV1 j
  have hV2' : ∀ j : ℕ, |-U j| ≤ (j : ℝ) + 3 := fun j => by rw [abs_neg]; exact hV2 j
  have hLne : ∀ j : ℕ, ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 → LFunction χ (x + U j * I) ≠ 0 :=
    fun j x _ _ h0 => (hU j).2.1.2 _ h0 (by simp)
  have hLne' : ∀ j : ℕ, ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
      LFunction χ (x + ((-U j : ℝ) : ℂ) * I) ≠ 0 :=
    fun j x _ _ h0 => (hU j).2.2.1.2 _ h0 (by simp)
  have hLb : ∀ j : ℕ, ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
      ‖logDeriv (LFunction χ) (x + U j * I)‖ ≤ C * Real.log (q * ((j : ℝ) + 2 + 6)) ^ 2 :=
    fun j x hx1 hx2 => ((hU j).2.2.2 x hx1 hx2).1
  have hLb' : ∀ j : ℕ, ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
      ‖logDeriv (LFunction χ) (x + ((-U j : ℝ) : ℂ) * I)‖ ≤
        C * Real.log (q * ((j : ℝ) + 2 + 6)) ^ 2 := by
    intro j x hx1 hx2
    have := ((hU j).2.2.2 x hx1 hx2).2
    rwa [show (x : ℂ) + ((-U j : ℝ) : ℂ) * I = x - U j * I by push_cast; ring]
  have hHtop := tendsto_HIntegral_zero hq1 hχ hh hc hX hσ hH hC0.le hV1 hV2 hLne hLb
  have hHbot := tendsto_HIntegral_zero hq1 hχ hh hc hX hσ hH hC0.le hV1' hV2' hLne' hLb'
  -- vertical pieces
  have h32 : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; ring
  have hm12 : ((-1 / 2 : ℝ) : ℂ) = -1 / 2 := by push_cast; ring
  have hIA : Integrable (fun y : ℝ => g (((3 / 2 : ℝ) : ℂ) + y * I)) := by
    rw [h32]; exact integrable_Ft_logDeriv_Xi hq1 hχ hFd hh hc hX hσ hH hM
  have hIB : Integrable (fun y : ℝ => g (((-1 / 2 : ℝ) : ℂ) + y * I)) := by
    rw [hm12]; exact integrable_left hq1 hprim hFd hFe hh hc hX hσ hH hM'
  have hUtop : Tendsto U atTop atTop :=
    tendsto_atTop_mono hUj tendsto_natCast_atTop_atTop
  have hUbot : Tendsto (fun j => -U j) atTop atBot := tendsto_neg_atTop_atBot.comp hUtop
  have hVA : Tendsto (fun j : ℕ => VIntegral g (3 / 2) (-U j) (U j)) atTop
      (𝓝 (I * ∫ y : ℝ, g (((3 / 2 : ℝ) : ℂ) + y * I))) := by
    have := (intervalIntegral_tendsto_integral hIA hUbot hUtop).const_mul I
    refine this.congr fun j => ?_
    simp only [VIntegral, smul_eq_mul]
  have hVB : Tendsto (fun j : ℕ => VIntegral g (-1 / 2) (-U j) (U j)) atTop
      (𝓝 (I * ∫ y : ℝ, g (((-1 / 2 : ℝ) : ℂ) + y * I))) := by
    have := (intervalIntegral_tendsto_integral hIB hUbot hUtop).const_mul I
    refine this.congr fun j => ?_
    simp only [VIntegral, smul_eq_mul]
  have hlimL : Tendsto (fun j : ℕ => RectangleIntegral' g (cornerL (-U j)) (cornerR (U j)))
      atTop (𝓝 ((1 / (2 * Real.pi * I)) * (0 - 0 + I * (∫ y : ℝ, g (((3 / 2 : ℝ) : ℂ) + y * I)) -
        I * ∫ y : ℝ, g (((-1 / 2 : ℝ) : ℂ) + y * I)))) := by
    have := (((hHbot.sub hHtop).add hVA).sub hVB).const_mul (1 / (2 * Real.pi * I))
    exact this.congr fun j => (hunfold j).symm
  have heq := tendsto_nhds_unique hlimR hlimL
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have key : ∀ A B : ℂ, (1 / (2 * Real.pi * I)) * (0 - 0 + I * A - I * B) =
      ((2 * Real.pi)⁻¹ : ℝ) * (A - B) := by
    intro A B; push_cast; field_simp; ring
  rw [heq, key]
  simp only [hg, h32, hm12]

/-! ## Proposition 6.1 -/

/-- **Proposition 6.1 (the explicit formula)**, lines 1881-1891, with exactly the type of the
    field `ExplicitFormulaInputs.explicit_formula`. -/
theorem explicit_formula_holds : ∀ (q : ℕ) [NeZero q], q.Prime →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ F : ℂ → ℂ, EntireEvenReal F → CondH F →
        Summable (fun ρ : zerosStrip χ => (mult χ ρ : ℂ) * F ((ρ.1 - 1 / 2) / I)) ∧
        Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) / Real.sqrt n *
            (χ n + (starRingEnd ℂ) (χ n)) * fourierHat F (Real.log n)) ∧
        ∑' ρ : zerosStrip χ, (mult χ ρ : ℂ) * F ((ρ.1 - 1 / 2) / I)
          = (2 * Real.pi)⁻¹ * (∫ t : ℝ, (ellHalf (kappa χ) q t : ℂ) * F t)
            - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / Real.sqrt n *
                (χ n + (starRingEnd ℂ) (χ n)) * fourierHat F (Real.log n) := by
  intro q _ hq χ hχ F hEER hCH
  obtain ⟨hFd, hFe, -⟩ := hEER
  obtain ⟨h, c, X, σ₁, hh, hc, hX, hσ, -, hH⟩ := hCH
  have hq1 := hq.one_lt
  have hprim := isPrimitive_of_prime hq hχ
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  obtain ⟨M, -, hM⟩ := exists_archim_strip_bound hq1 χ
  have hM' : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖archim χ⁻¹ s‖ ≤ M * (1 + |s.im|) := by
    intro s h1 h2; rw [archim_inv]; exact hM s h1 h2
  -- the two summabilities
  have hS1 : Summable (fun ρ : zerosStrip χ => (mult χ ρ : ℂ) * Ft F ρ.1) :=
    summable_zeroSum hq1 hprim hh hc.le hX hσ hH
  obtain ⟨hS2, hDir⟩ := dirichlet_integral_eq hFd hh hc hX hσ hH χ
  refine ⟨hS1, hS2, ?_⟩
  -- the limit of the rectangles
  have hlines := zeroSum_eq_lines hq hχ hFd hFe hh hc hX hσ hH hM
  -- the reflection
  rw [integral_left_eq hq1 hprim hFe, sub_neg_eq_add] at hlines
  -- the two integrands on Re s = 3/2 combine
  have hIA := integrable_Ft_logDeriv_Xi hq1 hχ hFd hh hc hX hσ hH hM
  have hIA' := integrable_Ft_logDeriv_Xi hq1 hχ' hFd hh hc hX hσ hH hM'
  have hIarch : Integrable (fun y : ℝ => Ft F (3 / 2 + y * I) * (2 * archim χ (3 / 2 + y * I))) := by
    have := (integrable_Ft_archim hFd hh hc hX hσ hH hM).const_mul 2
    refine this.congr (Eventually.of_forall fun y => ?_)
    show 2 * (Ft F (3 / 2 + y * I) * archim χ (3 / 2 + y * I)) = _
    ring
  have hIL : Integrable (fun y : ℝ => Ft F (3 / 2 + y * I) *
      (logDeriv (LFunction χ) (3 / 2 + y * I) + logDeriv (LFunction χ⁻¹) (3 / 2 + y * I))) := by
    have := (integrable_Ft_logDeriv_L hFd hh hc hX hσ hH hχ).add
      (integrable_Ft_logDeriv_L hFd hh hc hX hσ hH hχ')
    refine this.congr (Eventually.of_forall fun y => ?_)
    show Ft F (3 / 2 + y * I) * logDeriv (LFunction χ) (3 / 2 + y * I) +
      Ft F (3 / 2 + y * I) * logDeriv (LFunction χ⁻¹) (3 / 2 + y * I) = _
    ring
  have hcomb : (∫ y : ℝ, Ft F (3 / 2 + y * I) * logDeriv (Xi χ) (3 / 2 + y * I)) +
      ∫ y : ℝ, Ft F (3 / 2 + y * I) * logDeriv (Xi χ⁻¹) (3 / 2 + y * I) =
      (∫ y : ℝ, Ft F (3 / 2 + y * I) * (2 * archim χ (3 / 2 + y * I))) +
      ∫ y : ℝ, Ft F (3 / 2 + y * I) *
        (logDeriv (LFunction χ) (3 / 2 + y * I) + logDeriv (LFunction χ⁻¹) (3 / 2 + y * I)) := by
    rw [← integral_add hIA hIA', ← integral_add hIarch hIL]
    congr 1
    funext y
    rw [logDeriv_Xi_three_half hq1 hχ y, logDeriv_Xi_three_half hq1 hχ' y, archim_inv]
    ring
  rw [hcomb, archim_integral_eq hFd hFe hh hc hX hσ hH hM, hDir] at hlines
  -- assemble
  have hπ : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hefTerm : ∀ n : ℕ, efTerm χ F n = (ArithmeticFunction.vonMangoldt n : ℂ) / Real.sqrt n *
      (χ n + (starRingEnd ℂ) (χ n)) * fourierHat F (Real.log n) := fun n => rfl
  simp_rw [← hefTerm]
  show ∑' ρ : zerosStrip χ, (mult χ ρ : ℂ) * Ft F ρ.1 = _
  rw [hlines]
  push_cast
  field_simp
  ring

/-- The one input of milestone M2b, discharged. -/
theorem explicitFormulaInputs_holds : ExplicitFormulaInputs :=
  ⟨explicit_formula_holds⟩

/-- **Theorem 1.1 from the three remaining inputs** (the trust boundary after M3b):
    `Paper1InputsRest3 → Theorem11`. -/
theorem theorem11_of_rest3' (H : Paper1InputsRest3) : Theorem11 :=
  theorem11_of_rest3 explicitFormulaInputs_holds H

end ZetaGap.Paper1
