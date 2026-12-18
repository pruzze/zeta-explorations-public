/-
  ZetaGap/Paper1/ContourProof.lean -- **Proposition 2.4 (the contour identity)**,
  lines 395-402, proved (milestone M4a): for every prime q, every non-principal χ
  mod q, every σ > 0 and every θ, P, T,
    S₁(χ) = R₁(χ) − I₁(χ̄),   S₂(χ) = M₁(χ) + M₂(χ) − 2 Re I₂(χ),
  "without hypothesis on the zeros", together with the absolute convergence of
  S₁, S₂ (lines 371-376) and the integrability of the line integrands
  (lines 392-393).

  Route (lines 432-486): the residue theorem on the rectangles −1/2 ≤ Re s ≤ 3/2,
  −U_j ≤ Im s ≤ U_j at the good heights of M3b (`rect_identity_G1/G2` of M3a), the
  horizontal segments → 0, the vertical integrals → the line integrals, the zero sums
  → S₁, −S₂ (eq:G12, `rect_limit`); the reflection s ↦ 1−s of the left line
  (`G1_one_sub`, `G2_one_sub`), I₂(χ̄) = conj I₂(χ) (`G2_inv_conj`), and the shift of
  H to Re s = 1/2 with its real form (`integral_Hfun_shift`, `Hfun_half`).

  The hypotheses σ ≤ 1, T > 0 and y < q of the paper's statement are not needed
  (`ContourIdentityStrong`), nor any constraint on θ, P: the identity holds for every
  real finite Dirichlet polynomial M (review points M3a-C1, C2). `ContourIdentityProp`
  of ContourStatement.lean is unchanged and is derived from the strong form.
-/
import ZetaGap.Paper1.ContourH

open DirichletCharacter Complex Set MeasureTheory Filter Topology
open ComplexConjugate

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## The good heights as a sequence -/

/-- The good heights U_j ∈ [j+2, j+3] of `exists_good_height`, with the bound for L'/L on the
    two horizontal segments Im s = ±U_j. -/
theorem exists_good_seq (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ (U : ℕ → ℝ) (Cg : ℝ), 0 ≤ Cg ∧
      (∀ j : ℕ, (j : ℝ) + 2 ≤ U j ∧ U j ≤ (j : ℝ) + 3) ∧
      (∀ j : ℕ, GoodHeight χ (U j) ∧ GoodHeight χ (-U j)) ∧
      (∀ j : ℕ, ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
        ‖logDeriv (LFunction χ) (x + U j * I)‖ ≤ Cg * Real.log (q * ((j : ℝ) + 2 + 6)) ^ 2 ∧
        ‖logDeriv (LFunction χ) (x + ((-U j : ℝ) : ℂ) * I)‖ ≤
          Cg * Real.log (q * ((j : ℝ) + 2 + 6)) ^ 2) := by
  obtain ⟨C, hC0, hgood⟩ := exists_good_height
  have hex : ∀ j : ℕ, ∃ U : ℝ, ((j : ℝ) + 2 ≤ U ∧ U ≤ (j : ℝ) + 3) ∧
      (GoodHeight χ U ∧ GoodHeight χ (-U)) ∧
      ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
        ‖logDeriv (LFunction χ) (x + U * I)‖ ≤ C * Real.log (q * ((j : ℝ) + 2 + 6)) ^ 2 ∧
        ‖logDeriv (LFunction χ) (x + ((-U : ℝ) : ℂ) * I)‖ ≤
          C * Real.log (q * ((j : ℝ) + 2 + 6)) ^ 2 := by
    intro j
    obtain ⟨U, h1, h2, h3, h4, -, -, h5⟩ := hgood q χ hq hχ ((j : ℝ) + 2)
      (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    refine ⟨U, ⟨h1, by linarith⟩, ⟨h3, h4⟩, fun x hx1 hx2 => ⟨(h5 x hx1 hx2).1, ?_⟩⟩
    have := (h5 x hx1 hx2).2
    rwa [show (x : ℂ) + ((-U : ℝ) : ℂ) * I = x - U * I by push_cast; ring]
  choose U hU using hex
  exact ⟨U, C, hC0.le, fun j => (hU j).1, fun j => (hU j).2.1, fun j => (hU j).2.2⟩

/-! ## The first identity (lines 451-456) -/

section Identities

variable {θ : ℝ} {P : Polynomial ℝ} {χ : DirichletCharacter ℂ q} {σ T : ℝ}

/-- **S₁(χ) = R₁(χ) − I₁(χ̄)** for q prime, χ ≠ 1, σ > 0 and every θ, P, T. -/
theorem S1w_eq (hq : q.Prime) (hχ : χ ≠ 1) (hσ : 0 < σ) (θ : ℝ) (P : Polynomial ℝ) (T : ℝ) :
    S1w θ P q χ σ T = R1 θ P q χ σ T - I1 θ P q χ⁻¹ σ T := by
  have hq1 := hq.one_lt
  have hprim := isPrimitive_of_prime hq hχ
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  obtain ⟨U, Cg, hCg, hUb, hUg, hUL⟩ := exists_good_seq hq hχ
  have hUpos : ∀ j, 0 < U j := fun j => by
    linarith [(hUb j).1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hUj : ∀ j : ℕ, (j : ℝ) ≤ U j := fun j => by linarith [(hUb j).1]
  have hV1 : ∀ j : ℕ, (j : ℝ) + 2 ≤ |U j| := fun j => by
    rw [abs_of_pos (hUpos j)]; exact (hUb j).1
  have hV1' : ∀ j : ℕ, (j : ℝ) + 2 ≤ |-U j| := fun j => by rw [abs_neg]; exact hV1 j
  have hS := summable_S1w_terms hq hχ θ P hσ T
  have hrect : ∀ j, RectangleIntegral' (G1 θ P q χ σ T) (cornerL (-U j)) (cornerR (U j)) =
      ∑ ρ ∈ (zerosRect_finite hχ (-U j) (U j)).toFinset,
        (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ :=
    fun j => rect_identity_G1 hq hχ hσ (by linarith [hUpos j]) (hUg j).2 (hUg j).1
  have hlimR := tendsto_sum_zerosRect hχ hUj
    (f := fun ρ => (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ) hS
  have hHtop := tendsto_HIntegral_G1 hq hχ hσ θ P T hCg hV1 (fun j x h1 h2 => (hUL j x h1 h2).1)
  have hHbot := tendsto_HIntegral_G1 hq hχ hσ θ P T hCg (V := fun j => -U j) hV1'
    (fun j x h1 h2 => (hUL j x h1 h2).2)
  have hIA := integrable_G1_line hq hχ hσ θ P T
  have hleft : ∀ y : ℝ, G1 θ P q χ σ T (-1 / 2 + y * I) =
      G0 θ P q χ⁻¹ σ T (3 / 2 + ((-y : ℝ) : ℂ) * I) := by
    intro y
    have : (-1 / 2 : ℂ) + y * I = 1 - (3 / 2 + ((-y : ℝ) : ℂ) * I) := by push_cast; ring
    rw [this, G1_one_sub hq1 hprim (re_three_half _)]
  have hIB : Integrable (fun y : ℝ => G1 θ P q χ σ T (-1 / 2 + y * I)) := by
    have := (integrable_G0_line hq hχ' hσ θ P T).comp_neg
    refine this.congr (Eventually.of_forall fun y => ?_)
    exact (hleft y).symm
  have heq := rect_limit hUj hrect hlimR hHtop hHbot hIA hIB
  have hleftint : ∫ y : ℝ, G1 θ P q χ σ T (-1 / 2 + y * I) =
      ∫ y : ℝ, G0 θ P q χ⁻¹ σ T (3 / 2 + y * I) := by
    simp_rw [hleft]
    exact integral_neg_eq_self (fun y : ℝ => G0 θ P q χ⁻¹ σ T (3 / 2 + y * I)) volume
  unfold S1w
  rw [heq, hleftint, I1_eq_lineInt]
  unfold R1 lineInt
  push_cast
  ring

/-! ## The second identity (lines 458-486) -/

/-- **S₂(χ) = M₁(χ) + M₂(χ) − 2 Re I₂(χ)** for q prime, χ ≠ 1, σ > 0 and every θ, P, T. -/
theorem S2w_eq (hq : q.Prime) (hχ : χ ≠ 1) (hσ : 0 < σ) (θ : ℝ) (P : Polynomial ℝ) (T : ℝ) :
    S2w θ P q χ σ T =
      ((M1 θ P q χ σ T + M2 θ P q χ σ T : ℝ) : ℂ) - 2 * ((I2 θ P q χ σ T).re : ℂ) := by
  have hq1 := hq.one_lt
  have hprim := isPrimitive_of_prime hq hχ
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  obtain ⟨U, Cg, hCg, hUb, hUg, hUL⟩ := exists_good_seq hq hχ
  have hUpos : ∀ j, 0 < U j := fun j => by
    linarith [(hUb j).1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hUj : ∀ j : ℕ, (j : ℝ) ≤ U j := fun j => by linarith [(hUb j).1]
  have hV1 : ∀ j : ℕ, (j : ℝ) + 2 ≤ |U j| := fun j => by
    rw [abs_of_pos (hUpos j)]; exact (hUb j).1
  have hV1' : ∀ j : ℕ, (j : ℝ) + 2 ≤ |-U j| := fun j => by rw [abs_neg]; exact hV1 j
  have hS := summable_S2w_terms hq hχ θ P hσ T
  have hrect : ∀ j, RectangleIntegral' (G2 θ P q χ σ T) (cornerL (-U j)) (cornerR (U j)) =
      -∑ ρ ∈ (zerosRect_finite hχ (-U j) (U j)).toFinset,
        (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ * LpM θ P q χ⁻¹ (1 - ρ) :=
    fun j => rect_identity_G2 hq hχ hσ (by linarith [hUpos j]) (hUg j).2 (hUg j).1
  have hlimR := (tendsto_sum_zerosRect hχ hUj
    (f := fun ρ => (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ * LpM θ P q χ⁻¹ (1 - ρ)) hS).neg
  have hHtop := tendsto_HIntegral_G2 hq hχ hσ θ P T hCg hV1 (fun j x h1 h2 => (hUL j x h1 h2).1)
  have hHbot := tendsto_HIntegral_G2 hq hχ hσ θ P T hCg (V := fun j => -U j) hV1'
    (fun j x h1 h2 => (hUL j x h1 h2).2)
  have hIA := integrable_G2_line hq hχ hσ θ P T
  obtain ⟨hH32, -, hHshift⟩ := integral_Hfun_shift hq hχ hσ θ P T
  -- the left line, reflected
  have hleft : ∀ y : ℝ, G2 θ P q χ σ T (-1 / 2 + y * I) =
      -G2 θ P q χ⁻¹ σ T (3 / 2 + ((-y : ℝ) : ℂ) * I) +
        Hfun θ P q χ σ T (3 / 2 + ((-y : ℝ) : ℂ) * I) := by
    intro y
    have : (-1 / 2 : ℂ) + y * I = 1 - (3 / 2 + ((-y : ℝ) : ℂ) * I) := by push_cast; ring
    rw [this, G2_one_sub hq1 hprim (re_three_half _)]
  have h1 : Integrable (fun y : ℝ => -G2 θ P q χ⁻¹ σ T (3 / 2 + ((-y : ℝ) : ℂ) * I)) :=
    (integrable_G2_line hq hχ' hσ θ P T).comp_neg.neg
  have h2 : Integrable (fun y : ℝ => Hfun θ P q χ σ T (3 / 2 + ((-y : ℝ) : ℂ) * I)) :=
    hH32.comp_neg
  have hIB : Integrable (fun y : ℝ => G2 θ P q χ σ T (-1 / 2 + y * I)) := by
    refine (h1.add h2).congr (Eventually.of_forall fun y => ?_)
    exact (hleft y).symm
  have heq := rect_limit hUj hrect hlimR hHtop hHbot hIA hIB
  have hleftint : ∫ y : ℝ, G2 θ P q χ σ T (-1 / 2 + y * I) =
      -(∫ y : ℝ, G2 θ P q χ⁻¹ σ T (3 / 2 + y * I)) + ∫ y : ℝ, Hfun θ P q χ σ T (3 / 2 + y * I) := by
    simp_rw [hleft]
    rw [integral_add h1 h2, integral_neg]
    congr 1
    · congr 1
      exact integral_neg_eq_self (fun y : ℝ => G2 θ P q χ⁻¹ σ T (3 / 2 + y * I)) volume
    · exact integral_neg_eq_self (fun y : ℝ => Hfun θ P q χ σ T (3 / 2 + y * I)) volume
  -- I₂(χ̄) = conj I₂(χ)
  have hconj : ∫ y : ℝ, G2 θ P q χ⁻¹ σ T (3 / 2 + y * I) =
      conj (∫ y : ℝ, G2 θ P q χ σ T (3 / 2 + y * I)) := by
    have hpt : ∀ y : ℝ, G2 θ P q χ⁻¹ σ T (3 / 2 + y * I) =
        conj (G2 θ P q χ σ T (3 / 2 + ((-y : ℝ) : ℂ) * I)) := by
      intro y
      rw [G2_inv_conj θ P σ T hq1 hprim (re_three_half y)]
      have : conj (3 / 2 + y * I : ℂ) = 3 / 2 + ((-y : ℝ) : ℂ) * I := by
        rw [map_add, map_div₀, map_ofNat, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      rw [this]
    simp_rw [hpt]
    rw [integral_conj (f := fun y : ℝ => G2 θ P q χ σ T (3 / 2 + ((-y : ℝ) : ℂ) * I))]
    congr 1
    exact integral_neg_eq_self (fun y : ℝ => G2 θ P q χ σ T (3 / 2 + y * I)) volume
  -- the H integral is 2π(M₁ + M₂)
  obtain ⟨hI1, hI2⟩ := integrable_M12_integrands hq hχ hσ θ P T
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hFreal : (2 * Real.pi)⁻¹ * ∫ t : ℝ, Freal θ P q χ σ T t =
      M1 θ P q χ σ T + M2 θ P q χ σ T := by
    have : Freal θ P q χ σ T = fun t => 3 * (ellHalf (kappa χ) q t *
        ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 * wR σ T t) -
        ellHalf (kappa χ) q t ^ 3 *
          ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 * wR σ T t := by
      funext t; unfold Freal; ring
    rw [this, integral_sub (hI2.const_mul 3) hI1, integral_const_mul]
    unfold M1 M2
    ring
  have hFreal' : ∫ t : ℝ, Freal θ P q χ σ T t =
      2 * Real.pi * (M1 θ P q χ σ T + M2 θ P q χ σ T) := by
    rw [← hFreal, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hHval : ∫ y : ℝ, Hfun θ P q χ σ T (3 / 2 + y * I) =
      ((2 * Real.pi * (M1 θ P q χ σ T + M2 θ P q χ σ T) : ℝ) : ℂ) := by
    rw [hHshift, integral_congr_ae (g := fun y : ℝ => ((Freal θ P q χ σ T (-y) : ℝ) : ℂ))
      (Eventually.of_forall (Hfun_half hχ σ T)),
      integral_neg_eq_self (fun t : ℝ => ((Freal θ P q χ σ T t : ℝ) : ℂ)) volume]
    have h := integral_ofReal (𝕜 := ℂ) (μ := volume) (f := Freal θ P q χ σ T)
    rw [hFreal'] at h
    exact h
  -- assemble
  rw [hleftint, hconj, hHval] at heq
  have hre : ((2 * (I2 θ P q χ σ T).re : ℝ) : ℂ) = I2 θ P q χ σ T + conj (I2 θ P q χ σ T) :=
    (Complex.add_conj _).symm
  unfold S2w
  unfold I2 lineInt at hre ⊢
  push_cast at heq hre ⊢
  rw [map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal] at hre
  have h2π : ((2 : ℂ) * Real.pi)⁻¹ * (2 * Real.pi) = 1 := by
    have : (2 : ℂ) * Real.pi ≠ 0 := by
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hπ)
    exact inv_mul_cancel₀ this
  linear_combination (-1 : ℂ) * heq + hre +
    ((M1 θ P q χ σ T : ℂ) + (M2 θ P q χ σ T : ℂ)) * h2π

end Identities

/-! ## Proposition 2.4 -/

/-- **Proposition 2.4 (lines 395-402), strong form**: for every prime q, every θ, P, σ > 0, T
    and every non-principal χ mod q, the series S₁(χ), S₂(χ) converge absolutely
    (lines 371-376), the integrands of R₁(χ), I₁(χ̄), I₂(χ), M₁(χ), M₂(χ) are integrable
    (lines 392-393), and
      S₁(χ) = R₁(χ) − I₁(χ̄),   S₂(χ) = M₁(χ) + M₂(χ) − 2 Re I₂(χ).
    The paper's hypotheses σ ≤ 1, T > 0 and y < q are not needed, nor any constraint on θ
    and P (the identity holds for every real finite Dirichlet polynomial M; the reality of
    the b(n) enters once, in I₂(χ̄) = conj I₂(χ)). Here `G0 θ P q χ⁻¹ σ T` is the integrand
    of I₁(χ̄) (`I1_eq_lineInt`, definitional). -/
def ContourIdentityStrong : Prop :=
  ∀ (q : ℕ) [NeZero q], q.Prime → ∀ (θ : ℝ) (P : Polynomial ℝ) (σ T : ℝ), 0 < σ →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      Summable (fun ρ : zerosStrip χ => (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ) ∧
      Summable (fun ρ : zerosStrip χ =>
        (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ * LpM θ P q χ⁻¹ (1 - ρ)) ∧
      Integrable (fun t : ℝ => G1 θ P q χ σ T (3 / 2 + t * I)) ∧
      Integrable (fun t : ℝ => G0 θ P q χ⁻¹ σ T (3 / 2 + t * I)) ∧
      Integrable (fun t : ℝ => G2 θ P q χ σ T (3 / 2 + t * I)) ∧
      Integrable (fun t : ℝ => ellHalf (kappa χ) q t ^ 3 *
        ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 * wR σ T t) ∧
      Integrable (fun t : ℝ => ellHalf (kappa χ) q t *
        ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 * wR σ T t) ∧
      S1w θ P q χ σ T = R1 θ P q χ σ T - I1 θ P q χ⁻¹ σ T ∧
      S2w θ P q χ σ T = ((M1 θ P q χ σ T + M2 θ P q χ σ T : ℝ) : ℂ) - 2 * ((I2 θ P q χ σ T).re : ℂ)

/-- **Proposition 2.4, strong form, holds.** -/
theorem contour_identity_strong : ContourIdentityStrong := by
  intro q _ hq θ P σ T hσ χ hχ
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  obtain ⟨hI1, hI2⟩ := integrable_M12_integrands hq hχ hσ θ P T
  exact ⟨summable_S1w_terms hq hχ θ P hσ T, summable_S2w_terms hq hχ θ P hσ T,
    integrable_G1_line hq hχ hσ θ P T, integrable_G0_line hq hχ' hσ θ P T,
    integrable_G2_line hq hχ hσ θ P T, hI1, hI2, S1w_eq hq hχ hσ θ P T, S2w_eq hq hχ hσ θ P T⟩

/-- **Proposition 2.4 (lines 395-402)**: `ContourIdentityProp` of ContourStatement.lean, as a
    theorem. -/
theorem contour_identity_holds : ContourIdentityProp := by
  intro q _ hq θ P σ T hσ _ _ _ χ hχ
  have h := contour_identity_strong q hq θ P σ T hσ χ hχ
  exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

end ZetaGap.Paper1
