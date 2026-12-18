/-
  ZetaGap/Paper1/MomentsSummable.lean -- Section 2.3, lines 371-376 ("The
  series converge absolutely"), as a theorem with exactly the type of the
  field `Paper1InputsRest3.moments_summable` (milestone M3c).

  No hypothesis on the zeros: for every strip zero ρ = β + iγ, 0 < β < 1,
    ‖m_ρ w̃(ρ) L'(ρ,χ) M(ρ,χ)‖ ≤ m_ρ · hmaj(γ) · C (|γ|+5) e^{2|γ|} Mbd,
  with hmaj the (H)-majorant of w̃ (WeightStrip.lean, any σ > 0 and T) and
  C(|γ|+5)e^{2|γ|} the bound for L' in the closed strip from the functional
  equation and the crude Gamma bounds (DerivBound.lean). The Gaussian in
  hmaj absorbs the exponential (`hmaj_mul_poly_exp_le`), and the sum over
  the zeros converges by the unit-interval zero count
  (`summable_zeros_of_gauss`). The second series carries the extra factor
  L'(1−ρ,χ̄) M(1−ρ,χ̄), bounded in the same way at 1 − ρ for χ̄ = χ⁻¹.

  The field quantifies over every θ, P, T; nothing is weakened.
-/
import ZetaGap.Paper1.WeightStrip
import ZetaGap.Paper1.DerivBound
import ZetaGap.Paper1.Rest3

open DirichletCharacter Complex Set Filter Topology

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-- ‖L'(ρ,χ) M(ρ,χ)‖ ≤ C (|Im ρ| + 5) e^{2|Im ρ|} in the closed strip 0 ≤ Re ρ ≤ 1
    (q > 1, χ primitive), C = C(q,χ,θ,P). -/
theorem exists_norm_LpM_le (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    (θ : ℝ) (P : Polynomial ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℂ, 0 ≤ ρ.re → ρ.re ≤ 1 →
      ‖LpM θ P q χ ρ‖ ≤ C * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_deriv_LFunction_le hq hprim
  have hM := Mbd_nonneg θ P q
  refine ⟨C * Mbd θ P q, by positivity, fun ρ h1 h2 => ?_⟩
  unfold LpM
  rw [norm_mul]
  calc ‖deriv (LFunction χ) ρ‖ * ‖M θ P q χ ρ‖
      ≤ (C * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|)) * Mbd θ P q :=
        mul_le_mul (hC ρ h1 h2) (norm_M_le θ P χ h1) (norm_nonneg _) (by positivity)
    _ = C * Mbd θ P q * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|) := by ring

/-- **The series S₁(χ) converges absolutely** (lines 371-376), for every θ, P, T. -/
theorem summable_S1_terms (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (θ : ℝ) (P : Polynomial ℝ) (T : ℝ) :
    Summable (fun ρ : zerosStrip χ =>
      (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ) := by
  have hσ := sigma_pos hq.two_le
  have hprim := isPrimitive_of_prime hq hχ
  obtain ⟨C, hC0, hC⟩ := exists_norm_LpM_le hq.one_lt hprim θ P
  have hc := wC_nonneg hσ T
  have hX := abs_nonneg T
  refine summable_zeros_of_gauss hq.one_lt hprim
    (K := 5 * C * (wC (sigma q) T *
      Real.exp ((4 + 1 + 2 + 2 * |T| / sigma q ^ 2) ^ 2 * sigma q ^ 2)))
    (by positivity) hσ (Set.Subset.refl _)
    (f := fun ρ => (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ) fun ρ hρ => ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hw := norm_wtilde_le hσ T (ρ := ρ) (by linarith [hρ.2.1]) (by linarith [hρ.2.2])
  have hL := hC ρ hρ.2.1.le hρ.2.2.le
  have hpoly : C * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|) ≤
      (1 + |ρ.im|) ^ (1 : ℝ) * Real.exp (2 * |ρ.im|) * (5 * C) := by
    rw [Real.rpow_one]
    have h5 : |ρ.im| + 5 ≤ 5 * (1 + |ρ.im|) := by linarith [abs_nonneg ρ.im]
    calc C * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|)
        ≤ C * (5 * (1 + |ρ.im|)) * Real.exp (2 * |ρ.im|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hC0) (Real.exp_pos _).le
      _ = _ := by ring
  calc ‖wtilde (sigma q) T ρ‖ * ‖LpM θ P q χ ρ‖
      ≤ hmaj 4 (wC (sigma q) T) |T| (sigma q) ρ.im *
          ((1 + |ρ.im|) ^ (1 : ℝ) * Real.exp (2 * |ρ.im|) * (5 * C)) :=
        mul_le_mul hw (hL.trans hpoly) (norm_nonneg _) (hmaj_nonneg hc _)
    _ = hmaj 4 (wC (sigma q) T) |T| (sigma q) ρ.im *
          ((1 + |ρ.im|) ^ (1 : ℝ) * Real.exp (2 * |ρ.im|)) * (5 * C) := by ring
    _ ≤ wC (sigma q) T * Real.exp ((4 + 1 + 2 + 2 * |T| / sigma q ^ 2) ^ 2 * sigma q ^ 2) *
          Real.exp (-ρ.im ^ 2 / (4 * sigma q ^ 2)) * (5 * C) :=
        mul_le_mul_of_nonneg_right
          (hmaj_mul_poly_exp_le (by norm_num) hc hX hσ (by norm_num) (by norm_num) ρ.im)
          (by positivity)
    _ = _ := by ring

/-- **The series S₂(χ) converges absolutely** (lines 371-376), for every θ, P, T. -/
theorem summable_S2_terms (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (θ : ℝ) (P : Polynomial ℝ) (T : ℝ) :
    Summable (fun ρ : zerosStrip χ =>
      (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ * LpM θ P q χ⁻¹ (1 - ρ)) := by
  have hσ := sigma_pos hq.two_le
  have hprim := isPrimitive_of_prime hq hχ
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hprim' := isPrimitive_of_prime hq hχ'
  obtain ⟨C, hC0, hC⟩ := exists_norm_LpM_le hq.one_lt hprim θ P
  obtain ⟨C', hC0', hC'⟩ := exists_norm_LpM_le hq.one_lt hprim' θ P
  have hc := wC_nonneg hσ T
  have hX := abs_nonneg T
  refine summable_zeros_of_gauss hq.one_lt hprim
    (K := 25 * C * C' * (wC (sigma q) T *
      Real.exp ((4 + 2 + 4 + 2 * |T| / sigma q ^ 2) ^ 2 * sigma q ^ 2)))
    (by positivity) hσ (Set.Subset.refl _)
    (f := fun ρ => (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ *
      LpM θ P q χ⁻¹ (1 - ρ)) fun ρ hρ => ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hw := norm_wtilde_le hσ T (ρ := ρ) (by linarith [hρ.2.1]) (by linarith [hρ.2.2])
  have hL := hC ρ hρ.2.1.le hρ.2.2.le
  have hL' := hC' (1 - ρ) (by rw [Complex.sub_re, Complex.one_re]; linarith [hρ.2.2])
    (by rw [Complex.sub_re, Complex.one_re]; linarith [hρ.2.1])
  rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hL'
  have he : Real.exp (2 * |ρ.im|) * Real.exp (2 * |ρ.im|) = Real.exp (4 * |ρ.im|) := by
    rw [← Real.exp_add]; ring_nf
  have hpoly : (C * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|)) *
      (C' * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|)) ≤
      (1 + |ρ.im|) ^ (2 : ℝ) * Real.exp (4 * |ρ.im|) * (25 * C * C') := by
    have h5 : |ρ.im| + 5 ≤ 5 * (1 + |ρ.im|) := by linarith [abs_nonneg ρ.im]
    calc (C * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|)) *
          (C' * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|))
        = (C * C') * (|ρ.im| + 5) ^ 2 * (Real.exp (2 * |ρ.im|) * Real.exp (2 * |ρ.im|)) := by
          ring
      _ ≤ (C * C') * (5 * (1 + |ρ.im|)) ^ 2 *
            (Real.exp (2 * |ρ.im|) * Real.exp (2 * |ρ.im|)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h5 2) (by positivity))
            (by positivity)
      _ = (1 + |ρ.im|) ^ (2 : ℝ) * Real.exp (4 * |ρ.im|) * (25 * C * C') := by
          rw [Real.rpow_two, he]; ring
  calc ‖wtilde (sigma q) T ρ‖ * (‖LpM θ P q χ ρ‖ * ‖LpM θ P q χ⁻¹ (1 - ρ)‖)
      ≤ hmaj 4 (wC (sigma q) T) |T| (sigma q) ρ.im *
          ((1 + |ρ.im|) ^ (2 : ℝ) * Real.exp (4 * |ρ.im|) * (25 * C * C')) := by
        apply mul_le_mul hw _ (by positivity) (hmaj_nonneg hc _)
        exact (mul_le_mul hL hL' (norm_nonneg _) (by positivity)).trans hpoly
    _ = hmaj 4 (wC (sigma q) T) |T| (sigma q) ρ.im *
          ((1 + |ρ.im|) ^ (2 : ℝ) * Real.exp (4 * |ρ.im|)) * (25 * C * C') := by ring
    _ ≤ wC (sigma q) T * Real.exp ((4 + 2 + 4 + 2 * |T| / sigma q ^ 2) ^ 2 * sigma q ^ 2) *
          Real.exp (-ρ.im ^ 2 / (4 * sigma q ^ 2)) * (25 * C * C') :=
        mul_le_mul_of_nonneg_right
          (hmaj_mul_poly_exp_le (by norm_num) hc hX hσ (by norm_num) (by norm_num) ρ.im)
          (by positivity)
    _ = _ := by ring

/-! ## The field -/

/-- **Section 2.3, lines 371-376, in the shape of the field
    `Paper1InputsRest3.moments_summable`**: the statement below is the field's type verbatim. -/
theorem moments_summable_holds : ∀ (q : ℕ) [NeZero q], q.Prime →
    ∀ (θ : ℝ) (P : Polynomial ℝ) (T : ℝ),
    ∀ χ ∈ nonprincipal q,
      Summable (fun ρ : zerosStrip χ =>
        (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ) ∧
      Summable (fun ρ : zerosStrip χ =>
        (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ * LpM θ P q χ⁻¹ (1 - ρ)) := by
  intro q _ hq θ P T χ hχ
  have hχ1 : χ ≠ 1 := ne_one_of_mem_nonprincipal hχ
  exact ⟨summable_S1_terms hq hχ1 θ P T, summable_S2_terms hq hχ1 θ P T⟩

end ZetaGap.Paper1
