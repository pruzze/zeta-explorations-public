/-
  ZetaGap/Paper1/SimpleForm.lean -- Lemma 7.3, first two sentences and the
  first sentence of its proof (lines 2116-2118, 2127-2129), as a theorem
  with exactly the type of the field `Paper1InputsRest3.simple_form`
  (milestone M3c).

  Under form (1) of GRH for the modulus q (`ZerosOnLineMod q`): every zero
  ρ in the strip has ρ = 1/2 + iγ, so w̃(ρ) = w(γ) (real), 1 − ρ = ρ̄, and
  L'(1−ρ,χ̄) M(1−ρ,χ̄) = conj(L'(ρ,χ) M(ρ,χ)) (LConj.lean); at a multiple
  zero L'(ρ,χ) = 0 (the analytic order of L' is that of L minus one). Hence
  the terms of S₁(χ), S₂(χ) indexed by multiple zeros vanish and the others
  are the terms of the simple-zero forms: S₁(χ) = S₁simple(χ) and
  S₂(χ) = S₂simple(χ) hold as identities of indicator functions, with no
  summability needed. The three simple-zero series converge absolutely by
  the strip bound for w (WeightStrip.lean), the bound
  ‖L'(ρ,χ)‖ ≤ 32q(|γ|+4) on the critical line (DerivBound.lean), the
  trivial bound for M and the zero count (`summable_zeros_of_le`).

  The field quantifies over every real T, every θ and every P; the proof
  needs none of 0 < T, 0 < θ < 1/2, AdmissibleP P, σ(q) ≤ 1: the strip
  bound holds for every T (with X = |T|) and every σ > 0, and M is a finite
  sum for every θ and P. The field is true as stated; nothing is weakened.
-/
import ZetaGap.Paper1.WeightStrip
import ZetaGap.Paper1.LConj
import ZetaGap.Paper1.DerivBound
import ZetaGap.Paper1.Rest3

open DirichletCharacter Complex Set Filter Topology
open ComplexConjugate

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## Zeros on the line -/

/-- Under form (1), a strip zero has real part 1/2. -/
theorem re_eq_half_of_isZero (hZ : ZerosOnLineMod q) {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (hρ : IsZero χ ρ) : ρ.re = 1 / 2 :=
  hZ χ ρ hρ.2.1 hρ.2.2 hρ.1

theorem eq_half_add_im_mul_I {ρ : ℂ} (h : ρ.re = 1 / 2) : ρ = 1 / 2 + ρ.im * I := by
  apply Complex.ext <;> simp [h]

/-- w̃(ρ) = w(γ) as a real number when ρ = 1/2 + iγ. -/
theorem wtilde_eq_wR (σ T : ℝ) {ρ : ℂ} (h : ρ.re = 1 / 2) :
    wtilde σ T ρ = ((wR σ T ρ.im : ℝ) : ℂ) := by
  conv_lhs => rw [eq_half_add_im_mul_I h]
  rw [wtilde_half]
  unfold wR
  rw [w_ofReal, Complex.ofReal_re]

theorem simpleZeros_subset (χ : DirichletCharacter ℂ q) : simpleZeros χ ⊆ zerosStrip χ :=
  fun _ h => h.1

/-! ## Multiple zeros -/

/-- L'(ρ,χ) = 0 at a zero of multiplicity ≥ 2 (χ ≠ 1). -/
theorem deriv_eq_zero_of_two_le_mult {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ρ : ℂ}
    (h0 : LFunction χ ρ = 0) (h2 : 2 ≤ mult χ ρ) : deriv (LFunction χ) ρ = 0 := by
  have hA : AnalyticAt ℂ (LFunction χ) ρ := (differentiable_LFunction hχ).analyticAt ρ
  have hne : analyticOrderAt (LFunction χ) ρ ≠ ⊤ := by
    intro htop
    have : mult χ ρ = 0 := by
      unfold mult analyticOrderNatAt
      rw [htop]
      rfl
    omega
  have hcoe : ((mult χ ρ : ℕ) : ℕ∞) = analyticOrderAt (LFunction χ) ρ := by
    unfold mult analyticOrderNatAt
    exact ENat.natCast_toNat hne
  have h2' : ((1 : ℕ) : ℕ∞) + 1 ≤ analyticOrderAt (LFunction χ) ρ := by
    rw [← hcoe]
    norm_cast
  have h1 := (analyticOrderAt_deriv_ge_iff hA h0).mpr h2'
  by_contra hne0
  have := hA.deriv.analyticOrderAt_eq_zero.mpr hne0
  rw [this] at h1
  simp at h1

/-- L'(ρ,χ) M(ρ,χ) = 0 at a multiple zero. -/
theorem LpM_eq_zero_of_two_le_mult (θ : ℝ) (P : Polynomial ℝ) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {ρ : ℂ} (hρ : IsZero χ ρ) (h2 : 2 ≤ mult χ ρ) : LpM θ P q χ ρ = 0 := by
  unfold LpM
  rw [deriv_eq_zero_of_two_le_mult hχ hρ.1 h2, zero_mul]

/-- A strip zero that is not simple has multiplicity ≥ 2. -/
theorem two_le_mult_of_not_simple {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ρ : ℂ}
    (hz : ρ ∈ zerosStrip χ) (hs : ρ ∉ simpleZeros χ) : 2 ≤ mult χ ρ := by
  have h1 := one_le_mult_of_isZero hχ hz
  rcases Nat.lt_or_ge (mult χ ρ) 2 with h | h
  · exact absurd ⟨hz, by omega⟩ hs
  · exact h

/-! ## S₁(χ) and S₂(χ) in simple-zero form -/

/-- **Lemma 7.3 for S₁**: S₁(χ) = Σ_{ρ simple} w(γ) L'(ρ,χ) M(ρ,χ) under form (1). -/
theorem S1_eq_S1simple {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hZ : ZerosOnLineMod q)
    (θ : ℝ) (P : Polynomial ℝ) (T : ℝ) : S1 θ P q χ T = S1simple θ P q χ T := by
  unfold S1 S1simple
  set F : ℂ → ℂ := fun ρ => (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ with hF
  set G : ℂ → ℂ := fun ρ => (wR (sigma q) T ρ.im : ℂ) * LpM θ P q χ ρ with hG
  change (∑' ρ : zerosStrip χ, F ρ.1) = ∑' ρ : simpleZeros χ, G ρ.1
  rw [tsum_subtype (zerosStrip χ) F, tsum_subtype (simpleZeros χ) G]
  refine tsum_congr fun ρ => ?_
  by_cases hs : ρ ∈ simpleZeros χ
  · have hz : ρ ∈ zerosStrip χ := hs.1
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hs, hF, hG]
    simp only
    rw [hs.2, Nat.cast_one, one_mul, wtilde_eq_wR _ _ (re_eq_half_of_isZero hZ hs.1)]
  · rw [Set.indicator_of_notMem hs]
    by_cases hz : ρ ∈ zerosStrip χ
    · rw [Set.indicator_of_mem hz, hF]
      simp only
      rw [LpM_eq_zero_of_two_le_mult θ P hχ hz (two_le_mult_of_not_simple hχ hz hs), mul_zero]
    · rw [Set.indicator_of_notMem hz]

/-- **Lemma 7.3 for S₂** (line 2118): S₂(χ) = Σ_{ρ simple} w(γ) |L'(ρ,χ) M(ρ,χ)|² under form (1). -/
theorem S2_eq_S2simple {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hZ : ZerosOnLineMod q)
    (θ : ℝ) (P : Polynomial ℝ) (T : ℝ) : S2 θ P q χ T = (S2simple θ P q χ T : ℂ) := by
  unfold S2 S2simple
  rw [Complex.ofReal_tsum]
  set F : ℂ → ℂ := fun ρ => (mult χ ρ : ℂ) * wtilde (sigma q) T ρ * LpM θ P q χ ρ *
    LpM θ P q χ⁻¹ (1 - ρ) with hF
  set G : ℂ → ℂ := fun ρ => ((wR (sigma q) T ρ.im * ‖LpM θ P q χ ρ‖ ^ 2 : ℝ) : ℂ) with hG
  change (∑' ρ : zerosStrip χ, F ρ.1) = ∑' ρ : simpleZeros χ, G ρ.1
  rw [tsum_subtype (zerosStrip χ) F, tsum_subtype (simpleZeros χ) G]
  refine tsum_congr fun ρ => ?_
  by_cases hs : ρ ∈ simpleZeros χ
  · have hz : ρ ∈ zerosStrip χ := hs.1
    have hre := re_eq_half_of_isZero hZ hs.1
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hs, hF, hG]
    simp only
    rw [hs.2, Nat.cast_one, one_mul, wtilde_eq_wR _ _ hre, one_sub_eq_conj hre,
      LpM_inv_conj θ P hχ, mul_assoc, Complex.mul_conj']
    push_cast
    ring
  · rw [Set.indicator_of_notMem hs]
    by_cases hz : ρ ∈ zerosStrip χ
    · rw [Set.indicator_of_mem hz, hF]
      simp only
      rw [LpM_eq_zero_of_two_le_mult θ P hχ hz (two_le_mult_of_not_simple hχ hz hs), mul_zero,
        zero_mul]
    · rw [Set.indicator_of_notMem hz]

/-! ## The three simple-zero series converge -/

/-- hmaj(h+1) = hmaj(h) · (1 + |y|). -/
theorem hmaj_succ (h c X σ₁ y : ℝ) : hmaj (h + 1) c X σ₁ y = hmaj h c X σ₁ y * (1 + |y|) := by
  unfold hmaj
  rw [Real.rpow_add_one (by positivity)]
  ring

/-- A constant multiple of hmaj is hmaj with the constant absorbed. -/
theorem hmaj_const_mul (K h c X σ₁ y : ℝ) : hmaj h c X σ₁ y * K = hmaj h (K * c) X σ₁ y := by
  unfold hmaj
  ring

/-- |w(γ)| ≤ hmaj 4 (wC σ T) |T| σ γ when ρ = 1/2 + iγ. -/
theorem abs_wR_le {σ : ℝ} (hσ : 0 < σ) (T : ℝ) {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    |wR σ T ρ.im| ≤ hmaj 4 (wC σ T) |T| σ ρ.im := by
  have := norm_wtilde_le hσ T (ρ := ρ) (by linarith) (by linarith)
  rwa [wtilde_eq_wR _ _ hre, Complex.norm_real, Real.norm_eq_abs] at this

/-- ‖L'(ρ,χ) M(ρ,χ)‖ ≤ 32 q (|γ| + 4) Mbd on the critical line. -/
theorem norm_LpM_le_line (θ : ℝ) (P : Polynomial ℝ) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖LpM θ P q χ ρ‖ ≤ 32 * q * (|ρ.im| + 4) * Mbd θ P q := by
  unfold LpM
  rw [norm_mul]
  exact mul_le_mul (norm_deriv_LFunction_le_right hχ (by rw [hre]; norm_num))
    (norm_M_le θ P χ (by rw [hre]; norm_num)) (norm_nonneg _) (by positivity)

/-- 32 q (|γ| + 4) Mbd ≤ (1 + |γ|) · 128 q Mbd. -/
theorem line_bound_le (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (γ : ℝ) :
    32 * q * (|γ| + 4) * Mbd θ P q ≤ (1 + |γ|) * (128 * q * Mbd θ P q) := by
  have h1 : |γ| + 4 ≤ 4 * (1 + |γ|) := by linarith [abs_nonneg γ]
  have h2 : 0 ≤ 32 * (q : ℝ) * Mbd θ P q := by have := Mbd_nonneg θ P q; positivity
  calc 32 * q * (|γ| + 4) * Mbd θ P q = (32 * q * Mbd θ P q) * (|γ| + 4) := by ring
    _ ≤ (32 * q * Mbd θ P q) * (4 * (1 + |γ|)) := mul_le_mul_of_nonneg_left h1 h2
    _ = (1 + |γ|) * (128 * q * Mbd θ P q) := by ring

/-- Σ_{ρ simple} w(γ) converges (line 2121). -/
theorem summable_simple_wR (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hZ : ZerosOnLineMod q) (T : ℝ) :
    Summable (fun ρ : simpleZeros χ => wR (sigma q) T ρ.1.im) := by
  have hσ := sigma_pos hq.two_le
  have hprim := isPrimitive_of_prime hq hχ
  refine summable_zeros_of_le (E := ℝ) hq.one_lt hprim (h := 4) (c := wC (sigma q) T)
    (X := |T|) (σ₁ := sigma q) (by norm_num) (wC_nonneg hσ T) (abs_nonneg T) hσ
    (simpleZeros_subset χ) (f := fun ρ => wR (sigma q) T ρ.im) fun ρ hρ => ?_
  rw [hρ.2, Nat.cast_one, one_mul, Real.norm_eq_abs]
  exact abs_wR_le hσ T (re_eq_half_of_isZero hZ hρ.1)

/-- Σ_{ρ simple} w(γ) L'(ρ,χ) M(ρ,χ) converges absolutely. -/
theorem summable_simple_LpM (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hZ : ZerosOnLineMod q) (θ : ℝ) (P : Polynomial ℝ) (T : ℝ) :
    Summable (fun ρ : simpleZeros χ => (wR (sigma q) T ρ.1.im : ℂ) * LpM θ P q χ ρ) := by
  have hσ := sigma_pos hq.two_le
  have hprim := isPrimitive_of_prime hq hχ
  have hM := Mbd_nonneg θ P q
  refine summable_zeros_of_le hq.one_lt hprim (h := 4 + 1)
    (c := (128 * q * Mbd θ P q) * wC (sigma q) T) (X := |T|) (σ₁ := sigma q) (by norm_num)
    (by have := wC_nonneg hσ T; positivity) (abs_nonneg T) hσ (simpleZeros_subset χ)
    (f := fun ρ => (wR (sigma q) T ρ.im : ℂ) * LpM θ P q χ ρ) fun ρ hρ => ?_
  have hre := re_eq_half_of_isZero hZ hρ.1
  rw [hρ.2, Nat.cast_one, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hmaj_succ,
    ← hmaj_const_mul]
  calc |wR (sigma q) T ρ.im| * ‖LpM θ P q χ ρ‖
      ≤ hmaj 4 (wC (sigma q) T) |T| (sigma q) ρ.im * (32 * q * (|ρ.im| + 4) * Mbd θ P q) :=
        mul_le_mul (abs_wR_le hσ T hre) (norm_LpM_le_line θ P hχ hre) (norm_nonneg _)
          (hmaj_nonneg (wC_nonneg hσ T) _)
    _ ≤ hmaj 4 (wC (sigma q) T) |T| (sigma q) ρ.im * ((1 + |ρ.im|) * (128 * q * Mbd θ P q)) :=
        mul_le_mul_of_nonneg_left (line_bound_le θ P q ρ.im) (hmaj_nonneg (wC_nonneg hσ T) _)
    _ = _ := by ring

/-- Σ_{ρ simple} w(γ) |L'(ρ,χ) M(ρ,χ)|² converges. -/
theorem summable_simple_LpM_sq (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hZ : ZerosOnLineMod q) (θ : ℝ) (P : Polynomial ℝ) (T : ℝ) :
    Summable (fun ρ : simpleZeros χ => wR (sigma q) T ρ.1.im * ‖LpM θ P q χ ρ‖ ^ 2) := by
  have hσ := sigma_pos hq.two_le
  have hprim := isPrimitive_of_prime hq hχ
  have hM := Mbd_nonneg θ P q
  refine summable_zeros_of_le (E := ℝ) hq.one_lt hprim (h := 4 + 1 + 1)
    (c := (128 * q * Mbd θ P q) * ((128 * q * Mbd θ P q) * wC (sigma q) T)) (X := |T|)
    (σ₁ := sigma q) (by norm_num) (by have := wC_nonneg hσ T; positivity) (abs_nonneg T) hσ
    (simpleZeros_subset χ)
    (f := fun ρ => wR (sigma q) T ρ.im * ‖LpM θ P q χ ρ‖ ^ 2) fun ρ hρ => ?_
  have hre := re_eq_half_of_isZero hZ hρ.1
  have hL := norm_LpM_le_line θ P hχ hre
  have hB := line_bound_le θ P q ρ.im
  have h0 : 0 ≤ hmaj 4 (wC (sigma q) T) |T| (sigma q) ρ.im := hmaj_nonneg (wC_nonneg hσ T) _
  rw [hρ.2, Nat.cast_one, one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖LpM θ P q χ ρ‖),
    hmaj_succ, ← hmaj_const_mul, hmaj_succ, ← hmaj_const_mul]
  calc |wR (sigma q) T ρ.im| * ‖LpM θ P q χ ρ‖ ^ 2
      ≤ hmaj 4 (wC (sigma q) T) |T| (sigma q) ρ.im * ((1 + |ρ.im|) * (128 * q * Mbd θ P q)) ^ 2 := by
        apply mul_le_mul (abs_wR_le hσ T hre) _ (sq_nonneg _) h0
        exact pow_le_pow_left₀ (norm_nonneg _) (hL.trans hB) 2
    _ = _ := by ring

/-! ## The field -/

/-- **Lemma 7.3 (lines 2116-2118, 2127-2129) in the shape of the field
    `Paper1InputsRest3.simple_form`**: the statement below is the field's type verbatim. -/
theorem simple_form_holds : ∀ (q : ℕ) [NeZero q], q.Prime → ZerosOnLineMod q →
    ∀ (θ : ℝ) (P : Polynomial ℝ) (T : ℝ), ∀ χ ∈ nonprincipal q,
      Summable (fun ρ : simpleZeros χ => (wR (sigma q) T ρ.1.im : ℂ) * LpM θ P q χ ρ) ∧
      Summable (fun ρ : simpleZeros χ => wR (sigma q) T ρ.1.im * ‖LpM θ P q χ ρ‖ ^ 2) ∧
      Summable (fun ρ : simpleZeros χ => wR (sigma q) T ρ.1.im) ∧
      S1 θ P q χ T = S1simple θ P q χ T ∧
      S2 θ P q χ T = (S2simple θ P q χ T : ℂ) := by
  intro q _ hq hZ θ P T χ hχ
  have hχ1 : χ ≠ 1 := ne_one_of_mem_nonprincipal hχ
  exact ⟨summable_simple_LpM hq hχ1 hZ θ P T, summable_simple_LpM_sq hq hχ1 hZ θ P T,
    summable_simple_wR hq hχ1 hZ T, S1_eq_S1simple hχ1 hZ θ P T, S2_eq_S2simple hχ1 hZ θ P T⟩

end ZetaGap.Paper1
