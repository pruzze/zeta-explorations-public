/-
  ZetaGap/Paper1/GoodHeights.lean -- the good heights of the contour arguments
  (lines 434-437: "for each j ≥ 2 there is U_j ∈ [j, j+1] at distance ≫ 1/log(qj)
  from every ordinate of a zero of L(s,χ) or of L(s,χ̄), and
  (L'/L)(x ± iU_j, χ) ≪ log²(qj) for −1 ≤ x ≤ 2"; Appendix B, line 2512).

  Inputs: the partial-fraction bound and the local count of `LogDerivL.lean`
  (Landau's lemma on the disc |s − (2+it)| ≤ 3/2), the vendored q-uniform unit-
  interval zero count `Zeta23.ThmE.localCountChi_uniform_proof`, the functional
  equation (eq:FEdiff) in the form (L'/L)(s,χ) = −(L'/L)(1−s,χ̄) − ℓ_κ(s) for the
  half −1/2 ≤ x < 1/2, and the digamma bound of `DigammaBound.lean` for ℓ_κ.

  The pigeonhole step is a measure argument: the bad set ⋃_{s ∈ S} (s−δ, s+δ) has
  measure ≤ 2δ|S| < 1 = |[j, j+1]|, so a good U exists.

  The range is −1/2 ≤ x ≤ 3/2 (the rectangle of Proposition 2.4 and of the
  explicit formula as formalised, Appendix B's −1 ≤ x ≤ 2 shifted by the
  symmetry s ↦ 1−s to the same images; see PAPER1-M3b.md).
-/
import ZetaGap.Paper1.LogDerivL
import ZetaGap.Paper1.DigammaBound
import ZetaGap.Paper1.ContourIdentity

open DirichletCharacter Complex Set MeasureTheory

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## The pigeonhole step -/

/-- For a finite set S ⊂ ℝ there is U ∈ [a, a+1] at distance ≥ 1/(4(|S|+1)) from S. -/
theorem exists_avoid_finset (S : Finset ℝ) (a : ℝ) :
    ∃ U : ℝ, a ≤ U ∧ U ≤ a + 1 ∧ ∀ s ∈ S, 1 / (4 * ((S.card : ℝ) + 1)) ≤ |U - s| := by
  set δ : ℝ := 1 / (4 * ((S.card : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  by_contra hcon
  push Not at hcon
  -- the interval is covered by the bad intervals
  have hcov : Icc a (a + 1) ⊆ ⋃ s ∈ S, Ioo (s - δ) (s + δ) := by
    intro U hU
    obtain ⟨s, hs, hlt⟩ := hcon U hU.1 hU.2
    rw [mem_iUnion₂]
    refine ⟨s, hs, ?_⟩
    rw [mem_Ioo]
    constructor <;> linarith [abs_lt.mp hlt]
  have h1 : (volume (Icc a (a + 1)) : ENNReal) ≤ ∑ s ∈ S, volume (Ioo (s - δ) (s + δ)) :=
    (measure_mono hcov).trans (measure_biUnion_finset_le S _)
  rw [Real.volume_Icc] at h1
  simp only [Real.volume_Ioo] at h1
  have h2 : ∑ s ∈ S, ENNReal.ofReal (s + δ - (s - δ)) = ENNReal.ofReal ((S.card : ℝ) * (2 * δ)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => by linarith)]
    congr 1
    rw [Finset.sum_congr rfl (fun s _ => show s + δ - (s - δ) = 2 * δ by ring), Finset.sum_const,
      nsmul_eq_mul]
  rw [h2, show a + 1 - a = (1 : ℝ) by ring, ENNReal.ofReal_one, ENNReal.one_le_ofReal] at h1
  have h3 : (S.card : ℝ) * (2 * δ) < 1 := by
    rw [hδ]
    have hc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    rw [show (S.card : ℝ) * (2 * (1 / (4 * ((S.card : ℝ) + 1)))) =
      (S.card : ℝ) / (2 * ((S.card : ℝ) + 1)) by field_simp; ring]
    rw [div_lt_one (by positivity)]
    linarith
  linarith

/-! ## The local zero count on intervals of length 6 -/

/-- The uniform constant of the vendored unit-interval count
    `Zeta23.ThmE.localCountChi_uniform_proof`: N(t, t+1; χ) ≤ A₀ log(q(|t|+3)). -/
noncomputable def A0 : ℝ := Classical.choose Zeta23.ThmE.localCountChi_uniform_proof

theorem one_le_A0 : 1 ≤ A0 := (Classical.choose_spec Zeta23.ThmE.localCountChi_uniform_proof).1

theorem A0_spec (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (t : ℝ) :
    (Zeta23.ThmE.NcountL χ t (t + 1) : ℝ) ≤ A0 * Real.log (q * (|t| + 3)) :=
  (Classical.choose_spec Zeta23.ThmE.localCountChi_uniform_proof).2 q χ hq hprim t

/-- The strip zeros with ordinate in (T₁, T₂]. -/
def zerosIn (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) : Set ℂ :=
  {ρ | IsZero χ ρ ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}

theorem zerosIn_eq (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) :
    zerosIn χ T₁ T₂ = Zeta23.ThmE.zerosInL χ T₁ T₂ := rfl

theorem zerosIn_finite {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T₁ T₂ : ℝ) :
    (zerosIn χ T₁ T₂).Finite := by
  refine (zerosUpTo_finite hχ (|T₁| + |T₂|)).subset ?_
  rintro ρ ⟨hρ, h1, h2⟩
  refine ⟨hρ, ?_⟩
  rw [abs_le]; constructor
  · linarith [neg_abs_le T₁, le_abs_self T₂, abs_nonneg T₂]
  · linarith [neg_abs_le T₁, le_abs_self T₂, abs_nonneg T₁]

/-- The number of distinct strip zeros with ordinate in (t, t+1] is ≤ A₀ log(q(|t|+3)). -/
theorem card_zerosIn_le (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (t : ℝ) :
    ((zerosIn_finite (Zeta23.ThmE.ne_one_of_primitive hq hprim) t (t + 1)).toFinset.card : ℝ) ≤
      A0 * Real.log (q * (|t| + 3)) := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  refine le_trans ?_ (A0_spec hq hprim t)
  unfold Zeta23.ThmE.NcountL
  rw [← zerosIn_eq, finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite hχ t (t + 1))]
  push_cast
  rw [Finset.card_eq_sum_ones]
  push_cast
  refine Finset.sum_le_sum fun ρ hρ => ?_
  have hρ' := (zerosIn_finite hχ t (t + 1)).mem_toFinset.mp hρ
  have := one_le_mult_of_isZero hχ hρ'.1
  exact_mod_cast this

/-- The strip zeros with ordinate in (a−3, a+3]. -/
def ordSet (χ : DirichletCharacter ℂ q) (a : ℝ) : Set ℂ := zerosIn χ (a - 3) (a + 3)

theorem ordSet_finite {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a : ℝ) : (ordSet χ a).Finite :=
  zerosIn_finite hχ _ _

/-- |ordSet χ a| ≤ 6 A₀ log(q(|a|+6)). -/
theorem card_ordSet_le (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (a : ℝ) :
    ((ordSet_finite (Zeta23.ThmE.ne_one_of_primitive hq hprim) a).toFinset.card : ℝ) ≤
      6 * A0 * Real.log (q * (|a| + 6)) := by
  classical
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  -- cover by the six unit intervals (a−3+k, a−2+k], k = 0..5
  have hsub : (ordSet_finite hχ a).toFinset ⊆
      (Finset.range 6).biUnion fun k => (zerosIn_finite hχ (a - 3 + k) (a - 3 + k + 1)).toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    obtain ⟨hρz, h1, h2⟩ := hρ
    rw [Finset.mem_biUnion]
    -- k = ⌈ρ.im − (a − 3)⌉ − 1
    set x : ℝ := ρ.im - (a - 3) with hx
    have hx0 : 0 < x := by rw [hx]; linarith
    have hx6 : x ≤ 6 := by rw [hx]; linarith
    set k : ℕ := ⌈x⌉₊ - 1 with hk
    have hceil_pos : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
    have hkc : (k : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
      rw [hk, Nat.cast_sub hceil_pos]; simp
    have hceil_le : (⌈x⌉₊ : ℝ) ≤ 6 := by
      have : ⌈x⌉₊ ≤ 6 := Nat.ceil_le.mpr (by exact_mod_cast hx6)
      exact_mod_cast this
    have hle := Nat.le_ceil x
    have hlt := Nat.ceil_lt_add_one hx0.le
    refine ⟨k, ?_, ?_⟩
    · rw [Finset.mem_range]
      have : (k : ℝ) < 6 := by rw [hkc]; linarith
      exact_mod_cast this
    · rw [Set.Finite.mem_toFinset]
      refine ⟨hρz, ?_, ?_⟩
      · rw [hkc]; linarith
      · rw [hkc]; linarith
  have hcard := Finset.card_le_card hsub
  have hbi := Finset.card_biUnion_le (s := Finset.range 6)
    (t := fun k => (zerosIn_finite hχ (a - 3 + k) (a - 3 + k + 1)).toFinset)
  have hsum : ∀ k ∈ Finset.range 6,
      ((zerosIn_finite hχ (a - 3 + k) (a - 3 + k + 1)).toFinset.card : ℝ) ≤
        A0 * Real.log (q * (|a| + 6)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk5 : (k : ℝ) ≤ 5 := by exact_mod_cast (by omega : k ≤ 5)
    refine (card_zerosIn_le hq hprim (a - 3 + k)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith [one_le_A0])
    apply Real.log_le_log (by positivity)
    have : |a - 3 + k| ≤ |a| + 3 := by
      calc |a - 3 + k| ≤ |a| + |(-3 : ℝ) + k| := by
            rw [show a - 3 + k = a + ((-3 : ℝ) + k) by ring]; exact abs_add_le _ _
        _ ≤ |a| + 3 := by
            have : |(-3 : ℝ) + k| ≤ 3 := by
              rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
            linarith
    nlinarith
  calc ((ordSet_finite hχ a).toFinset.card : ℝ)
      ≤ (((Finset.range 6).biUnion fun k =>
          (zerosIn_finite hχ (a - 3 + k) (a - 3 + k + 1)).toFinset).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ ((∑ k ∈ Finset.range 6,
          (zerosIn_finite hχ (a - 3 + k) (a - 3 + k + 1)).toFinset.card : ℕ) : ℝ) := by
        exact_mod_cast hbi
    _ = ∑ k ∈ Finset.range 6,
          ((zerosIn_finite hχ (a - 3 + k) (a - 3 + k + 1)).toFinset.card : ℝ) := by push_cast; rfl
    _ ≤ ∑ k ∈ Finset.range 6, A0 * Real.log (q * (|a| + 6)) := Finset.sum_le_sum hsum
    _ = 6 * A0 * Real.log (q * (|a| + 6)) := by simp; ring

/-! ## The set of ordinates to avoid and the choice of U -/

/-- The finite set of real numbers U must avoid: the ordinates of the strip zeros of
    L(·,χ) and of L(·,χ̄) in (j−3, j+3], and the negatives of those in (−j−3, −j+3]. -/
noncomputable def avoidSet {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (j : ℝ) : Finset ℝ := by
  classical
  exact ((ordSet_finite hχ j).toFinset.image Complex.im) ∪
    ((ordSet_finite hχ (-j)).toFinset.image fun ρ => -ρ.im) ∪
    ((ordSet_finite (inv_ne_one.mpr hχ) j).toFinset.image Complex.im) ∪
    ((ordSet_finite (inv_ne_one.mpr hχ) (-j)).toFinset.image fun ρ => -ρ.im)

theorem mem_avoidSet_of_pos {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (j : ℝ) {ρ : ℂ}
    (h : ρ ∈ ordSet χ j) : ρ.im ∈ avoidSet hχ j := by
  classical
  unfold avoidSet
  simp only [Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
  exact Or.inl (Or.inl (Or.inl ⟨ρ, h, rfl⟩))

theorem mem_avoidSet_of_neg {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (j : ℝ) {ρ : ℂ}
    (h : ρ ∈ ordSet χ (-j)) : -ρ.im ∈ avoidSet hχ j := by
  classical
  unfold avoidSet
  simp only [Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
  exact Or.inl (Or.inl (Or.inr ⟨ρ, h, rfl⟩))

theorem mem_avoidSet_of_pos_inv {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (j : ℝ) {ρ : ℂ}
    (h : ρ ∈ ordSet χ⁻¹ j) : ρ.im ∈ avoidSet hχ j := by
  classical
  unfold avoidSet
  simp only [Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
  exact Or.inl (Or.inr ⟨ρ, h, rfl⟩)

theorem mem_avoidSet_of_neg_inv {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (j : ℝ) {ρ : ℂ}
    (h : ρ ∈ ordSet χ⁻¹ (-j)) : -ρ.im ∈ avoidSet hχ j := by
  classical
  unfold avoidSet
  simp only [Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
  exact Or.inr ⟨ρ, h, rfl⟩

theorem card_avoidSet_le (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    (j : ℝ) :
    ((avoidSet (Zeta23.ThmE.ne_one_of_primitive hq hprim) j).card : ℝ) ≤
      24 * A0 * Real.log (q * (|j| + 6)) := by
  classical
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hprim' : (χ⁻¹).IsPrimitive := by rw [isPrimitive_def, conductor_inv]; exact hprim
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have h1 := card_ordSet_le hq hprim j
  have h2 := card_ordSet_le hq hprim (-j)
  have h3 := card_ordSet_le hq hprim' j
  have h4 := card_ordSet_le hq hprim' (-j)
  rw [abs_neg] at h2 h4
  unfold avoidSet
  have e1 := Finset.card_image_le (s := (ordSet_finite hχ j).toFinset) (f := Complex.im)
  have e2 := Finset.card_image_le (s := (ordSet_finite hχ (-j)).toFinset) (f := fun ρ : ℂ => -ρ.im)
  have e3 := Finset.card_image_le (s := (ordSet_finite hχ' j).toFinset) (f := Complex.im)
  have e4 := Finset.card_image_le (s := (ordSet_finite hχ' (-j)).toFinset) (f := fun ρ : ℂ => -ρ.im)
  have u1 := Finset.card_union_le ((ordSet_finite hχ j).toFinset.image Complex.im)
    ((ordSet_finite hχ (-j)).toFinset.image fun ρ : ℂ => -ρ.im)
  have u2 := Finset.card_union_le (((ordSet_finite hχ j).toFinset.image Complex.im) ∪
    ((ordSet_finite hχ (-j)).toFinset.image fun ρ : ℂ => -ρ.im))
    ((ordSet_finite hχ' j).toFinset.image Complex.im)
  have u3 := Finset.card_union_le ((((ordSet_finite hχ j).toFinset.image Complex.im) ∪
    ((ordSet_finite hχ (-j)).toFinset.image fun ρ : ℂ => -ρ.im)) ∪
    ((ordSet_finite hχ' j).toFinset.image Complex.im))
    ((ordSet_finite hχ' (-j)).toFinset.image fun ρ : ℂ => -ρ.im)
  have hcast : ∀ a b : ℕ, a ≤ b → (a : ℝ) ≤ b := fun a b h => by exact_mod_cast h
  have := hcast _ _ u3
  have := hcast _ _ u2
  have := hcast _ _ u1
  have := hcast _ _ e1
  have := hcast _ _ e2
  have := hcast _ _ e3
  have := hcast _ _ e4
  push_cast at *
  linarith

/-- A zero of L(·,χ) (q > 1, χ primitive) with non-real ordinate lies in the strip. -/
theorem isZero_of_im_ne_zero (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    {ρ : ℂ} (h0 : LFunction χ ρ = 0) (him : ρ.im ≠ 0) : IsZero χ ρ := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  refine ⟨h0, ?_, ?_⟩
  · by_contra hre
    refine LFunction_ne_zero_of_re_nonpos hq hprim (not_lt.mp hre) ?_ h0
    intro hγ
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hγ
    have := congrArg Complex.im hn
    simp at this
    exact him this
  · by_contra hre
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (not_lt.mp hre) h0

/-- Γ_ℝ(z) ≠ 0 when Im z ≠ 0. -/
theorem Gammaℝ_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Gammaℝ z ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  have := congrArg Complex.im hn
  simp at this
  exact hz this

/-- The two Gamma factors of (eq:FEdiff) are nonzero off the real axis. -/
theorem Gammaℝ_pair_ne_zero (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.im ≠ 0) :
    Gammaℝ (s + kappa χ) ≠ 0 ∧ Gammaℝ (1 - s + kappa χ) ≠ 0 := by
  constructor
  · apply Gammaℝ_ne_zero_of_im_ne_zero; simpa using hs
  · apply Gammaℝ_ne_zero_of_im_ne_zero; simp; exact hs

/-- (eq:FEdiff) divided by the functional equation: (L'/L)(s,χ) = −(L'/L)(1−s,χ̄) − ℓ_κ(s)
    for primitive χ mod q > 1, Im s ≠ 0 and L(s,χ) ≠ 0. -/
theorem logDeriv_eq_neg_logDeriv_one_sub (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) {s : ℂ} (hs : s.im ≠ 0) (hL : LFunction χ s ≠ 0) :
    logDeriv (LFunction χ) s = -logDeriv (LFunction χ⁻¹) (1 - s) - ell (kappa χ) q s := by
  obtain ⟨hγ, hγ'⟩ := Gammaℝ_pair_ne_zero χ hs
  have hFE := LFunction_one_sub_eq hq hprim hγ
  have hD := deriv_LFunction_one_sub hq hprim hγ hγ'
  have hX := Xbar_ne_zero hq hprim hγ hγ'
  rw [logDeriv_apply, logDeriv_apply, hD, hFE]
  field_simp
  ring

/-! ## The main theorem: good heights with the bound for L'/L on the horizontal segments -/

/-- Away from the avoided ordinates, each partial-fraction term is ≤ m_ρ/δ. -/
theorem sum_partial_fractions_le {Z : Finset ℂ} {m : ℂ → ℕ} {s : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ρ ∈ Z, δ ≤ |s.im - ρ.im|) :
    ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ (∑ ρ ∈ Z, (m ρ : ℝ)) / δ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  have hρ' := h ρ hρ
  have hne : ‖s - ρ‖ ≠ 0 := by
    intro h0
    have : |s.im - ρ.im| ≤ ‖s - ρ‖ := by
      have := Complex.abs_im_le_norm (s - ρ); simpa using this
    linarith
  rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ (norm_pos_iff.mpr (norm_ne_zero_iff.mp hne)) hδ]
  have : |s.im - ρ.im| ≤ ‖s - ρ‖ := by
    have := Complex.abs_im_le_norm (s - ρ); simpa using this
  have hm : (0 : ℝ) ≤ m ρ := Nat.cast_nonneg _
  nlinarith

omit [NeZero q] in
/-- log(q(j+6)) ≥ 1 for q ≥ 2, j ≥ 0. -/
theorem one_le_log_qj (hq : 1 < q) {j : ℝ} (hj : 0 ≤ j) : 1 ≤ Real.log (q * (j + 6)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [← Real.log_exp 1]
  apply Real.log_le_log (Real.exp_pos 1)
  have := Real.exp_one_lt_d9
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Good heights** (lines 434-437; Appendix B line 2512). There is an absolute
    constant C such that for every prime q, every χ ≠ 1 mod q and every j ≥ 2 there
    is U ∈ [j, j+1] with: ±U are good heights for χ and for χ̄, and
      |(L'/L)(x ± iU, χ)| ≤ C log²(q(j+6))  for −1/2 ≤ x ≤ 3/2. -/
theorem exists_good_height : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q.Prime → χ ≠ 1 →
    ∀ j : ℝ, 2 ≤ j → ∃ U : ℝ, j ≤ U ∧ U ≤ j + 1 ∧
      GoodHeight χ U ∧ GoodHeight χ (-U) ∧ GoodHeight χ⁻¹ U ∧ GoodHeight χ⁻¹ (-U) ∧
      ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
        ‖logDeriv (LFunction χ) (x + U * I)‖ ≤ C * Real.log (q * (j + 6)) ^ 2 ∧
        ‖logDeriv (LFunction χ) (x - U * I)‖ ≤ C * Real.log (q * (j + 6)) ^ 2 := by
  -- the constant
  set C : ℝ := 2 * pfC + 2 * 100 * A0 * countC + 2 * 20 with hC
  have hA0 := one_le_A0
  have hpf := pfC_pos
  have hcc := countC_pos
  have hAc : 0 ≤ A0 * countC := by positivity
  have hCge : pfC + 100 * A0 * countC + 20 ≤ C := by rw [hC]; linarith
  refine ⟨C, by rw [hC]; positivity, ?_⟩
  intro q _ χ hq hχ j hj
  have hq1 := hq.one_lt
  have hprim := isPrimitive_of_prime hq hχ
  have hprim' : (χ⁻¹).IsPrimitive := by rw [isPrimitive_def, conductor_inv]; exact hprim
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  set L : ℝ := Real.log (q * (j + 6)) with hL
  have hL1 : 1 ≤ L := one_le_log_qj hq1 (by linarith)
  have hL0 : 0 < L := by linarith
  -- the set to avoid and its size
  set S := avoidSet hχ j with hS
  have hcardS : (S.card : ℝ) ≤ 24 * A0 * L := by
    have := card_avoidSet_le hq1 hprim j
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ j)] at this
  obtain ⟨U, hjU, hUj, hU⟩ := exists_avoid_finset S j
  set δ : ℝ := 1 / (4 * ((S.card : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδinv : 1 / δ ≤ 100 * A0 * L := by
    rw [hδ, one_div_one_div]
    have : (1 : ℝ) ≤ A0 * L := by nlinarith
    nlinarith
  have hU0 : 0 < U := by linarith
  -- good heights
  have hgood : ∀ (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      (∀ ρ, ρ ∈ ordSet ψ j → ρ.im ∈ S) → (∀ ρ, ρ ∈ ordSet ψ (-j) → -ρ.im ∈ S) →
      GoodHeight ψ U ∧ GoodHeight ψ (-U) := by
    intro ψ hψ hpos hneg
    constructor
    · refine ⟨hU0.ne', fun ρ h0 him => ?_⟩
      have hz : IsZero ψ ρ := isZero_of_im_ne_zero hq1 hψ h0 (by rw [him]; exact hU0.ne')
      have hmem : ρ ∈ ordSet ψ j := ⟨hz, by rw [him]; linarith, by rw [him]; linarith⟩
      have := hU _ (hpos ρ hmem)
      rw [him, sub_self, abs_zero] at this
      linarith
    · refine ⟨by linarith, fun ρ h0 him => ?_⟩
      have hz : IsZero ψ ρ := isZero_of_im_ne_zero hq1 hψ h0 (by rw [him]; linarith)
      have hmem : ρ ∈ ordSet ψ (-j) := ⟨hz, by rw [him]; linarith, by rw [him]; linarith⟩
      have := hU _ (hneg ρ hmem)
      rw [him, neg_neg, sub_self, abs_zero] at this
      linarith
  obtain ⟨hg1, hg2⟩ := hgood χ hprim (fun ρ h => mem_avoidSet_of_pos hχ j h)
    (fun ρ h => mem_avoidSet_of_neg hχ j h)
  obtain ⟨hg3, hg4⟩ := hgood χ⁻¹ hprim' (fun ρ h => mem_avoidSet_of_pos_inv hχ j h)
    (fun ρ h => mem_avoidSet_of_neg_inv hχ j h)
  refine ⟨U, hjU, hUj, hg1, hg2, hg3, hg4, ?_⟩
  -- the log-factor comparisons
  have hlogU : Real.log (q * (|U| + 3)) ≤ L := by
    apply Real.log_le_log (by positivity)
    rw [abs_of_pos hU0]; nlinarith
  have hlogU' : Real.log (q * (|-U| + 3)) ≤ L := by rwa [abs_neg]
  -- the right half: direct partial fractions at height t for L(·,ψ)
  have hright : ∀ (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (t : ℝ) (s : ℂ),
      ‖s - (2 + t * I)‖ ≤ 3 / 2 → s.im = t → LFunction ψ s ≠ 0 →
      (∀ ρ ∈ nearZeros ψ t, δ ≤ |t - ρ.im|) →
      Real.log (q * (|t| + 3)) ≤ L →
      ‖logDeriv (LFunction ψ) s‖ ≤ (pfC + 100 * A0 * countC) * L ^ 2 := by
    intro ψ hψ t s hs hsim hLs havoid hlog
    have hψ1 := Zeta23.ThmE.ne_one_of_primitive hq1 hψ
    have hpf := logDeriv_partial_fractions hq1 hψ t hs hLs
    have hcnt := sum_mult_nearZeros_le hq1 hψ t
    have hsum := sum_partial_fractions_le (Z := (nearZeros_finite hψ1 t).toFinset) (m := mult ψ)
      (s := s) hδpos (fun ρ hρ => by
        rw [hsim]; exact havoid ρ ((nearZeros_finite hψ1 t).mem_toFinset.mp hρ))
    have hlogt0 : 0 ≤ Real.log (q * (|t| + 3)) := Real.log_nonneg (by nlinarith [abs_nonneg t])
    have hsum' : ‖∑ ρ ∈ (nearZeros_finite hψ1 t).toFinset, (mult ψ ρ : ℂ) / (s - ρ)‖ ≤
        countC * L * (100 * A0 * L) := by
      refine hsum.trans ?_
      rw [div_eq_mul_one_div]
      have h1 : ∑ ρ ∈ (nearZeros_finite hψ1 t).toFinset, (mult ψ ρ : ℝ) ≤ countC * L :=
        hcnt.trans (by gcongr)
      have h2 : 0 ≤ ∑ ρ ∈ (nearZeros_finite hψ1 t).toFinset, (mult ψ ρ : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      exact mul_le_mul h1 hδinv (by positivity) (by positivity)
    calc ‖logDeriv (LFunction ψ) s‖
        = ‖(logDeriv (LFunction ψ) s - ∑ ρ ∈ (nearZeros_finite hψ1 t).toFinset,
            (mult ψ ρ : ℂ) / (s - ρ)) + ∑ ρ ∈ (nearZeros_finite hψ1 t).toFinset,
            (mult ψ ρ : ℂ) / (s - ρ)‖ := by congr 1; ring
      _ ≤ pfC * Real.log (q * (|t| + 3)) + countC * L * (100 * A0 * L) :=
          (norm_add_le _ _).trans (add_le_add hpf hsum')
      _ ≤ pfC * L + countC * L * (100 * A0 * L) := by gcongr
      _ ≤ (pfC + 100 * A0 * countC) * L ^ 2 := by
          have h1 : pfC * L ≤ pfC * L ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr hL1)])
              pfC_pos.le
          have h2 : countC * L * (100 * A0 * L) = 100 * A0 * countC * L ^ 2 := by ring
          linarith
  -- the avoidance facts for the four configurations
  have hav1 : ∀ ρ ∈ nearZeros χ U, δ ≤ |U - ρ.im| := by
    intro ρ hρ
    obtain ⟨-, him⟩ := re_sub_two_le_of_mem_nearZeros hρ
    have hz := isZero_of_mem_nearZeros hχ hρ
    have hmem : ρ ∈ ordSet χ j := ⟨hz, by linarith [abs_le.mp him], by linarith [abs_le.mp him]⟩
    exact hU _ (mem_avoidSet_of_pos hχ j hmem)
  have hav2 : ∀ ρ ∈ nearZeros χ (-U), δ ≤ |-U - ρ.im| := by
    intro ρ hρ
    obtain ⟨-, him⟩ := re_sub_two_le_of_mem_nearZeros hρ
    have hz := isZero_of_mem_nearZeros hχ hρ
    have hmem : ρ ∈ ordSet χ (-j) :=
      ⟨hz, by linarith [abs_le.mp him], by linarith [abs_le.mp him]⟩
    have := hU _ (mem_avoidSet_of_neg hχ j hmem)
    rwa [show U - -ρ.im = -(-U - ρ.im) by ring, abs_neg] at this
  have hav3 : ∀ ρ ∈ nearZeros χ⁻¹ (-U), δ ≤ |-U - ρ.im| := by
    intro ρ hρ
    obtain ⟨-, him⟩ := re_sub_two_le_of_mem_nearZeros hρ
    have hz := isZero_of_mem_nearZeros hχ' hρ
    have hmem : ρ ∈ ordSet χ⁻¹ (-j) :=
      ⟨hz, by linarith [abs_le.mp him], by linarith [abs_le.mp him]⟩
    have := hU _ (mem_avoidSet_of_neg_inv hχ j hmem)
    rwa [show U - -ρ.im = -(-U - ρ.im) by ring, abs_neg] at this
  have hav4 : ∀ ρ ∈ nearZeros χ⁻¹ U, δ ≤ |U - ρ.im| := by
    intro ρ hρ
    obtain ⟨-, him⟩ := re_sub_two_le_of_mem_nearZeros hρ
    have hz := isZero_of_mem_nearZeros hχ' hρ
    have hmem : ρ ∈ ordSet χ⁻¹ j := ⟨hz, by linarith [abs_le.mp him], by linarith [abs_le.mp him]⟩
    exact hU _ (mem_avoidSet_of_pos_inv hχ j hmem)
  -- the ℓ bound on the two segments
  have hell : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 → |s.im| = U →
      ‖ell (kappa χ) q s‖ ≤ 20 * L := by
    intro s h1 h2 h3
    have hb := norm_ell_le (kappa_le_one χ) hq1.le (by linarith : -1 ≤ s.re) (by linarith) (by
      rw [h3]; linarith)
    have hlq : Real.log q ≤ L := Real.log_le_log hq0 (by nlinarith)
    have hlu : Real.log (|s.im| + 4) ≤ L := by
      rw [h3]; apply Real.log_le_log (by linarith); nlinarith
    linarith
  -- nonvanishing at the good heights
  have hne : ∀ (ψ : DirichletCharacter ℂ q) (V : ℝ), GoodHeight ψ V → ∀ s : ℂ, s.im = V →
      LFunction ψ s ≠ 0 := fun ψ V hV s hs h0 => hV.2 s h0 hs
  intro x hx1 hx2
  have hx1' : -1 / 2 ≤ x := hx1
  constructor
  · -- s = x + iU
    set s : ℂ := x + U * I with hs
    have hsre : s.re = x := by simp [hs]
    have hsim : s.im = U := by simp [hs]
    have hLs : LFunction χ s ≠ 0 := hne χ U hg1 s hsim
    rcases le_or_gt (1 / 2) x with hhalf | hhalf
    · -- direct
      have hdist : ‖s - (2 + U * I)‖ ≤ 3 / 2 := by
        have : s - (2 + U * I) = ((x - 2 : ℝ) : ℂ) := by rw [hs]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
      have := hright χ hprim U s hdist hsim hLs hav1 hlogU
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
    · -- reflect
      rw [logDeriv_eq_neg_logDeriv_one_sub hq1 hprim (by rw [hsim]; exact hU0.ne') hLs]
      have h1s : (1 - s).im = -U := by simp [hs]
      have hL1s : LFunction χ⁻¹ (1 - s) ≠ 0 := hne χ⁻¹ (-U) hg4 (1 - s) h1s
      have hdist : ‖(1 - s) - (2 + (-U : ℝ) * I)‖ ≤ 3 / 2 := by
        have : (1 - s) - (2 + (-U : ℝ) * I) = ((-1 - x : ℝ) : ℂ) := by rw [hs]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
      have hr := hright χ⁻¹ hprim' (-U) (1 - s) hdist h1s hL1s hav3 hlogU'
      have he := hell s (by rw [hsre]; exact hx1') (by rw [hsre]; exact hx2)
        (by rw [hsim, abs_of_pos hU0])
      calc ‖-logDeriv (LFunction χ⁻¹) (1 - s) - ell (kappa χ) q s‖
          ≤ ‖-logDeriv (LFunction χ⁻¹) (1 - s)‖ + ‖ell (kappa χ) q s‖ := norm_sub_le _ _
        _ = ‖logDeriv (LFunction χ⁻¹) (1 - s)‖ + ‖ell (kappa χ) q s‖ := by rw [norm_neg]
        _ ≤ (pfC + 100 * A0 * countC) * L ^ 2 + 20 * L := add_le_add hr he
        _ ≤ C * L ^ 2 := by
            have h20 : 20 * L ≤ 20 * L ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr hL1)])
                (by norm_num)
            have h3 : (pfC + 100 * A0 * countC + 20) * L ^ 2 ≤ C * L ^ 2 :=
              mul_le_mul_of_nonneg_right hCge (sq_nonneg L)
            linarith
  · -- s = x − iU
    set s : ℂ := x - U * I with hs
    have hsre : s.re = x := by simp [hs]
    have hsim : s.im = -U := by simp [hs]
    have hLs : LFunction χ s ≠ 0 := hne χ (-U) hg2 s hsim
    rcases le_or_gt (1 / 2) x with hhalf | hhalf
    · have hdist : ‖s - (2 + (-U : ℝ) * I)‖ ≤ 3 / 2 := by
        have : s - (2 + (-U : ℝ) * I) = ((x - 2 : ℝ) : ℂ) := by rw [hs]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
      have := hright χ hprim (-U) s hdist hsim hLs hav2 hlogU'
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
    · rw [logDeriv_eq_neg_logDeriv_one_sub hq1 hprim (by rw [hsim]; linarith) hLs]
      have h1s : (1 - s).im = U := by simp [hs]
      have hL1s : LFunction χ⁻¹ (1 - s) ≠ 0 := hne χ⁻¹ U hg3 (1 - s) h1s
      have hdist : ‖(1 - s) - (2 + U * I)‖ ≤ 3 / 2 := by
        have : (1 - s) - (2 + U * I) = ((-1 - x : ℝ) : ℂ) := by rw [hs]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
      have hr := hright χ⁻¹ hprim' U (1 - s) hdist h1s hL1s hav4 hlogU
      have he := hell s (by rw [hsre]; exact hx1') (by rw [hsre]; exact hx2)
        (by rw [hsim, abs_neg, abs_of_pos hU0])
      calc ‖-logDeriv (LFunction χ⁻¹) (1 - s) - ell (kappa χ) q s‖
          ≤ ‖-logDeriv (LFunction χ⁻¹) (1 - s)‖ + ‖ell (kappa χ) q s‖ := norm_sub_le _ _
        _ = ‖logDeriv (LFunction χ⁻¹) (1 - s)‖ + ‖ell (kappa χ) q s‖ := by rw [norm_neg]
        _ ≤ (pfC + 100 * A0 * countC) * L ^ 2 + 20 * L := add_le_add hr he
        _ ≤ C * L ^ 2 := by
            have h20 : 20 * L ≤ 20 * L ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr hL1)])
                (by norm_num)
            have h3 : (pfC + 100 * A0 * countC + 20) * L ^ 2 ≤ C * L ^ 2 :=
              mul_le_mul_of_nonneg_right hCge (sq_nonneg L)
            linarith

end ZetaGap.Paper1
