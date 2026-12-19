/-
  ZetaGap/Paper1/EFSummable.lean -- absolute convergence of Σ_ρ m_ρ w̃(ρ) over the
  strip zeros for an (H)-weight (Appendix B, lines 2521-2522: "the sum converging
  absolutely by (H) and N(t+1,χ) − N(t,χ) ≪ log(q(|t|+2))"), and the convergence
  of the partial sums over −U_j ≤ Im ρ ≤ U_j to the full sum.

  Route: group the zeros by the unit interval (k, k+1] of their ordinates; the
  count in each is ≤ A₀ log(q(|k|+3)) (the vendored uniform local count), and the
  (H)-majorant is ≤ K r^{|k|} there with r = e^{−1/(2σ₁²)} < 1.
-/
import ZetaGap.Paper1.EFSetup

open DirichletCharacter Complex Set MeasureTheory Filter Topology

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## The majorant on unit intervals -/

/-- hmaj(y) ≤ K₂ r^{|k|} for y ∈ (k, k+1], with r = e^{−1/(2σ₁²)} and
    K₂ = c e^{(h + 2X/σ₁²)²σ₁²} e^{3/(4σ₁²)}. -/
theorem hmaj_le_geom {h c X σ₁ : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    {y : ℝ} {k : ℤ} (hk1 : (k : ℝ) < y) (hk2 : y ≤ k + 1) :
    hmaj h c X σ₁ y ≤
      c * Real.exp ((h + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) * Real.exp (3 / (4 * σ₁ ^ 2)) *
        Real.exp (-(1 / (2 * σ₁ ^ 2))) ^ k.natAbs := by
  have hσ2 : 0 < σ₁ ^ 2 := by positivity
  refine (hmaj_le hh hc hX hσ y).trans ?_
  rw [mul_assoc (c * Real.exp _), ← Real.exp_natCast_mul, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  -- −y²/(4σ²) ≤ 3/(4σ²) − |k|/(2σ²): from y² ≥ 2|y| − 1 and |y| ≥ |k| − 1
  have hky : (k.natAbs : ℝ) - 1 ≤ |y| := by
    have habs : (k.natAbs : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    have h1 := abs_sub_abs_le_abs_sub (k : ℝ) y
    have hneg : (k : ℝ) - y < 0 := by linarith
    rw [abs_of_neg hneg] at h1
    linarith
  have hy2 : 2 * |y| - 1 ≤ y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  have e : 3 / (4 * σ₁ ^ 2) + (k.natAbs : ℝ) * -(1 / (2 * σ₁ ^ 2)) =
      (3 - 2 * (k.natAbs : ℝ)) / (4 * σ₁ ^ 2) := by field_simp; ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-- The geometric-type series Σ_{k∈ℤ} (|k| + 3) r^{|k|} converges for 0 ≤ r < 1. -/
theorem summable_int_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℤ => ((k.natAbs : ℝ) + 3) * r ^ k.natAbs := by
  have hnat : Summable fun n : ℕ => ((n : ℝ) + 3) * r ^ n := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
    have h2 := (summable_geometric_of_lt_one hr0 hr1).mul_left 3
    refine (h1.add h2).congr fun n => ?_
    show (n : ℝ) ^ 1 * r ^ n + 3 * r ^ n = ((n : ℝ) + 3) * r ^ n
    ring
  apply Summable.of_nat_of_neg_add_one
  · refine hnat.congr fun n => ?_
    simp
  · refine (hnat.comp_injective (add_left_injective 1)).congr fun n => ?_
    simp only [Function.comp, Int.natAbs_neg]
    have : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rw [this]

/-! ## The weighted count over the zeros -/

/-- The zero-sum weight: m_ρ · hmaj(Im ρ). -/
noncomputable def zw {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h c X σ₁ : ℝ) (ρ : ℂ) : ℝ :=
  (mult χ ρ : ℝ) * hmaj h c X σ₁ ρ.im

theorem zw_nonneg {χ : DirichletCharacter ℂ q} {h c X σ₁ : ℝ} (hc : 0 ≤ c) (ρ : ℂ) :
    0 ≤ zw χ h c X σ₁ ρ :=
  mul_nonneg (Nat.cast_nonneg _) (hmaj_nonneg hc _)

/-- The sum of m_ρ over the strip zeros with ordinate in (k, k+1] is ≤ A₀ log(q(|k|+3)). -/
theorem sum_mult_zerosIn_le (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    (k : ℤ) :
    ∑ ρ ∈ (zerosIn_finite (Zeta23.ThmE.ne_one_of_primitive hq hprim) k (k + 1)).toFinset,
      (mult χ ρ : ℝ) ≤ A0 * Real.log (q * ((k.natAbs : ℝ) + 3)) := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have h := A0_spec hq hprim (k : ℝ)
  unfold Zeta23.ThmE.NcountL at h
  rw [← zerosIn_eq, finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite hχ k (k + 1))] at h
  push_cast at h
  have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs] at h
  exact h

/-- **The weighted count is bounded on every finite set of strip zeros**: for the
    geometric majorant, Σ_{ρ∈u} m_ρ hmaj(Im ρ) ≤ Σ'_{k∈ℤ} A₀ K₂ log(q(|k|+3)) r^{|k|}. -/
theorem sum_zw_le (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    {h c X σ₁ : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    (u : Finset (zerosStrip χ)) :
    ∑ ρ ∈ u, zw χ h c X σ₁ ρ.1 ≤
      ∑' k : ℤ, A0 * (c * Real.exp ((h + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) *
        Real.exp (3 / (4 * σ₁ ^ 2))) * Real.log (q * ((k.natAbs : ℝ) + 3)) *
          Real.exp (-(1 / (2 * σ₁ ^ 2))) ^ k.natAbs := by
  classical
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  set K₂ : ℝ := c * Real.exp ((h + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) * Real.exp (3 / (4 * σ₁ ^ 2))
    with hK₂
  set r : ℝ := Real.exp (-(1 / (2 * σ₁ ^ 2))) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have : Real.exp (-(1 / (2 * σ₁ ^ 2))) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by linarith [show (0 : ℝ) < 1 / (2 * σ₁ ^ 2) by positivity])
    rwa [Real.exp_zero] at this
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  set g : ℤ → ℝ := fun k => A0 * K₂ * Real.log (q * ((k.natAbs : ℝ) + 3)) * r ^ k.natAbs with hg
  have hA0 : 0 ≤ A0 := by linarith [one_le_A0]
  have hg0 : ∀ k, 0 ≤ g k := by
    intro k
    have : 0 ≤ Real.log (q * ((k.natAbs : ℝ) + 3)) :=
      Real.log_nonneg (by nlinarith [(Nat.cast_nonneg k.natAbs : (0:ℝ) ≤ k.natAbs)])
    rw [hg]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA0 hK₂0) this) (pow_nonneg hr0 _)
  have hgsum : Summable g := by
    refine (summable_int_geom hr0 hr1).mul_left (A0 * K₂ * q) |>.of_nonneg_of_le hg0 fun k => ?_
    rw [hg]
    have hl : Real.log (q * ((k.natAbs : ℝ) + 3)) ≤ q * ((k.natAbs : ℝ) + 3) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < q * ((k.natAbs : ℝ) + 3))
      linarith
    have hA : 0 ≤ A0 * K₂ := mul_nonneg hA0 hK₂0
    calc A0 * K₂ * Real.log (q * ((k.natAbs : ℝ) + 3)) * r ^ k.natAbs
        ≤ A0 * K₂ * (q * ((k.natAbs : ℝ) + 3)) * r ^ k.natAbs := by gcongr
      _ = A0 * K₂ * q * (((k.natAbs : ℝ) + 3) * r ^ k.natAbs) := by ring
  -- the fibre map ρ ↦ ⌈Im ρ⌉ − 1
  set kk : zerosStrip χ → ℤ := fun ρ => ⌈ρ.1.im⌉ - 1 with hkk
  have hfib : ∀ ρ : zerosStrip χ, ((kk ρ : ℤ) : ℝ) < ρ.1.im ∧ ρ.1.im ≤ (kk ρ : ℤ) + 1 := by
    intro ρ
    have h1 := Int.le_ceil ρ.1.im
    have h2 := Int.ceil_lt_add_one ρ.1.im
    rw [hkk]; push_cast
    constructor <;> linarith
  have hsplit := Finset.sum_fiberwise_of_maps_to (s := u) (t := u.image kk) (g := kk)
    (fun ρ hρ => Finset.mem_image_of_mem kk hρ) (fun ρ => zw χ h c X σ₁ ρ.1)
  rw [← hsplit]
  -- each fibre
  have hfibre : ∀ k ∈ u.image kk, ∑ ρ ∈ u with kk ρ = k, zw χ h c X σ₁ ρ.1 ≤ g k := by
    intro k _
    -- the fibre maps injectively into the strip zeros with ordinate in (k, k+1]
    have hsub : (u.filter fun ρ => kk ρ = k).image Subtype.val ⊆
        (zerosIn_finite hχ k (k + 1)).toFinset := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨ρ, hρ, rfl⟩ := hz
      rw [Finset.mem_filter] at hρ
      rw [Set.Finite.mem_toFinset]
      obtain ⟨h1, h2⟩ := hfib ρ
      rw [hρ.2] at h1 h2
      exact ⟨ρ.2, h1, h2⟩
    calc ∑ ρ ∈ u with kk ρ = k, zw χ h c X σ₁ ρ.1
        ≤ ∑ ρ ∈ u with kk ρ = k, (mult χ ρ.1 : ℝ) * (K₂ * r ^ k.natAbs) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [Finset.mem_filter] at hρ
          obtain ⟨h1, h2⟩ := hfib ρ
          rw [hρ.2] at h1 h2
          unfold zw
          exact mul_le_mul_of_nonneg_left (hmaj_le_geom hh hc hX hσ h1 h2) (Nat.cast_nonneg _)
      _ = (∑ ρ ∈ u with kk ρ = k, (mult χ ρ.1 : ℝ)) * (K₂ * r ^ k.natAbs) := by
          rw [Finset.sum_mul]
      _ = (∑ z ∈ (u.filter fun ρ => kk ρ = k).image Subtype.val, (mult χ z : ℝ)) *
            (K₂ * r ^ k.natAbs) := by
          rw [Finset.sum_image (fun a _ b _ hab => Subtype.val_injective hab)]
      _ ≤ (∑ z ∈ (zerosIn_finite hχ k (k + 1)).toFinset, (mult χ z : ℝ)) *
            (K₂ * r ^ k.natAbs) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _)
            (by positivity)
      _ ≤ A0 * Real.log (q * ((k.natAbs : ℝ) + 3)) * (K₂ * r ^ k.natAbs) :=
          mul_le_mul_of_nonneg_right (sum_mult_zerosIn_le hq hprim k) (by positivity)
      _ = g k := by rw [hg]; ring
  calc ∑ k ∈ u.image kk, ∑ ρ ∈ u with kk ρ = k, zw χ h c X σ₁ ρ.1
      ≤ ∑ k ∈ u.image kk, g k := Finset.sum_le_sum hfibre
    _ ≤ ∑' k : ℤ, g k := hgsum.sum_le_tsum _ (fun k _ => hg0 k)

/-- **Absolute convergence of the zero sum** (lines 2521-2522). -/
theorem summable_zeroSum (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    {F : ℂ → ℂ} {h c X σ₁ : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2)) :
    Summable (fun ρ : zerosStrip χ => (mult χ ρ : ℂ) * Ft F ρ.1) := by
  have hzw : Summable (fun ρ : zerosStrip χ => zw χ h c X σ₁ ρ.1) :=
    summable_of_sum_le (fun ρ => zw_nonneg hc _) (sum_zw_le hq hprim hh hc hX hσ)
  refine hzw.of_norm_bounded fun ρ => ?_
  rw [norm_mul, Complex.norm_natCast]
  unfold zw
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have := norm_Ft_le hH (x := ρ.1.re) (by linarith [ρ.2.2.1]) (by linarith [ρ.2.2.2]) ρ.1.im
  rwa [Complex.re_add_im] at this

/-! ## The partial sums over the rectangles converge to the full sum -/

open Classical in
/-- The finite sum over −U ≤ Im ρ ≤ U as a sum over a finset of the subtype. -/
theorem sum_zerosRect_eq_sum_subtype {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (U : ℝ)
    (f : ℂ → ℂ) :
    ∑ ρ ∈ (zerosRect_finite hχ (-U) U).toFinset, f ρ =
      ∑ ρ ∈ (zerosRect_finite hχ (-U) U).toFinset.subtype (· ∈ zerosStrip χ), f ρ.1 := by
  classical
  rw [Finset.sum_subtype_of_mem]
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ
  exact hρ.1

open Classical in
/-- If U j ≥ j, the rectangle finsets exhaust the strip zeros. -/
theorem tendsto_rectFinset {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {U : ℕ → ℝ}
    (hU : ∀ j : ℕ, (j : ℝ) ≤ U j) :
    Tendsto (fun j : ℕ => (zerosRect_finite hχ (-U j) (U j)).toFinset.subtype (· ∈ zerosStrip χ))
      atTop atTop := by
  classical
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b.sup fun ρ => ⌈|ρ.1.im|⌉₊, fun j hj ρ hρ => ?_⟩
  have h1 : ⌈|ρ.1.im|⌉₊ ≤ j := le_trans (Finset.le_sup (f := fun ρ => ⌈|ρ.1.im|⌉₊) hρ) hj
  have h2 : |ρ.1.im| ≤ j := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have h3 := hU j
  rw [Finset.mem_subtype, Set.Finite.mem_toFinset]
  refine ⟨ρ.2, ?_, ?_⟩
  · linarith [neg_abs_le ρ.1.im]
  · linarith [le_abs_self ρ.1.im]

open Classical in
/-- The partial sums over the rectangles tend to the full zero sum. -/
theorem tendsto_sum_zerosRect {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {U : ℕ → ℝ}
    (hU : ∀ j : ℕ, (j : ℝ) ≤ U j) {f : ℂ → ℂ}
    (hs : Summable (fun ρ : zerosStrip χ => f ρ.1)) :
    Tendsto (fun j : ℕ => ∑ ρ ∈ (zerosRect_finite hχ (-U j) (U j)).toFinset, f ρ) atTop
      (𝓝 (∑' ρ : zerosStrip χ, f ρ.1)) := by
  classical
  have h := hs.hasSum
  have h' : Tendsto (fun s : Finset (zerosStrip χ) => ∑ ρ ∈ s, f ρ.1) atTop
      (𝓝 (∑' ρ : zerosStrip χ, f ρ.1)) := h
  have := h'.comp (tendsto_rectFinset hχ hU)
  refine this.congr fun j => ?_
  simp only [Function.comp]
  exact (sum_zerosRect_eq_sum_subtype hχ (U j) f).symm

end ZetaGap.Paper1
