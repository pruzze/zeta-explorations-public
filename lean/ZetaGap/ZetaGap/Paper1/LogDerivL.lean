/-
  ZetaGap/Paper1/LogDerivL.lean -- the partial-fraction bound for L'/L near the
  critical strip (the paper's citation of Davenport ch. 16 at lines 433-434:
  "for −1 ≤ Re s ≤ 2 and |t| ≥ 2, (L'/L)(s,χ) = Σ_{|γ−t|≤1}(s−ρ)^{-1} + O(log q|t|)"),
  proved here for 1/2 ≤ Re s ≤ 7/2 (the disc |s − (2+it)| ≤ 3/2) with the zeros
  within distance 1.596 of 2 + it, together with the count of those zeros; the
  left half −1 ≤ Re s < 1/2 is reached through the functional equation
  ((eq:FEdiff), ContourDefs.lean) in `GoodHeights.lean`.

  Route: Landau's lemma (`LandauLemma.lean`) applied to
    G(z) = L(2 + it + 1.9 z, χ) / L(2 + it, χ),
  on the discs r₀ = 0.79 < r = 0.84 < R = 0.95 < 1 (the same rescaling as the
  vendored `Zeta23.ThmE.localCountChi_uniform_proof`): on |z| ≤ R the argument has
  real part ≥ 0.195, where the vendored growth bound |L(s,χ)| ≤ 8q(|Im s|+3)
  (`LFunction_growth_right_uniform`) applies, and |L(2+it,χ)| ≥ 1/3
  (`LFunction_lower_bound_two`), so log B ≤ 4 log(q(|t|+3)). No Gamma-function
  bound and no Hadamard product is needed.
-/
import ZetaGap.Paper1.LandauLemma
import ZetaGap.Paper1.ContourDefs
import ZetaGap.Paper1.Statement
import ZetaGap.Upstream.ThmE.LocalCountChi

open DirichletCharacter Complex Set Metric

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## The zeros near 2 + it -/

/-- The zeros of L(·,χ) within distance 1.596 of 2 + it. -/
def nearZeros (χ : DirichletCharacter ℂ q) (t : ℝ) : Set ℂ :=
  {ρ | LFunction χ ρ = 0 ∧ ‖ρ - (2 + t * I)‖ ≤ 1.596}

theorem re_sub_two_le_of_mem_nearZeros {χ : DirichletCharacter ℂ q} {t : ℝ} {ρ : ℂ}
    (h : ρ ∈ nearZeros χ t) : |ρ.re - 2| ≤ 1.596 ∧ |ρ.im - t| ≤ 1.596 := by
  have h1 := h.2
  have hre : (ρ - (2 + t * I)).re = ρ.re - 2 := by simp
  have him : (ρ - (2 + t * I)).im = ρ.im - t := by simp
  constructor
  · rw [← hre]; exact (Complex.abs_re_le_norm _).trans h1
  · rw [← him]; exact (Complex.abs_im_le_norm _).trans h1

theorem isZero_of_mem_nearZeros {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {t : ℝ} {ρ : ℂ}
    (h : ρ ∈ nearZeros χ t) : IsZero χ ρ := by
  obtain ⟨hre, -⟩ := re_sub_two_le_of_mem_nearZeros h
  rw [abs_le] at hre
  refine ⟨h.1, by linarith, ?_⟩
  by_contra h1
  exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (not_lt.mp h1) h.1

theorem nearZeros_subset {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    nearZeros χ t ⊆ zerosUpTo χ (|t| + 2) := by
  intro ρ hρ
  refine ⟨isZero_of_mem_nearZeros hχ hρ, ?_⟩
  obtain ⟨-, him⟩ := re_sub_two_le_of_mem_nearZeros hρ
  calc |ρ.im| = |(ρ.im - t) + t| := by ring_nf
    _ ≤ |ρ.im - t| + |t| := abs_add_le _ _
    _ ≤ |t| + 2 := by linarith

theorem nearZeros_finite {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    (nearZeros χ t).Finite :=
  (zerosUpTo_finite hχ _).subset (nearZeros_subset hχ t)

/-! ## The rescaled function -/

/-- G(z) = L(2 + it + 1.9 z, χ) / L(2 + it, χ) (the vendored `gfunL`). -/
noncomputable def Gt (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ → ℂ :=
  Zeta23.ThmE.gfunL χ (2 + t * I) ((1.9 : ℝ) : ℂ) (LFunction χ (2 + t * I))⁻¹

/-- φ(ρ) = (ρ − (2+it))/1.9, the inverse of z ↦ 2 + it + 1.9 z. -/
noncomputable def phiT (t : ℝ) (ρ : ℂ) : ℂ := (ρ - (2 + t * I)) / ((1.9 : ℝ) : ℂ)

theorem kappa19_ne_zero : ((1.9 : ℝ) : ℂ) ≠ 0 := by
  rw [Ne, Complex.ofReal_eq_zero]; norm_num

theorem norm_kappa19 : ‖((1.9 : ℝ) : ℂ)‖ = 1.9 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

theorem phiT_inv (t : ℝ) (ρ : ℂ) : 2 + t * I + ((1.9 : ℝ) : ℂ) * phiT t ρ = ρ := by
  unfold phiT; rw [mul_div_cancel₀ _ kappa19_ne_zero]; ring

theorem phiT_injective (t : ℝ) : Function.Injective (phiT t) := by
  intro a b h
  have := congrArg (fun w => 2 + t * I + ((1.9 : ℝ) : ℂ) * w) h
  simpa only [phiT_inv] using this

theorem norm_phiT (t : ℝ) (ρ : ℂ) : ‖phiT t ρ‖ = ‖ρ - (2 + t * I)‖ / 1.9 := by
  unfold phiT; rw [norm_div, norm_kappa19]

theorem Gt_apply (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) :
    Gt χ t z = LFunction χ (2 + t * I + ((1.9 : ℝ) : ℂ) * z) * (LFunction χ (2 + t * I))⁻¹ := rfl

theorem LFunction_two_add_ne_zero (χ : DirichletCharacter ℂ q) (t : ℝ) :
    LFunction χ (2 + t * I) ≠ 0 :=
  Zeta23.ThmE.LFunction_ne_zero_of_two_le_re (by simp)

theorem Gt_analyticOnNhd {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    AnalyticOnNhd ℂ (Gt χ t) (closedBall 0 1) :=
  fun z _ => Zeta23.ThmE.gfunL_analyticAt hχ _ _ _ z

theorem Gt_zero (χ : DirichletCharacter ℂ q) (t : ℝ) : Gt χ t 0 = 1 := by
  rw [Gt_apply, mul_zero, add_zero]
  exact mul_inv_cancel₀ (LFunction_two_add_ne_zero χ t)

theorem Gt_finite {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    (SetOfZeros 1 (Gt χ t)).Finite := by
  have h := Zeta23.RvM.finite_zeros_closedBall (f := Gt χ t) (R := 1.05) (r := 1) (by norm_num)
    (fun z _ => Zeta23.ThmE.gfunL_analyticAt hχ _ _ _ z) (z₀ := 0) (by simp; norm_num)
    (by rw [Gt_zero]; exact one_ne_zero)
  exact h.subset (by intro z hz; exact hz)

/-- |G(z)| ≤ 24 q (|t| + 5) on |z| ≤ 0.95. -/
theorem Gt_bound {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 0.95) :
    ‖Gt χ t z‖ ≤ 24 * q * (|t| + 5) := by
  rw [Gt_apply, norm_mul]
  set s : ℂ := 2 + t * I + ((1.9 : ℝ) : ℂ) * z with hs
  have hzre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hzim := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  have hsre : s.re = 2 + 1.9 * z.re := by simp [hs]
  have hsim : s.im = t + 1.9 * z.im := by simp [hs]
  have h1 : (0.15 : ℝ) ≤ s.re := by rw [hsre]; nlinarith
  have h3 := Zeta23.ThmE.LFunction_growth_right_uniform hχ h1
  have hbase : |s.im| + 3 ≤ |t| + 5 := by
    rw [hsim]
    have h4 := abs_add_le t (1.9 * z.im)
    have h5 : |1.9 * z.im| ≤ 1.9 * 0.95 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1.9)]
      have : |z.im| ≤ 0.95 := abs_le.mpr ⟨hzim.1, hzim.2⟩
      nlinarith
    linarith
  have hLc₀ : (1/3 : ℝ) ≤ ‖LFunction χ (2 + t * I)‖ :=
    Zeta23.ThmE.LFunction_lower_bound_two (by simp)
  have hnu : ‖(LFunction χ (2 + t * I))⁻¹‖ ≤ 3 := by
    rw [norm_inv]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  calc ‖LFunction χ s‖ * ‖(LFunction χ (2 + t * I))⁻¹‖
      ≤ (8 * q * (|s.im| + 3)) * 3 := by
        apply mul_le_mul h3 hnu (norm_nonneg _) (by positivity)
    _ ≤ (8 * q * (|t| + 5)) * 3 := by gcongr
    _ = 24 * q * (|t| + 5) := by ring

omit [NeZero q] in
/-- log(24 q (|t|+5)) ≤ 4 log(q(|t|+3)) for q ≥ 2. -/
theorem log_B_le (hq : 1 < q) (t : ℝ) :
    Real.log (24 * q * (|t| + 5)) ≤ 4 * Real.log (q * (|t| + 3)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hat : 0 ≤ |t| := abs_nonneg t
  have hx : (6 : ℝ) ≤ q * (|t| + 3) := by nlinarith
  have h4 : 4 * Real.log (q * (|t| + 3)) = Real.log ((q * (|t| + 3)) ^ 4) := by
    rw [Real.log_pow]; push_cast; ring
  rw [h4]
  apply Real.log_le_log (by positivity)
  have h1 : (216 : ℝ) ≤ (q * (|t| + 3)) ^ 3 := by
    calc (216 : ℝ) = 6 ^ 3 := by norm_num
      _ ≤ (q * (|t| + 3)) ^ 3 := by gcongr
  have h2 : 24 * (|t| + 5) ≤ 216 * (|t| + 3) := by linarith
  calc 24 * (q : ℝ) * (|t| + 5) = q * (24 * (|t| + 5)) := by ring
    _ ≤ q * (216 * (|t| + 3)) := by gcongr
    _ = 216 * (q * (|t| + 3)) := by ring
    _ ≤ (q * (|t| + 3)) ^ 3 * (q * (|t| + 3)) := by gcongr
    _ = (q * (|t| + 3)) ^ 4 := by ring

/-- The zero set of G in the closed disc of radius 0.84 is the image of the near zeros. -/
theorem Gt_zeros_eq {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    (finiteSetOfZeros_mono (by norm_num : (0.84 : ℝ) < 1) (Gt_finite hχ t)).toFinset =
      Finset.image (phiT t) (nearZeros_finite hχ t).toFinset := by
  ext ζ
  rw [Set.Finite.mem_toFinset, Finset.mem_image]
  constructor
  · rintro ⟨hζ, hG⟩
    refine ⟨2 + t * I + ((1.9 : ℝ) : ℂ) * ζ, ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      refine ⟨?_, ?_⟩
      · rw [Gt_apply] at hG
        exact (mul_eq_zero.mp hG).resolve_right (inv_ne_zero (LFunction_two_add_ne_zero χ t))
      · rw [add_sub_cancel_left, norm_mul, norm_kappa19]; nlinarith
    · unfold phiT; rw [add_sub_cancel_left]; exact mul_div_cancel_left₀ ζ kappa19_ne_zero
  · rintro ⟨ρ, hρ, rfl⟩
    rw [Set.Finite.mem_toFinset] at hρ
    refine ⟨?_, ?_⟩
    · show ‖phiT t ρ‖ ≤ 0.84
      rw [norm_phiT, div_le_iff₀ (by norm_num)]
      exact hρ.2.trans (by norm_num)
    · show Gt χ t (phiT t ρ) = 0
      rw [Gt_apply, phiT_inv, hρ.1, zero_mul]

theorem analyticOrderNatAt_Gt {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) (ρ : ℂ) :
    analyticOrderNatAt (Gt χ t) (phiT t ρ) = mult χ ρ := by
  unfold Gt
  rw [Zeta23.ThmE.analyticOrderNatAt_gfunL hχ kappa19_ne_zero
    (inv_ne_zero (LFunction_two_add_ne_zero χ t)), phiT_inv]
  rfl

/-! ## The two consequences of Landau's lemma -/

/-- The absolute constant of the partial-fraction bound. -/
noncomputable def pfC : ℝ := 4 * landauC 0.79 0.84 0.95 / 1.9

/-- The absolute constant of the local zero count. -/
noncomputable def countC : ℝ := 4 / Real.log (0.95 / 0.84)

theorem pfC_pos : 0 < pfC := by
  unfold pfC
  have := landauC_pos (r₀ := 0.79) (r := 0.84) (R := 0.95) (by norm_num) (by norm_num) (by norm_num)
  positivity

theorem countC_pos : 0 < countC := by
  unfold countC
  have : 0 < Real.log (0.95 / 0.84) := Real.log_pos (by norm_num)
  positivity

/-- **The partial-fraction bound for L'/L** (Davenport ch. 16, lines 433-434, on the
    disc |s − (2+it)| ≤ 3/2): for primitive χ mod q > 1, every t and every s in the
    disc with L(s,χ) ≠ 0,
      |(L'/L)(s,χ) − Σ_{ρ ∈ nearZeros} m_ρ/(s−ρ)| ≤ pfC · log(q(|t|+3)),
    the sum over the zeros of L(·,χ) within distance 1.596 of 2+it, with multiplicity. -/
theorem logDeriv_partial_fractions (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (t : ℝ) {s : ℂ} (hs : ‖s - (2 + t * I)‖ ≤ 3 / 2)
    (hLs : LFunction χ s ≠ 0) :
    ‖logDeriv (LFunction χ) s -
        ∑ ρ ∈ (nearZeros_finite (Zeta23.ThmE.ne_one_of_primitive hq hprim) t).toFinset,
          (mult χ ρ : ℂ) / (s - ρ)‖ ≤ pfC * Real.log (q * (|t| + 3)) := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  set c₀ : ℂ := 2 + t * I with hc₀
  set κ : ℂ := ((1.9 : ℝ) : ℂ) with hκ
  set z : ℂ := phiT t s with hz
  have hzn : ‖z‖ ≤ 0.79 := by
    rw [hz, norm_phiT, div_le_iff₀ (by norm_num)]; linarith
  have hsz : c₀ + κ * z = s := phiT_inv t s
  have hGz : Gt χ t z ≠ 0 := by
    rw [Gt_apply, hsz]
    exact mul_ne_zero hLs (inv_ne_zero (LFunction_two_add_ne_zero χ t))
  have hB : 1 < 24 * (q : ℝ) * (|t| + 5) := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [abs_nonneg t]
  have hL := landau_logDeriv (r₀ := 0.79) (r := 0.84) (R := 0.95) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Gt_analyticOnNhd hχ t) (Gt_zero χ t) (Gt_finite hχ t) hB
    (fun w hw => Gt_bound hχ t hw) hzn hGz
  rw [Gt_zeros_eq hχ t, Finset.sum_image (fun a _ b _ h => phiT_injective t h)] at hL
  -- logDeriv G z = κ · logDeriv L s
  have hlogG : logDeriv (Gt χ t) z = logDeriv (LFunction χ) s * κ := by
    have hG : Gt χ t = fun w => (LFunction χ ∘ fun w => c₀ + κ * w) w * (LFunction χ c₀)⁻¹ := rfl
    have hd : DifferentiableAt ℂ (fun w : ℂ => c₀ + κ * w) z :=
      (differentiableAt_id.const_mul κ).const_add c₀
    rw [hG, logDeriv_mul_const z _ (inv_ne_zero (LFunction_two_add_ne_zero χ t)),
      logDeriv_comp ((differentiable_LFunction hχ) _) hd, hsz]
    congr 1
    have : HasDerivAt (fun w : ℂ => c₀ + κ * w) κ z := by
      simpa using ((hasDerivAt_id z).const_mul κ).const_add c₀
    rw [this.deriv]
  -- the sum transfers
  have hsum : ∑ ρ ∈ (nearZeros_finite hχ t).toFinset,
      (analyticOrderNatAt (Gt χ t) (phiT t ρ) : ℂ) / (z - phiT t ρ) =
      (∑ ρ ∈ (nearZeros_finite hχ t).toFinset, (mult χ ρ : ℂ) / (s - ρ)) * κ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [analyticOrderNatAt_Gt hχ t ρ]
    have : z - phiT t ρ = (s - ρ) / κ := by
      rw [hz]; unfold phiT; ring
    rw [this]
    have hκ0 : κ ≠ 0 := kappa19_ne_zero
    field_simp
  rw [hlogG, hsum, ← sub_mul, norm_mul, hκ, norm_kappa19] at hL
  have hlogB := log_B_le hq t
  have hpos := landauC_pos (r₀ := 0.79) (r := 0.84) (R := 0.95) (by norm_num) (by norm_num)
    (by norm_num)
  unfold pfC
  have h1 : ‖logDeriv (LFunction χ) s - ∑ ρ ∈ (nearZeros_finite hχ t).toFinset,
      (mult χ ρ : ℂ) / (s - ρ)‖ * 1.9 ≤ landauC 0.79 0.84 0.95 * (4 * Real.log (q * (|t| + 3))) :=
    hL.trans (by gcongr)
  have h2 := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1.9)
  rw [mul_div_cancel_right₀ _ (by norm_num : (1.9 : ℝ) ≠ 0)] at h2
  refine h2.trans (le_of_eq ?_)
  ring

/-- **The local zero count** (Jensen): Σ_{ρ ∈ nearZeros} m_ρ ≤ countC · log(q(|t|+3)) for
    primitive χ mod q > 1. -/
theorem sum_mult_nearZeros_le (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (t : ℝ) :
    ∑ ρ ∈ (nearZeros_finite (Zeta23.ThmE.ne_one_of_primitive hq hprim) t).toFinset,
        (mult χ ρ : ℝ) ≤ countC * Real.log (q * (|t| + 3)) := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hZ := ZerosBound (B := 24 * q * (|t| + 5)) (r := 0.84) (R := 0.95) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Gt_analyticOnNhd hχ t) (Gt_zero χ t)
    (Gt_finite hχ t) (fun w hw => Gt_bound hχ t hw)
  rw [Gt_zeros_eq hχ t, Finset.sum_image (fun a _ b _ h => phiT_injective t h)] at hZ
  have hcast : ((∑ ρ ∈ (nearZeros_finite hχ t).toFinset,
      analyticOrderNatAt (Gt χ t) (phiT t ρ) : ℕ) : ℝ) =
      ∑ ρ ∈ (nearZeros_finite hχ t).toFinset, (mult χ ρ : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun ρ _ => by rw [analyticOrderNatAt_Gt hχ t ρ]
  rw [hcast] at hZ
  refine hZ.trans ?_
  unfold countC
  have hlogB := log_B_le hq t
  have : 0 < Real.log (0.95 / 0.84) := Real.log_pos (by norm_num)
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right this]
  linarith

end ZetaGap.Paper1
