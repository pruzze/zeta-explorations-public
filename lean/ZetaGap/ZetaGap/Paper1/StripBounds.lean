/-
  ZetaGap/Paper1/StripBounds.lean -- growth bounds on the closed strip
  −1/2 ≤ Re s ≤ 3/2 of Proposition 2.4 (milestone M4a), lines 437-439:
  "On the strip, L, L', X(1−s,χ̄) and ℓ are bounded by polynomials in q and
  |t|+2, M ≪_P y^{3/2}".

  The bounds are crude (exponential in |Im s|, which the Gaussian decay of w̃
  absorbs) and existential in the constants; they extend the bounds of
  DerivBound.lean (M3c) from −1/4 ≤ Re s ≤ 5/4 to the whole rectangle strip:

  * `norm_M_le2`: ‖M(s,χ)‖ ≤ Σ_{n≤y} |b(n)| √n for Re s ≥ −1/2;
  * `exists_norm_LFunction_strip_le'`: ‖L(z,χ)‖ ≤ C (|Im z|+4) e^{2|Im z|} for Re z ≥ −3/4;
  * `exists_norm_deriv_LFunction_le'`: ‖L'(s,χ)‖ ≤ C (|Im s|+5) e^{2|Im s|} for Re s ≥ −1/2;
  * `exists_norm_Xbar_le`: ‖X(1−s,χ̄)‖ ≤ C e^{2|Im s|} on the strip off |Im s| < 1
    (the Gamma quotient through the recurrence Γ_ℝ(z+2) = Γ_ℝ(z) z/(2π), so that
    the real Gamma values stay on the compact interval [1/4, 5/2]);
  * `continuousOn_ell`: ℓ_κ is continuous on −1 < Re s < 2 away from 0 and 1;
  * `exists_strip_bound`: all of the above in one constant, in the form
    ‖·‖ ≤ C e^{3|Im s|} for −1/2 ≤ Re s ≤ 3/2, |Im s| ≥ 1.
-/
import ZetaGap.Paper1.DerivBound
import ZetaGap.Paper1.ContourIdentity
import ZetaGap.Paper1.DigammaBound
import ZetaGap.Paper1.GoodHeights

open DirichletCharacter Complex Set Filter Topology

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## Gamma on a compact interval -/

/-- Γ is bounded by some G ≥ 1 on [1/4, 5/2]. -/
theorem exists_Gamma_bound' : ∃ G : ℝ, 1 ≤ G ∧
    ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 5 / 2 → Real.Gamma x ≤ G := by
  have hc : ContinuousOn Real.Gamma (Set.Icc (1 / 4) (5 / 2)) := by
    intro x hx
    have hx0 : (1 / 4 : ℝ) ≤ x := hx.1
    refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt.continuousWithinAt
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    intro h
    linarith
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max G 1, le_max_right _ _, fun x h1 h2 => ?_⟩
  have := hG x ⟨h1, h2⟩
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-! ## The mollifier on Re s ≥ −1/2 -/

/-- Σ_{1 ≤ n ≤ y} |b(n)| √n, the trivial bound for M on Re s ≥ −1/2 (the paper's
    M ≪_P y^{3/2}, line 439). -/
noncomputable def Mbd2 (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, |bcoef θ P q n| * Real.sqrt n

theorem Mbd2_nonneg (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : 0 ≤ Mbd2 θ P q :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- ‖M(s,χ)‖ ≤ Σ_{n≤y} |b(n)| √n for Re s ≥ −1/2. -/
theorem norm_M_le2 (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : -1 / 2 ≤ s.re) : ‖M θ P q χ s‖ ≤ Mbd2 θ P q := by
  unfold M Mbd2
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast_cpow_of_pos (by omega)]
  have h1 : ‖χ n‖ ≤ 1 := by
    have := DirichletCharacter.norm_le_one χ (n : ZMod q)
    simpa using this
  have h2 : (n : ℝ) ^ (-s).re ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hn1'
    rw [Complex.neg_re]; linarith
  calc |bcoef θ P q n| * ‖χ n‖ * (n : ℝ) ^ (-s).re ≤ |bcoef θ P q n| * 1 * Real.sqrt n := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (by positivity)
        positivity
    _ = |bcoef θ P q n| * Real.sqrt n := by ring

/-! ## L and L' on Re s ≥ −3/4 -/

/-- ‖X(z,χ)‖ ≤ ‖ε(χ)‖ q^{5/4} G² e^{π|Im z|/2} for −3/4 ≤ Re z ≤ 3/20, where G bounds Γ on
    [1/4, 5/2]. -/
theorem norm_Xbar_le' (hq : 1 < q) (χ : DirichletCharacter ℂ q) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 5 / 2 → Real.Gamma x ≤ G) {z : ℂ}
    (hz1 : -3 / 4 ≤ z.re) (hz2 : z.re ≤ 3 / 20) :
    ‖Xbar χ⁻¹ (1 - z)‖ ≤
      ‖rootNumber χ‖ * (q : ℝ) ^ (5 / 4 : ℝ) * G * (G * Real.exp (Real.pi * |z.im| / 2)) := by
  have hκ0 : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
  have hκ1 : (kappa χ : ℝ) ≤ 1 := by exact_mod_cast kappa_le_one χ
  unfold Xbar
  rw [inv_inv, kappa_inv, sub_sub_cancel, div_eq_mul_inv, norm_mul, norm_mul, norm_mul,
    Complex.norm_natCast_cpow_of_pos (by omega)]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have h1 : (q : ℝ) ^ (1 - z - 1 / 2).re ≤ (q : ℝ) ^ (5 / 4 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hq1
    rw [Complex.sub_re, Complex.sub_re, Complex.one_re]
    norm_num
    linarith
  have h2 : ‖Gammaℝ (1 - z + kappa χ)‖ ≤ G := by
    have hre : (1 - z + kappa χ).re = 1 - z.re + kappa χ := by
      rw [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
    refine (norm_Gammaℝ_le (by rw [hre]; linarith)).trans ?_
    rw [hre]
    exact hG _ (by linarith) (by linarith)
  have h3 : ‖(Gammaℝ (z + kappa χ))⁻¹‖ ≤ G * Real.exp (Real.pi * |z.im| / 2) := by
    have hre : (z + kappa χ).re = z.re + kappa χ := by
      rw [Complex.add_re, Complex.natCast_re]
    have him : (z + kappa χ).im = z.im := by
      rw [Complex.add_im, Complex.natCast_im, add_zero]
    refine (norm_inv_Gammaℝ_le (by rw [hre]; linarith)).trans ?_
    rw [hre, him]
    exact mul_le_mul_of_nonneg_right (hG _ (by linarith) (by linarith)) (Real.exp_pos _).le
  calc ‖rootNumber χ‖ * (q : ℝ) ^ (1 - z - 1 / 2).re * ‖Gammaℝ (1 - z + kappa χ)‖ *
        ‖(Gammaℝ (z + kappa χ))⁻¹‖
      ≤ ‖rootNumber χ‖ * (q : ℝ) ^ (5 / 4 : ℝ) * G * (G * Real.exp (Real.pi * |z.im| / 2)) := by
        gcongr

/-- **L on Re z ≥ −3/4**: ‖L(z,χ)‖ ≤ C (|Im z| + 4) e^{2|Im z|}, C = C(q,χ) ≥ 0, q > 1,
    χ primitive. -/
theorem exists_norm_LFunction_strip_le' (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -3 / 4 ≤ z.re →
      ‖LFunction χ z‖ ≤ C * (|z.im| + 4) * Real.exp (2 * |z.im|) := by
  obtain ⟨G, hG1, hG⟩ := exists_Gamma_bound'
  have hG0 : 0 ≤ G := by linarith
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  set E : ℝ := ‖rootNumber χ‖ with hE
  set C : ℝ := 8 * q + 8 * q * (E * (q : ℝ) ^ (5 / 4 : ℝ) * G * G) with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨C, hC0, fun z hz1 => ?_⟩
  have hexp1 : 1 ≤ Real.exp (2 * |z.im|) := Real.one_le_exp (by positivity)
  have hpos : 0 ≤ (|z.im| + 4) := by positivity
  rcases le_or_gt (3 / 20) z.re with hre | hre
  · calc ‖LFunction χ z‖ ≤ 8 * q * (|z.im| + 3) := norm_LFunction_le_right hχ hre
      _ ≤ 8 * q * (|z.im| + 4) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ C * (|z.im| + 4) * Real.exp (2 * |z.im|) := by
          apply mul_le_mul _ hexp1 zero_le_one (by positivity)
          apply mul_le_mul_of_nonneg_right _ hpos
          rw [hC]
          have : 0 ≤ 8 * q * (E * (q : ℝ) ^ (5 / 4 : ℝ) * G * G) := by positivity
          linarith
  · rw [LFunction_eq_Xbar_mul hq hprim (by linarith), norm_mul]
    have hX := norm_Xbar_le' hq χ hG0 hG hz1 hre.le
    have hL : ‖LFunction χ⁻¹ (1 - z)‖ ≤ 8 * q * (|z.im| + 3) := by
      have := norm_LFunction_le_right hχ' (s := 1 - z)
        (by rw [Complex.sub_re, Complex.one_re]; linarith)
      rwa [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at this
    have hexp2 : Real.exp (Real.pi * |z.im| / 2) ≤ Real.exp (2 * |z.im|) := by
      apply Real.exp_le_exp.mpr
      have := Real.pi_le_four
      nlinarith [abs_nonneg z.im]
    calc ‖Xbar χ⁻¹ (1 - z)‖ * ‖LFunction χ⁻¹ (1 - z)‖
        ≤ (E * (q : ℝ) ^ (5 / 4 : ℝ) * G * (G * Real.exp (Real.pi * |z.im| / 2))) *
            (8 * q * (|z.im| + 3)) := mul_le_mul hX hL (norm_nonneg _) (by positivity)
      _ ≤ (E * (q : ℝ) ^ (5 / 4 : ℝ) * G * (G * Real.exp (2 * |z.im|))) *
            (8 * q * (|z.im| + 4)) := by
          apply mul_le_mul _ (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 hG0) (by positivity)
      _ = (8 * q * (E * (q : ℝ) ^ (5 / 4 : ℝ) * G * G)) * (|z.im| + 4) *
            Real.exp (2 * |z.im|) := by ring
      _ ≤ C * (|z.im| + 4) * Real.exp (2 * |z.im|) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ hpos
          rw [hC]
          have : 0 ≤ 8 * (q : ℝ) := by positivity
          linarith

/-- **L' on Re s ≥ −1/2**: ‖L'(s,χ)‖ ≤ C (|Im s| + 5) e^{2|Im s|}, C = C(q,χ) ≥ 0 (Cauchy's
    estimate on the disc of radius 1/4, which stays in Re z ≥ −3/4). -/
theorem exists_norm_deriv_LFunction_le' (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re →
      ‖deriv (LFunction χ) s‖ ≤ C * (|s.im| + 5) * Real.exp (2 * |s.im|) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_LFunction_strip_le' hq hprim
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  refine ⟨4 * C * Real.exp (1 / 2), by positivity, fun s hs1 => ?_⟩
  have h := norm_deriv_le_of_circle (differentiable_LFunction hχ) s
    (B := C * Real.exp (1 / 2) * (|s.im| + 5) * Real.exp (2 * |s.im|)) fun z hz => by
      have hre := Complex.abs_re_le_norm (z - s)
      have him := Complex.abs_im_le_norm (z - s)
      rw [hz, Complex.sub_re] at hre
      rw [hz, Complex.sub_im] at him
      obtain ⟨hre1, hre2⟩ := abs_le.mp hre
      have hzim : |z.im| ≤ |s.im| + 1 / 4 := by
        have := abs_sub_abs_le_abs_sub z.im s.im
        linarith
      have hexp : Real.exp (2 * |z.im|) ≤ Real.exp (1 / 2) * Real.exp (2 * |s.im|) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      calc ‖LFunction χ z‖ ≤ C * (|z.im| + 4) * Real.exp (2 * |z.im|) :=
            hC z (by linarith)
        _ ≤ C * (|s.im| + 5) * (Real.exp (1 / 2) * Real.exp (2 * |s.im|)) := by
            apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
            apply mul_le_mul_of_nonneg_left _ hC0
            linarith
        _ = C * Real.exp (1 / 2) * (|s.im| + 5) * Real.exp (2 * |s.im|) := by ring
  calc ‖deriv (LFunction χ) s‖
      ≤ 4 * (C * Real.exp (1 / 2) * (|s.im| + 5) * Real.exp (2 * |s.im|)) := h
    _ = 4 * C * Real.exp (1 / 2) * (|s.im| + 5) * Real.exp (2 * |s.im|) := by ring

/-! ## X(1−s,χ̄) on the strip -/

/-- ‖z⁻¹‖ ≤ 1 when |Im z| ≥ 1. -/
theorem norm_inv_le_one_of_im {z : ℂ} (hz : 1 ≤ |z.im|) : ‖z⁻¹‖ ≤ 1 := by
  have h : 1 ≤ ‖z‖ := hz.trans (Complex.abs_im_le_norm z)
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h

/-- **X(1−s,χ̄) on the strip** (line 437-438, "X(1−s,χ̄) is bounded by polynomials in q and
    |t|+2" — here crudely by C e^{2|Im s|}): for q > 1 there is C ≥ 0 with
    ‖X(1−s,χ̄)‖ ≤ C e^{2|Im s|} for −1/2 ≤ Re s ≤ 3/2 and |Im s| ≥ 1 (primitivity is not
    needed: the bound is on the Gamma quotient alone). The Gamma quotient is
    moved by the recurrence Γ_ℝ(z+2) = Γ_ℝ(z) z/(2π) to arguments where the crude bounds
    of GammaBounds.lean apply with real Gamma values in [3/4, 9/4]. -/
theorem exists_norm_Xbar_le (hq : 1 < q) (χ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 → 1 ≤ |s.im| →
      ‖Xbar χ s‖ ≤ C * Real.exp (2 * |s.im|) := by
  obtain ⟨G, hG1, hG⟩ := exists_Gamma_bound'
  have hG0 : 0 ≤ G := by linarith
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hπ0 := Real.pi_pos
  refine ⟨‖rootNumber χ⁻¹‖ * q * (2 * Real.pi * G) * (2 * Real.pi * G), by positivity,
    fun s h1 h2 him => ?_⟩
  have hκ0 : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
  have hκ1 : (kappa χ : ℝ) ≤ 1 := by exact_mod_cast kappa_le_one χ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  -- the numerator through the recurrence
  set z : ℂ := s + kappa χ with hz
  have hzre : z.re = s.re + kappa χ := by simp [hz]
  have hzim : z.im = s.im := by simp [hz]
  have hz0 : z ≠ 0 := by
    intro h; rw [h, Complex.zero_im] at hzim; rw [← hzim, abs_zero] at him; norm_num at him
  have hnum : Gammaℝ z = Gammaℝ (z + 2) * (2 * Real.pi) * z⁻¹ := by
    rw [Gammaℝ_add_two hz0]; field_simp
  have hnum_le : ‖Gammaℝ z‖ ≤ G * (2 * Real.pi) := by
    rw [hnum, norm_mul, norm_mul]
    have hG2 : ‖Gammaℝ (z + 2)‖ ≤ G := by
      have hre : (z + 2).re = s.re + kappa χ + 2 := by simp [hz]
      refine (norm_Gammaℝ_le (by rw [hre]; linarith)).trans ?_
      rw [hre]
      exact hG _ (by linarith) (by linarith)
    have h2π : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hinv : ‖z⁻¹‖ ≤ 1 := norm_inv_le_one_of_im (by rw [hzim]; exact him)
    calc ‖Gammaℝ (z + 2)‖ * ‖(2 * Real.pi : ℂ)‖ * ‖z⁻¹‖ ≤ G * (2 * Real.pi) * 1 := by
          rw [h2π]; gcongr
      _ = G * (2 * Real.pi) := mul_one _
  -- the denominator through the recurrence
  set w : ℂ := 1 - s + kappa χ with hw
  have hwre : (w - 2).re = -1 - s.re + kappa χ := by simp [hw]; ring
  have hwim : (w - 2).im = -s.im := by simp [hw]
  have hw0 : w - 2 ≠ 0 := by
    intro h; rw [h, Complex.zero_im] at hwim
    have : s.im = 0 := by linarith
    rw [this, abs_zero] at him; norm_num at him
  have hden : (Gammaℝ w)⁻¹ = (Gammaℝ (w - 2))⁻¹ * (2 * Real.pi) * (w - 2)⁻¹ := by
    have := Gammaℝ_add_two hw0
    rw [sub_add_cancel] at this
    rw [this]
    field_simp
  have hden_le : ‖(Gammaℝ w)⁻¹‖ ≤ G * Real.exp (Real.pi * |s.im| / 2) * (2 * Real.pi) := by
    rw [hden, norm_mul, norm_mul]
    have hG2 : ‖(Gammaℝ (w - 2))⁻¹‖ ≤ G * Real.exp (Real.pi * |s.im| / 2) := by
      refine (norm_inv_Gammaℝ_le (by rw [hwre]; linarith)).trans ?_
      rw [hwre, hwim, abs_neg]
      exact mul_le_mul_of_nonneg_right (hG _ (by linarith) (by linarith)) (Real.exp_pos _).le
    have h2π : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hinv : ‖(w - 2)⁻¹‖ ≤ 1 := norm_inv_le_one_of_im (by rw [hwim, abs_neg]; exact him)
    calc ‖(Gammaℝ (w - 2))⁻¹‖ * ‖(2 * Real.pi : ℂ)‖ * ‖(w - 2)⁻¹‖
        ≤ G * Real.exp (Real.pi * |s.im| / 2) * (2 * Real.pi) * 1 := by rw [h2π]; gcongr
      _ = _ := mul_one _
  -- the power of q
  have hqpow : (q : ℝ) ^ (s - 1 / 2).re ≤ q := by
    have : (q : ℝ) ^ (s - 1 / 2).re ≤ (q : ℝ) ^ (1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hq1
      rw [Complex.sub_re]; norm_num; linarith
    rwa [Real.rpow_one] at this
  have hexp : Real.exp (Real.pi * |s.im| / 2) ≤ Real.exp (2 * |s.im|) := by
    apply Real.exp_le_exp.mpr
    have := Real.pi_le_four
    nlinarith [abs_nonneg s.im]
  unfold Xbar
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
  rw [← hz, ← hw]
  calc ‖rootNumber χ⁻¹‖ * (q : ℝ) ^ (s - 1 / 2).re * ‖Gammaℝ z‖ * ‖(Gammaℝ w)⁻¹‖
      ≤ ‖rootNumber χ⁻¹‖ * q * (G * (2 * Real.pi)) *
          (G * Real.exp (Real.pi * |s.im| / 2) * (2 * Real.pi)) := by gcongr
    _ ≤ ‖rootNumber χ⁻¹‖ * q * (G * (2 * Real.pi)) *
          (G * Real.exp (2 * |s.im|) * (2 * Real.pi)) := by gcongr
    _ = ‖rootNumber χ⁻¹‖ * q * (2 * Real.pi * G) * (2 * Real.pi * G) * Real.exp (2 * |s.im|) := by
        ring

/-! ## ℓ_κ: continuity off {0, 1} and the linear bound -/

/-- The open set −1 < Re s < 2, s ≠ 0, s ≠ 1, on which ℓ_κ is continuous. -/
def Omega01 : Set ℂ := Omega ∩ {s | s ≠ 0} ∩ {s | s ≠ 1}

theorem isOpen_Omega01 : IsOpen Omega01 := (isOpen_Omega.inter isOpen_ne).inter isOpen_ne

theorem mem_Omega01 {s : ℂ} : s ∈ Omega01 ↔ s ∈ Omega ∧ s ≠ 0 ∧ s ≠ 1 := by
  simp only [Omega01, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

/-- ℓ_κ is continuous on −1 < Re s < 2 away from 0 and 1 (through `ell_eq_ellReg`). -/
theorem continuousOn_ell (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    ContinuousOn (ell (kappa χ) q) Omega01 := by
  have hsub : Omega01 ⊆ Omega := fun s hs => (mem_Omega01.mp hs).1
  have hd : DifferentiableOn ℂ
      (fun s : ℂ => ellReg χ s - (1 - kappa χ) * (s⁻¹ + (1 - s)⁻¹)) Omega01 := by
    refine ((differentiableOn_ellReg hq hprim).mono hsub).sub (DifferentiableOn.const_mul ?_ _)
    refine (differentiableOn_id.inv fun s hs => (mem_Omega01.mp hs).2.1).add
      ((differentiableOn_id.const_sub _).inv fun s hs => ?_)
    exact sub_ne_zero.mpr (Ne.symm (mem_Omega01.mp hs).2.2)
  refine hd.continuousOn.congr fun s hs => ?_
  obtain ⟨hΩ, h0, h1⟩ := mem_Omega01.mp hs
  rw [ell_eq_ellReg hq hprim hΩ h0 h1, one_div, one_div]

/-- ‖ℓ_κ(s)‖ ≤ (log q + 21)(1 + |Im s|) for −1 ≤ Re s ≤ 2, |Im s| ≥ 1, κ ≤ 1, q ≥ 1. -/
theorem norm_ell_le_lin {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) {s : ℂ} (hre1 : -1 ≤ s.re)
    (hre2 : s.re ≤ 2) (him : 1 ≤ |s.im|) :
    ‖ell κ q s‖ ≤ (Real.log q + 21) * (1 + |s.im|) := by
  have h := norm_ell_le hκ hq hre1 hre2 him
  have hlog : Real.log (|s.im| + 4) ≤ |s.im| + 3 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |s.im| + 4)
    linarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  nlinarith [abs_nonneg s.im]

/-! ## The master bound -/

/-- 1 + |y| ≤ e^{|y|}. -/
theorem one_add_abs_le_exp (y : ℝ) : 1 + |y| ≤ Real.exp |y| := by
  have := Real.add_one_le_exp |y|; linarith

/-- **The strip bounds in one constant** (lines 437-439): `StripBound θ P χ C` says C ≥ 1,
    Σ_{n≤y}|b(n)|√n ≤ C (so ‖M(s,ψ)‖ ≤ C for every ψ mod q and Re s ≥ −1/2), and for
    −1/2 ≤ Re s ≤ 3/2, |Im s| ≥ 1:
      ‖L(s,χ)‖, ‖L'(s,χ)‖, ‖ℓ_κ(s)‖, ‖X(1−s,χ̄)‖ ≤ C e^{3|Im s|}. -/
def StripBound (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) (C : ℝ) : Prop :=
  1 ≤ C ∧ Mbd2 θ P q ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 → 1 ≤ |s.im| →
    ‖LFunction χ s‖ ≤ C * Real.exp (3 * |s.im|) ∧
    ‖deriv (LFunction χ) s‖ ≤ C * Real.exp (3 * |s.im|) ∧
    ‖ell (kappa χ) q s‖ ≤ C * Real.exp (3 * |s.im|) ∧
    ‖Xbar χ s‖ ≤ C * Real.exp (3 * |s.im|)

theorem StripBound.mono {θ : ℝ} {P : Polynomial ℝ} {χ : DirichletCharacter ℂ q} {C C' : ℝ}
    (h : StripBound θ P χ C) (hCC : C ≤ C') : StripBound θ P χ C' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.trans hCC, h2.trans hCC, fun s hs1 hs2 him => ?_⟩
  obtain ⟨a, b, c, d⟩ := h3 s hs1 hs2 him
  have he : 0 ≤ Real.exp (3 * |s.im|) := (Real.exp_pos _).le
  exact ⟨a.trans (by gcongr), b.trans (by gcongr), c.trans (by gcongr), d.trans (by gcongr)⟩

/-- A strip bound exists for every q prime, χ ≠ 1, θ, P. -/
theorem exists_stripBound (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (θ : ℝ)
    (P : Polynomial ℝ) : ∃ C : ℝ, StripBound θ P χ C := by
  have hq1 := hq.one_lt
  have hprim := isPrimitive_of_prime hq hχ
  obtain ⟨CL, hCL0, hCL⟩ := exists_norm_LFunction_strip_le' hq1 hprim
  obtain ⟨CL', hCL0', hCL'⟩ := exists_norm_deriv_LFunction_le' hq1 hprim
  obtain ⟨CX, hCX0, hCX⟩ := exists_norm_Xbar_le hq1 χ
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1.le)
  have hM0 := Mbd2_nonneg θ P q
  set C : ℝ := 1 + 4 * CL + 5 * CL' + (Real.log q + 21) + CX + Mbd2 θ P q with hC
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  refine ⟨C, hC1, by rw [hC]; linarith, fun s h1 h2 him => ?_⟩
  have hy0 : 0 ≤ |s.im| := abs_nonneg _
  have he1 : 1 + |s.im| ≤ Real.exp |s.im| := one_add_abs_le_exp s.im
  have he3 : Real.exp |s.im| * Real.exp (2 * |s.im|) = Real.exp (3 * |s.im|) := by
    rw [← Real.exp_add]; ring_nf
  have hE1 : 1 ≤ Real.exp |s.im| := Real.one_le_exp hy0
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hCL s (by linarith)).trans ?_
    have h4 : |s.im| + 4 ≤ 4 * Real.exp |s.im| := by linarith
    calc CL * (|s.im| + 4) * Real.exp (2 * |s.im|)
        ≤ CL * (4 * Real.exp |s.im|) * Real.exp (2 * |s.im|) := by gcongr
      _ = 4 * CL * Real.exp (3 * |s.im|) := by rw [← he3]; ring
      _ ≤ C * Real.exp (3 * |s.im|) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [hC]; linarith
  · refine (hCL' s (by linarith)).trans ?_
    have h5 : |s.im| + 5 ≤ 5 * Real.exp |s.im| := by linarith
    calc CL' * (|s.im| + 5) * Real.exp (2 * |s.im|)
        ≤ CL' * (5 * Real.exp |s.im|) * Real.exp (2 * |s.im|) := by gcongr
      _ = 5 * CL' * Real.exp (3 * |s.im|) := by rw [← he3]; ring
      _ ≤ C * Real.exp (3 * |s.im|) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [hC]; linarith
  · refine (norm_ell_le_lin (kappa_le_one χ) hq1.le (by linarith) (by linarith) him).trans ?_
    calc (Real.log q + 21) * (1 + |s.im|) ≤ (Real.log q + 21) * Real.exp (3 * |s.im|) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact he1.trans (Real.exp_le_exp.mpr (by linarith))
      _ ≤ C * Real.exp (3 * |s.im|) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [hC]; linarith
  · refine (hCX s h1 h2 him).trans ?_
    calc CX * Real.exp (2 * |s.im|) ≤ CX * Real.exp (3 * |s.im|) := by gcongr; linarith
      _ ≤ C * Real.exp (3 * |s.im|) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [hC]; linarith

end ZetaGap.Paper1
