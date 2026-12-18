/-
  ZetaGap/Paper1/DerivBound.lean -- growth of L and L' in the critical strip
  (milestone M3c), the analytic input behind "the series converge absolutely"
  (Section 2.3, lines 371-376: "Davenport, Chapter 16"):

  * M(s,χ) is bounded by Σ_{n≤y} |b(n)| for Re s ≥ 0 (`norm_M_le`);
  * on Re s ≥ 2/5, Cauchy's estimate on the disc of radius 1/4 and the
    vendored bound ‖L(s,χ)‖ ≤ 8q(|Im s|+3) on Re s ≥ 0.15 give
    ‖L'(s,χ)‖ ≤ 32 q (|Im s| + 4) (`norm_deriv_LFunction_le_right`); this is
    all that is needed on the critical line (Lemma 7.3 under GRH);
  * on −1/4 ≤ Re s ≤ 5/4 the functional equation L(s,χ) = X(s,χ) L(1−s,χ̄)
    with the crude Gamma bounds of GammaBounds.lean gives
    ‖L(s,χ)‖ ≤ C (|Im s| + 4) e^{2|Im s|} with C = C(q,χ)
    (`exists_norm_LFunction_strip_le`), hence, by Cauchy's estimate,
    ‖L'(s,χ)‖ ≤ C' (|Im s| + 5) e^{2|Im s|} on 0 ≤ Re s ≤ 1
    (`exists_norm_deriv_LFunction_le`), which is what the summability of
    S₁(χ), S₂(χ) without any hypothesis on the zeros needs.
  The constants of the functional-equation part are existential (they
  involve ‖ε(χ)‖ and the maximum of Γ on [2/5, 6/5]); the Gaussian weight
  absorbs the exponential.
-/
import ZetaGap.Paper1.ContourDefs
import ZetaGap.Paper1.GammaBounds
import ZetaGap.Upstream.ThmE.LGrowth

open DirichletCharacter Complex Set Filter Topology

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## The mollifier -/

/-- Σ_{1 ≤ n ≤ y} |b(n)|, the trivial bound for M on Re s ≥ 0. -/
noncomputable def Mbd (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, |bcoef θ P q n|

theorem Mbd_nonneg (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : 0 ≤ Mbd θ P q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- ‖M(s,χ)‖ ≤ Σ_{n≤y} |b(n)| for Re s ≥ 0 (|χ(n)| ≤ 1, |n^{-s}| = n^{-Re s} ≤ 1). -/
theorem norm_M_le (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 ≤ s.re) : ‖M θ P q χ s‖ ≤ Mbd θ P q := by
  unfold M Mbd
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast_cpow_of_pos (by omega)]
  have h1 : ‖χ n‖ ≤ 1 := by
    have := DirichletCharacter.norm_le_one χ (n : ZMod q)
    simpa using this
  have h2 : (n : ℝ) ^ (-s).re ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1)
    rw [Complex.neg_re]; linarith
  calc |bcoef θ P q n| * ‖χ n‖ * (n : ℝ) ^ (-s).re ≤ |bcoef θ P q n| * 1 * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (by positivity)
        positivity
    _ = |bcoef θ P q n| := by ring

/-! ## Cauchy's estimate on the disc of radius 1/4 -/

/-- Cauchy's estimate: ‖f'(c)‖ ≤ 4 B when ‖f‖ ≤ B on the circle |z − c| = 1/4. -/
theorem norm_deriv_le_of_circle {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) {B : ℝ}
    (hB : ∀ z : ℂ, ‖z - c‖ = 1 / 4 → ‖f z‖ ≤ B) : ‖deriv f c‖ ≤ 4 * B := by
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := c) (R := 1 / 4) (f := f)
    (by norm_num) hf.diffContOnCl (fun z hz => hB z (by simpa [dist_eq_norm] using hz))
  rwa [show B / (1 / 4) = 4 * B by ring] at this

/-- The vendored growth bound: ‖L(s,χ)‖ ≤ 8q(|Im s| + 3) on Re s ≥ 3/20, χ ≠ 1. -/
theorem norm_LFunction_le_right {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 3 / 20 ≤ s.re) : ‖LFunction χ s‖ ≤ 8 * q * (|s.im| + 3) :=
  Zeta23.ThmE.LFunction_growth_right_uniform hχ (by norm_num; linarith)

/-- **L' on the right of the strip**: ‖L'(s,χ)‖ ≤ 32 q (|Im s| + 4) for Re s ≥ 2/5, χ ≠ 1
    (Cauchy on the disc of radius 1/4, which stays in Re z ≥ 3/20). -/
theorem norm_deriv_LFunction_le_right {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 2 / 5 ≤ s.re) : ‖deriv (LFunction χ) s‖ ≤ 32 * q * (|s.im| + 4) := by
  have h := norm_deriv_le_of_circle (differentiable_LFunction hχ) s
    (B := 8 * q * (|s.im| + 4)) fun z hz => by
      have hre := Complex.abs_re_le_norm (z - s)
      have him := Complex.abs_im_le_norm (z - s)
      rw [hz, Complex.sub_re] at hre
      rw [hz, Complex.sub_im] at him
      have hzre : 3 / 20 ≤ z.re := by linarith [(abs_le.mp hre).1]
      have hzim : |z.im| ≤ |s.im| + 1 / 4 := by
        have := abs_sub_abs_le_abs_sub z.im s.im
        linarith
      calc ‖LFunction χ z‖ ≤ 8 * q * (|z.im| + 3) := norm_LFunction_le_right hχ hzre
        _ ≤ 8 * q * (|s.im| + 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-! ## The functional equation and the left of the strip -/

theorem Gammaℝ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Gammaℝ s ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  have := congrArg Complex.re hn
  simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
    Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at this
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The functional equation in the form L(z,χ) = X(z,χ) L(1−z,χ̄), X(z,χ) = `Xbar χ⁻¹ (1−z)`,
    for Re z < 1 (so that Γ_ℝ(1 − z + κ) ≠ 0; no condition at z = 0). -/
theorem LFunction_eq_Xbar_mul (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    {z : ℂ} (hz : z.re < 1) :
    LFunction χ z = Xbar χ⁻¹ (1 - z) * LFunction χ⁻¹ (1 - z) := by
  have hprim' : (χ⁻¹).IsPrimitive := by
    rw [isPrimitive_def, conductor_inv]; exact hprim
  have hγ : Gammaℝ (1 - z + kappa χ⁻¹) ≠ 0 := by
    apply Gammaℝ_ne_zero_of_re_pos
    rw [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg (kappa χ⁻¹) : (0 : ℝ) ≤ kappa χ⁻¹)]
  have := LFunction_one_sub_eq hq hprim' (s := 1 - z) hγ
  simpa using this

/-- ‖X(z,χ)‖ ≤ ‖ε(χ)‖ q^{3/4} G² e^{π|Im z|/2} for −1/4 ≤ Re z ≤ 3/20, where G bounds Γ on
    [2/5, 6/5]. -/
theorem norm_Xbar_le (hq : 1 < q) (χ : DirichletCharacter ℂ q) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ x : ℝ, 2 / 5 ≤ x → x ≤ 6 / 5 → Real.Gamma x ≤ G) {z : ℂ}
    (hz1 : -1 / 4 ≤ z.re) (hz2 : z.re ≤ 3 / 20) :
    ‖Xbar χ⁻¹ (1 - z)‖ ≤
      ‖rootNumber χ‖ * (q : ℝ) ^ (3 / 4 : ℝ) * G * (G * Real.exp (Real.pi * |z.im| / 2)) := by
  have hκ0 : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
  have hκ1 : (kappa χ : ℝ) ≤ 1 := by exact_mod_cast kappa_le_one χ
  unfold Xbar
  rw [inv_inv, kappa_inv, sub_sub_cancel, div_eq_mul_inv, norm_mul, norm_mul, norm_mul,
    Complex.norm_natCast_cpow_of_pos (by omega)]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  -- q^{Re(1 − z − 1/2)} ≤ q^{3/4}
  have h1 : (q : ℝ) ^ (1 - z - 1 / 2).re ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hq1
    rw [Complex.sub_re, Complex.sub_re, Complex.one_re]
    norm_num
    linarith
  -- ‖Γ_ℝ(1 − z + κ)‖ ≤ G
  have h2 : ‖Gammaℝ (1 - z + kappa χ)‖ ≤ G := by
    have hre : (1 - z + kappa χ).re = 1 - z.re + kappa χ := by
      rw [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
    refine (norm_Gammaℝ_le (by rw [hre]; linarith)).trans ?_
    rw [hre]
    exact hG _ (by linarith) (by linarith)
  -- ‖Γ_ℝ(z + κ)⁻¹‖ ≤ G e^{π|Im z|/2}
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
      ≤ ‖rootNumber χ‖ * (q : ℝ) ^ (3 / 4 : ℝ) * G * (G * Real.exp (Real.pi * |z.im| / 2)) := by
        gcongr

/-- **L in the strip −1/4 ≤ Re z ≤ 5/4**: ‖L(z,χ)‖ ≤ C (|Im z| + 4) e^{2|Im z|} for a constant
    C = C(q,χ) ≥ 0 (q > 1, χ primitive). On Re z ≥ 3/20 this is the vendored bound; on
    Re z ≤ 3/20 the functional equation with the crude Gamma bounds. -/
theorem exists_norm_LFunction_strip_le (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 5 / 4 →
      ‖LFunction χ z‖ ≤ C * (|z.im| + 4) * Real.exp (2 * |z.im|) := by
  obtain ⟨G, hG0, hG⟩ := exists_Gamma_bound
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  set E : ℝ := ‖rootNumber χ‖ with hE
  set C : ℝ := 8 * q + 8 * q * (E * (q : ℝ) ^ (3 / 4 : ℝ) * G * G) with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨C, hC0, fun z hz1 hz2 => ?_⟩
  have hexp1 : 1 ≤ Real.exp (2 * |z.im|) := Real.one_le_exp (by positivity)
  have hpos : 0 ≤ (|z.im| + 4) := by positivity
  rcases le_or_gt (3 / 20) z.re with hre | hre
  · -- the right part: the vendored bound
    calc ‖LFunction χ z‖ ≤ 8 * q * (|z.im| + 3) := norm_LFunction_le_right hχ hre
      _ ≤ 8 * q * (|z.im| + 4) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ C * (|z.im| + 4) * Real.exp (2 * |z.im|) := by
          apply mul_le_mul _ hexp1 zero_le_one (by positivity)
          apply mul_le_mul_of_nonneg_right _ hpos
          rw [hC]
          have : 0 ≤ 8 * q * (E * (q : ℝ) ^ (3 / 4 : ℝ) * G * G) := by positivity
          linarith
  · -- the left part: the functional equation
    rw [LFunction_eq_Xbar_mul hq hprim (by linarith), norm_mul]
    have hX := norm_Xbar_le hq χ hG0 hG hz1 hre.le
    have hL : ‖LFunction χ⁻¹ (1 - z)‖ ≤ 8 * q * (|z.im| + 3) := by
      have := norm_LFunction_le_right hχ' (s := 1 - z)
        (by rw [Complex.sub_re, Complex.one_re]; linarith)
      rwa [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at this
    have hexp2 : Real.exp (Real.pi * |z.im| / 2) ≤ Real.exp (2 * |z.im|) := by
      apply Real.exp_le_exp.mpr
      have := Real.pi_le_four
      nlinarith [abs_nonneg z.im]
    calc ‖Xbar χ⁻¹ (1 - z)‖ * ‖LFunction χ⁻¹ (1 - z)‖
        ≤ (E * (q : ℝ) ^ (3 / 4 : ℝ) * G * (G * Real.exp (Real.pi * |z.im| / 2))) *
            (8 * q * (|z.im| + 3)) := mul_le_mul hX hL (norm_nonneg _) (by positivity)
      _ ≤ (E * (q : ℝ) ^ (3 / 4 : ℝ) * G * (G * Real.exp (2 * |z.im|))) *
            (8 * q * (|z.im| + 4)) := by
          apply mul_le_mul _ (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 hG0) (by positivity)
      _ = (8 * q * (E * (q : ℝ) ^ (3 / 4 : ℝ) * G * G)) * (|z.im| + 4) *
            Real.exp (2 * |z.im|) := by ring
      _ ≤ C * (|z.im| + 4) * Real.exp (2 * |z.im|) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ hpos
          rw [hC]
          have : 0 ≤ 8 * (q : ℝ) := by positivity
          linarith

/-- **L' in the closed strip 0 ≤ Re s ≤ 1**: ‖L'(s,χ)‖ ≤ C (|Im s| + 5) e^{2|Im s|} for a
    constant C = C(q,χ) ≥ 0 (q > 1, χ primitive): Cauchy's estimate on the disc of radius
    1/4 and `exists_norm_LFunction_strip_le`. -/
theorem exists_norm_deriv_LFunction_le (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 →
      ‖deriv (LFunction χ) s‖ ≤ C * (|s.im| + 5) * Real.exp (2 * |s.im|) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_LFunction_strip_le hq hprim
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  refine ⟨4 * C * Real.exp (1 / 2), by positivity, fun s hs1 hs2 => ?_⟩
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
            hC z (by linarith) (by linarith)
        _ ≤ C * (|s.im| + 5) * (Real.exp (1 / 2) * Real.exp (2 * |s.im|)) := by
            apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
            apply mul_le_mul_of_nonneg_left _ hC0
            linarith
        _ = C * Real.exp (1 / 2) * (|s.im| + 5) * Real.exp (2 * |s.im|) := by ring
  calc ‖deriv (LFunction χ) s‖
      ≤ 4 * (C * Real.exp (1 / 2) * (|s.im| + 5) * Real.exp (2 * |s.im|)) := h
    _ = 4 * C * Real.exp (1 / 2) * (|s.im| + 5) * Real.exp (2 * |s.im|) := by ring

end ZetaGap.Paper1
