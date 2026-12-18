/-
  ZetaGap/Paper1/WeightFourierBounds.lean -- Lemma 2.3(e) of paper 1, the bounds
  (milestone M4c; line 272, proof lines 326-335):

      |ŵ^{(j)}(u)| ≤ whatC · (1+T)^4 D_σ(u)      (j ≤ 3, u ∈ ℝ, 0 < σ ≤ 1, T > 0),

  D_σ(u) = exp(−σ²(|u|−1/σ)₊²/4) (`Dsigma`, M3a), with the explicit constant
  whatC = 2 · 6 · 8! · 3 = 1,451,520 (the paper's "≪" is an absolute constant).

  Route (the paper's): by WeightFourier.lean, ŵ^{(j)} = (1/16)Φ^{(j)} − (1/2)Φ^{(j+2)}
  + Φ^{(j+4)} with Φ = φ_S · E, E(u) = e^{−σ²u²/4}. Leibniz' rule in the form of
  Mathlib's `norm_iteratedFDeriv_mul_le` bounds Φ^{(k)} by Σ_i C(k,i)|φ_S^{(i)}||E^{(k−i)}|.
  Here |φ_S^{(i)}(u)| ≤ 6(1+T)^4 for i ≤ 7 (differentiation under the integral sign,
  `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, and the pointwise
  bound |v|^i (1/4+v²)^{−2} ≤ 17(1+T)^3 on |v| ≤ T; the paper's μ_i ≪ (1+T)^4), and
  |E^{(m)}(u)| ≤ m! e^{1/4} D_σ(u) by Cauchy's estimate on the circle |z−u| = 1/σ, where
  Re z² ≥ (|u|−1/σ)₊² − 1/σ² (Mathlib's `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`
  for the entire function z ↦ e^{−σ²z²/4}, transported to the real line by
  `iteratedDeriv_comp_ofReal`). Σ_i C(k,i)(k−i)! ≤ (k+1)k! ≤ 8! for k ≤ 7.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.WeightFourier

open Complex MeasureTheory Set Filter Topology Metric
open scoped Interval

namespace ZetaGap.Paper1

/-! ## The derivatives of φ_S (line 332-335) -/

/-- The integrand of φ_S^{(i)}: (−iv)^i e^{−ivu} (1/4+v²)^{−2}. -/
noncomputable def phiInt (i : ℕ) (u : ℝ) (v : ℝ) : ℂ :=
  (-(I * v)) ^ i * Complex.exp (-(I * v * u)) * ((1 / 4 + (v : ℂ) ^ 2) ^ 2)⁻¹

theorem quarter_add_sq_ofReal (v : ℝ) : (1 / 4 + (v : ℂ) ^ 2) = (((1 / 4 + v ^ 2 : ℝ)) : ℂ) := by
  push_cast; ring

theorem quarter_add_sq_C_ne_zero (v : ℝ) : (1 / 4 + (v : ℂ) ^ 2) ^ 2 ≠ 0 := by
  rw [quarter_add_sq_ofReal]
  exact_mod_cast (by positivity : (1 / 4 + v ^ 2 : ℝ) ^ 2 ≠ 0)

theorem norm_phiInt (i : ℕ) (u v : ℝ) : ‖phiInt i u v‖ = |v| ^ i * ((1 / 4 + v ^ 2) ^ 2)⁻¹ := by
  unfold phiInt
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_exp, norm_inv, norm_pow]
  have h1 : (-(I * v * u)).re = 0 := by simp
  rw [h1, Real.exp_zero, mul_one, quarter_add_sq_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show (0 : ℝ) < 1 / 4 + v ^ 2 by positivity)]

theorem norm_phiInt_le {T : ℝ} (i : ℕ) (u : ℝ) {v : ℝ} (hv : |v| ≤ T) :
    ‖phiInt i u v‖ ≤ 16 * T ^ i := by
  rw [norm_phiInt]
  have h1 : ((1 / 4 + v ^ 2) ^ 2)⁻¹ ≤ 16 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg v, sq_nonneg (v ^ 2)]
  have h2 : |v| ^ i ≤ T ^ i := pow_le_pow_left₀ (abs_nonneg v) hv i
  calc |v| ^ i * ((1 / 4 + v ^ 2) ^ 2)⁻¹ ≤ T ^ i * 16 :=
        mul_le_mul h2 h1 (by positivity) (pow_nonneg ((abs_nonneg v).trans hv) i)
    _ = 16 * T ^ i := by ring

/-- The pointwise bound of line 332-335 in uniform form: for |v| ≤ T and i ≤ 7,
    |v|^i (1/4+v²)^{−2} ≤ 17 (1+T)^3. -/
theorem norm_phiInt_le_seven {T : ℝ} (hT : 0 ≤ T) {i : ℕ} (hi : i ≤ 7) (u : ℝ) {v : ℝ}
    (hv : |v| ≤ T) : ‖phiInt i u v‖ ≤ 17 * (1 + T) ^ 3 := by
  rw [norm_phiInt]
  set a := |v| with ha
  have ha0 : 0 ≤ a := abs_nonneg v
  have ha2 : a ^ 2 = v ^ 2 := sq_abs v
  have hc : 0 < (1 / 4 + v ^ 2) ^ 2 := by positivity
  have hpow : a ^ i ≤ 1 + a ^ 7 := by
    rcases le_or_gt a 1 with h1 | h1
    · have := pow_le_one₀ ha0 h1 (n := i); linarith [pow_nonneg ha0 7]
    · have := pow_le_pow_right₀ h1.le hi; linarith
  have h16 : (1 : ℝ) ≤ 16 * (1 / 4 + v ^ 2) ^ 2 := by nlinarith [sq_nonneg v, sq_nonneg (v ^ 2)]
  have ha4 : a ^ 4 ≤ (1 / 4 + v ^ 2) ^ 2 := by
    have : a ^ 4 = (v ^ 2) ^ 2 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2]
    rw [this]; nlinarith [sq_nonneg v, sq_nonneg (v ^ 2)]
  have ha3 : a ^ 3 ≤ (1 + T) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
  have h7 : a ^ 7 ≤ (1 + T) ^ 3 * (1 / 4 + v ^ 2) ^ 2 := by
    rw [show a ^ 7 = a ^ 3 * a ^ 4 by ring]
    exact mul_le_mul ha3 ha4 (by positivity) (by positivity)
  have hT3 : (1 : ℝ) ≤ (1 + T) ^ 3 := one_le_pow₀ (by linarith)
  have hsum : 1 + a ^ 7 ≤ 17 * (1 + T) ^ 3 * (1 / 4 + v ^ 2) ^ 2 := by nlinarith
  calc a ^ i * ((1 / 4 + v ^ 2) ^ 2)⁻¹ ≤ (1 + a ^ 7) * ((1 / 4 + v ^ 2) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (1 + a ^ 7) / (1 / 4 + v ^ 2) ^ 2 := (div_eq_mul_inv _ _).symm
    _ ≤ 17 * (1 + T) ^ 3 := by rw [div_le_iff₀ hc]; exact hsum

theorem continuous_phiInt (i : ℕ) (u : ℝ) : Continuous (phiInt i u) := by
  unfold phiInt
  apply Continuous.mul (by fun_prop)
  exact (by fun_prop : Continuous fun v : ℝ => (1 / 4 + (v : ℂ) ^ 2) ^ 2).inv₀
    quarter_add_sq_C_ne_zero

theorem hasDerivAt_phiInt (i : ℕ) (v u : ℝ) :
    HasDerivAt (fun x : ℝ => phiInt i x v) (phiInt (i + 1) u v) u := by
  unfold phiInt
  have h1 : HasDerivAt (fun z : ℂ => -(I * v * z)) (-(I * v)) (u : ℂ) := by
    have := ((hasDerivAt_id (u : ℂ)).const_mul (I * v)).neg
    rw [mul_one] at this
    exact this
  have h2 := ((h1.cexp.const_mul ((-(I * v)) ^ i)).mul_const
    (((1 / 4 + (v : ℂ) ^ 2) ^ 2)⁻¹)).comp_ofReal
  convert h2 using 1
  ring

theorem abs_le_of_mem_uIoc {T v : ℝ} (hT : 0 ≤ T) (hv : v ∈ Ι (-T) T) : |v| ≤ T := by
  rw [uIoc_of_le (by linarith)] at hv
  exact abs_le.mpr ⟨hv.1.le, hv.2⟩

/-- Differentiation under the integral sign for (2π)^{-1} ∫_{−T}^T phiInt i u v dv. -/
theorem hasDerivAt_phiS_int {T : ℝ} (hT : 0 ≤ T) (i : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ => (2 * Real.pi)⁻¹ * ∫ v in (-T)..T, phiInt i x v)
      ((2 * Real.pi)⁻¹ * ∫ v in (-T)..T, phiInt (i + 1) u v) u := by
  apply HasDerivAt.const_mul
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := -T) (b := T) (x₀ := u) (s := univ)
    (F := fun (x : ℝ) v => phiInt i x v) (F' := fun (x : ℝ) v => phiInt (i + 1) x v)
    (bound := fun _ => 16 * T ^ (i + 1))
    univ_mem
    (Filter.Eventually.of_forall fun x => (continuous_phiInt i x).aestronglyMeasurable)
    ((continuous_phiInt i u).intervalIntegrable _ _)
    (continuous_phiInt (i + 1) u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v hv x _ => norm_phiInt_le (i + 1) x (abs_le_of_mem_uIoc hT hv))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun v _ x _ => hasDerivAt_phiInt i v x)
  exact h.2

/-- φ_S^{(i)}(u) = (2π)^{-1} ∫_{−T}^T (−iv)^i e^{−ivu} (1/4+v²)^{−2} dv. -/
theorem iteratedDeriv_phiS {T : ℝ} (hT : 0 ≤ T) (i : ℕ) :
    iteratedDeriv i (phiS T) = fun u : ℝ => (2 * Real.pi)⁻¹ * ∫ v in (-T)..T, phiInt i u v := by
  induction i with
  | zero =>
    funext u
    simp only [iteratedDeriv_zero, phiS, phiInt, pow_zero, one_mul]
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    exact (hasDerivAt_phiS_int hT i u).deriv

theorem differentiable_iteratedDeriv_phiS {T : ℝ} (hT : 0 ≤ T) (i : ℕ) :
    Differentiable ℝ (iteratedDeriv i (phiS T)) := by
  rw [iteratedDeriv_phiS hT]
  exact fun u => (hasDerivAt_phiS_int hT i u).differentiableAt

theorem contDiff_phiS {T : ℝ} (hT : 0 ≤ T) : ContDiff ℝ (⊤ : ℕ∞) (phiS T) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ => differentiable_iteratedDeriv_phiS hT m

/-- |φ_S^{(i)}(u)| ≤ 6 (1+T)^4 for i ≤ 7 (the paper's μ_i ≪ (1+T)^4, line 335). -/
theorem norm_iteratedDeriv_phiS_le {T : ℝ} (hT : 0 < T) {i : ℕ} (hi : i ≤ 7) (u : ℝ) :
    ‖iteratedDeriv i (phiS T) u‖ ≤ 6 * (1 + T) ^ 4 := by
  rw [iteratedDeriv_phiS hT.le]
  simp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
    (f := fun v => phiInt i u v) (C := 17 * (1 + T) ^ 3)
    (fun v hv => norm_phiInt_le_seven hT.le hi u (abs_le_of_mem_uIoc hT.le hv))
  rw [sub_neg_eq_add, abs_of_pos (by positivity)] at h
  have hπ : 0 < (2 * Real.pi)⁻¹ := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∫ v in (-T)..T, phiInt i u v‖
      ≤ (2 * Real.pi)⁻¹ * (17 * (1 + T) ^ 3 * (T + T)) := mul_le_mul_of_nonneg_left h hπ.le
    _ = 17 / Real.pi * (T * (1 + T) ^ 3) := by field_simp; ring
    _ ≤ 6 * (1 + T) ^ 4 := by
        have h1 : 17 / Real.pi ≤ 6 := by
          rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
        have h2 : T * (1 + T) ^ 3 ≤ (1 + T) ^ 4 := by
          rw [show (1 + T) ^ 4 = (1 + T) * (1 + T) ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (by norm_num)

/-! ## E(z) = e^{−σ²z²/4}: Cauchy estimates (lines 329-331) -/

/-- E(z) := e^{−σ²z²/4}, as an entire function. -/
noncomputable def Ec (σ : ℝ) (z : ℂ) : ℂ := Complex.exp (-((σ : ℂ) ^ 2 * z ^ 2 / 4))

theorem differentiable_Ec (σ : ℝ) : Differentiable ℂ (Ec σ) := by
  unfold Ec; fun_prop

theorem PhiW_eq_mul_Ec (σ T : ℝ) : PhiW σ T = fun u : ℝ => phiS T u * Ec σ u := rfl

/-- On the circle |z − u| = 1/σ, |E(z)| ≤ e^{1/4} D_σ(u) (line 330-331). -/
theorem norm_Ec_le_on_sphere {σ : ℝ} (hσ0 : 0 < σ) (u : ℝ) {z : ℂ}
    (hz : z ∈ sphere (u : ℂ) (1 / σ)) : ‖Ec σ z‖ ≤ Real.exp (1 / 4) * Dsigma σ u := by
  rw [mem_sphere_iff_norm] at hz
  unfold Ec Dsigma
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hre : (-((σ : ℂ) ^ 2 * z ^ 2 / 4)).re = -(σ ^ 2 * (z.re ^ 2 - z.im ^ 2) / 4) := by
    have : -((σ : ℂ) ^ 2 * z ^ 2 / 4) = ((-(σ ^ 2 / 4) : ℝ) : ℂ) * (z * z) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.mul_re]
    ring
  rw [hre]
  have hx : |z.re - u| ≤ 1 / σ := by
    have := Complex.abs_re_le_norm (z - u)
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have hy : |z.im| ≤ 1 / σ := by
    have := Complex.abs_im_le_norm (z - u)
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    linarith
  have hy2 : σ ^ 2 * z.im ^ 2 ≤ 1 := by
    have h1 : σ * |z.im| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hy hσ0.le
      rwa [mul_one_div_cancel hσ0.ne'] at this
    have h2 : (σ * |z.im|) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hσ0.le (abs_nonneg z.im)]
    rw [mul_pow, sq_abs] at h2
    exact h2
  have hm : (max (|u| - 1 / σ) 0) ^ 2 ≤ z.re ^ 2 := by
    have hxx : max (|u| - 1 / σ) 0 ≤ |z.re| := by
      rcases le_or_gt (|u| - 1 / σ) 0 with h0 | h0
      · rw [max_eq_right h0]; exact abs_nonneg _
      · rw [max_eq_left h0.le]
        have := abs_sub_abs_le_abs_sub u z.re
        rw [abs_sub_comm] at this
        linarith
    have := pow_le_pow_left₀ (le_max_right _ _) hxx 2
    rwa [sq_abs] at this
  nlinarith [sq_nonneg σ]

/-- Cauchy's estimate for E (line 331): |E^{(m)}(u)| ≤ m! e^{1/4} D_σ(u) for 0 < σ ≤ 1. -/
theorem norm_iteratedDeriv_Ec_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (m : ℕ) (u : ℝ) :
    ‖iteratedDeriv m (Ec σ) u‖ ≤ (m.factorial : ℝ) * Real.exp (1 / 4) * Dsigma σ u := by
  have hR : 0 < 1 / σ := by positivity
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR
    ((differentiable_Ec σ).differentiableOn.diffContOnCl)
    (fun z hz => norm_Ec_le_on_sphere hσ0 u hz)
  refine h.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ (1 / σ) ^ m := one_le_pow₀ (by rw [le_div_iff₀ hσ0]; linarith)
  have hD : 0 ≤ Dsigma σ u := by unfold Dsigma; positivity
  have hC : 0 ≤ (m.factorial : ℝ) * (Real.exp (1 / 4) * Dsigma σ u) := by positivity
  calc (m.factorial : ℝ) * (Real.exp (1 / 4) * Dsigma σ u)
      = (m.factorial : ℝ) * (Real.exp (1 / 4) * Dsigma σ u) * 1 := by ring
    _ ≤ (m.factorial : ℝ) * (Real.exp (1 / 4) * Dsigma σ u) * (1 / σ) ^ m :=
        mul_le_mul_of_nonneg_left h1 hC
    _ = (m.factorial : ℝ) * Real.exp (1 / 4) * Dsigma σ u * (1 / σ) ^ m := by ring

/-- The derivatives of the restriction of an entire function to the real line. -/
theorem iteratedDeriv_comp_ofReal {g : ℂ → ℂ} (hg : Differentiable ℂ g) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => g x) = fun x : ℝ => iteratedDeriv n g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    have hd : Differentiable ℂ (iteratedDeriv n g) :=
      (hg.contDiff (n := ⊤)).differentiable_iteratedDeriv n (WithTop.coe_lt_top _)
    exact ((hd x).hasDerivAt.comp_ofReal).deriv

theorem contDiff_Ec_real (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Ec σ u) :=
  ((differentiable_Ec σ).contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff

theorem norm_iteratedDeriv_Ec_real_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (m : ℕ) (u : ℝ) :
    ‖iteratedDeriv m (fun x : ℝ => Ec σ x) u‖ ≤ (m.factorial : ℝ) * Real.exp (1 / 4) * Dsigma σ u := by
  rw [iteratedDeriv_comp_ofReal (differentiable_Ec σ)]
  exact norm_iteratedDeriv_Ec_le hσ0 hσ1 m u

/-! ## Leibniz' rule for Φ = φ_S · E (line 326-328) -/

/-- Σ_{i ≤ k} C(k,i) (k−i)! ≤ (k+1) k!. -/
theorem sum_choose_mul_factorial_le (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((k - i).factorial : ℝ) ≤
      (k + 1 : ℝ) * (k.factorial : ℝ) := by
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ((k - i).factorial : ℝ) ≤ (k.factorial : ℝ) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h := Nat.choose_mul_factorial_mul_factorial hik
    have h1 : (1 : ℕ) ≤ i.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero i)
    have : k.choose i * (k - i).factorial ≤ k.factorial := by
      calc k.choose i * (k - i).factorial = k.choose i * (k - i).factorial * 1 := by ring
        _ ≤ k.choose i * (k - i).factorial * i.factorial :=
            Nat.mul_le_mul_left _ h1
        _ = k.factorial := by rw [← h]; ring
    exact_mod_cast this
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((k - i).factorial : ℝ)
      ≤ ∑ _i ∈ Finset.range (k + 1), (k.factorial : ℝ) := Finset.sum_le_sum hterm
    _ = (k + 1 : ℝ) * (k.factorial : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- (k+1) k! ≤ 8! = 40320 for k ≤ 7. -/
theorem succ_mul_factorial_le {k : ℕ} (hk : k ≤ 7) : (k + 1 : ℝ) * (k.factorial : ℝ) ≤ 40320 := by
  have : (k + 1) * k.factorial ≤ 40320 := by
    rw [← Nat.factorial_succ]
    calc (k + 1).factorial ≤ (8 : ℕ).factorial := Nat.factorial_le (by omega)
      _ = 40320 := by decide
  exact_mod_cast this

/-- The constant of the bound on Φ^{(k)}, k ≤ 7: 6 · 8! · 3. -/
def PhiC : ℝ := 6 * 40320 * 3

/-- |Φ^{(k)}(u)| ≤ PhiC (1+T)^4 D_σ(u) for k ≤ 7 (Leibniz' rule, lines 326-328). -/
theorem norm_iteratedDeriv_PhiW_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {k : ℕ}
    (hk : k ≤ 7) (u : ℝ) :
    ‖iteratedDeriv k (PhiW σ T) u‖ ≤ PhiC * (1 + T) ^ 4 * Dsigma σ u := by
  rw [PhiW_eq_mul_Ec, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (contDiff_phiS hT.le) (contDiff_Ec_real σ) u
    (n := k) (by exact_mod_cast le_top)
  refine hleib.trans ?_
  have hD : 0 ≤ Dsigma σ u := by unfold Dsigma; positivity
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (phiS T) u‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun x : ℝ => Ec σ x) u‖ ≤
      (k.choose i : ℝ) * ((k - i).factorial : ℝ) *
        (6 * (1 + T) ^ 4 * Real.exp (1 / 4) * Dsigma σ u) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have h1 := norm_iteratedDeriv_phiS_le hT (by omega : i ≤ 7) u
    have h2 := norm_iteratedDeriv_Ec_real_le hσ0 hσ1 (k - i) u
    calc (k.choose i : ℝ) * ‖iteratedDeriv i (phiS T) u‖ *
          ‖iteratedDeriv (k - i) (fun x : ℝ => Ec σ x) u‖
        ≤ (k.choose i : ℝ) * (6 * (1 + T) ^ 4) *
          (((k - i).factorial : ℝ) * Real.exp (1 / 4) * Dsigma σ u) := by
          gcongr
      _ = (k.choose i : ℝ) * ((k - i).factorial : ℝ) *
          (6 * (1 + T) ^ 4 * Real.exp (1 / 4) * Dsigma σ u) := by ring
  have hsum := Finset.sum_le_sum hterm
  refine hsum.trans ?_
  rw [← Finset.sum_mul]
  have hS := (sum_choose_mul_factorial_le k).trans (succ_mul_factorial_le hk)
  have he : Real.exp (1 / 4) ≤ 3 := by
    have := Real.exp_one_lt_three
    have h := Real.exp_le_exp.mpr (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    linarith
  have hpos : 0 ≤ 6 * (1 + T) ^ 4 * Real.exp (1 / 4) * Dsigma σ u := by positivity
  calc (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((k - i).factorial : ℝ)) *
        (6 * (1 + T) ^ 4 * Real.exp (1 / 4) * Dsigma σ u)
      ≤ 40320 * (6 * (1 + T) ^ 4 * Real.exp (1 / 4) * Dsigma σ u) :=
        mul_le_mul_of_nonneg_right hS hpos
    _ ≤ 40320 * (6 * (1 + T) ^ 4 * 3 * Dsigma σ u) := by gcongr
    _ = PhiC * (1 + T) ^ 4 * Dsigma σ u := by unfold PhiC; ring

/-! ## Lemma 2.3(e), the bounds (line 272) -/

/-- The explicit constant of Lemma 2.3(e): 2 · PhiC = 2 · 6 · 8! · 3 = 1,451,520. -/
def whatC : ℝ := 2 * PhiC

theorem whatC_pos : 0 < whatC := by unfold whatC PhiC; norm_num

/-- **Lemma 2.3(e), the bounds** (line 272): |ŵ^{(j)}(u)| ≤ whatC (1+T)^4 D_σ(u) for j ≤ 3,
    0 < σ ≤ 1, T > 0, u ∈ ℝ. -/
theorem norm_iteratedDeriv_fourierHat_w_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T)
    {j : ℕ} (hj : j ≤ 3) (u : ℝ) :
    ‖iteratedDeriv j (fourierHat (w σ T)) u‖ ≤ whatC * (1 + T) ^ 4 * Dsigma σ u := by
  rw [iteratedDeriv_fourierHat_w hσ0 hσ1 hT j u]
  have h0 := norm_iteratedDeriv_PhiW_le hσ0 hσ1 hT (k := j) (by omega) u
  have h2 := norm_iteratedDeriv_PhiW_le hσ0 hσ1 hT (k := j + 2) (by omega) u
  have h4 := norm_iteratedDeriv_PhiW_le hσ0 hσ1 hT (k := j + 4) (by omega) u
  have hD : 0 ≤ Dsigma σ u := by unfold Dsigma; positivity
  have hB : 0 ≤ PhiC * (1 + T) ^ 4 * Dsigma σ u := by unfold PhiC; positivity
  calc ‖(1 / 16 : ℂ) * iteratedDeriv j (PhiW σ T) u - (1 / 2 : ℂ) * iteratedDeriv (j + 2) (PhiW σ T) u
        + iteratedDeriv (j + 4) (PhiW σ T) u‖
      ≤ ‖(1 / 16 : ℂ) * iteratedDeriv j (PhiW σ T) u - (1 / 2 : ℂ) * iteratedDeriv (j + 2) (PhiW σ T) u‖
        + ‖iteratedDeriv (j + 4) (PhiW σ T) u‖ := norm_add_le _ _
    _ ≤ ‖(1 / 16 : ℂ) * iteratedDeriv j (PhiW σ T) u‖ + ‖(1 / 2 : ℂ) * iteratedDeriv (j + 2) (PhiW σ T) u‖
        + ‖iteratedDeriv (j + 4) (PhiW σ T) u‖ := by gcongr; exact norm_sub_le _ _
    _ = (1 / 16) * ‖iteratedDeriv j (PhiW σ T) u‖ + (1 / 2) * ‖iteratedDeriv (j + 2) (PhiW σ T) u‖
        + ‖iteratedDeriv (j + 4) (PhiW σ T) u‖ := by
        rw [norm_mul, norm_mul]; norm_num
    _ ≤ (1 / 16) * (PhiC * (1 + T) ^ 4 * Dsigma σ u) + (1 / 2) * (PhiC * (1 + T) ^ 4 * Dsigma σ u)
        + PhiC * (1 + T) ^ 4 * Dsigma σ u := by gcongr
    _ ≤ whatC * (1 + T) ^ 4 * Dsigma σ u := by unfold whatC; nlinarith

/-- Lemma 2.3(e), the bound for ŵ itself (j = 0): |ŵ(u)| ≤ whatC (1+T)^4 D_σ(u). -/
theorem norm_fourierHat_w_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (u : ℝ) :
    ‖fourierHat (w σ T) u‖ ≤ whatC * (1 + T) ^ 4 * Dsigma σ u := by
  have := norm_iteratedDeriv_fourierHat_w_le hσ0 hσ1 hT (j := 0) (by norm_num) u
  simpa using this

end ZetaGap.Paper1
