/-
  ZetaGap/Paper1/KernelPhi.lean -- the functions φ_j of Theorem 3.5(ii), |t| ≥ 1
  (milestone M4d; paper lines 659-663, 666-667):

      φ_0 := H,   φ_{j+1} := (e^u φ_j)',   so that
      φ_j = e^{(j−1/2)u} Σ_{i≤j} c_{j,i} ŵ^{(i)}  and  |φ_3(u)| ≪ (1+T)^4 e^{5u/2} D_σ(u),

  with the explicit coefficients c_{1,·} = (1/2, 1), c_{2,·} = (3/4, 2, 1),
  c_{3,·} = (15/8, 23/4, 9/2, 1) (the paper: "absolute real constants c_{j,i}"), the
  derivatives (e^u φ_j)' = φ_{j+1} for j = 0, 1, 2, and the bounds
  |φ_j(u)| ≤ c_j·whatC (1+T)^4 e^{(j−1/2)u} D_σ(u) with c_0 = 1, c_1 = 2, c_2 = 4, c_3 = 14,
  from Lemma 2.3(e) (M4c's `norm_iteratedDeriv_fourierHat_w_le`).

  Also here: ŵ^{(k)} is differentiable with derivative ŵ^{(k+1)} (so ŵ ∈ C^∞);
  the Gaussian envelope e^{k|u|} D_σ(u) ≤ e^{k/σ + 2k²/σ² + 1/8} e^{−σ²(|u|−1/σ)²/8}
  (M4c's `exp_half_abs_mul_Dsigma_le` is the case k = 1/2), its integrability and its
  limits at ±∞; the bounds a(u)^{−c} ≤ 2(u^{−c⁺} + 1) for u > 0 and
  (−a(u))^{−c} ≤ |u|^{−c⁺} + e^{c⁻|u|} for u < 0 ("a ≍ u near 0, 0 < a < 1 for u > 0,
  a⁻ ≤ e^{|u|} for u < 0", line 666-667); and the absolute convergence of
  ∫_0^∞ φ a^s du and ∫_{−∞}^0 φ (a⁻)^s du for Re s > −1 and every φ with
  |φ(u)| ≤ K e^{ku} D_σ(u) (line 665-666, "Both converge absolutely").

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.KernelRealB

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## ŵ is C^∞: the derivative of ŵ^{(k)} is ŵ^{(k+1)} -/

/-- ŵ^{(k)} has derivative ŵ^{(k+1)} at every u (differentiation under the integral sign,
    as in M4c's `iteratedDeriv_fourierR`). -/
theorem hasDerivAt_iteratedDeriv_fourierHat_w {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T)
    (k : ℕ) (u : ℝ) :
    HasDerivAt (iteratedDeriv k (fourierHat (w σ T)))
      (iteratedDeriv (k + 1) (fourierHat (w σ T)) u) u := by
  rw [iteratedDeriv_fourierHat_w_eq hσ0 hσ1 hT k, iteratedDeriv_fourierHat_w_eq hσ0 hσ1 hT (k + 1)]
  apply HasDerivAt.const_mul
  have hC := continuous_wR σ T
  have hint := integrable_moment_abs_wR hσ0 hσ1 hT
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := u) (s := univ)
    (F := fun (x : ℝ) τ => (wR σ T τ : ℂ) * (-(I * τ)) ^ k * Complex.exp (-(I * τ * x)))
    (F' := fun (x : ℝ) τ => (wR σ T τ : ℂ) * (-(I * τ)) ^ (k + 1) * Complex.exp (-(I * τ * x)))
    (bound := fun τ => (1 + |τ|) ^ (k + 1) * |wR σ T τ|)
    univ_mem
    (Filter.Eventually.of_forall fun x =>
      (integrable_fourierR_integrand hC (hint k) x).aestronglyMeasurable)
    (integrable_fourierR_integrand hC (hint k) u)
    (integrable_fourierR_integrand hC (hint (k + 1)) u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ x _ => by
      rw [norm_fourierR_integrand, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_pow_le_one_add_pow τ (k + 1)) (abs_nonneg _))
    (hint (k + 1))
    (Filter.Eventually.of_forall fun τ x _ => hasDerivAt_fourierR_integrand (wR σ T) k τ x)
  exact h.2

theorem continuous_iteratedDeriv_fourierHat_w {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T)
    (k : ℕ) : Continuous (iteratedDeriv k (fourierHat (w σ T))) :=
  continuous_iff_continuousAt.mpr fun u =>
    (hasDerivAt_iteratedDeriv_fourierHat_w hσ0 hσ1 hT k u).continuousAt

/-! ## The real exponential e^{cu} as a complex number -/

/-- e^{cu}, cast to ℂ. -/
noncomputable def expR (c u : ℝ) : ℂ := ((Real.exp (c * u) : ℝ) : ℂ)

theorem norm_expR (c u : ℝ) : ‖expR c u‖ = Real.exp (c * u) := by
  unfold expR
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem continuous_expR (c : ℝ) : Continuous (expR c) := by
  unfold expR; fun_prop

theorem expR_mul (c d u : ℝ) : expR c u * expR d u = expR (c + d) u := by
  unfold expR
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_mul]

theorem hasDerivAt_expR (c u : ℝ) : HasDerivAt (expR c) ((c : ℂ) * expR c u) u := by
  have h : HasDerivAt (fun u : ℝ => Real.exp (c * u)) (Real.exp (c * u) * c) u := by
    have := (Real.hasDerivAt_exp (c * u)).comp u ((hasDerivAt_id' u).const_mul c)
    rw [mul_one] at this
    exact this
  have := h.ofReal_comp
  unfold expR
  convert this using 1
  rw [Complex.ofReal_mul, mul_comm]

/-! ## The functions φ_0 = H, φ_1, φ_2, φ_3 (lines 659-662) -/

theorem Hker_eq_expR (σ T u : ℝ) :
    Hker σ T u = expR (-1 / 2) u * iteratedDeriv 0 (fourierHat (w σ T)) u := by
  unfold Hker expR
  rw [iteratedDeriv_zero]
  congr 2; ring

/-- φ_1 = e^{u/2}((1/2)ŵ + ŵ'). -/
noncomputable def phi1 (σ T : ℝ) (u : ℝ) : ℂ :=
  expR (1 / 2) u * (((1 / 2 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) u +
    iteratedDeriv 1 (fourierHat (w σ T)) u)

/-- φ_2 = e^{3u/2}((3/4)ŵ + 2ŵ' + ŵ''). -/
noncomputable def phi2 (σ T : ℝ) (u : ℝ) : ℂ :=
  expR (3 / 2) u * (((3 / 4 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) u +
    ((2 : ℝ) : ℂ) * iteratedDeriv 1 (fourierHat (w σ T)) u + iteratedDeriv 2 (fourierHat (w σ T)) u)

/-- φ_3 = e^{5u/2}((15/8)ŵ + (23/4)ŵ' + (9/2)ŵ'' + ŵ'''). -/
noncomputable def phi3 (σ T : ℝ) (u : ℝ) : ℂ :=
  expR (5 / 2) u * (((15 / 8 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) u +
    ((23 / 4 : ℝ) : ℂ) * iteratedDeriv 1 (fourierHat (w σ T)) u +
    ((9 / 2 : ℝ) : ℂ) * iteratedDeriv 2 (fourierHat (w σ T)) u +
    iteratedDeriv 3 (fourierHat (w σ T)) u)

/-- (e^u φ_0)' = φ_1 (line 660, j = 0). -/
theorem hasDerivAt_exp_mul_Hker {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (u : ℝ) :
    HasDerivAt (fun v => expR 1 v * Hker σ T v) (phi1 σ T u) u := by
  have hf : (fun v => expR 1 v * Hker σ T v) =
      fun v => expR (1 / 2) v * iteratedDeriv 0 (fourierHat (w σ T)) v := by
    funext v
    rw [Hker_eq_expR, ← mul_assoc, expR_mul]
    norm_num
  rw [hf]
  have h := (hasDerivAt_expR (1 / 2) u).mul (hasDerivAt_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 0 u)
  refine h.congr_deriv ?_
  unfold phi1
  try simp only [Pi.add_apply, Nat.reduceAdd]
  push_cast; ring

/-- (e^u φ_1)' = φ_2 (line 660, j = 1). -/
theorem hasDerivAt_exp_mul_phi1 {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (u : ℝ) :
    HasDerivAt (fun v => expR 1 v * phi1 σ T v) (phi2 σ T u) u := by
  have hf : (fun v => expR 1 v * phi1 σ T v) =
      fun v => expR (3 / 2) v * (((1 / 2 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) v +
        iteratedDeriv 1 (fourierHat (w σ T)) v) := by
    funext v
    unfold phi1
    rw [← mul_assoc, expR_mul]
    norm_num
  rw [hf]
  have hd0 := hasDerivAt_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 0 u
  have hd1 := hasDerivAt_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 1 u
  have h := (hasDerivAt_expR (3 / 2) u).mul ((hd0.const_mul (((1 / 2 : ℝ) : ℂ))).add hd1)
  refine h.congr_deriv ?_
  unfold phi2
  try simp only [Pi.add_apply, Nat.reduceAdd]
  push_cast; ring

/-- (e^u φ_2)' = φ_3 (line 660, j = 2). -/
theorem hasDerivAt_exp_mul_phi2 {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (u : ℝ) :
    HasDerivAt (fun v => expR 1 v * phi2 σ T v) (phi3 σ T u) u := by
  have hf : (fun v => expR 1 v * phi2 σ T v) =
      fun v => expR (5 / 2) v * (((3 / 4 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) v +
        ((2 : ℝ) : ℂ) * iteratedDeriv 1 (fourierHat (w σ T)) v +
        iteratedDeriv 2 (fourierHat (w σ T)) v) := by
    funext v
    unfold phi2
    rw [← mul_assoc, expR_mul]
    norm_num
  rw [hf]
  have hd0 := hasDerivAt_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 0 u
  have hd1 := hasDerivAt_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 1 u
  have hd2 := hasDerivAt_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 2 u
  have h := (hasDerivAt_expR (5 / 2) u).mul
    (((hd0.const_mul (((3 / 4 : ℝ) : ℂ))).add (hd1.const_mul (((2 : ℝ) : ℂ)))).add hd2)
  refine h.congr_deriv ?_
  unfold phi3
  try simp only [Pi.add_apply, Nat.reduceAdd]
  push_cast; ring

theorem continuous_phi1 {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    Continuous (phi1 σ T) := by
  unfold phi1
  have h0 := continuous_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 0
  have h1 := continuous_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 1
  have he := continuous_expR (1 / 2)
  fun_prop

theorem continuous_phi2 {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    Continuous (phi2 σ T) := by
  unfold phi2
  have h0 := continuous_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 0
  have h1 := continuous_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 1
  have h2 := continuous_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 2
  have he := continuous_expR (3 / 2)
  fun_prop

theorem continuous_phi3 {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    Continuous (phi3 σ T) := by
  unfold phi3
  have h0 := continuous_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 0
  have h1 := continuous_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 1
  have h2 := continuous_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 2
  have h3 := continuous_iteratedDeriv_fourierHat_w hσ0 hσ1 hT 3
  have he := continuous_expR (5 / 2)
  fun_prop

/-! ## The bounds |φ_j(u)| ≤ c_j whatC (1+T)^4 e^{(j−1/2)u} D_σ(u) (line 661-663) -/

theorem Dsigma_nonneg (σ u : ℝ) : 0 ≤ Dsigma σ u := (Real.exp_pos _).le

theorem Dsigma_le_one (σ u : ℝ) : Dsigma σ u ≤ 1 := by
  unfold Dsigma
  apply Real.exp_le_one_iff.mpr
  have : 0 ≤ σ ^ 2 * (max (|u| - 1 / σ) 0) ^ 2 := by positivity
  linarith

theorem continuous_Dsigma (σ : ℝ) : Continuous (Dsigma σ) := by
  unfold Dsigma
  fun_prop

/-- |H(u)| ≤ whatC (1+T)^4 e^{−u/2} D_σ(u) (the sharp form of M4c's `norm_Hker_le`). -/
theorem norm_Hker_le' {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (u : ℝ) :
    ‖Hker σ T u‖ ≤ 1 * (whatC * (1 + T) ^ 4) * (Real.exp (-1 / 2 * u) * Dsigma σ u) := by
  rw [Hker_eq_expR, norm_mul, norm_expR, iteratedDeriv_zero]
  have h := norm_fourierHat_w_le hσ0 hσ1 hT u
  have he := (Real.exp_pos (-1 / 2 * u)).le
  calc Real.exp (-1 / 2 * u) * ‖fourierHat (w σ T) u‖
      ≤ Real.exp (-1 / 2 * u) * (whatC * (1 + T) ^ 4 * Dsigma σ u) :=
        mul_le_mul_of_nonneg_left h he
    _ = 1 * (whatC * (1 + T) ^ 4) * (Real.exp (-1 / 2 * u) * Dsigma σ u) := by ring

theorem norm_phi1_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (u : ℝ) :
    ‖phi1 σ T u‖ ≤ 2 * (whatC * (1 + T) ^ 4) * (Real.exp (1 / 2 * u) * Dsigma σ u) := by
  unfold phi1
  rw [norm_mul, norm_expR]
  set B := whatC * (1 + T) ^ 4 * Dsigma σ u with hB
  have hB0 : 0 ≤ B := by
    rw [hB]; exact mul_nonneg (mul_nonneg whatC_pos.le (by positivity)) (Dsigma_nonneg σ u)
  have h0 : ‖iteratedDeriv 0 (fourierHat (w σ T)) u‖ ≤ B :=
    norm_iteratedDeriv_fourierHat_w_le hσ0 hσ1 hT (by norm_num) u
  have h1 : ‖iteratedDeriv 1 (fourierHat (w σ T)) u‖ ≤ B :=
    norm_iteratedDeriv_fourierHat_w_le hσ0 hσ1 hT (by norm_num) u
  have hsum : ‖((1 / 2 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) u +
      iteratedDeriv 1 (fourierHat (w σ T)) u‖ ≤ 2 * B := by
    calc _ ≤ ‖((1 / 2 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) u‖ +
          ‖iteratedDeriv 1 (fourierHat (w σ T)) u‖ := norm_add_le _ _
      _ = 1 / 2 * ‖iteratedDeriv 0 (fourierHat (w σ T)) u‖ +
          ‖iteratedDeriv 1 (fourierHat (w σ T)) u‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      _ ≤ 1 / 2 * B + B := by gcongr
      _ ≤ 2 * B := by linarith
  have he := (Real.exp_pos (1 / 2 * u)).le
  calc Real.exp (1 / 2 * u) * ‖_‖ ≤ Real.exp (1 / 2 * u) * (2 * B) :=
        mul_le_mul_of_nonneg_left hsum he
    _ = 2 * (whatC * (1 + T) ^ 4) * (Real.exp (1 / 2 * u) * Dsigma σ u) := by rw [hB]; ring

theorem norm_phi2_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (u : ℝ) :
    ‖phi2 σ T u‖ ≤ 4 * (whatC * (1 + T) ^ 4) * (Real.exp (3 / 2 * u) * Dsigma σ u) := by
  unfold phi2
  rw [norm_mul, norm_expR]
  set B := whatC * (1 + T) ^ 4 * Dsigma σ u with hB
  have hB0 : 0 ≤ B := by
    rw [hB]; exact mul_nonneg (mul_nonneg whatC_pos.le (by positivity)) (Dsigma_nonneg σ u)
  have h0 : ‖iteratedDeriv 0 (fourierHat (w σ T)) u‖ ≤ B :=
    norm_iteratedDeriv_fourierHat_w_le hσ0 hσ1 hT (by norm_num) u
  have h1 : ‖iteratedDeriv 1 (fourierHat (w σ T)) u‖ ≤ B :=
    norm_iteratedDeriv_fourierHat_w_le hσ0 hσ1 hT (by norm_num) u
  have h2 : ‖iteratedDeriv 2 (fourierHat (w σ T)) u‖ ≤ B :=
    norm_iteratedDeriv_fourierHat_w_le hσ0 hσ1 hT (by norm_num) u
  have hsum : ‖((3 / 4 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) u +
      ((2 : ℝ) : ℂ) * iteratedDeriv 1 (fourierHat (w σ T)) u +
      iteratedDeriv 2 (fourierHat (w σ T)) u‖ ≤ 4 * B := by
    calc _ ≤ ‖((3 / 4 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) u +
            ((2 : ℝ) : ℂ) * iteratedDeriv 1 (fourierHat (w σ T)) u‖ +
          ‖iteratedDeriv 2 (fourierHat (w σ T)) u‖ := norm_add_le _ _
      _ ≤ ‖((3 / 4 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) u‖ +
          ‖((2 : ℝ) : ℂ) * iteratedDeriv 1 (fourierHat (w σ T)) u‖ +
          ‖iteratedDeriv 2 (fourierHat (w σ T)) u‖ := by gcongr; exact norm_add_le _ _
      _ = 3 / 4 * ‖iteratedDeriv 0 (fourierHat (w σ T)) u‖ +
          2 * ‖iteratedDeriv 1 (fourierHat (w σ T)) u‖ +
          ‖iteratedDeriv 2 (fourierHat (w σ T)) u‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
      _ ≤ 3 / 4 * B + 2 * B + B := by gcongr
      _ ≤ 4 * B := by linarith
  have he := (Real.exp_pos (3 / 2 * u)).le
  calc Real.exp (3 / 2 * u) * ‖_‖ ≤ Real.exp (3 / 2 * u) * (4 * B) :=
        mul_le_mul_of_nonneg_left hsum he
    _ = 4 * (whatC * (1 + T) ^ 4) * (Real.exp (3 / 2 * u) * Dsigma σ u) := by rw [hB]; ring

/-- |φ_3(u)| ≤ 14 whatC (1+T)^4 e^{5u/2} D_σ(u) (line 662-663; 15/8 + 23/4 + 9/2 + 1 = 105/8 ≤ 14). -/
theorem norm_phi3_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (u : ℝ) :
    ‖phi3 σ T u‖ ≤ 14 * (whatC * (1 + T) ^ 4) * (Real.exp (5 / 2 * u) * Dsigma σ u) := by
  unfold phi3
  rw [norm_mul, norm_expR]
  set B := whatC * (1 + T) ^ 4 * Dsigma σ u with hB
  have hB0 : 0 ≤ B := by
    rw [hB]; exact mul_nonneg (mul_nonneg whatC_pos.le (by positivity)) (Dsigma_nonneg σ u)
  have h0 : ‖iteratedDeriv 0 (fourierHat (w σ T)) u‖ ≤ B :=
    norm_iteratedDeriv_fourierHat_w_le hσ0 hσ1 hT (by norm_num) u
  have h1 : ‖iteratedDeriv 1 (fourierHat (w σ T)) u‖ ≤ B :=
    norm_iteratedDeriv_fourierHat_w_le hσ0 hσ1 hT (by norm_num) u
  have h2 : ‖iteratedDeriv 2 (fourierHat (w σ T)) u‖ ≤ B :=
    norm_iteratedDeriv_fourierHat_w_le hσ0 hσ1 hT (by norm_num) u
  have h3 : ‖iteratedDeriv 3 (fourierHat (w σ T)) u‖ ≤ B :=
    norm_iteratedDeriv_fourierHat_w_le hσ0 hσ1 hT (by norm_num) u
  have hsum : ‖((15 / 8 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) u +
      ((23 / 4 : ℝ) : ℂ) * iteratedDeriv 1 (fourierHat (w σ T)) u +
      ((9 / 2 : ℝ) : ℂ) * iteratedDeriv 2 (fourierHat (w σ T)) u +
      iteratedDeriv 3 (fourierHat (w σ T)) u‖ ≤ 14 * B := by
    calc _ ≤ ‖((15 / 8 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) u +
            ((23 / 4 : ℝ) : ℂ) * iteratedDeriv 1 (fourierHat (w σ T)) u +
            ((9 / 2 : ℝ) : ℂ) * iteratedDeriv 2 (fourierHat (w σ T)) u‖ +
          ‖iteratedDeriv 3 (fourierHat (w σ T)) u‖ := norm_add_le _ _
      _ ≤ ‖((15 / 8 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) u +
            ((23 / 4 : ℝ) : ℂ) * iteratedDeriv 1 (fourierHat (w σ T)) u‖ +
          ‖((9 / 2 : ℝ) : ℂ) * iteratedDeriv 2 (fourierHat (w σ T)) u‖ +
          ‖iteratedDeriv 3 (fourierHat (w σ T)) u‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖((15 / 8 : ℝ) : ℂ) * iteratedDeriv 0 (fourierHat (w σ T)) u‖ +
          ‖((23 / 4 : ℝ) : ℂ) * iteratedDeriv 1 (fourierHat (w σ T)) u‖ +
          ‖((9 / 2 : ℝ) : ℂ) * iteratedDeriv 2 (fourierHat (w σ T)) u‖ +
          ‖iteratedDeriv 3 (fourierHat (w σ T)) u‖ := by gcongr; exact norm_add_le _ _
      _ = 15 / 8 * ‖iteratedDeriv 0 (fourierHat (w σ T)) u‖ +
          23 / 4 * ‖iteratedDeriv 1 (fourierHat (w σ T)) u‖ +
          9 / 2 * ‖iteratedDeriv 2 (fourierHat (w σ T)) u‖ +
          ‖iteratedDeriv 3 (fourierHat (w σ T)) u‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num),
            abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
      _ ≤ 15 / 8 * B + 23 / 4 * B + 9 / 2 * B + B := by gcongr
      _ ≤ 14 * B := by linarith
  have he := (Real.exp_pos (5 / 2 * u)).le
  calc Real.exp (5 / 2 * u) * ‖_‖ ≤ Real.exp (5 / 2 * u) * (14 * B) :=
        mul_le_mul_of_nonneg_left hsum he
    _ = 14 * (whatC * (1 + T) ^ 4) * (Real.exp (5 / 2 * u) * Dsigma σ u) := by rw [hB]; ring

/-! ## The Gaussian envelope of e^{k|u|} D_σ(u) -/

/-- e^{k|u|} D_σ(u) ≤ e^{k/σ + 2k²/σ² + 1/8} exp(−(|u|−1/σ)²/(4(√2/σ)²)) for k ≥ 0
    (M4c's `exp_half_abs_mul_Dsigma_le` is k = 1/2). -/
theorem exp_mul_abs_mul_Dsigma_le {σ : ℝ} (hσ0 : 0 < σ) {k : ℝ} (hk : 0 ≤ k) (u : ℝ) :
    Real.exp (k * |u|) * Dsigma σ u ≤ Real.exp (k / σ + 2 * k ^ 2 / σ ^ 2 + 1 / 8) *
      Real.exp (-((|u| - 1 / σ) ^ 2) / (4 * (Real.sqrt 2 / σ) ^ 2)) := by
  unfold Dsigma
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : (Real.sqrt 2 / σ) ^ 2 = 2 / σ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  rw [hs]
  have hσ2 : 0 < σ ^ 2 := by positivity
  have h8 : 4 * (2 / σ ^ 2) = 8 / σ ^ 2 := by ring
  rw [h8]
  have hdiv : ∀ x : ℝ, -(x ^ 2) / (8 / σ ^ 2) = -(σ ^ 2 * x ^ 2 / 8) := by
    intro x; field_simp
  rw [hdiv]
  have h2k : 2 * k ^ 2 / σ ^ 2 = 2 * (k / σ) ^ 2 := by field_simp
  rw [h2k]
  have hu0 := abs_nonneg u
  have hkσ : k / σ * σ = k := div_mul_cancel₀ k hσ0.ne'
  rcases le_or_gt |u| (1 / σ) with h | h
  · rw [max_eq_right (by linarith)]
    have h1 : k * |u| ≤ k / σ := by
      calc k * |u| ≤ k * (1 / σ) := mul_le_mul_of_nonneg_left h hk
        _ = k / σ := by ring
    have h2 : σ ^ 2 * (1 / σ) ^ 2 = 1 := by field_simp
    have h5 : σ ^ 2 * (|u| - 1 / σ) ^ 2 ≤ 1 := by
      have h3 : (|u| - 1 / σ) ^ 2 ≤ (1 / σ) ^ 2 := by nlinarith
      nlinarith
    have h6 : 0 ≤ (k / σ) ^ 2 := sq_nonneg _
    nlinarith
  · rw [max_eq_left (by linarith)]
    set y := |u| - 1 / σ with hy
    have hy0 : 0 ≤ y := by linarith
    have hu : |u| = y + 1 / σ := by rw [hy]; ring
    rw [hu]
    have e2 : σ * y * (k / σ) = k * y := by
      field_simp
    have key : k * y - σ ^ 2 * y ^ 2 / 8 ≤ 2 * (k / σ) ^ 2 := by
      nlinarith [sq_nonneg (σ * y - 4 * (k / σ)), e2]
    have h7 : k * (1 / σ) = k / σ := by ring
    nlinarith [key, h7]

theorem integrable_exp_mul_abs_mul_Dsigma {σ : ℝ} (hσ0 : 0 < σ) {k : ℝ} (hk : 0 ≤ k) :
    Integrable fun u : ℝ => Real.exp (k * |u|) * Dsigma σ u := by
  have hσ' : 0 < Real.sqrt 2 / σ := by positivity
  have henv := (integrable_envelope hσ' (1 / σ)).const_mul
    (Real.exp (k / σ + 2 * k ^ 2 / σ ^ 2 + 1 / 8))
  refine henv.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · have := continuous_Dsigma σ
    exact (by fun_prop : Continuous fun u : ℝ => Real.exp (k * |u|) * Dsigma σ u).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Dsigma_nonneg σ u))]
    exact exp_mul_abs_mul_Dsigma_le hσ0 hk u

/-- e^{k|u|} D_σ(u) → 0 along any filter on which |u| → ∞ (the Gaussian factor, line 671). -/
theorem tendsto_exp_mul_abs_mul_Dsigma {σ : ℝ} (hσ0 : 0 < σ) {k : ℝ} (hk : 0 ≤ k) {l : Filter ℝ}
    (hl : Tendsto (fun u : ℝ => |u|) l atTop) :
    Tendsto (fun u : ℝ => Real.exp (k * |u|) * Dsigma σ u) l (𝓝 0) := by
  have hpos : 0 < 4 * (Real.sqrt 2 / σ) ^ 2 := by positivity
  have h2 : Tendsto (fun u : ℝ => (|u| - 1 / σ) ^ 2) l atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp (tendsto_atTop_add_const_right l (-(1 / σ)) hl)
  have h3 := tendsto_neg_atTop_atBot.comp (h2.atTop_div_const hpos)
  have h4 : Tendsto (fun u : ℝ => Real.exp (k / σ + 2 * k ^ 2 / σ ^ 2 + 1 / 8) *
      Real.exp (-((|u| - 1 / σ) ^ 2) / (4 * (Real.sqrt 2 / σ) ^ 2))) l (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp h3).const_mul (Real.exp (k / σ + 2 * k ^ 2 / σ ^ 2 + 1 / 8))
    rw [mul_zero] at this
    refine this.congr fun u => ?_
    simp only [Function.comp]
    congr 2
    ring
  refine squeeze_zero (fun u => mul_nonneg (Real.exp_pos _).le (Dsigma_nonneg σ u))
    (fun u => exp_mul_abs_mul_Dsigma_le hσ0 hk u) h4

/-! ## The size of a(u) and a⁻(u) = −a(u) (line 666-667) -/

theorem aFun_lt_one (u : ℝ) : aFun u < 1 := by
  unfold aFun; linarith [Real.exp_pos (-u)]

/-- For u > 0 and c < 1: a(u)^{−c} ≤ 2 (u^{−max(c,0)} + 1) (from a ≥ min(u,1)/2 and a < 1). -/
theorem aFun_rpow_neg_le {u c : ℝ} (hu : 0 < u) (hc : c < 1) :
    aFun u ^ (-c) ≤ 2 * (u ^ (-(max c 0)) + 1) := by
  have ha := aFun_pos_of_pos hu
  have ha1 := (aFun_lt_one u).le
  set c' := max c 0 with hc'
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hc'1 : c' < 1 := max_lt hc one_pos
  have hcc' : c ≤ c' := le_max_left _ _
  have h1 : aFun u ^ (-c) ≤ aFun u ^ (-c') :=
    Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)
  have hmin := abs_aFun_ge u
  rw [abs_of_pos hu, abs_of_pos ha] at hmin
  have hmin0 : 0 < min u 1 / 2 := by positivity
  have h2 : aFun u ^ (-c') ≤ (min u 1 / 2) ^ (-c') :=
    Real.rpow_le_rpow_of_nonpos hmin0 hmin (by linarith)
  have h3 : (min u 1 / 2) ^ (-c') = (min u 1) ^ (-c') * 2 ^ c' := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv, inv_inv]
  have h4 : (2 : ℝ) ^ c' ≤ 2 := by
    calc (2 : ℝ) ^ c' ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc'1.le
      _ = 2 := Real.rpow_one 2
  have h5 : (min u 1) ^ (-c') ≤ u ^ (-c') + 1 := by
    rcases le_or_gt u 1 with hu1 | hu1
    · rw [min_eq_left hu1]; linarith
    · rw [min_eq_right hu1.le, Real.one_rpow]
      linarith [Real.rpow_nonneg hu.le (-c')]
  have h6 : 0 ≤ (min u 1) ^ (-c') := Real.rpow_nonneg (by positivity) _
  calc aFun u ^ (-c) ≤ (min u 1 / 2) ^ (-c') := h1.trans h2
    _ = (min u 1) ^ (-c') * 2 ^ c' := h3
    _ ≤ (u ^ (-c') + 1) * 2 := mul_le_mul h5 h4 (by positivity) (by positivity)
    _ = 2 * (u ^ (-c') + 1) := by ring

/-- For u < 0: |u| ≤ a⁻(u) = e^{|u|} − 1. -/
theorem abs_le_neg_aFun {u : ℝ} (hu : u < 0) : |u| ≤ -aFun u := by
  unfold aFun
  rw [abs_of_neg hu]
  linarith [Real.add_one_le_exp (-u)]

/-- For u < 0: a⁻(u) ≤ e^{|u|}. -/
theorem neg_aFun_le_exp {u : ℝ} (hu : u < 0) : -aFun u ≤ Real.exp |u| := by
  unfold aFun
  rw [abs_of_neg hu]
  linarith

/-- For u < 0: (a⁻(u))^{−c} ≤ |u|^{−max(c,0)} + e^{max(−c,0)|u|}. -/
theorem neg_aFun_rpow_neg_le {u c : ℝ} (hu : u < 0) :
    (-aFun u) ^ (-c) ≤ |u| ^ (-(max c 0)) + Real.exp (max (-c) 0 * |u|) := by
  have ha : 0 < -aFun u := by linarith [aFun_neg_of_neg hu]
  have hu0 : 0 < |u| := abs_pos.mpr hu.ne
  rcases le_or_gt 0 c with hc | hc
  · rw [max_eq_left hc, max_eq_right (by linarith), zero_mul, Real.exp_zero]
    have : (-aFun u) ^ (-c) ≤ |u| ^ (-c) :=
      Real.rpow_le_rpow_of_nonpos hu0 (abs_le_neg_aFun hu) (by linarith)
    linarith
  · rw [max_eq_right hc.le, max_eq_left (by linarith), neg_zero, Real.rpow_zero]
    have : (-aFun u) ^ (-c) ≤ (Real.exp |u|) ^ (-c) :=
      Real.rpow_le_rpow ha.le (neg_aFun_le_exp hu) (by linarith)
    rw [← Real.exp_mul, mul_comm] at this
    linarith

/-! ## Absolute convergence of ∫ φ a^s on (0,∞) and ∫ φ (a⁻)^s on (−∞,0) for Re s > −1 -/

/-- |u|^{−c} e^{k|u|} D_σ(u) is integrable for 0 ≤ c < 1, k ≥ 0 (split at |u| = 1). -/
theorem integrable_abs_rpow_mul_envelope {σ : ℝ} (hσ0 : 0 < σ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {k : ℝ} (hk : 0 ≤ k) :
    Integrable fun u : ℝ => |u| ^ (-c) * (Real.exp (k * |u|) * Dsigma σ u) := by
  have hD := continuous_Dsigma σ
  have hcont : Continuous fun u : ℝ => Real.exp (k * |u|) * Dsigma σ u := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => |u| ^ (-c) * (Real.exp (k * |u|) * Dsigma σ u)) volume := by
    apply Measurable.aestronglyMeasurable
    exact (measurable_id.abs.pow_const _).mul hcont.measurable
  have hnn : ∀ u : ℝ, 0 ≤ |u| ^ (-c) * (Real.exp (k * |u|) * Dsigma σ u) := fun u =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg u) _)
      (mul_nonneg (Real.exp_pos _).le (Dsigma_nonneg σ u))
  have hIcc : IntegrableOn (fun u : ℝ => |u| ^ (-c) * (Real.exp (k * |u|) * Dsigma σ u))
      (Icc (-1) 1) := by
    refine ((integrableOn_abs_rpow_Icc hc1).mul_const (Real.exp k)).mono' hmeas.restrict ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn u)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (abs_nonneg u) _)
    have hu1 : |u| ≤ 1 := abs_le.mpr hu
    calc Real.exp (k * |u|) * Dsigma σ u ≤ Real.exp k * 1 :=
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (Dsigma_le_one σ u) (Dsigma_nonneg σ u)
            (Real.exp_pos _).le
      _ = Real.exp k := mul_one _
  have hcompl : IntegrableOn (fun u : ℝ => |u| ^ (-c) * (Real.exp (k * |u|) * Dsigma σ u))
      (Icc (-1) 1)ᶜ := by
    refine (integrable_exp_mul_abs_mul_Dsigma hσ0 hk).integrableOn.mono' hmeas.restrict ?_
    rw [ae_restrict_iff' measurableSet_Icc.compl]
    refine Filter.Eventually.of_forall fun u hu => ?_
    have h1 : 1 ≤ |u| := by
      by_contra hcon
      push Not at hcon
      exact hu ⟨(abs_le.mp hcon.le).1, (abs_le.mp hcon.le).2⟩
    have h2 : |u| ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn u)]
    calc |u| ^ (-c) * (Real.exp (k * |u|) * Dsigma σ u)
        ≤ 1 * (Real.exp (k * |u|) * Dsigma σ u) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.exp_pos _).le (Dsigma_nonneg σ u))
      _ = Real.exp (k * |u|) * Dsigma σ u := one_mul _
  have := hIcc.union hcompl
  rwa [union_compl_self, integrableOn_univ] at this

theorem measurable_aFun_cpow (s : ℂ) : Measurable fun u : ℝ => ((aFun u : ℝ) : ℂ) ^ s :=
  (Complex.measurable_ofReal.comp continuous_aFun.measurable).pow_const s

theorem measurable_neg_aFun_cpow (s : ℂ) : Measurable fun u : ℝ => ((-aFun u : ℝ) : ℂ) ^ s :=
  (Complex.measurable_ofReal.comp continuous_aFun.measurable.neg).pow_const s

/-- **Absolute convergence on (0,∞)** (line 665-666): for Re s > −1 and continuous φ with
    |φ(u)| ≤ K e^{ku} D_σ(u), the function φ(u) a(u)^s is integrable on (0,∞). -/
theorem integrableOn_Ioi_mul_aFun_cpow {σ : ℝ} (hσ0 : 0 < σ) {φ : ℝ → ℂ} (hφc : Continuous φ)
    {K k : ℝ} (hK : 0 ≤ K) (hφ : ∀ u, ‖φ u‖ ≤ K * (Real.exp (k * u) * Dsigma σ u))
    {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun u : ℝ => φ u * ((aFun u : ℝ) : ℂ) ^ s) (Ioi 0) := by
  set c' := max (-s.re) 0 with hc'
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hc'1 : c' < 1 := max_lt (by linarith) one_pos
  have hk' : 0 ≤ |k| := abs_nonneg k
  have hdom : Integrable fun u : ℝ =>
      K * 2 * ((|u| ^ (-c') + 1) * (Real.exp (|k| * |u|) * Dsigma σ u)) := by
    have h1 := integrable_abs_rpow_mul_envelope hσ0 hc'0 hc'1 hk'
    have h2 := integrable_exp_mul_abs_mul_Dsigma hσ0 hk'
    have := (h1.add h2).const_mul (K * 2)
    refine this.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply]; ring
  refine hdom.integrableOn.mono' ?_ ?_
  · exact (hφc.measurable.mul (measurable_aFun_cpow s)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu : 0 < u := hu
    have ha := aFun_pos_of_pos hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha]
    have h1 : aFun u ^ s.re ≤ 2 * (|u| ^ (-c') + 1) := by
      rw [abs_of_pos hu]
      have := aFun_rpow_neg_le hu (c := -s.re) (by linarith)
      rwa [neg_neg] at this
    have h2 : Real.exp (k * u) ≤ Real.exp (|k| * |u|) := by
      apply Real.exp_le_exp.mpr
      calc k * u ≤ |k * u| := le_abs_self _
        _ = |k| * |u| := abs_mul k u
    have hD := Dsigma_nonneg σ u
    calc ‖φ u‖ * aFun u ^ s.re
        ≤ (K * (Real.exp (k * u) * Dsigma σ u)) * (2 * (|u| ^ (-c') + 1)) :=
          mul_le_mul (hφ u) h1 (Real.rpow_nonneg ha.le _) (by positivity)
      _ ≤ (K * (Real.exp (|k| * |u|) * Dsigma σ u)) * (2 * (|u| ^ (-c') + 1)) := by gcongr
      _ = K * 2 * ((|u| ^ (-c') + 1) * (Real.exp (|k| * |u|) * Dsigma σ u)) := by ring

/-- **Absolute convergence on (−∞,0)** (line 665-666): for Re s > −1 and continuous φ with
    |φ(u)| ≤ K e^{ku} D_σ(u), the function φ(u) (−a(u))^s is integrable on (−∞,0). -/
theorem integrableOn_Iio_mul_neg_aFun_cpow {σ : ℝ} (hσ0 : 0 < σ) {φ : ℝ → ℂ} (hφc : Continuous φ)
    {K k : ℝ} (hK : 0 ≤ K) (hφ : ∀ u, ‖φ u‖ ≤ K * (Real.exp (k * u) * Dsigma σ u))
    {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun u : ℝ => φ u * ((-aFun u : ℝ) : ℂ) ^ s) (Iio 0) := by
  set c' := max (-s.re) 0 with hc'
  set m := max s.re 0 with hm
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hc'1 : c' < 1 := max_lt (by linarith) one_pos
  have hm0 : 0 ≤ m := le_max_right _ _
  have hk' : 0 ≤ |k| := abs_nonneg k
  have hdom : Integrable fun u : ℝ =>
      K * (|u| ^ (-c') * (Real.exp (|k| * |u|) * Dsigma σ u) +
        Real.exp ((m + |k|) * |u|) * Dsigma σ u) := by
    have h1 := integrable_abs_rpow_mul_envelope hσ0 hc'0 hc'1 hk'
    have h2 := integrable_exp_mul_abs_mul_Dsigma hσ0 (k := m + |k|) (by positivity)
    exact (h1.add h2).const_mul K
  refine hdom.integrableOn.mono' ?_ ?_
  · exact (hφc.measurable.mul (measurable_neg_aFun_cpow s)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Iio]
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu : u < 0 := hu
    have ha : 0 < -aFun u := by linarith [aFun_neg_of_neg hu]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha]
    have h1 : (-aFun u) ^ s.re ≤ |u| ^ (-c') + Real.exp (m * |u|) := by
      have := neg_aFun_rpow_neg_le hu (c := -s.re)
      simp only [neg_neg] at this
      exact this
    have h2 : Real.exp (k * u) ≤ Real.exp (|k| * |u|) := by
      apply Real.exp_le_exp.mpr
      calc k * u ≤ |k * u| := le_abs_self _
        _ = |k| * |u| := abs_mul k u
    have hD := Dsigma_nonneg σ u
    have h3 : Real.exp (|k| * |u|) * Real.exp (m * |u|) = Real.exp ((m + |k|) * |u|) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖φ u‖ * (-aFun u) ^ s.re
        ≤ (K * (Real.exp (k * u) * Dsigma σ u)) * (|u| ^ (-c') + Real.exp (m * |u|)) :=
          mul_le_mul (hφ u) h1 (Real.rpow_nonneg ha.le _) (by positivity)
      _ ≤ (K * (Real.exp (|k| * |u|) * Dsigma σ u)) * (|u| ^ (-c') + Real.exp (m * |u|)) := by
          gcongr
      _ = K * (|u| ^ (-c') * (Real.exp (|k| * |u|) * Dsigma σ u) +
            (Real.exp (|k| * |u|) * Real.exp (m * |u|)) * Dsigma σ u) := by ring
      _ = K * (|u| ^ (-c') * (Real.exp (|k| * |u|) * Dsigma σ u) +
            Real.exp ((m + |k|) * |u|) * Dsigma σ u) := by rw [h3]

theorem integrableOn_Iic_mul_neg_aFun_cpow {σ : ℝ} (hσ0 : 0 < σ) {φ : ℝ → ℂ} (hφc : Continuous φ)
    {K k : ℝ} (hK : 0 ≤ K) (hφ : ∀ u, ‖φ u‖ ≤ K * (Real.exp (k * u) * Dsigma σ u))
    {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun u : ℝ => φ u * ((-aFun u : ℝ) : ℂ) ^ s) (Iic 0) :=
  (integrableOn_Iic_iff_integrableOn_Iio).mpr (integrableOn_Iio_mul_neg_aFun_cpow hσ0 hφc hK hφ hs)

end ZetaGap.Paper1
