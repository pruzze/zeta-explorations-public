/-
  ZetaGap/Paper1/S5Perron.lean -- the Perron-type integral of the proof of Lemma
  lem:Ssum (line 1577 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M5b):

      (2πi)^{−1} ∫_{(1)} x^z z^{−j−1} dz = 1_{x>1} (log x)^j / j!      (j ≥ 1).

  Proved for every line Re z = c > 0 and every x > 0, by Mathlib's Mellin inversion
  theorem (`mellinInv_mellin_eq`) applied to f(t) = max(log t, 0)^j / j!, whose Mellin
  transform on Re s < 0 is (−s)^{−j−1}: with t = e^u it is Euler's integral
  ∫_0^∞ u^j e^{su} du / j! = Γ(j+1)(−s)^{−j−1}/j! (`integral_cpow_mul_exp_neg_mul_Ioi_complex`,
  M4b). f is continuous on (0,∞) because j ≥ 1; the line integrand is integrable
  because |z|^{−j−1} ≤ C(1+(Im z)²)^{−1} for j ≥ 1 (`integrable_perronKer`).
-/
import ZetaGap.Paper1.GammaIntegralComplex
import ZetaGap.Paper1.ContourStatement

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-- f_j(t) = max(log t, 0)^j / j!, i.e. 1_{t>1}(log t)^j/j! for t > 0 and j ≥ 1. -/
noncomputable def perronF (j : ℕ) (t : ℝ) : ℂ :=
  ((max (Real.log t) 0 ^ j / (j.factorial : ℝ) : ℝ) : ℂ)

theorem perronF_eq_ite {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t) :
    perronF j t = ((if 1 < t then Real.log t ^ j / (j.factorial : ℝ) else 0 : ℝ) : ℂ) := by
  unfold perronF
  split_ifs with h
  · rw [max_eq_left (Real.log_pos h).le]
  · rw [max_eq_right (Real.log_nonpos ht.le (not_lt.1 h)), zero_pow (by omega), zero_div]

theorem perronF_exp {j : ℕ} {u : ℝ} (hu : 0 < u) :
    perronF j (Real.exp u) = ((u ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by
  unfold perronF
  rw [Real.log_exp, max_eq_left hu.le]

theorem perronF_eq_zero {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (h0 : 0 < t) (ht : t ≤ 1) :
    perronF j t = 0 := by
  unfold perronF
  rw [max_eq_right (Real.log_nonpos h0.le ht), zero_pow (by omega), zero_div,
    Complex.ofReal_zero]

theorem continuousAt_perronF (j : ℕ) {x : ℝ} (hx : 0 < x) : ContinuousAt (perronF j) x := by
  unfold perronF
  apply Complex.continuous_ofReal.continuousAt.comp
  apply ContinuousAt.div_const
  apply ContinuousAt.pow
  exact (Real.continuousAt_log hx.ne').max continuousAt_const

/-- The substituted integrand: for u > 0 and any s,
    e^u · (e^u)^{s−1} f(e^u) = u^{(j+1)−1} e^{−(−s)u} / j!. -/
theorem perron_subst {j : ℕ} (s : ℂ) {u : ℝ} (hu : 0 < u) :
    (Real.exp u) • (((Real.exp u : ℝ) : ℂ) ^ (s - 1) • perronF j (Real.exp u))
      = ((j.factorial : ℂ))⁻¹ *
        ((u : ℂ) ^ (((j : ℂ) + 1) - 1) * Complex.exp (-((-s) * u))) := by
  rw [perronF_exp hu, add_sub_cancel_right, Complex.cpow_natCast]
  rw [Complex.ofReal_exp, ← Complex.exp_log (Complex.exp_ne_zero (u : ℂ))]
  rw [Complex.log_exp (by simp [Complex.ofReal_im]; linarith [Real.pi_pos])
    (by simp [Complex.ofReal_im]; linarith [Real.pi_pos])]
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Complex.ofReal_im]; linarith [Real.pi_pos])
    (by simp [Complex.ofReal_im]; linarith [Real.pi_pos])]
  rw [Complex.real_smul, smul_eq_mul]
  push_cast
  have h1 : Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (s - 1)) = Complex.exp (-(-s * u)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc Complex.exp (u : ℂ) * (Complex.exp ((u : ℂ) * (s - 1)) * ((u : ℂ) ^ j / (j.factorial : ℂ)))
      = (Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (s - 1))) *
          ((u : ℂ) ^ j / (j.factorial : ℂ)) := by ring
    _ = _ := by rw [h1]; ring

/-- f_j is Mellin convergent at every σ < 0. -/
theorem mellinConvergent_perronF {j : ℕ} (hj : 1 ≤ j) {σ : ℝ} (hσ : σ < 0) :
    MellinConvergent (perronF j) (σ : ℂ) := by
  unfold MellinConvergent
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := Ioc (0 : ℝ) 1))
      (fun t ht => ?_) measurableSet_Ioc
    rw [perronF_eq_zero hj ht.1 ht.2, smul_zero]
  · have h1 : (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    rw [h1, ← integrableOn_comp_exp_Ioi]
    have hG := (integrableOn_cpow_mul_exp_neg_mul_Ioi (a := (j : ℂ) + 1) (c := -(σ : ℂ))
      (by simp; positivity) (by simp; linarith)).const_mul ((j.factorial : ℂ))⁻¹
    refine IntegrableOn.congr_fun hG (fun u hu => ?_) measurableSet_Ioi
    exact (perron_subst (σ : ℂ) hu).symm

/-- **The Mellin transform of f_j**: for Re s < 0, ∫_0^∞ t^{s−1} f_j(t) dt = ((−s)^{j+1})^{−1}. -/
theorem mellin_perronF {j : ℕ} (hj : 1 ≤ j) {s : ℂ} (hs : s.re < 0) :
    mellin (perronF j) s = ((-s) ^ (j + 1))⁻¹ := by
  unfold mellin
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi zero_le_one) (fun t ht => by
      rw [perronF_eq_zero hj ht.1 (not_lt.1 ht.2), smul_zero])]
  have h1 : (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
  rw [h1, ← integral_comp_exp_Ioi]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => perron_subst s hu)]
  rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi_complex (by simp; positivity)
    (by simp; linarith)]
  have hΓ : Complex.Gamma ((j : ℂ) + 1) = (j.factorial : ℂ) := Complex.Gamma_nat_eq_factorial j
  rw [hΓ, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos j).ne'), one_mul]
  have : -((j : ℂ) + 1) = -(((j + 1 : ℕ) : ℂ)) := by push_cast; ring
  rw [this, Complex.cpow_neg, Complex.cpow_natCast]

/-- |w^{j+1}|^{−1} ≤ K (1 + (Im w)²)^{−1} on Re w = c > 0, for j ≥ 1. -/
theorem norm_inv_pow_le {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ‖(((c : ℂ) + y * I) ^ (j + 1))⁻¹‖
      ≤ (c ^ (j - 1))⁻¹ * (max 1 (c ^ 2)⁻¹) * (1 + y ^ 2)⁻¹ := by
  set w : ℂ := (c : ℂ) + y * I
  have hw2 : ‖w‖ ^ 2 = c ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [w, Complex.normSq_apply]; ring
  have hwc : c ≤ ‖w‖ := by
    have : c ^ 2 ≤ ‖w‖ ^ 2 := by rw [hw2]; nlinarith
    exact abs_le_of_sq_le_sq' this (norm_nonneg _) |>.2 |> fun h => by
      nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - c)]
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le hc hwc
  rw [norm_inv, norm_pow]
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hsplit : ‖w‖ ^ (k + 1 + 1) = ‖w‖ ^ k * ‖w‖ ^ 2 := by ring
  rw [hsplit, mul_inv]
  have hk : (‖w‖ ^ k)⁻¹ ≤ (c ^ k)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le hwc k)
  have hm : (‖w‖ ^ 2)⁻¹ ≤ max 1 (c ^ 2)⁻¹ * (1 + y ^ 2)⁻¹ := by
    rw [hw2]
    rcases le_or_gt 1 c with h1 | h1
    · have : 1 + y ^ 2 ≤ c ^ 2 + y ^ 2 := by nlinarith
      calc (c ^ 2 + y ^ 2)⁻¹ ≤ (1 + y ^ 2)⁻¹ := inv_anti₀ (by positivity) this
        _ ≤ max 1 (c ^ 2)⁻¹ * (1 + y ^ 2)⁻¹ := by
            have := le_max_left 1 (c ^ 2)⁻¹
            nlinarith [inv_pos.2 (show (0:ℝ) < 1 + y ^ 2 by positivity)]
    · have hc2 : 0 < c ^ 2 := by positivity
      have hc1 : c ^ 2 ≤ 1 := by nlinarith
      have : c ^ 2 * (1 + y ^ 2) ≤ c ^ 2 + y ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hc1 (sq_nonneg y)]
      calc (c ^ 2 + y ^ 2)⁻¹ ≤ (c ^ 2 * (1 + y ^ 2))⁻¹ := inv_anti₀ (by positivity) this
        _ = (c ^ 2)⁻¹ * (1 + y ^ 2)⁻¹ := mul_inv _ _
        _ ≤ max 1 (c ^ 2)⁻¹ * (1 + y ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  calc (‖w‖ ^ k)⁻¹ * (‖w‖ ^ 2)⁻¹ ≤ (c ^ k)⁻¹ * (max 1 (c ^ 2)⁻¹ * (1 + y ^ 2)⁻¹) :=
        mul_le_mul hk hm (by positivity) (by positivity)
    _ = _ := by ring

theorem continuous_inv_pow_line {j : ℕ} {c : ℝ} (hc : 0 < c) :
    Continuous (fun y : ℝ => (((c : ℂ) + y * I) ^ (j + 1))⁻¹) := by
  apply Continuous.inv₀ (by fun_prop)
  intro y h
  have := pow_eq_zero_iff (n := j + 1) (by omega) |>.1 h
  have hre := congrArg Complex.re this
  simp at hre
  linarith

theorem integrable_inv_pow_line {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => (((c : ℂ) + y * I) ^ (j + 1))⁻¹) := by
  refine (integrable_inv_one_add_sq.const_mul ((c ^ (j - 1))⁻¹ * (max 1 (c ^ 2)⁻¹))).mono'
    (continuous_inv_pow_line hc).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  exact norm_inv_pow_le hj hc y

/-- The line integrand x^z z^{−j−1} of the Perron integral. -/
noncomputable def perronKer (j : ℕ) (x : ℝ) (z : ℂ) : ℂ := (x : ℂ) ^ z * (z ^ (j + 1))⁻¹

/-- The Perron integrand is integrable on every line Re z = c > 0 (x > 0, j ≥ 1). -/
theorem integrable_perronKer {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ => perronKer j x ((c : ℂ) + y * I)) := by
  unfold perronKer
  have hcont : Continuous (fun y : ℝ => (x : ℂ) ^ ((c : ℂ) + y * I)) := by
    have : Continuous (fun y : ℝ => (c : ℂ) + y * I) := by fun_prop
    exact this.const_cpow (Or.inl (by exact_mod_cast hx.ne'))
  refine ((integrable_inv_pow_line hj hc).norm.const_mul (x ^ c)).mono'
    (hcont.mul (continuous_inv_pow_line hc)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- **The Perron integral** (line 1577): for j ≥ 1, c > 0 and x > 0,
    (2πi)^{−1} ∫_{(c)} x^z z^{−j−1} dz = 1_{x>1} (log x)^j / j!. -/
theorem perron_lineInt {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    lineInt (perronKer j x) c
      = ((if 1 < x then Real.log x ^ j / (j.factorial : ℝ) else 0 : ℝ) : ℂ) := by
  rw [← perronF_eq_ite hj hx]
  have hσ : -c < 0 := by linarith
  have hvert : VerticalIntegrable (mellin (perronF j)) (-c) := by
    unfold VerticalIntegrable
    have : (fun y : ℝ => mellin (perronF j) (((-c : ℝ) : ℂ) + y * I))
        = fun y : ℝ => (((c : ℂ) + (-y : ℝ) * I) ^ (j + 1))⁻¹ := by
      funext y
      rw [mellin_perronF hj (by simp; linarith)]
      congr 2; push_cast; ring
    rw [this]
    exact (integrable_inv_pow_line hj hc).comp_neg
  have hinv := mellinInv_mellin_eq (-c) (perronF j) hx
    (by exact_mod_cast mellinConvergent_perronF hj hσ) hvert (continuousAt_perronF j hx)
  rw [← hinv]
  unfold mellinInv lineInt perronKer
  rw [Complex.real_smul]
  congr 1
  · push_cast; ring
  · rw [← integral_neg_eq_self]
    congr 1
    funext y
    rw [smul_eq_mul, mellin_perronF hj (by simp; linarith)]
    congr 1
    · congr 1; push_cast; ring
    · congr 2; push_cast; ring

end ZetaGap.Paper1
