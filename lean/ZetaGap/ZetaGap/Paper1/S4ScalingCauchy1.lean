/-
  ZetaGap/Paper1/S4ScalingCauchy1.lean -- (eq:gen) of paper 1 at the level of Dirichlet series, nu = 1
  (Section 4.5, lines 1165-1169 and 1256-1260 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`;
  milestone M6f).

  Lambda = -d/dalpha c_alpha at 0 and log = -d/dbeta e_beta at 0, so a_1 = Lambda * log is
  d/dbeta d/dalpha (c_alpha * e_beta) at 0; the derivatives are written as the Cauchy integrals
  `ccSc rho` on circles of radius rho.

  * `circleIntegral_tsumSc`: circle integral of an absolutely, uniformly summable series of
    continuous functions = sum of the circle integrals (dominated convergence);
  * `a1_eq_ccSc`: a_1(n) as the iterated Cauchy integral of f^{(1)}(n) = (c_alpha * e_beta)(n)
    (a finite sum of entire functions; Cauchy's formula for f'(0) twice);
  * `GfEu_a1_eq_ccSc`: the same for G_f(s,w), f = a_1 vs f = f^{(1)}, for 6/5 <= Re s <= 3/2,
    Re w = 1, 0 < rho <= 1/20. G_f is written as one sum over triples (k,l,m)
    (`scCa_GfEu_eq_tsum`), dominated on the circles by K k^{-5/4} l^{-15/8} m^{-43/40}
    (`scCa_bound`), and both Cauchy integrals are taken termwise (`scCa_ccSc_tsum`).
  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingDefs


open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-- A circle integral of an absolutely and uniformly summable series of continuous functions is
    the sum of the circle integrals. -/
theorem circleIntegral_tsumSc {ι : Type*} [Countable ι] {c : ℂ} {R : ℝ} {f : ι → ℂ → ℂ}
    {u : ι → ℝ} (hu : Summable u) (hc : ∀ i, ContinuousOn (f i) (Metric.sphere c |R|))
    (hb : ∀ i, ∀ z ∈ Metric.sphere c |R|, ‖f i z‖ ≤ u i) :
    (∮ z in C(c, R), ∑' i, f i z) = ∑' i, ∮ z in C(c, R), f i z := by
  unfold circleIntegral
  have hcont : ∀ i, Continuous (fun θ : ℝ => deriv (circleMap c R) θ • f i (circleMap c R θ)) := by
    intro i
    have h1 : Continuous (fun θ : ℝ => deriv (circleMap c R) θ) := by
      rw [funext (deriv_circleMap c R)]
      fun_prop
    exact h1.smul ((hc i).comp_continuous (continuous_circleMap c R)
      (circleMap_mem_sphere' c R))
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun i _ => |R| * u i) (fun i => (hcont i).aestronglyMeasurable) ?_ ?_ ?_ ?_).tsum_eq.symm
  · intro i
    refine ae_of_all _ fun θ _ => ?_
    have h := hb i _ (circleMap_mem_sphere' c R θ)
    simp only [deriv_circleMap, smul_eq_mul, norm_mul, norm_circleMap_zero, norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg R)
  · exact ae_of_all _ fun θ _ => hu.mul_left |R|
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun θ _ => ?_
    have hs : Summable fun i => f i (circleMap c R θ) :=
      Summable.of_norm_bounded hu (fun i => hb i _ (circleMap_mem_sphere' c R θ))
    exact hs.hasSum.const_smul _

/-- `ccSc ρ f` only depends on f on the circle |z| = ρ. -/
theorem scCa_ccSc_congr {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℂ → ℂ} (h : EqOn f g (Metric.sphere 0 ρ)) :
    ccSc ρ f = ccSc ρ g := by
  unfold ccSc resCirc
  congr 1
  exact circleIntegral.integral_congr hρ (fun z hz => by simp only [h hz])

theorem scCa_ccSc_const_mul (ρ : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    ccSc ρ (fun z => a * f z) = a * ccSc ρ f := by
  unfold ccSc
  simp_rw [mul_div_assoc]
  exact resCirc_const_mul _ _ _ a

/-- Cauchy's formula: for f entire, `ccSc ρ f = f'(0)`. -/
theorem scCa_ccSc_eq_deriv {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ccSc ρ f = deriv f 0 := by
  have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    isOpen_univ (c := 0) (w₀ := 0) (R := ρ) (subset_univ _) hf.differentiableOn
    (Metric.mem_ball_self hρ)
  rw [← h]
  unfold ccSc resCirc
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm (f _)]

/-- The Cauchy estimate: |f| ≤ C on |z| = ρ gives |ccSc ρ f| ≤ C/ρ. -/
theorem scCa_norm_ccSc_le {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ} {C : ℝ}
    (hf : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖f z‖ ≤ C) : ‖ccSc ρ f‖ ≤ C / ρ := by
  unfold ccSc resCirc
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (c := 0)
    (f := fun z => f z / z ^ 2) hρ.le (C := C / ρ ^ 2) (fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      rw [norm_div, norm_pow, hz]
      exact div_le_div_of_nonneg_right (hf z (by simpa using hz)) (by positivity))
  rw [smul_eq_mul] at h
  calc _ ≤ ρ * (C / ρ ^ 2) := h
    _ = C / ρ := by field_simp

/-- `ccSc ρ` of an absolutely, uniformly summable series of continuous functions, termwise. -/
theorem scCa_ccSc_tsum {ι : Type*} [Countable ι] {ρ : ℝ} (hρ : 0 < ρ) {F : ι → ℂ → ℂ}
    {u : ι → ℝ} (hu : Summable u) (hc : ∀ i, ContinuousOn (F i) (Metric.sphere 0 ρ))
    (hb : ∀ i, ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖F i z‖ ≤ u i) :
    ccSc ρ (fun z => ∑' i, F i z) = ∑' i, ccSc ρ (F i) := by
  unfold ccSc resCirc
  have habs : |ρ| = ρ := abs_of_pos hρ
  have hfun : (fun z => (∑' i, F i z) / z ^ 2) = fun z => ∑' i, F i z / z ^ 2 :=
    funext fun z => (tsum_div_const).symm
  rw [hfun, circleIntegral_tsumSc (u := fun i => u i / ρ ^ 2) (hu.div_const _), tsum_mul_left]
  · intro i
    rw [habs]
    refine (hc i).div (continuousOn_id.pow 2) fun z hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz
    have : z ≠ 0 := by rintro rfl; simp at hz; linarith
    exact pow_ne_zero 2 this
  · intro i z hz
    rw [habs] at hz
    have hz' := hz
    rw [mem_sphere_zero_iff_norm] at hz'
    rw [norm_div, norm_pow, hz']
    exact div_le_div_of_nonneg_right (hb i z hz) (by positivity)

theorem scCa_hasDerivAt_eAFEu (a : ℕ) (α : ℂ) :
    HasDerivAt (fun η => eAFEu η a) (-(Real.log a : ℂ) * eAFEu α a) α := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [nuEu_eAFEu_apply, ite_true, mul_zero]
    exact hasDerivAt_const _ _
  simp only [nuEu_eAFEu_apply, ite_eq_right ha]
  have h := (hasDerivAt_id' α).neg.const_cpow (c := (a : ℂ)) (Or.inl (by exact_mod_cast ha))
  refine h.congr_deriv ?_
  rw [Complex.natCast_log]
  simp only [Pi.neg_apply]
  ring

theorem scCa_differentiable_eAFEu (a : ℕ) : Differentiable ℂ (fun η => eAFEu η a) :=
  fun α => (scCa_hasDerivAt_eAFEu a α).differentiableAt

private lemma scCa_log_mul_eAFEu_zero (a : ℕ) : Complex.log a * eAFEu 0 a = Complex.log a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  simp [nuEu_eAFEu_apply, ha]

private lemma scCa_cAFEu_eq (α : ℂ) (d : ℕ) :
    cAFEu α d = ∑ y ∈ d.divisorsAntidiagonal,
      eAFEu α y.1 * (ArithmeticFunction.moebius : ArithmeticFunction ℂ) y.2 := by
  rw [cAFEu, ArithmeticFunction.mul_apply]

private lemma scCa_f1AFEu_eq (α β : ℂ) (n : ℕ) :
    f1AFEu α β n = ∑ x ∈ n.divisorsAntidiagonal, cAFEu α x.1 * eAFEu β x.2 := by
  rw [f1AFEu, ArithmeticFunction.mul_apply]

theorem scCa_differentiable_cAFEu (d : ℕ) : Differentiable ℂ (fun α => cAFEu α d) := by
  simp_rw [scCa_cAFEu_eq]
  exact Differentiable.fun_sum fun y _ => (scCa_differentiable_eAFEu y.1).mul_const _

theorem scCa_hasDerivAt_cAFEu (d : ℕ) :
    HasDerivAt (fun α => cAFEu α d) (-((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ)) 0 := by
  simp_rw [scCa_cAFEu_eq]
  have h := HasDerivAt.fun_sum (u := d.divisorsAntidiagonal)
    (fun y _ => (scCa_hasDerivAt_eAFEu y.1 0).mul_const
      ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) y.2))
  refine h.congr_deriv ?_
  rw [← ArithmeticFunction.log_mul_moebius_eq_vonMangoldt, ArithmeticFunction.mul_apply]
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [neg_mul]
  rw [scCa_log_mul_eAFEu_zero, ArithmeticFunction.log_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.intCoe_apply]
  push_cast
  ring

theorem scCa_differentiable_f1AFEu_left (β : ℂ) (n : ℕ) :
    Differentiable ℂ (fun α => f1AFEu α β n) := by
  simp_rw [scCa_f1AFEu_eq]
  exact Differentiable.fun_sum fun x _ => (scCa_differentiable_cAFEu x.1).mul_const _

/-- ∂_α f^{(1)}(n) at α = 0, as a function of β: Σ_{de=n} (−Λ(d)) e_β(e). -/
noncomputable def scCa_D1 (n : ℕ) (β : ℂ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal, -((ArithmeticFunction.vonMangoldt x.1 : ℝ) : ℂ) * eAFEu β x.2

theorem scCa_hasDerivAt_f1AFEu_left (β : ℂ) (n : ℕ) :
    HasDerivAt (fun α => f1AFEu α β n) (scCa_D1 n β) 0 := by
  simp_rw [scCa_f1AFEu_eq]
  exact HasDerivAt.fun_sum fun x _ => (scCa_hasDerivAt_cAFEu x.1).mul_const _

theorem scCa_differentiable_D1 (n : ℕ) : Differentiable ℂ (scCa_D1 n) := by
  unfold scCa_D1
  exact Differentiable.fun_sum fun x _ => (scCa_differentiable_eAFEu x.2).const_mul _

theorem scCa_hasDerivAt_D1 (n : ℕ) : HasDerivAt (scCa_D1 n) (cplxAF a1 n) 0 := by
  unfold scCa_D1
  have h := HasDerivAt.fun_sum (u := n.divisorsAntidiagonal)
    (fun x _ => (scCa_hasDerivAt_eAFEu x.2 0).const_mul
      (-((ArithmeticFunction.vonMangoldt x.1 : ℝ) : ℂ)))
  refine h.congr_deriv ?_
  unfold cplxAF
  rw [a1, ArithmeticFunction.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [neg_mul, mul_neg, neg_neg]
  rw [scCa_log_mul_eAFEu_zero, ArithmeticFunction.log_apply,
    Complex.natCast_log]

theorem scCa_ccSc_f1AFEu_left {ρ : ℝ} (hρ : 0 < ρ) (β : ℂ) (n : ℕ) :
    ccSc ρ (fun α => f1AFEu α β n) = scCa_D1 n β := by
  rw [scCa_ccSc_eq_deriv hρ (scCa_differentiable_f1AFEu_left β n),
    (scCa_hasDerivAt_f1AFEu_left β n).deriv]

/-- (eq:gen), ν = 1, pointwise: a₁(n) = ∂_β∂_α (c_α * e_β)(n) at 0, as iterated Cauchy integrals
    (inner α, outer β) on circles of any radius ρ > 0. -/
theorem a1_eq_ccSc {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    cplxAF a1 n = ccSc ρ (fun β => ccSc ρ (fun α => f1AFEu α β n)) := by
  have h1 : (fun β => ccSc ρ (fun α => f1AFEu α β n)) = scCa_D1 n :=
    funext fun β => scCa_ccSc_f1AFEu_left hρ β n
  rw [h1, scCa_ccSc_eq_deriv hρ (scCa_differentiable_D1 n), (scCa_hasDerivAt_D1 n).deriv]

/-- The coefficient of f(lm) in the (k,l,m)-summand of 𝒢_f(s,w), t = (k,l,m). -/
noncomputable def scCa_cT (q : ℕ) (s w : ℂ) (t : ℕ × ℕ × ℕ) : ℂ :=
  if 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ Squarefree t.1 ∧ Squarefree t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
      t.2.2 ≠ 0 ∧ Nat.Coprime t.2.2 (t.1 * q) then
    ((ArithmeticFunction.moebius t.2.1 : ℤ) : ℂ) * (t.1 : ℂ) ^ (s - 1 - w) /
      ((Nat.totient t.1 : ℕ) : ℂ) * (t.2.1 : ℂ) ^ (-1 - w) * (t.2.2 : ℂ) ^ (-s)
  else 0

/-- 𝒢_f(s,w) as a single sum over triples (k,l,m), when that triple family is absolutely
    summable. -/
theorem scCa_GfEu_eq_tsum {f : ℕ → ℂ} {q : ℕ} {s w : ℂ}
    (hf : Summable fun t : ℕ × ℕ × ℕ => ‖scCa_cT q s w t * f (t.2.1 * t.2.2)‖) :
    GfEu f q s w = ∑' t : ℕ × ℕ × ℕ, scCa_cT q s w t * f (t.2.1 * t.2.2) := by
  have hs := hf.of_norm
  rw [hs.tsum_prod]
  unfold GfEu
  congr 1
  funext k
  have hk : Summable fun lm : ℕ × ℕ => scCa_cT q s w (k, lm) * f (lm.1 * lm.2) :=
    hs.prod_factor k
  rw [hk.tsum_prod]
  congr 1
  funext l
  split_ifs with h
  · unfold Dser
    rw [← tsum_mul_left]
    congr 1
    funext m
    unfold scCa_cT
    dsimp only
    by_cases hm : m ≠ 0 ∧ Nat.Coprime m (k * q)
    · rw [ite_eq_left hm, ite_eq_left ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hm.1, hm.2⟩]
      ring
    · rw [ite_eq_right hm, ite_eq_right (fun h' => hm ⟨h'.2.2.2.2.2.1, h'.2.2.2.2.2.2⟩)]
      ring
  · have h0 : ∀ m : ℕ, scCa_cT q s w (k, l, m) * f (l * m) = 0 := fun m => by
      rw [scCa_cT, ite_eq_right (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1⟩),
        zero_mul]
    simp only [h0, tsum_zero]

/-- The majorant k^{−5/4} l^{−15/8} m^{−43/40} of the (k,l,m)-summand. -/
noncomputable def scCa_V (t : ℕ × ℕ × ℕ) : ℝ :=
  (t.1 : ℝ) ^ (-(5 / 4 : ℝ)) * ((t.2.1 : ℝ) ^ (-(15 / 8 : ℝ)) * (t.2.2 : ℝ) ^ (-(43 / 40 : ℝ)))

theorem scCa_V_nonneg (t : ℕ × ℕ × ℕ) : 0 ≤ scCa_V t := by
  unfold scCa_V; positivity

theorem scCa_summable_V : Summable scCa_V := by
  have h1 : Summable fun k : ℕ => (k : ℝ) ^ (-(5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have h2 : Summable fun l : ℕ => (l : ℝ) ^ (-(15 / 8 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have h3 : Summable fun m : ℕ => (m : ℝ) ^ (-(43 / 40 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  exact h1.mul_of_nonneg (h2.mul_of_nonneg h3 (fun _ => by positivity) (fun _ => by positivity))
    (fun _ => by positivity) (fun x => by positivity)

theorem scCa_norm_f1AFEu_le {α β : ℂ} (hα : |α.re| ≤ 1 / 10) (hβ : |β.re| ≤ 1 / 10) (n : ℕ) :
    ‖f1AFEu α β n‖ ≤ (tauJ 3 n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) := by
  have h := nuEu_norm_mul_le (nuEu_norm_mul_le (nuEu_norm_eAFEu_le (abs_le.mp hα).1)
    nuEu_norm_moebius_le) (nuEu_norm_eAFEu_le (abs_le.mp hβ).1) n
  rwa [tauJ, pow_three']

/-- The uniform majorant of the (k,l,m)-summand of 𝒢_{f^{(1)}} for 6/5 ≤ Re s ≤ 3/2,
    Re w = 1, |Re α|, |Re β| ≤ 1/10. -/
theorem scCa_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) (s w α β : ℂ), 6 / 5 ≤ s.re → s.re ≤ 3 / 2 →
    w.re = 1 → |α.re| ≤ 1 / 10 → |β.re| ≤ 1 / 10 → ∀ t : ℕ × ℕ × ℕ,
      ‖scCa_cT q s w t * f1AFEu α β (t.2.1 * t.2.2)‖ ≤ K * scCa_V t := by
  obtain ⟨B, hB1, hB⟩ := exists_totient_inv_le (δ := 1 / 4) (by norm_num)
  obtain ⟨C, hC1, hC⟩ := exists_tauJ_le 3 (by norm_num) (1 / 40) (by norm_num)
  refine ⟨B * C, by positivity, fun q s w α β hs1 hs2 hw hα hβ t => ?_⟩
  obtain ⟨k, l, m⟩ := t
  unfold scCa_cT
  dsimp only
  split_ifs with h
  swap
  · rw [zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (scCa_V_nonneg _)
  obtain ⟨hk, hl, -, -, -, hm, -⟩ := h
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hk0 : (0 : ℝ) < k := by linarith
  have hl0 : (0 : ℝ) < l := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 : ‖((ArithmeticFunction.moebius l : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : ‖(k : ℂ) ^ (s - 1 - w)‖ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_natCast_cpow_of_pos (by omega)]
    exact Real.rpow_le_rpow_of_exponent_le hkR (by simp only [sub_re, one_re]; linarith)
  have h3 : ‖((Nat.totient k : ℕ) : ℂ)‖⁻¹ ≤ B * (k : ℝ) ^ ((1 / 4 : ℝ) - 1) := by
    rw [Complex.norm_natCast]
    exact hB k hk
  have h4 : ‖(l : ℂ) ^ (-1 - w)‖ = (l : ℝ) ^ (-2 : ℝ) := by
    rw [norm_natCast_cpow_of_pos (by omega)]
    congr 1
    simp only [sub_re, neg_re, one_re, hw]
    norm_num
  have h5 : ‖(m : ℂ) ^ (-s)‖ ≤ (m : ℝ) ^ (-(6 / 5 : ℝ)) := by
    rw [norm_natCast_cpow_of_pos (by omega)]
    exact Real.rpow_le_rpow_of_exponent_le hmR (by simp only [neg_re]; linarith)
  have h6 : ‖f1AFEu α β (l * m)‖ ≤ C * ((l : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ)) := by
    have hlm : 1 ≤ l * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hlm0 : (0 : ℝ) < ((l * m : ℕ) : ℝ) := by positivity
    refine (scCa_norm_f1AFEu_le hα hβ _).trans ?_
    calc (tauJ 3 (l * m) : ℝ) * ((l * m : ℕ) : ℝ) ^ ((1 : ℝ) / 10)
        ≤ (C * ((l * m : ℕ) : ℝ) ^ (1 / 40 : ℝ)) * ((l * m : ℕ) : ℝ) ^ ((1 : ℝ) / 10) := by
          gcongr
          exact hC _ hlm
      _ = C * ((l * m : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hlm0]
          norm_num
      _ = C * ((l : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ)) := by
          rw [Nat.cast_mul, Real.mul_rpow hl0.le hm0.le]
  rw [norm_mul, norm_mul, norm_mul, norm_div, norm_mul, div_eq_mul_inv]
  have ek : (k : ℝ) ^ (-(5 / 4 : ℝ)) = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ ((1 / 4 : ℝ) - 1) := by
    rw [← Real.rpow_add hk0]; norm_num
  have el : (l : ℝ) ^ (-(15 / 8 : ℝ)) = (l : ℝ) ^ (-2 : ℝ) * (l : ℝ) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hl0]; norm_num
  have em : (m : ℝ) ^ (-(43 / 40 : ℝ)) = (m : ℝ) ^ (-(6 / 5 : ℝ)) * (m : ℝ) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hm0]; norm_num
  calc _ ≤ 1 * (k : ℝ) ^ (-(1 / 2 : ℝ)) * (B * (k : ℝ) ^ ((1 / 4 : ℝ) - 1)) * (l : ℝ) ^ (-2 : ℝ) *
        (m : ℝ) ^ (-(6 / 5 : ℝ)) * (C * ((l : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ))) := by
        rw [← h4]
        gcongr
    _ = B * C * scCa_V (k, l, m) := by
        unfold scCa_V
        dsimp only
        rw [ek, el, em]
        ring

theorem scCa_ccSc_D1 {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : ccSc ρ (scCa_D1 n) = cplxAF a1 n := by
  rw [scCa_ccSc_eq_deriv hρ (scCa_differentiable_D1 n), (scCa_hasDerivAt_D1 n).deriv]

/-- 𝒢_{a₁} = ∂_β∂_α 𝒢_{f^{(1)}} at α = β = 0, as iterated Cauchy integrals, on the range
    6/5 ≤ Re s ≤ 3/2, Re w = 1, for 0 < ρ ≤ 1/20. -/
theorem GfEu_a1_eq_ccSc {q : ℕ} (hq : q.Prime) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 20)
    {s w : ℂ} (hs1 : 6 / 5 ≤ s.re) (hs2 : s.re ≤ 3 / 2) (hw : w.re = 1) :
    GfEu (cplxAF a1) q s w = ccSc ρ (fun β => ccSc ρ (fun α => GfEu (f1AFEu α β) q s w)) := by
  obtain ⟨K, hK, hKb⟩ := scCa_bound
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, |z.re| ≤ 1 / 10 := fun z hz =>
    (abs_re_le_norm z).trans (by rw [mem_sphere_zero_iff_norm.mp hz]; linarith)
  have hVs : Summable fun t => K * scCa_V t := scCa_summable_V.mul_left K
  -- the triple-sum form of 𝒢_{f^{(1)}}
  have hflat : ∀ α β : ℂ, |α.re| ≤ 1 / 10 → |β.re| ≤ 1 / 10 →
      GfEu (f1AFEu α β) q s w =
        ∑' t : ℕ × ℕ × ℕ, scCa_cT q s w t * f1AFEu α β (t.2.1 * t.2.2) := fun α β hα hβ =>
    scCa_GfEu_eq_tsum (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (hKb q s w α β hs1 hs2 hw hα hβ) hVs)
  -- the bound after the inner Cauchy integral
  have hD : ∀ t : ℕ × ℕ × ℕ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ‖scCa_cT q s w t * scCa_D1 (t.2.1 * t.2.2) β‖ ≤ K * scCa_V t / ρ := by
    intro t β hβ
    rw [← scCa_ccSc_f1AFEu_left hρ, ← scCa_ccSc_const_mul]
    exact scCa_norm_ccSc_le hρ fun α hα => hKb q s w α β hs1 hs2 hw (hsph α hα) (hsph β hβ) t
  -- the inner Cauchy integral, termwise
  have hinner : EqOn (fun β => ccSc ρ (fun α => GfEu (f1AFEu α β) q s w))
      (fun β => ∑' t : ℕ × ℕ × ℕ, scCa_cT q s w t * scCa_D1 (t.2.1 * t.2.2) β)
      (Metric.sphere 0 ρ) := by
    intro β hβ
    dsimp only
    rw [scCa_ccSc_congr hρ.le (g := fun α =>
        ∑' t : ℕ × ℕ × ℕ, scCa_cT q s w t * f1AFEu α β (t.2.1 * t.2.2))
      (fun α hα => hflat α β (hsph α hα) (hsph β hβ))]
    rw [scCa_ccSc_tsum (F := fun t α => scCa_cT q s w t * f1AFEu α β (t.2.1 * t.2.2)) hρ hVs
      (fun t => (continuous_const.mul
        (scCa_differentiable_f1AFEu_left β _).continuous).continuousOn)
      (fun t α hα => hKb q s w α β hs1 hs2 hw (hsph α hα) (hsph β hβ) t)]
    congr 1
    funext t
    rw [scCa_ccSc_const_mul, scCa_ccSc_f1AFEu_left hρ]
  -- the a₁ side
  have hA : ∀ t : ℕ × ℕ × ℕ, scCa_cT q s w t * cplxAF a1 (t.2.1 * t.2.2) =
      ccSc ρ (fun β => scCa_cT q s w t * scCa_D1 (t.2.1 * t.2.2) β) := fun t => by
    rw [scCa_ccSc_const_mul, scCa_ccSc_D1 hρ]
  have hAs : Summable fun t : ℕ × ℕ × ℕ => ‖scCa_cT q s w t * cplxAF a1 (t.2.1 * t.2.2)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_)
      ((hVs.div_const ρ).div_const ρ)
    rw [hA]
    exact scCa_norm_ccSc_le hρ (hD t)
  rw [scCa_ccSc_congr hρ.le hinner, scCa_ccSc_tsum
      (F := fun t β => scCa_cT q s w t * scCa_D1 (t.2.1 * t.2.2) β) hρ (hVs.div_const ρ)
      (fun t => (continuous_const.mul (scCa_differentiable_D1 _).continuous).continuousOn) hD,
    scCa_GfEu_eq_tsum hAs]
  exact tsum_congr hA

end ZetaGap.Paper1
