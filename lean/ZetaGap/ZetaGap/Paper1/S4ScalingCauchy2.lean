/-
  ZetaGap/Paper1/S4ScalingCauchy2.lean -- (eq:gen) of paper 1 at the level of Dirichlet series, nu = 2
  (Section 4.5, lines 1165-1177 and 1256-1268 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`;
  milestone M6f).

  a_2 = -(Lambda * log * log) * b, and Lambda * log * log = d_gamma d_beta d_alpha
  (c_alpha * e_beta * e_gamma) at 0; b is written by the Perron formula in w' (line 1170),
  b(e) = mu(e) (2 pi i)^{-1} int_{(1)} K(w') e^{-w'} dw', so with
  f^{(2)} = c_alpha * e_beta * e_gamma * (mu e_{w'}):

  * `a2_eq_lineInt_ccSc`: a_2(n) = (2 pi i)^{-1} int_{(1)} K(w') d_gamma d_beta d_alpha
    f^{(2)}(n)|_0 dw', the derivatives as iterated Cauchy integrals `ccSc rho`. The three
    derivatives are explicit finite sums (`scCb_H1`, `scCb_H2`, `scCb_H3`); the finite sum is
    interchanged with the line integral (`scPer_integrable_ker_mul_cpow`).
  * `GfEu_a2_eq_lineInt_ccSc`: the same for G_f(s,w), for 6/5 <= Re s <= 3/2, Re w = 1,
    0 < rho <= 1/20. As in S4ScalingCauchy1: G_f as one sum over triples (k,l,m)
    (`scCa_GfEu_eq_tsum`), dominated by K k^{-5/4} l^{-15/8} m^{-43/40} on the circles and on
    Re w' >= -1/10 (`scCb_norm_cT_mul_le`, `scCb_norm_f2AFEu_le`); the three Cauchy integrals
    are taken termwise (`scCa_ccSc_tsum`), and the w'-line integral is interchanged with the
    (k,l,m)-sum by `integral_tsum_of_summable_integral_norm` (majorant |K(1+it)| times a
    summable sequence; K(1+it) is integrable).
  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingCauchy1
import ZetaGap.Paper1.S4ScalingParam
import ZetaGap.Paper1.S4ScalingPerron


open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## The three derivatives of f^{(2)}(n) -/

/-- ∂_α (c_α * e_β * e_γ)(d) at α = 0. -/
noncomputable def scCb_G1 (β γ : ℂ) (d : ℕ) : ℂ :=
  ∑ y ∈ d.divisorsAntidiagonal, scCa_D1 y.1 β * eAFEu γ y.2

/-- ∂_β∂_α (c_α * e_β * e_γ)(d) at α = β = 0. -/
noncomputable def scCb_G2 (γ : ℂ) (d : ℕ) : ℂ :=
  ∑ y ∈ d.divisorsAntidiagonal, cplxAF a1 y.1 * eAFEu γ y.2

/-- ∂_γ∂_β∂_α (c_α * e_β * e_γ)(d) at α = β = γ = 0. -/
noncomputable def scCb_G3 (d : ℕ) : ℂ :=
  ∑ y ∈ d.divisorsAntidiagonal, cplxAF a1 y.1 * (-(Real.log y.2 : ℂ) * eAFEu 0 y.2)

/-- ∂_α f^{(2)}(n) at α = 0. -/
noncomputable def scCb_H1 (w' β γ : ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal, scCb_G1 β γ x.1 * muEEu w' x.2

/-- ∂_β∂_α f^{(2)}(n) at α = β = 0. -/
noncomputable def scCb_H2 (w' γ : ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal, scCb_G2 γ x.1 * muEEu w' x.2

/-- ∂_γ∂_β∂_α f^{(2)}(n) at α = β = γ = 0. -/
noncomputable def scCb_H3 (w' : ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal, scCb_G3 x.1 * muEEu w' x.2

private lemma scCb_f2AFEu_eq (w' α β γ : ℂ) (n : ℕ) :
    f2AFEu w' α β γ n = ∑ x ∈ n.divisorsAntidiagonal,
      (∑ y ∈ x.1.divisorsAntidiagonal, f1AFEu α β y.1 * eAFEu γ y.2) * muEEu w' x.2 := by
  rw [f2AFEu, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ArithmeticFunction.mul_apply]
  rfl

theorem scCb_differentiable_f2AFEu_alpha (w' β γ : ℂ) (n : ℕ) :
    Differentiable ℂ (fun α => f2AFEu w' α β γ n) := by
  simp_rw [scCb_f2AFEu_eq]
  exact Differentiable.fun_sum fun x _ => (Differentiable.fun_sum fun y _ =>
    (scCa_differentiable_f1AFEu_left β y.1).mul_const _).mul_const _

theorem scCb_hasDerivAt_f2AFEu_alpha (w' β γ : ℂ) (n : ℕ) :
    HasDerivAt (fun α => f2AFEu w' α β γ n) (scCb_H1 w' β γ n) 0 := by
  simp_rw [scCb_f2AFEu_eq]
  exact HasDerivAt.fun_sum fun x _ => (HasDerivAt.fun_sum fun y _ =>
    (scCa_hasDerivAt_f1AFEu_left β y.1).mul_const _).mul_const _

theorem scCb_differentiable_H1 (w' γ : ℂ) (n : ℕ) : Differentiable ℂ (fun β => scCb_H1 w' β γ n) := by
  unfold scCb_H1 scCb_G1
  exact Differentiable.fun_sum fun x _ => (Differentiable.fun_sum fun y _ =>
    (scCa_differentiable_D1 y.1).mul_const _).mul_const _

theorem scCb_hasDerivAt_H1 (w' γ : ℂ) (n : ℕ) :
    HasDerivAt (fun β => scCb_H1 w' β γ n) (scCb_H2 w' γ n) 0 := by
  unfold scCb_H1 scCb_G1 scCb_H2 scCb_G2
  exact HasDerivAt.fun_sum fun x _ => (HasDerivAt.fun_sum fun y _ =>
    (scCa_hasDerivAt_D1 y.1).mul_const _).mul_const _

theorem scCb_differentiable_H2 (w' : ℂ) (n : ℕ) : Differentiable ℂ (fun γ => scCb_H2 w' γ n) := by
  unfold scCb_H2 scCb_G2
  exact Differentiable.fun_sum fun x _ => (Differentiable.fun_sum fun y _ =>
    (scCa_differentiable_eAFEu y.2).const_mul _).mul_const _

theorem scCb_hasDerivAt_H2 (w' : ℂ) (n : ℕ) :
    HasDerivAt (fun γ => scCb_H2 w' γ n) (scCb_H3 w' n) 0 := by
  unfold scCb_H2 scCb_G2 scCb_H3 scCb_G3
  exact HasDerivAt.fun_sum fun x _ => (HasDerivAt.fun_sum fun y _ =>
    (scCa_hasDerivAt_eAFEu y.2 0).const_mul _).mul_const _

theorem scCb_ccSc_f2AFEu_alpha {ρ : ℝ} (hρ : 0 < ρ) (w' β γ : ℂ) (n : ℕ) :
    ccSc ρ (fun α => f2AFEu w' α β γ n) = scCb_H1 w' β γ n := by
  rw [scCa_ccSc_eq_deriv hρ (scCb_differentiable_f2AFEu_alpha w' β γ n),
    (scCb_hasDerivAt_f2AFEu_alpha w' β γ n).deriv]

theorem scCb_ccSc_H1 {ρ : ℝ} (hρ : 0 < ρ) (w' γ : ℂ) (n : ℕ) :
    ccSc ρ (fun β => scCb_H1 w' β γ n) = scCb_H2 w' γ n := by
  rw [scCa_ccSc_eq_deriv hρ (scCb_differentiable_H1 w' γ n), (scCb_hasDerivAt_H1 w' γ n).deriv]

theorem scCb_ccSc_H2 {ρ : ℝ} (hρ : 0 < ρ) (w' : ℂ) (n : ℕ) :
    ccSc ρ (fun γ => scCb_H2 w' γ n) = scCb_H3 w' n := by
  rw [scCa_ccSc_eq_deriv hρ (scCb_differentiable_H2 w' n), (scCb_hasDerivAt_H2 w' n).deriv]

/-- The triple Cauchy integral of f^{(2)}(n) (inner α, then β, outer γ) is `scCb_H3 w' n`. -/
theorem scCb_ccSc3_f2AFEu {ρ : ℝ} (hρ : 0 < ρ) (w' : ℂ) (n : ℕ) :
    ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => f2AFEu w' α β γ n))) = scCb_H3 w' n := by
  simp_rw [scCb_ccSc_f2AFEu_alpha hρ, scCb_ccSc_H1 hρ]
  exact scCb_ccSc_H2 hρ w' n

/-! ## The Perron formula in w' -/

private lemma scCb_log_mul_eAFEu_zero (a : ℕ) :
    (Real.log a : ℂ) * eAFEu 0 a = (Real.log a : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  simp [nuEu_eAFEu_apply, ha]

/-- G3(d) = −(Λ * log * log)(d). -/
theorem scCb_G3_eq (d : ℕ) :
    scCb_G3 d = -(((ArithmeticFunction.vonMangoldt * ArithmeticFunction.log *
      ArithmeticFunction.log : ArithmeticFunction ℝ) d : ℝ) : ℂ) := by
  unfold scCb_G3
  rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [neg_mul, scCb_log_mul_eAFEu_zero, show (ArithmeticFunction.vonMangoldt * ArithmeticFunction.log :
    ArithmeticFunction ℝ) = a1 from rfl, ArithmeticFunction.log_apply]
  unfold cplxAF
  push_cast
  ring

private lemma scCb_mem_ad_snd {n : ℕ} {x : ℕ × ℕ} (hx : x ∈ n.divisorsAntidiagonal) : 1 ≤ x.2 :=
  Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)

/-- K(w') ∂_γ∂_β∂_α f^{(2)}(n)|₀ as a finite sum of multiples of K(w') e^{−w'}. -/
theorem scCb_ker_mul_H3 (θ : ℝ) (q : ℕ) (P : Polynomial ℝ) (n : ℕ) (w' : ℂ) :
    perronKerS4 θ (Lq q) P w' * scCb_H3 w' n =
      ∑ x ∈ n.divisorsAntidiagonal, scCb_G3 x.1 * ((ArithmeticFunction.moebius x.2 : ℤ) : ℂ) *
        (perronKerS4 θ (Lq q) P w' * (x.2 : ℂ) ^ (-w')) := by
  unfold scCb_H3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [muEEu, ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply, nuEu_eAFEu_apply,
    ite_eq_right (by have := scCb_mem_ad_snd hx; omega)]
  ring

/-- K(1+it) ∂_γ∂_β∂_α f^{(2)}(n)|₀ is integrable in t. -/
theorem scCb_integrable_ker_mul_H3 {θ : ℝ} {q : ℕ} (hq : 2 ≤ q) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (n : ℕ) :
    Integrable (fun t : ℝ => perronKerS4 θ (Lq q) P ((1 : ℝ) + t * I) *
      scCb_H3 ((1 : ℝ) + t * I) n) := by
  simp_rw [scCb_ker_mul_H3]
  exact integrable_finsetSum _ fun x hx =>
    (scPer_integrable_ker_mul_cpow hq hP0 (scCb_mem_ad_snd hx)).const_mul _

/-- The w'-line integral of K(w') ∂_γ∂_β∂_α f^{(2)}(n)|₀ is a₂(n). -/
theorem scCb_lineInt_H3 {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (n : ℕ) :
    lineInt (fun w' => perronKerS4 θ (Lq q) P w' * scCb_H3 w' n) 1 = cplxAF (a2 θ P q) n := by
  have hx2 : ∀ x ∈ n.divisorsAntidiagonal, 1 ≤ x.2 := fun x hx => scCb_mem_ad_snd hx
  simp_rw [scCb_ker_mul_H3]
  rw [lineInt_finset_sum n.divisorsAntidiagonal
    (fun x w' => scCb_G3 x.1 * ((ArithmeticFunction.moebius x.2 : ℤ) : ℂ) *
      (perronKerS4 θ (Lq q) P w' * (x.2 : ℂ) ^ (-w'))) 1 (fun x hx =>
    (scPer_integrable_ker_mul_cpow hq hP0 (hx2 x hx)).const_mul _)]
  simp_rw [lineInt_const_mul]
  unfold cplxAF
  rw [a2, neg_apply, ArithmeticFunction.mul_apply, Complex.ofReal_neg,
    Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mul_assoc, ← bcoef_eq_lineInt_kerS4 hθ hq hP0 (hx2 x hx), scCb_G3_eq,
    bArith_apply]
  push_cast
  ring

/-- (eq:gen), ν = 2, pointwise, with the Perron formula for b in w': for n ≥ 1,
    a₂(n) = (2πi)⁻¹∫_{(1)} K(w') ∂_γ∂_β∂_α f^{(2)}(n)|₀ dw', the derivatives as iterated Cauchy
    integrals (inner α, then β, outer γ) on circles of radius ρ > 0. -/
theorem a2_eq_lineInt_ccSc {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    cplxAF (a2 θ P q) n = lineInt (fun w' => perronKerS4 θ (Lq q) P w' *
      ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => f2AFEu w' α β γ n)))) 1 := by
  simp_rw [scCb_ccSc3_f2AFEu hρ]
  exact (scCb_lineInt_H3 hθ hq hP0 n).symm


/-! ## 𝒢 -/

/-- The majorant of the (k,l,m)-summand of 𝒢_f for any f with |f(n)| ≤ C n^{1/8} (n ≥ 1), on
    6/5 ≤ Re s ≤ 3/2, Re w = 1. -/
theorem scCb_norm_cT_mul_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ (q : ℕ) (s w : ℂ), 6 / 5 ≤ s.re →
    s.re ≤ 3 / 2 → w.re = 1 → ∀ (f : ℕ → ℂ) (C : ℝ), 0 ≤ C →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ (1 / 8 : ℝ)) → ∀ t : ℕ × ℕ × ℕ,
        ‖scCa_cT q s w t * f (t.2.1 * t.2.2)‖ ≤ B * C * scCa_V t := by
  obtain ⟨B, hB1, hB⟩ := exists_totient_inv_le (δ := 1 / 4) (by norm_num)
  refine ⟨B, by positivity, fun q s w hs1 hs2 hw f C hC0 hC t => ?_⟩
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
  have h6 : ‖f (l * m)‖ ≤ C * ((l : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ)) := by
    have hlm : 1 ≤ l * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine (hC _ hlm).trans (le_of_eq ?_)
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

/-- |f^{(2)}(n)| ≤ C n^{1/8} (n ≥ 1) for Re w' ≥ −1/10 and |Re α|, |Re β|, |Re γ| ≤ 1/10. -/
theorem scCb_norm_f2AFEu_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ w' α β γ : ℂ, -(1 / 10) ≤ w'.re →
    |α.re| ≤ 1 / 10 → |β.re| ≤ 1 / 10 → |γ.re| ≤ 1 / 10 → ∀ n : ℕ, 1 ≤ n →
      ‖f2AFEu w' α β γ n‖ ≤ C * (n : ℝ) ^ (1 / 8 : ℝ) := by
  obtain ⟨C, hC1, hC⟩ := exists_tauJ_le 5 (by norm_num) (1 / 40) (by norm_num)
  refine ⟨C, by linarith, fun w' α β γ hw' hα hβ hγ n hn => ?_⟩
  have h := nuEu_norm_mul_le (nuEu_norm_mul_le (nuEu_norm_mul_le (nuEu_norm_mul_le
    (nuEu_norm_eAFEu_le (abs_le.mp hα).1) nuEu_norm_moebius_le)
    (nuEu_norm_eAFEu_le (abs_le.mp hβ).1)) (nuEu_norm_eAFEu_le (abs_le.mp hγ).1))
    (nuEu_norm_muEEu_le hw') n
  rw [show (ArithmeticFunction.zeta * ArithmeticFunction.zeta * ArithmeticFunction.zeta *
      ArithmeticFunction.zeta * ArithmeticFunction.zeta : ArithmeticFunction ℕ) =
      ArithmeticFunction.zeta ^ 5 by
    rw [show (5 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_succ,
      pow_succ, pow_succ, pow_zero, one_mul]] at h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc ‖f2AFEu w' α β γ n‖ ≤ ((ArithmeticFunction.zeta ^ 5 : ArithmeticFunction ℕ) n : ℝ) *
        (n : ℝ) ^ ((1 : ℝ) / 10) := h
    _ ≤ (C * (n : ℝ) ^ (1 / 40 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right (hC n hn) (by positivity)
    _ = C * (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hn0]
        norm_num


/-- 𝒢_{a₂}(s,w) = (2πi)⁻¹∫_{(1)} K(w') ∂_γ∂_β∂_α 𝒢_{f^{(2)}}(s,w)|₀ dw' on the range
    6/5 ≤ Re s ≤ 3/2, Re w = 1, for 0 < ρ ≤ 1/20. -/
theorem GfEu_a2_eq_lineInt_ccSc {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 20)
    {s w : ℂ} (hs1 : 6 / 5 ≤ s.re) (hs2 : s.re ≤ 3 / 2) (hw : w.re = 1) :
    GfEu (cplxAF (a2 θ P q)) q s w = lineInt (fun w' => perronKerS4 θ (Lq q) P w' *
      ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => GfEu (f2AFEu w' α β γ) q s w)))) 1 := by
  have hq2 := hq.two_le
  obtain ⟨B, hB0, hB⟩ := scCb_norm_cT_mul_le
  obtain ⟨C, hC0, hC⟩ := scCb_norm_f2AFEu_le
  set K := B * C with hKdef
  have hK : 0 ≤ K := mul_nonneg hB0 hC0
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, |z.re| ≤ 1 / 10 := fun z hz =>
    (abs_re_le_norm z).trans (by rw [mem_sphere_zero_iff_norm.mp hz]; linarith)
  have hVs : Summable fun t => K * scCa_V t := scCa_summable_V.mul_left K
  -- the bound of the (k,l,m)-summand of 𝒢_{f^{(2)}}
  have hb0 : ∀ w' α β γ : ℂ, -(1 / 10) ≤ w'.re → |α.re| ≤ 1 / 10 → |β.re| ≤ 1 / 10 →
      |γ.re| ≤ 1 / 10 → ∀ t : ℕ × ℕ × ℕ,
        ‖scCa_cT q s w t * f2AFEu w' α β γ (t.2.1 * t.2.2)‖ ≤ K * scCa_V t :=
    fun w' α β γ hw' hα hβ hγ => hB q s w hs1 hs2 hw _ C hC0 (hC w' α β γ hw' hα hβ hγ)
  -- the bounds after one, two, three Cauchy integrals
  have hb1 : ∀ w' β γ : ℂ, -(1 / 10) ≤ w'.re → β ∈ Metric.sphere (0 : ℂ) ρ →
      γ ∈ Metric.sphere (0 : ℂ) ρ → ∀ t : ℕ × ℕ × ℕ,
        ‖scCa_cT q s w t * scCb_H1 w' β γ (t.2.1 * t.2.2)‖ ≤ K * scCa_V t / ρ := by
    intro w' β γ hw' hβ hγ t
    rw [← scCb_ccSc_f2AFEu_alpha hρ, ← scCa_ccSc_const_mul]
    exact scCa_norm_ccSc_le hρ fun α hα =>
      hb0 w' α β γ hw' (hsph α hα) (hsph β hβ) (hsph γ hγ) t
  have hb2 : ∀ w' γ : ℂ, -(1 / 10) ≤ w'.re → γ ∈ Metric.sphere (0 : ℂ) ρ →
      ∀ t : ℕ × ℕ × ℕ,
        ‖scCa_cT q s w t * scCb_H2 w' γ (t.2.1 * t.2.2)‖ ≤ K * scCa_V t / ρ / ρ := by
    intro w' γ hw' hγ t
    rw [← scCb_ccSc_H1 hρ, ← scCa_ccSc_const_mul]
    exact scCa_norm_ccSc_le hρ fun β hβ => hb1 w' β γ hw' hβ hγ t
  have hb3 : ∀ w' : ℂ, -(1 / 10) ≤ w'.re → ∀ t : ℕ × ℕ × ℕ,
      ‖scCa_cT q s w t * scCb_H3 w' (t.2.1 * t.2.2)‖ ≤ K * scCa_V t / ρ / ρ / ρ := by
    intro w' hw' t
    rw [← scCb_ccSc_H2 hρ, ← scCa_ccSc_const_mul]
    exact scCa_norm_ccSc_le hρ fun γ hγ => hb2 w' γ hw' hγ t
  -- the triple Cauchy integral of 𝒢_{f^{(2)}}, termwise
  have htriple : ∀ w' : ℂ, -(1 / 10) ≤ w'.re →
      ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => GfEu (f2AFEu w' α β γ) q s w))) =
        ∑' t : ℕ × ℕ × ℕ, scCa_cT q s w t * scCb_H3 w' (t.2.1 * t.2.2) := by
    intro w' hw'
    have s1 : ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
        ccSc ρ (fun α => GfEu (f2AFEu w' α β γ) q s w) =
          ∑' t : ℕ × ℕ × ℕ, scCa_cT q s w t * scCb_H1 w' β γ (t.2.1 * t.2.2) := by
      intro β hβ γ hγ
      rw [scCa_ccSc_congr hρ.le (g := fun α =>
          ∑' t : ℕ × ℕ × ℕ, scCa_cT q s w t * f2AFEu w' α β γ (t.2.1 * t.2.2))
        (fun α hα => scCa_GfEu_eq_tsum (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (hb0 w' α β γ hw' (hsph α hα) (hsph β hβ) (hsph γ hγ)) hVs))]
      rw [scCa_ccSc_tsum (F := fun t α => scCa_cT q s w t * f2AFEu w' α β γ (t.2.1 * t.2.2)) hρ
        hVs (fun t => (continuous_const.mul
          (scCb_differentiable_f2AFEu_alpha w' β γ _).continuous).continuousOn)
        (fun t α hα => hb0 w' α β γ hw' (hsph α hα) (hsph β hβ) (hsph γ hγ) t)]
      congr 1
      funext t
      rw [scCa_ccSc_const_mul, scCb_ccSc_f2AFEu_alpha hρ]
    have s2 : ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
        ccSc ρ (fun β => ccSc ρ (fun α => GfEu (f2AFEu w' α β γ) q s w)) =
          ∑' t : ℕ × ℕ × ℕ, scCa_cT q s w t * scCb_H2 w' γ (t.2.1 * t.2.2) := by
      intro γ hγ
      rw [scCa_ccSc_congr hρ.le (g := fun β =>
          ∑' t : ℕ × ℕ × ℕ, scCa_cT q s w t * scCb_H1 w' β γ (t.2.1 * t.2.2))
        (fun β hβ => s1 β hβ γ hγ)]
      rw [scCa_ccSc_tsum (F := fun t β => scCa_cT q s w t * scCb_H1 w' β γ (t.2.1 * t.2.2)) hρ
        (hVs.div_const ρ) (fun t => (continuous_const.mul
          (scCb_differentiable_H1 w' γ _).continuous).continuousOn)
        (fun t β hβ => hb1 w' β γ hw' hβ hγ t)]
      congr 1
      funext t
      rw [scCa_ccSc_const_mul, scCb_ccSc_H1 hρ]
    rw [scCa_ccSc_congr hρ.le (g := fun γ =>
        ∑' t : ℕ × ℕ × ℕ, scCa_cT q s w t * scCb_H2 w' γ (t.2.1 * t.2.2)) s2]
    rw [scCa_ccSc_tsum (F := fun t γ => scCa_cT q s w t * scCb_H2 w' γ (t.2.1 * t.2.2)) hρ
      ((hVs.div_const ρ).div_const ρ) (fun t => (continuous_const.mul
        (scCb_differentiable_H2 w' _).continuous).continuousOn)
      (fun t γ hγ => hb2 w' γ hw' hγ t)]
    congr 1
    funext t
    rw [scCa_ccSc_const_mul, scCb_ccSc_H2 hρ]
  -- the kernel K(1+it) is integrable
  have hKer : Integrable (fun τ : ℝ => perronKerS4 θ (Lq q) P ((1 : ℝ) + τ * I)) := by
    have h := scPer_integrable_ker_mul_cpow (θ := θ) hq2 hP0 (n := 1) le_rfl
    simpa only [Nat.cast_one, one_cpow, mul_one] using h
  have hre : ∀ τ : ℝ, -(1 / 10) ≤ (((1 : ℝ) : ℂ) + τ * I).re := fun τ => by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    norm_num
  -- the interchange of the w'-line integral with the (k,l,m)-sum
  set F : ℕ × ℕ × ℕ → ℝ → ℂ := fun t τ => scCa_cT q s w t *
    (perronKerS4 θ (Lq q) P ((1 : ℝ) + τ * I) * scCb_H3 ((1 : ℝ) + τ * I) (t.2.1 * t.2.2))
    with hFdef
  have hFint : ∀ t, Integrable (F t) := fun t =>
    (scCb_integrable_ker_mul_H3 hq2 hP0 _).const_mul _
  set c := ∫ τ : ℝ, ‖perronKerS4 θ (Lq q) P ((1 : ℝ) + τ * I)‖ with hcdef
  have hFnorm : ∀ t, ∫ τ, ‖F t τ‖ ≤ c * (K * scCa_V t / ρ / ρ / ρ) := by
    intro t
    rw [hcdef, ← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun τ => norm_nonneg _)
      (hKer.norm.mul_const _) (Eventually.of_forall fun τ => ?_)
    rw [hFdef]
    dsimp only
    rw [mul_left_comm, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb3 _ (hre τ) t) (norm_nonneg _)
  have hFsum : Summable fun t => ∫ τ, ‖F t τ‖ :=
    Summable.of_nonneg_of_le (fun t => integral_nonneg fun _ => norm_nonneg _) hFnorm
      ((((hVs.div_const ρ).div_const ρ).div_const ρ).mul_left c)
  have hT : ∀ t, (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ τ, F t τ =
      scCa_cT q s w t * cplxAF (a2 θ P q) (t.2.1 * t.2.2) := by
    intro t
    rw [← scCb_lineInt_H3 hθ hq2 hP0, ← lineInt_const_mul]
    simp only [hFdef, lineInt]
  -- summability of the a₂-triple family
  have hAs : Summable fun t : ℕ × ℕ × ℕ =>
      ‖scCa_cT q s w t * cplxAF (a2 θ P q) (t.2.1 * t.2.2)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_)
      (hFsum.mul_left (2 * Real.pi)⁻¹)
    rw [← hT, norm_mul]
    refine mul_le_mul (le_of_eq ?_) (norm_integral_le_integral_norm _) (norm_nonneg _)
      (by positivity)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [scCa_GfEu_eq_tsum hAs]
  have hrhs : lineInt (fun w' => perronKerS4 θ (Lq q) P w' *
      ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => GfEu (f2AFEu w' α β γ) q s w)))) 1 =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ τ, ∑' t, F t τ := by
    have hpt : ∀ τ : ℝ, perronKerS4 θ (Lq q) P ((1 : ℝ) + τ * I) *
        ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α =>
          GfEu (f2AFEu ((1 : ℝ) + τ * I) α β γ) q s w))) = ∑' t, F t τ := by
      intro τ
      rw [htriple _ (hre τ), ← tsum_mul_left, hFdef]
      congr 1
      funext t
      ring
    unfold lineInt
    simp only [hpt]
  rw [hrhs, ← integral_tsum_of_summable_integral_norm hFint hFsum, ← tsum_mul_left]
  exact tsum_congr fun t => (hT t).symm

end ZetaGap.Paper1
