/-
  ZetaGap/Paper1/KernelNearOne.lean -- the bounds of Proposition 3.7 of paper 1
  (milestone M4c; lines 717-726, proof lines 728-745): with r_T := 1/log(T+e⁴),
  for |u| ≤ r_T and σ admissible for T,

      |Ŵ_+(1+u)| + |Ŵ_−(1+u)| ≤ C_W 𝔪(w),
      |Ŵ^{(i)}(1)| ≤ i! C_W 𝔪(w) (log(T+e⁴))^i      (i ≥ 0),

  with the explicit constant C_W = 12 · C₁ · (3 + 32√π · tailC 5), C₁ = 216 (Lemma
  3.6(b), `rhoC`), tailC from M3a's Lemma 2.3(f).

  Route: the identity (eq:W1u) `What_one_add` (M4b) and Lemma 3.6(b) `norm_rhoG_le`
  bound the integrand by 6 C₁ (1+|τ|)^{Re u} w(τ) (|(2π)^{−u}| ≤ (2π)^{1/4} ≤ 2,
  |e^{±iπu/2}| |ρ| ≤ C₁ e^{π|Im u|} (1+|τ|)^{Re u} ≤ C₁ e^{π/4} (1+|τ|)^{Re u}, e^{π/4} ≤ 3).
  The moment ∫ (1+|τ|)^{x} w with |x| ≤ r_T is split at |τ| = T+1 (M3a's `tailSet`),
  not at the paper's τ₀ = (T+e⁴)²: on |τ| ≤ T+1, (1+|τ|)^x ≤ (2+T)^{r_T} ≤ e; on
  |τ| > T+1, (1+|τ|)^x ≤ 1+|τ| and Lemma 2.3(f) (`tail_moment_le`, j = 1) with
  admissibility gives ≤ 32√π tailC 5 · (1+T)σ ≤ 32√π tailC 5 · T ≤ 32√π tailC 5 ∫w.
  The derivative bound is Cauchy's estimate (Mathlib's
  `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`) on |u| = r_T.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.KernelRatioBound

open Complex MeasureTheory Filter Topology Set Metric

namespace ZetaGap.Paper1

/-! ## r_T := 1/log(T+e⁴) (line 718) -/

/-- r_T := 1/log(T+e⁴). -/
noncomputable def rT (T : ℝ) : ℝ := 1 / Real.log (T + Real.exp 4)

theorem four_le_log_T_add_exp_four {T : ℝ} (hT : 0 ≤ T) : 4 ≤ Real.log (T + Real.exp 4) := by
  have h : Real.exp 4 ≤ T + Real.exp 4 := by linarith
  calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
    _ ≤ Real.log (T + Real.exp 4) := Real.log_le_log (Real.exp_pos 4) h

theorem log_T_add_exp_four_pos {T : ℝ} (hT : 0 ≤ T) : 0 < Real.log (T + Real.exp 4) := by
  linarith [four_le_log_T_add_exp_four hT]

theorem rT_pos {T : ℝ} (hT : 0 ≤ T) : 0 < rT T := by
  unfold rT; exact div_pos one_pos (log_T_add_exp_four_pos hT)

theorem rT_le_quarter {T : ℝ} (hT : 0 ≤ T) : rT T ≤ 1 / 4 := by
  unfold rT
  rw [div_le_div_iff₀ (log_T_add_exp_four_pos hT) (by norm_num)]
  linarith [four_le_log_T_add_exp_four hT]

theorem rT_mul_log {T : ℝ} (hT : 0 ≤ T) : rT T * Real.log (T + Real.exp 4) = 1 := by
  unfold rT; exact div_mul_cancel₀ _ (log_T_add_exp_four_pos hT).ne'

/-- 1/r_T = log(T+e⁴). -/
theorem inv_rT (T : ℝ) : (rT T)⁻¹ = Real.log (T + Real.exp 4) := by
  unfold rT; rw [one_div, inv_inv]

/-! ## The moment ∫ (1+|τ|)^x w(τ) dτ for |x| ≤ r_T (lines 735-743, with a different split) -/

/-- The constant of the moment bound: 3 + 32√π · tailC 5. -/
noncomputable def momC : ℝ := 3 + 32 * Real.sqrt Real.pi * tailC 5

theorem momC_pos : 0 < momC := by
  unfold momC
  have := tailC_pos 5
  have := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- (1+T)σ ≤ T for admissible σ (σ ≤ 1/2 and σ ≤ 2T/5). -/
theorem one_add_mul_le_of_admissible {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) :
    (1 + T) * σ ≤ T := by
  obtain ⟨h1, _, h2, _⟩ := hadm
  rcases le_or_gt 1 T with hT1 | hT1
  · nlinarith
  · nlinarith

/-- (1+|τ|)^x ≤ e for |τ| ≤ T+1 and |x| ≤ r_T. -/
theorem rpow_le_exp_one_of_le {T : ℝ} (hT : 0 ≤ T) {x : ℝ} (hx : |x| ≤ rT T) {τ : ℝ}
    (hτ : |τ| ≤ T + 1) : (1 + |τ|) ^ x ≤ Real.exp 1 := by
  have hb : 1 ≤ 1 + |τ| := by linarith [abs_nonneg τ]
  have hr0 : 0 ≤ rT T := (rT_pos hT).le
  calc (1 + |τ|) ^ x ≤ (1 + |τ|) ^ (rT T) :=
        Real.rpow_le_rpow_of_exponent_le hb ((le_abs_self x).trans hx)
    _ ≤ (T + Real.exp 4) ^ (rT T) := by
        apply Real.rpow_le_rpow (by positivity) _ hr0
        have : (2 : ℝ) ≤ Real.exp 4 := by
          have := Real.add_one_le_exp (4 : ℝ); linarith
        linarith
    _ = Real.exp 1 := by
        rw [Real.rpow_def_of_pos (by positivity), mul_comm, rT_mul_log hT]

/-- (1+|τ|)^x ≤ 1+|τ| for x ≤ 1. -/
theorem rpow_le_self_of_le_one {x : ℝ} (hx : x ≤ 1) (τ : ℝ) : (1 + |τ|) ^ x ≤ 1 + |τ| := by
  have hb : 1 ≤ 1 + |τ| := by linarith [abs_nonneg τ]
  calc (1 + |τ|) ^ x ≤ (1 + |τ|) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb hx
    _ = 1 + |τ| := Real.rpow_one _

theorem continuous_rpow_moment (σ T x : ℝ) : Continuous fun τ : ℝ => (1 + |τ|) ^ x * wR σ T τ := by
  apply Continuous.mul _ (continuous_wR σ T)
  exact (continuous_const.add continuous_abs).rpow_const fun τ =>
    Or.inl (by show (1 + |τ|) ≠ 0; positivity)

/-- (1+|τ|)^x w is integrable for x ≤ 1. -/
theorem integrable_rpow_moment {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {x : ℝ}
    (hx : x ≤ 1) : Integrable fun τ : ℝ => (1 + |τ|) ^ x * wR σ T τ := by
  have h1 := integrable_moment hσ0 hσ1 hT 1
  refine h1.mono' (continuous_rpow_moment σ T x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (wR_nonneg hσ0 hT τ)), pow_one]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_le_one hx τ) (wR_nonneg hσ0 hT τ)

/-- The moment bound: for admissible σ and |x| ≤ r_T,
    ∫ (1+|τ|)^x w(τ) dτ ≤ momC · ∫ w. -/
theorem integral_rpow_moment_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    {x : ℝ} (hx : |x| ≤ rT T) :
    ∫ τ, (1 + |τ|) ^ x * wR σ T τ ≤ momC * ∫ τ, wR σ T τ := by
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hx1 : x ≤ 1 := by
    have := rT_le_quarter hT.le
    linarith [le_abs_self x]
  have hint := integrable_rpow_moment hσ0 hσ1 hT hx1
  have hw := integrable_wR hσ0 hσ1 hT
  have hsplit := integral_add_compl (measurableSet_tailSet T) hint
  rw [← hsplit]
  -- the bounded range |τ| ≤ T + 1
  have hbdd : ∫ τ in (tailSet T)ᶜ, (1 + |τ|) ^ x * wR σ T τ ≤ Real.exp 1 * ∫ τ, wR σ T τ := by
    calc ∫ τ in (tailSet T)ᶜ, (1 + |τ|) ^ x * wR σ T τ
        ≤ ∫ τ in (tailSet T)ᶜ, Real.exp 1 * wR σ T τ := by
          apply setIntegral_mono_on hint.integrableOn (hw.const_mul _).integrableOn
            (measurableSet_tailSet T).compl
          intro τ hτ
          rw [tailSet_compl] at hτ
          have : |τ| ≤ T + 1 := abs_le.mpr hτ
          exact mul_le_mul_of_nonneg_right (rpow_le_exp_one_of_le hT.le hx this) (wR_nonneg hσ0 hT τ)
      _ = Real.exp 1 * ∫ τ in (tailSet T)ᶜ, wR σ T τ := integral_const_mul _ _
      _ ≤ Real.exp 1 * ∫ τ, wR σ T τ := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          exact setIntegral_le_integral hw (Filter.Eventually.of_forall fun τ => wR_nonneg hσ0 hT τ)
  -- the tail |τ| > T + 1
  have htail : ∫ τ in tailSet T, (1 + |τ|) ^ x * wR σ T τ ≤
      32 * Real.sqrt Real.pi * tailC 5 * ∫ τ, wR σ T τ := by
    have h1 : ∫ τ in tailSet T, (1 + |τ|) ^ x * wR σ T τ ≤
        ∫ τ in tailSet T, (1 + |τ|) ^ (1 : ℕ) * wR σ T τ := by
      apply setIntegral_mono_on hint.integrableOn (integrableOn_moment_tail hσ0 hσ1 hT 1)
        (measurableSet_tailSet T)
      intro τ _
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (rpow_le_self_of_le_one hx1 τ) (wR_nonneg hσ0 hT τ)
    have h2 := tail_moment_le hσ0 hσ1 hT 1
    have hexp := hadm.2.2.2
    have h3 : (1 + T) ^ (4 + 1) * σ * Real.exp (-1 / (2 * σ ^ 2)) ≤ T := by
      have e : (1 + T) ^ (4 + 1) * σ * Real.exp (-1 / (2 * σ ^ 2))
          = ((1 + T) * σ) * ((1 + T) ^ 4 * Real.exp (-1 / (2 * σ ^ 2))) := by ring
      rw [e]
      calc ((1 + T) * σ) * ((1 + T) ^ 4 * Real.exp (-1 / (2 * σ ^ 2))) ≤ ((1 + T) * σ) * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ T := by rw [mul_one]; exact one_add_mul_le_of_admissible hσ0 hT hadm
    have h4 : T ≤ ∫ τ, wR σ T τ := by
      have := le_mw_of_admissible hσ0 hT hadm
      unfold mw at this
      have hπ : 0 < 2 * Real.pi := by positivity
      rw [div_eq_inv_mul] at this
      exact le_of_mul_le_mul_left this (inv_pos.mpr hπ)
    have hC : 0 ≤ 32 * Real.sqrt Real.pi * tailC 5 := by
      have := tailC_pos 5; have := Real.sqrt_pos.mpr Real.pi_pos; positivity
    calc ∫ τ in tailSet T, (1 + |τ|) ^ x * wR σ T τ
        ≤ ∫ τ in tailSet T, (1 + |τ|) ^ (1 : ℕ) * wR σ T τ := h1
      _ ≤ 32 * Real.sqrt Real.pi * tailC (4 + 1) * (1 + T) ^ (4 + 1) * σ *
          Real.exp (-1 / (2 * σ ^ 2)) := h2
      _ = 32 * Real.sqrt Real.pi * tailC 5 *
          ((1 + T) ^ (4 + 1) * σ * Real.exp (-1 / (2 * σ ^ 2))) := by ring
      _ ≤ 32 * Real.sqrt Real.pi * tailC 5 * T := mul_le_mul_of_nonneg_left h3 hC
      _ ≤ 32 * Real.sqrt Real.pi * tailC 5 * ∫ τ, wR σ T τ := mul_le_mul_of_nonneg_left h4 hC
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hw0 : 0 ≤ ∫ τ, wR σ T τ := integral_nonneg fun τ => wR_nonneg hσ0 hT τ
  calc (∫ τ in tailSet T, (1 + |τ|) ^ x * wR σ T τ) + ∫ τ in (tailSet T)ᶜ, (1 + |τ|) ^ x * wR σ T τ
      ≤ 32 * Real.sqrt Real.pi * tailC 5 * (∫ τ, wR σ T τ) + Real.exp 1 * ∫ τ, wR σ T τ :=
        add_le_add htail hbdd
    _ ≤ 32 * Real.sqrt Real.pi * tailC 5 * (∫ τ, wR σ T τ) + 3 * ∫ τ, wR σ T τ := by
        gcongr
    _ = momC * ∫ τ, wR σ T τ := by unfold momC; ring

/-! ## The integrand of (eq:W1u) (lines 720-721) -/

/-- |(2π)^{−u}| ≤ 2 for |Re u| ≤ 1/4 (the paper: ≤ (2π)^{1/4}). -/
theorem norm_exp_neg_mul_log_two_pi_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) :
    ‖Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ))‖ ≤ 2 := by
  rw [Complex.norm_exp]
  have hre : (-u * (Real.log (2 * Real.pi) : ℂ)).re = -u.re * Real.log (2 * Real.pi) := by simp
  rw [hre]
  have hre_u : |u.re| ≤ 1 / 4 := (Complex.abs_re_le_norm u).trans hu
  have hlog : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlog16 : Real.log (2 * Real.pi) ≤ Real.log 16 :=
    Real.log_le_log (by positivity) (by linarith [Real.pi_lt_four])
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h1 : -u.re * Real.log (2 * Real.pi) ≤ Real.log 2 := by
    have : -u.re ≤ 1 / 4 := by linarith [(abs_le.mp hre_u).1]
    calc -u.re * Real.log (2 * Real.pi) ≤ 1 / 4 * Real.log 16 := by
          rcases le_or_gt 0 (-u.re) with h0 | h0
          · exact mul_le_mul this hlog16 hlog (by norm_num)
          · have : -u.re * Real.log (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le hlog
            have : 0 ≤ 1 / 4 * Real.log 16 := by
              apply mul_nonneg (by norm_num); exact Real.log_nonneg (by norm_num)
            linarith
      _ = Real.log 2 := by rw [h16]; ring
  calc Real.exp (-u.re * Real.log (2 * Real.pi)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h1
    _ = 2 := Real.exp_log (by norm_num)

/-- |e^{επiu/2}| ≤ e^{π|Im u|/2} for |ε| = 1. -/
theorem norm_exp_phase_mul_le {ε : ℝ} (hε : |ε| = 1) (u : ℂ) :
    ‖Complex.exp ((ε : ℂ) * Real.pi * I * u / 2)‖ ≤ Real.exp (Real.pi * |u.im| / 2) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : ((ε : ℂ) * Real.pi * I * u / 2).re = -(ε * Real.pi * u.im) / 2 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have : |ε * Real.pi * u.im| = Real.pi * |u.im| := by
    rw [abs_mul, abs_mul, hε, abs_of_pos Real.pi_pos, one_mul]
  have h := (abs_le.mp (le_of_eq this)).1
  linarith

/-- The pointwise bound on the integrand of (eq:W1u): for |u| ≤ 1/4,
    |w(τ)(2π)^{−u}e^{επiu/2}ρ(u,τ)/(1+e^{−2επτ})| ≤ 6 C₁ (1+|τ|)^{Re u} w(τ). -/
theorem norm_W1u_integrand_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) (τ : ℝ) :
    ‖((wR σ T τ : ℝ) : ℂ) * Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ)) *
        Complex.exp ((ε : ℂ) * Real.pi * I * u / 2) * rhoG u τ /
        (1 + ((Real.exp (-(2 * ε * (Real.pi * τ))) : ℝ) : ℂ))‖ ≤
      6 * rhoC * ((1 + |τ|) ^ u.re * wR σ T τ) := by
  have him_u : |u.im| ≤ 1 / 4 := (Complex.abs_im_le_norm u).trans hu
  have hw := wR_nonneg hσ0 hT τ
  have hden : 1 ≤ ‖(1 + ((Real.exp (-(2 * ε * (Real.pi * τ))) : ℝ) : ℂ))‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith [Real.exp_pos (-(2 * ε * (Real.pi * τ)))]
  have h1 := norm_exp_neg_mul_log_two_pi_le hu
  have h2 := norm_exp_phase_mul_le hε u
  have h3 := norm_rhoG_le hu τ
  have hexp : Real.exp (Real.pi * |u.im| / 2) * Real.exp (Real.pi * |u.im| / 2) ≤ 3 := by
    rw [← Real.exp_add]
    have : Real.pi * |u.im| / 2 + Real.pi * |u.im| / 2 ≤ 1 := by
      nlinarith [Real.pi_lt_four, abs_nonneg u.im]
    exact (Real.exp_le_exp.mpr this).trans Real.exp_one_lt_three.le
  have hrpow : 0 ≤ (1 + |τ|) ^ u.re := Real.rpow_nonneg (by positivity) _
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  have hnum : wR σ T τ * ‖Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ))‖ *
      ‖Complex.exp ((ε : ℂ) * Real.pi * I * u / 2)‖ * ‖rhoG u τ‖ ≤
      6 * rhoC * ((1 + |τ|) ^ u.re * wR σ T τ) := by
    have hρC := rhoC_pos
    calc wR σ T τ * ‖Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ))‖ *
          ‖Complex.exp ((ε : ℂ) * Real.pi * I * u / 2)‖ * ‖rhoG u τ‖
        ≤ wR σ T τ * 2 * Real.exp (Real.pi * |u.im| / 2) *
          (rhoC * (1 + |τ|) ^ u.re * Real.exp (Real.pi * |u.im| / 2)) := by
          gcongr
      _ = 2 * rhoC * ((1 + |τ|) ^ u.re * wR σ T τ) *
          (Real.exp (Real.pi * |u.im| / 2) * Real.exp (Real.pi * |u.im| / 2)) := by ring
      _ ≤ 2 * rhoC * ((1 + |τ|) ^ u.re * wR σ T τ) * 3 := by
          apply mul_le_mul_of_nonneg_left hexp; positivity
      _ = 6 * rhoC * ((1 + |τ|) ^ u.re * wR σ T τ) := by ring
  calc wR σ T τ * ‖Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ))‖ *
        ‖Complex.exp ((ε : ℂ) * Real.pi * I * u / 2)‖ * ‖rhoG u τ‖ /
        ‖(1 + ((Real.exp (-(2 * ε * (Real.pi * τ))) : ℝ) : ℂ))‖
      ≤ wR σ T τ * ‖Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ))‖ *
        ‖Complex.exp ((ε : ℂ) * Real.pi * I * u / 2)‖ * ‖rhoG u τ‖ / 1 := by
        apply div_le_div_of_nonneg_left _ one_pos hden
        positivity
    _ = _ := div_one _
    _ ≤ 6 * rhoC * ((1 + |τ|) ^ u.re * wR σ T τ) := hnum

/-! ## Proposition 3.7, the bounds (lines 723-725) -/

/-- The explicit absolute constant C_W of Proposition 3.7: 12 · C₁ · momC. -/
noncomputable def CW : ℝ := 12 * rhoC * momC

theorem CW_pos : 0 < CW := by
  unfold CW; have := rhoC_pos; have := momC_pos; positivity

/-- **Proposition 3.7, first bound, one sign**: |Ŵ_±(1+u)| ≤ (C_W/2) 𝔪(w) for |u| ≤ r_T,
    σ admissible for T. -/
theorem norm_What_one_add_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) {ε : ℝ}
    (hε : |ε| = 1) {u : ℂ} (hu : ‖u‖ ≤ rT T) :
    ‖What σ T ε (1 + u)‖ ≤ CW / 2 * mw σ T := by
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hu4 : ‖u‖ ≤ 1 / 4 := hu.trans (rT_le_quarter hT.le)
  have hre_u : |u.re| ≤ 1 / 4 := (Complex.abs_re_le_norm u).trans hu4
  have hre_rT : |u.re| ≤ rT T := (Complex.abs_re_le_norm u).trans hu
  rw [What_one_add hσ0 hσ1 hT hε (by linarith [(abs_le.mp hre_u).1]) (by linarith [(abs_le.mp hre_u).2])]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hint := integrable_rpow_moment hσ0 hσ1 hT (x := u.re) (by linarith [(abs_le.mp hre_u).2])
  have hbound := norm_integral_le_of_norm_le (hint.const_mul (6 * rhoC))
    (Filter.Eventually.of_forall fun τ => norm_W1u_integrand_le hσ0 hT hε hu4 τ)
  rw [integral_const_mul] at hbound
  have hmom := integral_rpow_moment_le hσ0 hT hadm hre_rT
  have hπ : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hρC := rhoC_pos
  calc (2 * Real.pi)⁻¹ * ‖∫ τ : ℝ, ((wR σ T τ : ℝ) : ℂ) * Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ)) *
        Complex.exp ((ε : ℂ) * Real.pi * I * u / 2) * rhoG u τ /
        (1 + ((Real.exp (-(2 * ε * (Real.pi * τ))) : ℝ) : ℂ))‖
      ≤ (2 * Real.pi)⁻¹ * (6 * rhoC * ∫ τ, (1 + |τ|) ^ u.re * wR σ T τ) :=
        mul_le_mul_of_nonneg_left hbound hπ.le
    _ ≤ (2 * Real.pi)⁻¹ * (6 * rhoC * (momC * ∫ τ, wR σ T τ)) := by
        apply mul_le_mul_of_nonneg_left _ hπ.le
        exact mul_le_mul_of_nonneg_left hmom (by positivity)
    _ = CW / 2 * mw σ T := by unfold CW mw; ring

/-- **Proposition 3.7, first bound** (line 723-724): |Ŵ_+(1+u)| + |Ŵ_−(1+u)| ≤ C_W 𝔪(w)
    for |u| ≤ r_T, σ admissible for T. -/
theorem norm_What_add_norm_What_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    {u : ℂ} (hu : ‖u‖ ≤ rT T) :
    ‖What σ T 1 (1 + u)‖ + ‖What σ T (-1) (1 + u)‖ ≤ CW * mw σ T := by
  have h1 := norm_What_one_add_le hσ0 hT hadm (ε := 1) (by simp) hu
  have h2 := norm_What_one_add_le hσ0 hT hadm (ε := -1) (by simp) hu
  linarith

/-- |Ŵ(1+u)| ≤ C_W 𝔪(w) for |u| ≤ r_T. -/
theorem norm_Whatsum_one_add_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    {u : ℂ} (hu : ‖u‖ ≤ rT T) :
    ‖Whatsum σ T (1 + u)‖ ≤ CW * mw σ T :=
  (norm_add_le _ _).trans (norm_What_add_norm_What_le hσ0 hT hadm hu)

/-- The closed disc |z − 1| ≤ r_T lies in Re z > 0. -/
theorem closedBall_one_rT_subset {T : ℝ} (hT : 0 ≤ T) :
    closedBall (1 : ℂ) (rT T) ⊆ {z : ℂ | 0 < z.re} := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have h := (Complex.abs_re_le_norm (z - 1)).trans (hz.trans (rT_le_quarter hT))
  simp only [Complex.sub_re, Complex.one_re] at h
  show 0 < z.re
  linarith [(abs_le.mp h).1]

/-- Ŵ is differentiable on the open disc and continuous on its closure. -/
theorem diffContOnCl_Whatsum {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    DiffContOnCl ℂ (Whatsum σ T) (ball (1 : ℂ) (rT T)) := by
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball _ (rT_pos hT.le).ne']
  exact (differentiableOn_Whatsum hσ0 hσ1 hT).mono (closedBall_one_rT_subset hT.le)

/-- **Proposition 3.7, second bound** (line 725): |Ŵ^{(i)}(1)| ≤ i! C_W 𝔪(w) (log(T+e⁴))^i
    for every i ≥ 0, σ admissible for T (Cauchy's estimate on |u| = r_T). -/
theorem norm_iteratedDeriv_Whatsum_one_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T)
    (hadm : Admissible σ T) (i : ℕ) :
    ‖iteratedDeriv i (Whatsum σ T) 1‖ ≤
      (i.factorial : ℝ) * CW * mw σ T * (Real.log (T + Real.exp 4)) ^ i := by
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hr := rT_pos hT.le
  have hC : ∀ z ∈ sphere (1 : ℂ) (rT T), ‖Whatsum σ T z‖ ≤ CW * mw σ T := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have := norm_Whatsum_one_add_le hσ0 hT hadm (u := z - 1) hz.le
    rwa [add_sub_cancel] at this
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr
    (diffContOnCl_Whatsum hσ0 hσ1 hT) hC
  refine h.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← inv_pow, inv_rT T]
  ring

/-- The form Theorem 4.12 consumes (line 1438-1439): |Ŵ^{(i)}(1)|/i! ≤ C_W 𝔪(w) (log(T+e⁴))^i. -/
theorem norm_iteratedDeriv_Whatsum_one_div_factorial_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T)
    (hadm : Admissible σ T) (i : ℕ) :
    ‖iteratedDeriv i (Whatsum σ T) 1‖ / (i.factorial : ℝ) ≤
      CW * mw σ T * (Real.log (T + Real.exp 4)) ^ i := by
  have hf : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  rw [div_le_iff₀ hf]
  have := norm_iteratedDeriv_Whatsum_one_le hσ0 hT hadm i
  linarith

end ZetaGap.Paper1
