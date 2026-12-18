/-
  ZetaGap/Paper1/Section6Compare.lean -- "w ≤ W_out off [−T,T]" (proof of
  Theorem 7.6, lines 2214-2223), from Lemma 2.3(b) (lines 259-261,
  proof lines 290-305).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.

  The paper's argument, with the constants made explicit here:

    (eq:ratio), line 293-295:  (1/4+t²)/(1/4+u²) ≤ 1 + 2|t−u| + 4|t−u|².
    Hence w(x) ≤ Ψ(|x|−T) for |x| > T, Ψ(d) := ∫_d^∞ G_σ(v)(1+2v+4v²)² dv
    (line 296-300), and Ψ(d) ≤ b₂ e^{-d²/(2σ²)} (line 301-305); here
    b₂ = 1600, from (1+2v+4v²)² ≤ 800 e^{v²/4} and σ ≤ 1.
    For |t| > T, d := |t| − T: W_out(t) ≥ ∫_{d−σ}^{d} G_{2σ} (line 2216).
    If d ≤ σ this is ≥ σ G_{2σ}(σ) = e^{-1/4}/(2√π) ≥ 1/(6√π) (the paper
    uses the sharper (1/2) erf(1/2) > 0.26); if d > σ it is ≥ σ G_{2σ}(d)
    = (2√π)^{-1} e^{-d²/(4σ²)} ≥ (2√π)^{-1} e^{-d²/(2σ²)} (line 2221-2222).
    So w ≤ b' W_out off [−T,T] with b' := 9600√π (b₂·6√π; the paper's
    b' = max(4(1+c₂), 2√π b₂) is also a fixed absolute constant).

  This is the theorem `w_le_Wout_holds`; it discharged a field `w_le_Wout`
  that an earlier draft of `Section6Inputs` carried (removed).
-/
import ZetaGap.Paper1.Section6Mass

open MeasureTheory Set

namespace ZetaGap.Paper1

/-! ## (eq:ratio) and the bound w ≤ Ψ -/

/-- P(a) := (1 + 2a + 4a²)², the square of the right side of (eq:ratio). -/
noncomputable def Pbd (a : ℝ) : ℝ := (1 + 2 * a + 4 * a ^ 2) ^ 2

theorem Pbd_nonneg (a : ℝ) : 0 ≤ Pbd a := by unfold Pbd; positivity

/-- (eq:ratio), lines 290-295: 1/4 + t² ≤ (1/4 + u²)(1 + 2|t−u| + 4|t−u|²). -/
theorem ratio_le (t u : ℝ) :
    1 / 4 + t ^ 2 ≤ (1 / 4 + u ^ 2) * (1 + 2 * |t - u| + 4 * |t - u| ^ 2) := by
  have ha : 0 ≤ |t - u| := abs_nonneg _
  have htri : |t| ≤ |u| + |t - u| := by
    calc |t| = |u + (t - u)| := by ring_nf
      _ ≤ |u| + |t - u| := abs_add_le _ _
  have h1 : t ^ 2 ≤ (|u| + |t - u|) ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) htri 2
  have hu : |u| ^ 2 = u ^ 2 := sq_abs u
  nlinarith [mul_nonneg ha (sq_nonneg (|u| - 1 / 2)), abs_nonneg u]

/-- w(t) ≤ ∫_{-T}^{T} G_σ(t−u) P(|t−u|) du (line 296-300, before the change
    of variables). -/
theorem wR_le_integral_P {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (t : ℝ) :
    wR σ T t ≤ ∫ u in (-T)..T, (fun v => gaussR σ v * Pbd |v|) (t - u) := by
  rw [wR_eq, ← intervalIntegral.integral_const_mul]
  have hc : Continuous fun v => gaussR σ v * Pbd |v| := by
    unfold Pbd; exact (continuous_gaussR σ).mul (by fun_prop)
  apply intervalIntegral.integral_mono_on (by linarith)
    ((continuous_const.mul (continuous_wIntegrand σ t)).intervalIntegrable _ _)
    ((hc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
  intro u _
  simp only [Pi.mul_apply]
  unfold wIntegrand Pbd
  have hr := ratio_le t u
  have hG := (gaussR_pos hσ (t - u)).le
  have hpos : 0 < (1 / 4 + u ^ 2) ^ 2 := by positivity
  have h0 : 0 ≤ 1 / 4 + t ^ 2 := by positivity
  rw [show (1 / 4 + t ^ 2) ^ 2 * (gaussR σ (t - u) * ((1 / 4 + u ^ 2) ^ 2)⁻¹)
      = gaussR σ (t - u) * ((1 / 4 + t ^ 2) ^ 2 / (1 / 4 + u ^ 2) ^ 2) by ring]
  apply mul_le_mul_of_nonneg_left _ hG
  rw [div_le_iff₀ hpos]
  calc (1 / 4 + t ^ 2) ^ 2 ≤ ((1 / 4 + u ^ 2) * (1 + 2 * |t - u| + 4 * |t - u| ^ 2)) ^ 2 :=
        pow_le_pow_left₀ h0 hr 2
    _ = (1 + 2 * |t - u| + 4 * |t - u| ^ 2) ^ 2 * (1 / 4 + u ^ 2) ^ 2 := by ring

/-- (1 + 2a + 4a²)² ≤ 800 e^{a²/4} for a ≥ 0 (from 1 + x + x²/2 ≤ eˣ). -/
theorem Pbd_le_exp {a : ℝ} (ha : 0 ≤ a) : Pbd a ≤ 800 * Real.exp (a ^ 2 / 4) := by
  unfold Pbd
  have h := Real.quadratic_le_exp_of_nonneg (x := a ^ 2 / 4) (by positivity)
  have h1 : 1 + 2 * a + 4 * a ^ 2 ≤ 5 * (1 + a ^ 2) := by nlinarith [sq_nonneg (a - 1)]
  have h2 : (1 + 2 * a + 4 * a ^ 2) ^ 2 ≤ (5 * (1 + a ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (5 * (1 + a ^ 2)) ^ 2 ≤ 800 * (1 + a ^ 2 / 4 + (a ^ 2 / 4) ^ 2 / 2) := by
    nlinarith [sq_nonneg a]
  linarith

/-- G_{2σ} as a multiple of the width-2σ Gaussian written with σ. -/
theorem gaussR_two_mul (σ v : ℝ) :
    gaussR (2 * σ) v = 1 / 2 * ((σ * Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / (4 * σ ^ 2))) := by
  unfold gaussR
  rw [show (2 * σ) ^ 2 = 4 * σ ^ 2 by ring]
  rw [mul_inv, mul_inv, ← mul_inv]
  ring

/-- Pointwise domination for σ ≤ 1 and 0 ≤ d ≤ v:
    G_σ(v) P(v) ≤ 1600 e^{-d²/(2σ²)} G_{2σ}(v) (lines 301-305). -/
theorem gaussR_mul_Pbd_le {σ d v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hd : 0 ≤ d) (hv : d ≤ v) :
    gaussR σ v * Pbd v ≤ 1600 * Real.exp (-(d ^ 2) / (2 * σ ^ 2)) * gaussR (2 * σ) v := by
  rw [gaussR_two_mul]
  unfold gaussR
  have hP := Pbd_le_exp (le_trans hd hv)
  have hc : 0 ≤ (σ * Real.sqrt Real.pi)⁻¹ := by positivity
  have hexp : Real.exp (-(v ^ 2) / σ ^ 2) * Real.exp (v ^ 2 / 4)
      ≤ Real.exp (-(d ^ 2) / (2 * σ ^ 2)) * Real.exp (-(v ^ 2) / (4 * σ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hσ2 : 0 < σ ^ 2 := by positivity
    have hσ21 : σ ^ 2 ≤ 1 := by nlinarith
    have hdv : d ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hd hv 2
    rw [div_add_div _ _ hσ2.ne' (by norm_num : (4 : ℝ) ≠ 0),
      div_add_div _ _ (by positivity : (2 * σ ^ 2) ≠ 0) (by positivity : (4 * σ ^ 2) ≠ 0),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hσ21) (sq_nonneg v), mul_nonneg hσ2.le (sub_nonneg.mpr hdv),
      mul_nonneg (mul_nonneg hσ2.le hσ2.le) (sub_nonneg.mpr hdv),
      mul_nonneg (mul_nonneg hσ2.le hσ2.le) (sub_nonneg.mpr hσ21), sq_nonneg v, sq_nonneg σ]
  have hE : 0 ≤ Real.exp (-(v ^ 2) / σ ^ 2) := (Real.exp_pos _).le
  calc (σ * Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / σ ^ 2) * Pbd v
      ≤ (σ * Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / σ ^ 2) * (800 * Real.exp (v ^ 2 / 4)) := by
        apply mul_le_mul_of_nonneg_left hP (mul_nonneg hc hE)
    _ = 800 * (σ * Real.sqrt Real.pi)⁻¹ * (Real.exp (-(v ^ 2) / σ ^ 2) * Real.exp (v ^ 2 / 4)) := by ring
    _ ≤ 800 * (σ * Real.sqrt Real.pi)⁻¹ *
          (Real.exp (-(d ^ 2) / (2 * σ ^ 2)) * Real.exp (-(v ^ 2) / (4 * σ ^ 2))) := by
        apply mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 1600 * Real.exp (-(d ^ 2) / (2 * σ ^ 2)) *
          (1 / 2 * ((σ * Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / (4 * σ ^ 2)))) := by ring

/-- G_σ P is integrable on (d, ∞) for 0 < σ ≤ 1, d ≥ 0 (dominated by the Gaussian G_{2σ}). -/
theorem integrableOn_gaussR_mul_Pbd {σ d : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hd : 0 ≤ d) :
    IntegrableOn (fun v => gaussR σ v * Pbd v) (Ioi d) := by
  have hg : Integrable (fun v => 1600 * Real.exp (-(d ^ 2) / (2 * σ ^ 2)) * gaussR (2 * σ) v) :=
    (integrable_gaussR (by positivity)).const_mul _
  have hcont : Continuous fun v => gaussR σ v * Pbd v := by
    unfold Pbd; exact (continuous_gaussR σ).mul (by fun_prop)
  refine Integrable.mono' hg.integrableOn hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussR_pos hσ0 v).le (Pbd_nonneg v))]
  exact gaussR_mul_Pbd_le hσ0 hσ1 hd (le_of_lt hv)

/-- Lemma 2.3(b), "Ψ(d) ≤ b₂ e^{-d²/(2σ²)}" (lines 301-305), with b₂ = 1600,
    Ψ(d) := ∫_{Ioi d} G_σ(v) P(v) dv, for 0 < σ ≤ 1 and d ≥ 0. -/
theorem Psi_le {σ d : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hd : 0 ≤ d) :
    ∫ v in Ioi d, gaussR σ v * Pbd v ≤ 1600 * Real.exp (-(d ^ 2) / (2 * σ ^ 2)) := by
  have hg : Integrable (fun v => 1600 * Real.exp (-(d ^ 2) / (2 * σ ^ 2)) * gaussR (2 * σ) v) :=
    (integrable_gaussR (by positivity)).const_mul _
  have hbound : ∀ v ∈ Ioi d, gaussR σ v * Pbd v
      ≤ 1600 * Real.exp (-(d ^ 2) / (2 * σ ^ 2)) * gaussR (2 * σ) v :=
    fun v hv => gaussR_mul_Pbd_le hσ0 hσ1 hd (le_of_lt hv)
  calc ∫ v in Ioi d, gaussR σ v * Pbd v
      ≤ ∫ v in Ioi d, 1600 * Real.exp (-(d ^ 2) / (2 * σ ^ 2)) * gaussR (2 * σ) v :=
        setIntegral_mono_on (integrableOn_gaussR_mul_Pbd hσ0 hσ1 hd) hg.integrableOn
          measurableSet_Ioi hbound
    _ ≤ ∫ v, 1600 * Real.exp (-(d ^ 2) / (2 * σ ^ 2)) * gaussR (2 * σ) v :=
        setIntegral_le_integral hg (Filter.Eventually.of_forall fun v => by
          have := gaussR_pos (σ := 2 * σ) (by positivity) v
          positivity)
    _ = 1600 * Real.exp (-(d ^ 2) / (2 * σ ^ 2)) := by
        rw [MeasureTheory.integral_const_mul, integral_gaussR (by positivity), mul_one]

/-- Lemma 2.3(b), "w(x) ≤ Ψ(|x| − T) for |x| > T" (line 259-260), for x = t > T
    and σ ≤ 1. -/
theorem wR_le_Psi {σ T t : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (ht : T < t) :
    wR σ T t ≤ ∫ v in Ioi (t - T), gaussR σ v * Pbd v := by
  refine (wR_le_integral_P hσ0 hT t).trans ?_
  rw [intervalIntegral.integral_comp_sub_left (fun v => gaussR σ v * Pbd |v|) t,
    sub_neg_eq_add, intervalIntegral.integral_of_le (by linarith)]
  have hint : IntegrableOn (fun v => gaussR σ v * Pbd v) (Ioi (t - T)) :=
    integrableOn_gaussR_mul_Pbd hσ0 hσ1 (by linarith)
  calc ∫ v in Ioc (t - T) (t + T), gaussR σ v * Pbd |v|
      = ∫ v in Ioc (t - T) (t + T), gaussR σ v * Pbd v := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro v hv
        simp only
        rw [abs_of_pos (by linarith [hv.1])]
    _ ≤ ∫ v in Ioi (t - T), gaussR σ v * Pbd v := by
        apply setIntegral_mono_set hint
        · exact Filter.Eventually.of_forall fun v => mul_nonneg (gaussR_pos hσ0 v).le (Pbd_nonneg v)
        · exact Filter.Eventually.of_forall fun v hv => (mem_Ioi.mpr hv.1)

/-! ## The lower bounds for W_out (lines 2215-2222) -/

/-- For t > T, d := t − T: W_out(t) ≥ ∫_{d−σ}^{d} G_{2σ}(v) dv (line 2216, the
    first piece of W_out after v = t − u; the second piece is ≥ 0). -/
theorem Wout_ge_window {σ T t : ℝ} (hσ : 0 < σ) :
    ∫ v in (t - T - σ)..(t - T), gaussR (2 * σ) v ≤ Wout σ T t := by
  unfold Wout
  have h2 : 0 ≤ ∫ u in (-(T + σ))..(-T), gaussR (2 * σ) (t - u) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => gaussR_nonneg (by linarith) _
  have h1 : ∫ u in T..(T + σ), gaussR (2 * σ) (t - u)
      = ∫ v in (t - (T + σ))..(t - T), gaussR (2 * σ) v :=
    intervalIntegral.integral_comp_sub_left _ t
  rw [h1, show t - (T + σ) = t - T - σ by ring]
  linarith

/-- Case d > σ (line 2221-2222): ∫_{d−σ}^{d} G_{2σ} ≥ σ G_{2σ}(d) = (2√π)^{-1} e^{-d²/(4σ²)}. -/
theorem window_ge_far {σ d : ℝ} (hσ : 0 < σ) (hd : σ ≤ d) :
    (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-(d ^ 2) / (4 * σ ^ 2))
      ≤ ∫ v in (d - σ)..d, gaussR (2 * σ) v := by
  have hmono : ∀ v ∈ Icc (d - σ) d, gaussR (2 * σ) d ≤ gaussR (2 * σ) v := by
    intro v hv
    unfold gaussR
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [hv.1, hv.2]
  calc (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-(d ^ 2) / (4 * σ ^ 2)) = σ * gaussR (2 * σ) d := by
        rw [gaussR_two_mul]
        field_simp
    _ = ∫ _ in (d - σ)..d, gaussR (2 * σ) d := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ ∫ v in (d - σ)..d, gaussR (2 * σ) v :=
        intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
          ((continuous_gaussR _).intervalIntegrable _ _) hmono

/-- Case 0 ≤ d ≤ σ (line 2216-2218, crude form): ∫_{d−σ}^{d} G_{2σ} ≥ σ G_{2σ}(σ)
    = e^{-1/4}/(2√π) ≥ 1/(6√π). -/
theorem window_ge_near {σ d : ℝ} (hσ : 0 < σ) (hd0 : 0 ≤ d) (hd : d ≤ σ) :
    (6 * Real.sqrt Real.pi)⁻¹ ≤ ∫ v in (d - σ)..d, gaussR (2 * σ) v := by
  have hmono : ∀ v ∈ Icc (d - σ) d, gaussR (2 * σ) σ ≤ gaussR (2 * σ) v := by
    intro v hv
    unfold gaussR
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [hv.1, hv.2]
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have he : 1 / 3 ≤ Real.exp (-(σ ^ 2) / (4 * σ ^ 2)) := by
    rw [show -(σ ^ 2) / (4 * σ ^ 2) = -(1 / 4) by field_simp, Real.exp_neg]
    have h3 : Real.exp (1 / 4) ≤ 3 := by
      have := Real.exp_one_lt_d9
      have h := Real.exp_le_exp.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1)
      linarith
    rw [one_div]
    exact inv_anti₀ (Real.exp_pos _) h3
  calc (6 * Real.sqrt Real.pi)⁻¹ = (2 * Real.sqrt Real.pi)⁻¹ * (1 / 3) := by
        field_simp
        norm_num
    _ ≤ (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-(σ ^ 2) / (4 * σ ^ 2)) := by gcongr
    _ = σ * gaussR (2 * σ) σ := by
        rw [gaussR_two_mul]
        field_simp
    _ = ∫ _ in (d - σ)..d, gaussR (2 * σ) σ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ ∫ v in (d - σ)..d, gaussR (2 * σ) v :=
        intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
          ((continuous_gaussR _).intervalIntegrable _ _) hmono

/-! ## w ≤ b' W_out off [−T,T] -/

/-- "So w ≤ W_out off [−T,T]" (line 2222-2223) for t > T, with b' = 9600√π. -/
theorem wR_le_Wout_pos {σ T t : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (ht : T < t) :
    wR σ T t ≤ 9600 * Real.sqrt Real.pi * Wout σ T t := by
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hd : 0 < t - T := by linarith
  have hw := (wR_le_Psi hσ0 hσ1 hT ht).trans (Psi_le hσ0 hσ1 hd.le)
  have hW := Wout_ge_window (T := T) (t := t) hσ0
  have hE1 : Real.exp (-((t - T) ^ 2) / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  rcases le_or_gt (t - T) σ with hle | hlt
  · have hwin := window_ge_near hσ0 hd.le hle
    calc wR σ T t ≤ 1600 * Real.exp (-((t - T) ^ 2) / (2 * σ ^ 2)) := hw
      _ ≤ 1600 := by nlinarith
      _ = 9600 * Real.sqrt Real.pi * (6 * Real.sqrt Real.pi)⁻¹ := by field_simp; ring
      _ ≤ 9600 * Real.sqrt Real.pi * Wout σ T t := by gcongr; exact hwin.trans hW
  · have hwin := window_ge_far hσ0 hlt.le
    have hE2 : Real.exp (-((t - T) ^ 2) / (2 * σ ^ 2)) ≤ Real.exp (-((t - T) ^ 2) / (4 * σ ^ 2)) := by
      rw [Real.exp_le_exp]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (t - T), sq_nonneg σ]
    calc wR σ T t ≤ 1600 * Real.exp (-((t - T) ^ 2) / (2 * σ ^ 2)) := hw
      _ ≤ 1600 * Real.exp (-((t - T) ^ 2) / (4 * σ ^ 2)) := by gcongr
      _ ≤ 9600 * Real.sqrt Real.pi *
            ((2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - T) ^ 2) / (4 * σ ^ 2))) := by
          rw [show 9600 * Real.sqrt Real.pi * ((2 * Real.sqrt Real.pi)⁻¹ *
              Real.exp (-((t - T) ^ 2) / (4 * σ ^ 2)))
              = 4800 * Real.exp (-((t - T) ^ 2) / (4 * σ ^ 2)) by field_simp; ring]
          have := Real.exp_pos (-((t - T) ^ 2) / (4 * σ ^ 2))
          nlinarith
      _ ≤ 9600 * Real.sqrt Real.pi * Wout σ T t := by gcongr; exact hwin.trans hW

/-- w is even on ℝ (Lemma 2.3(a), line 256). -/
theorem wR_even (σ T t : ℝ) : wR σ T (-t) = wR σ T t := by
  rw [wR_eq, wR_eq, neg_sq]
  congr 1
  have h : ∀ u : ℝ, wIntegrand σ (-t) u = wIntegrand σ t (-u) := by
    intro u
    unfold wIntegrand gaussR
    rw [show -t - u = -(t - -u) by ring, neg_sq, neg_sq]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_neg (fun u => wIntegrand σ t u), neg_neg]

/-- W_out is even on ℝ. -/
theorem Wout_even (σ T t : ℝ) : Wout σ T (-t) = Wout σ T t := by
  unfold Wout
  have h : ∀ u : ℝ, gaussR (2 * σ) (-t - u) = gaussR (2 * σ) (t - -u) := by
    intro u
    unfold gaussR
    rw [show -t - u = -(t - -u) by ring, neg_sq]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_neg (fun u => gaussR (2 * σ) (t - u)),
    intervalIntegral.integral_comp_neg (fun u => gaussR (2 * σ) (t - u)), neg_neg, neg_neg,
    add_comm]

/-- The field `Section6Inputs.w_le_Wout` as a theorem, with b' = 9600√π. -/
theorem w_le_Wout_holds : ∃ b' : ℝ, 0 < b' ∧ ∀ σ T : ℝ, 0 < σ → σ ≤ 1 → 0 < T →
    ∀ t : ℝ, T < |t| → wR σ T t ≤ b' * Wout σ T t := by
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  refine ⟨9600 * Real.sqrt Real.pi, by positivity, fun σ T hσ0 hσ1 hT t ht => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    exact wR_le_Wout_pos hσ0 hσ1 hT ht
  · rw [abs_of_neg h0] at ht
    have := wR_le_Wout_pos hσ0 hσ1 hT ht
    rwa [wR_even, Wout_even] at this

end ZetaGap.Paper1
