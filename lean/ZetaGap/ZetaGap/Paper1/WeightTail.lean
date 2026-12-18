/-
  ZetaGap/Paper1/WeightTail.lean -- Lemma 2.3(f) (milestone M3a): the moments
  of the weight w outside [−T−1, T+1] and, for an admissible σ, on ℝ.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  Lemma 2.3(f), lines 274-276, proof lines 338-345: "For j ≥ 0,
  ∫_{|τ|>T+1} (1+|τ|)^j w(τ) dτ ≪_j (1+T)^{4+j} σ e^{-1/(2σ²)}, and, if σ is
  admissible for T, ∫_ℝ (1+|τ|)^j w(τ) dτ ≪_j (1+T)^j T."

  The implied constants are made explicit: with
    tailC k := 2^k (2 + k! 8^k)   (so that (1+x)^k ≤ tailC k · e^{x²/8} for x ≥ 0),
  the first bound holds with the constant 32√π · tailC(4+j) and the second with
  3·2^j + 32√π · tailC(4+j). The first clause of Lemma 2.3(b) (line 259),
  w(x) ≤ (1+4x²)² e^{-d(x)²/σ²}, is proved here in the form
  w(x) ≤ (1+4x²)² (1/2) e^{-(|x|−T)²/σ²} for |x| > T (the factor 1/2 is the
  one-sided Gaussian tail). "σ admissible for T" is Definition 2.2, lines
  240-242, with the explicit c₂ = 600 of WeightBounds.lean.
-/
import ZetaGap.Paper1.WeightBounds

open MeasureTheory Set Complex

namespace ZetaGap.Paper1

/-! ## Lemma 2.3(b), first clause -/

/-- w(t) ≤ (1+4t²)² (1/2) e^{-(t−T)²/σ²} for t > T (line 259, proof line 296-298). -/
theorem wR_le_decay_pos {σ T t : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (ht : T < t) :
    wR σ T t ≤ (1 + 4 * t ^ 2) ^ 2 * (1 / 2 * Real.exp (-((t - T) ^ 2) / σ ^ 2)) := by
  rw [wR_eq]
  have hG : ∀ u, 0 ≤ gaussR σ (t - u) := fun u => (gaussR_pos hσ0 _).le
  have h16 : ∀ u : ℝ, wIntegrand σ t u ≤ 16 * gaussR σ (t - u) := by
    intro u
    unfold wIntegrand
    have hu : (1 / 4 : ℝ) ≤ 1 / 4 + u ^ 2 := by nlinarith [sq_nonneg u]
    have hpos : (0 : ℝ) < (1 / 4 + u ^ 2) ^ 2 := by positivity
    have : ((1 / 4 + u ^ 2) ^ 2)⁻¹ ≤ 16 := by
      rw [inv_le_comm₀ hpos (by norm_num)]
      nlinarith [sq_nonneg u]
    calc gaussR σ (t - u) * ((1 / 4 + u ^ 2) ^ 2)⁻¹ ≤ gaussR σ (t - u) * 16 :=
          mul_le_mul_of_nonneg_left this (hG u)
      _ = 16 * gaussR σ (t - u) := by ring
  have h1 : ∫ u in (-T)..T, wIntegrand σ t u ≤ ∫ u in (-T)..T, 16 * gaussR σ (t - u) :=
    intervalIntegral.integral_mono_on (by linarith)
      ((continuous_wIntegrand σ t).intervalIntegrable _ _)
      ((continuous_const.mul ((continuous_gaussR σ).comp
        (continuous_const.sub continuous_id))).intervalIntegrable _ _)
      (fun u _ => h16 u)
  have h2 : ∫ u in (-T)..T, gaussR σ (t - u) ≤ 1 / 2 * Real.exp (-((t - T) ^ 2) / σ ^ 2) := by
    rw [intervalIntegral.integral_comp_sub_left (gaussR σ) t, sub_neg_eq_add,
      intervalIntegral.integral_of_le (by linarith)]
    calc ∫ v in Ioc (t - T) (t + T), gaussR σ v ≤ ∫ v in Ioi (t - T), gaussR σ v := by
          apply setIntegral_mono_set (integrable_gaussR hσ0).integrableOn
          · exact Filter.Eventually.of_forall fun v => (gaussR_pos hσ0 v).le
          · exact Filter.Eventually.of_forall fun v hv => mem_Ioi.mpr hv.1
      _ ≤ 1 / 2 * Real.exp (-((t - T) ^ 2) / σ ^ 2) := gaussR_tail_le hσ0 (by linarith)
  rw [intervalIntegral.integral_const_mul] at h1
  have h0 : (0 : ℝ) ≤ (1 / 4 + t ^ 2) ^ 2 := by positivity
  calc (1 / 4 + t ^ 2) ^ 2 * ∫ u in (-T)..T, wIntegrand σ t u
      ≤ (1 / 4 + t ^ 2) ^ 2 * (16 * (1 / 2 * Real.exp (-((t - T) ^ 2) / σ ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ h0
        refine h1.trans ?_
        exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = (1 + 4 * t ^ 2) ^ 2 * (1 / 2 * Real.exp (-((t - T) ^ 2) / σ ^ 2)) := by ring

/-- Lemma 2.3(b), first clause, for |t| > T (line 259). -/
theorem wR_le_decay {σ T t : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (ht : T < |t|) :
    wR σ T t ≤ (1 + 4 * t ^ 2) ^ 2 * (1 / 2 * Real.exp (-((|t| - T) ^ 2) / σ ^ 2)) := by
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    exact wR_le_decay_pos hσ0 hT ht
  · rw [abs_of_neg h0] at ht ⊢
    have := wR_le_decay_pos hσ0 hT ht
    rwa [wR_even, neg_sq] at this

/-- w is continuous on ℝ. -/
theorem continuous_wR (σ T : ℝ) : Continuous (wR σ T) := by
  have h : wR σ T = fun t => (1 / 4 + t ^ 2) ^ 2 * ∫ u in (-T)..T, wIntegrand σ t u := by
    funext t; exact wR_eq σ T t
  rw [h]
  apply Continuous.mul (by fun_prop)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold wIntegrand gaussR Function.uncurry
  fun_prop (disch := intro p; positivity)

/-! ## The constant tailC and the envelope -/

/-- tailC k := 2^k (2 + k! 8^k), so that (1+x)^k ≤ tailC k · e^{x²/8} for x ≥ 0. -/
noncomputable def tailC (k : ℕ) : ℝ := 2 ^ k * (2 + (k.factorial : ℝ) * 8 ^ k)

theorem tailC_pos (k : ℕ) : 0 < tailC k := by unfold tailC; positivity

theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k ≤ tailC k * Real.exp (x ^ 2 / 8) := by
  have hexp1 : (1 : ℝ) ≤ Real.exp (x ^ 2 / 8) := Real.one_le_exp (by positivity)
  have hA : (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := by
    rcases le_or_gt x 1 with hx1 | hx1
    · calc (1 + x) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ ≤ 2 ^ k * (1 + x ^ k) := by
          have : (0 : ℝ) ≤ x ^ k := by positivity
          nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
    · calc (1 + x) ^ k ≤ (2 * x) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ = 2 ^ k * x ^ k := mul_pow 2 x k
        _ ≤ 2 ^ k * (1 + x ^ k) := by
          have : (0 : ℝ) ≤ 2 ^ k := by positivity
          nlinarith
  have hB : x ^ k ≤ 1 + x ^ (2 * k) := by
    rcases le_or_gt x 1 with hx1 | hx1
    · have : x ^ k ≤ 1 := pow_le_one₀ hx hx1
      have : (0 : ℝ) ≤ x ^ (2 * k) := by positivity
      linarith
    · have : x ^ k ≤ x ^ (2 * k) := pow_le_pow_right₀ hx1.le (by omega)
      linarith
  have hC : x ^ (2 * k) ≤ (k.factorial : ℝ) * 8 ^ k * Real.exp (x ^ 2 / 8) := by
    have h := Real.pow_div_factorial_le_exp (x := x ^ 2 / 8) (by positivity) k
    have hk : (0 : ℝ) < k.factorial := by positivity
    rw [div_le_iff₀ hk] at h
    have e : x ^ (2 * k) = 8 ^ k * (x ^ 2 / 8) ^ k := by
      rw [← mul_pow, pow_mul]; congr 1; field_simp
    rw [e]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) k]
  calc (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := hA
    _ ≤ 2 ^ k * (2 + (k.factorial : ℝ) * 8 ^ k * Real.exp (x ^ 2 / 8)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hB, hC]
    _ ≤ 2 ^ k * (2 * Real.exp (x ^ 2 / 8) + (k.factorial : ℝ) * 8 ^ k * Real.exp (x ^ 2 / 8)) := by
        gcongr; linarith
    _ = tailC k * Real.exp (x ^ 2 / 8) := by unfold tailC; ring

/-- The pointwise tail bound (lines 338-341): for |τ| ≥ T + 1, 0 < σ ≤ 1 and T > 0,
    (1+|τ|)^j w(τ) ≤ 8 tailC(4+j) (1+T)^{4+j} e^{-1/(2σ²)} e^{-(|τ|−T)²/(4σ²)}. -/
theorem moment_pointwise_le {σ T τ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T)
    (hτ : T + 1 ≤ |τ|) (j : ℕ) :
    (1 + |τ|) ^ j * wR σ T τ ≤
      8 * tailC (4 + j) * (1 + T) ^ (4 + j) * Real.exp (-1 / (2 * σ ^ 2)) *
        Real.exp (-((|τ| - T) ^ 2) / (4 * σ ^ 2)) := by
  set x := |τ| - T with hx_def
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hw := wR_le_decay hσ0 hT (by linarith : T < |τ|)
  have hb : 1 + |τ| ≤ (1 + T) * (1 + x) := by rw [hx_def]; nlinarith [abs_nonneg τ]
  have hc : 1 + 4 * τ ^ 2 ≤ 4 * ((1 + T) * (1 + x)) ^ 2 := by
    have h1 : 1 + 4 * τ ^ 2 ≤ 4 * (1 + |τ|) ^ 2 := by nlinarith [abs_nonneg τ, sq_abs τ]
    have h2 : (1 + |τ|) ^ 2 ≤ ((1 + T) * (1 + x)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb 2
    linarith
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
  have hd : Real.exp (-(x ^ 2) / σ ^ 2) ≤
      Real.exp (-1 / (2 * σ ^ 2)) * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    rw [show -1 / (2 * σ ^ 2) + -(x ^ 2) / (2 * σ ^ 2) = -(1 + x ^ 2) / (2 * σ ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr hx2)]
  have he : (1 + x) ^ (4 + j) * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) ≤
      tailC (4 + j) * Real.exp (-(x ^ 2) / (4 * σ ^ 2)) := by
    calc (1 + x) ^ (4 + j) * Real.exp (-(x ^ 2) / (2 * σ ^ 2))
        ≤ tailC (4 + j) * Real.exp (x ^ 2 / 8) * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) := by
          gcongr; exact one_add_pow_le hx0 _
      _ = tailC (4 + j) * Real.exp (x ^ 2 / 8 + -(x ^ 2) / (2 * σ ^ 2)) := by
          rw [Real.exp_add]; ring
      _ ≤ tailC (4 + j) * Real.exp (-(x ^ 2) / (4 * σ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (tailC_pos _).le
          rw [Real.exp_le_exp, div_add_div _ _ (by norm_num) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg x, sq_nonneg σ, mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hσ2),
            mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg σ)) (sub_nonneg.mpr hσ2)]
  have hw0 : 0 ≤ (1 + |τ|) ^ j := by positivity
  have hE := Real.exp_pos (-(x ^ 2) / σ ^ 2)
  calc (1 + |τ|) ^ j * wR σ T τ
      ≤ ((1 + T) * (1 + x)) ^ j *
          ((4 * ((1 + T) * (1 + x)) ^ 2) ^ 2 * (1 / 2 * Real.exp (-(x ^ 2) / σ ^ 2))) := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) hb j) _ (wR_nonneg hσ0 hT τ)
          (by positivity)
        refine hw.trans ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hc 2
    _ = 8 * (1 + T) ^ (4 + j) * ((1 + x) ^ (4 + j) * Real.exp (-(x ^ 2) / σ ^ 2)) := by
        rw [mul_pow, pow_add, pow_add]; ring
    _ ≤ 8 * (1 + T) ^ (4 + j) * ((1 + x) ^ (4 + j) *
          (Real.exp (-1 / (2 * σ ^ 2)) * Real.exp (-(x ^ 2) / (2 * σ ^ 2)))) := by gcongr
    _ = 8 * (1 + T) ^ (4 + j) * Real.exp (-1 / (2 * σ ^ 2)) *
          ((1 + x) ^ (4 + j) * Real.exp (-(x ^ 2) / (2 * σ ^ 2))) := by ring
    _ ≤ 8 * (1 + T) ^ (4 + j) * Real.exp (-1 / (2 * σ ^ 2)) *
          (tailC (4 + j) * Real.exp (-(x ^ 2) / (4 * σ ^ 2))) := by gcongr
    _ = 8 * tailC (4 + j) * (1 + T) ^ (4 + j) * Real.exp (-1 / (2 * σ ^ 2)) *
          Real.exp (-((|τ| - T) ^ 2) / (4 * σ ^ 2)) := by rw [hx_def]; ring

/-- The envelope e^{-(|τ|−T)²/(4σ²)} is dominated by two shifted Gaussians. -/
theorem envelope_le (σ T τ : ℝ) :
    Real.exp (-((|τ| - T) ^ 2) / (4 * σ ^ 2)) ≤
      Real.exp (-((τ - T) ^ 2) / (4 * σ ^ 2)) + Real.exp (-((τ + T) ^ 2) / (4 * σ ^ 2)) := by
  rcases le_or_gt 0 τ with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-((τ + T) ^ 2) / (4 * σ ^ 2))]
  · rw [abs_of_neg h, show (-τ - T) ^ 2 = (τ + T) ^ 2 by ring]
    linarith [Real.exp_pos (-((τ - T) ^ 2) / (4 * σ ^ 2))]

theorem integrable_shifted_gauss {σ : ℝ} (hσ0 : 0 < σ) (c : ℝ) :
    Integrable fun τ : ℝ => Real.exp (-((τ - c) ^ 2) / (4 * σ ^ 2)) := by
  have h : Integrable fun v : ℝ => Real.exp (-(1 / (4 * σ ^ 2)) * v ^ 2) :=
    integrable_exp_neg_mul_sq (by positivity)
  have h2 := h.comp_sub_right c
  refine h2.congr (Filter.Eventually.of_forall fun τ => ?_)
  simp only
  congr 1; ring

theorem integral_shifted_gauss {σ : ℝ} (hσ0 : 0 < σ) (c : ℝ) :
    ∫ τ : ℝ, Real.exp (-((τ - c) ^ 2) / (4 * σ ^ 2)) = 2 * σ * Real.sqrt Real.pi := by
  have e : (fun τ : ℝ => Real.exp (-((τ - c) ^ 2) / (4 * σ ^ 2))) =
      fun τ => (fun v => Real.exp (-(1 / (4 * σ ^ 2)) * v ^ 2)) (τ - c) := by
    funext τ; simp only; congr 1; ring
  rw [e, integral_sub_right_eq_self (fun v => Real.exp (-(1 / (4 * σ ^ 2)) * v ^ 2)) c,
    integral_gaussian]
  have hπ := Real.pi_pos
  rw [show Real.pi / (1 / (4 * σ ^ 2)) = (2 * σ) ^ 2 * Real.pi by field_simp; ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem integrable_envelope {σ : ℝ} (hσ0 : 0 < σ) (T : ℝ) :
    Integrable fun τ : ℝ => Real.exp (-((|τ| - T) ^ 2) / (4 * σ ^ 2)) := by
  have hg := (integrable_shifted_gauss hσ0 T).add (integrable_shifted_gauss hσ0 (-T))
  refine hg.mono' (by fun_prop) (Filter.Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  simp only [Pi.add_apply, sub_neg_eq_add]
  exact envelope_le σ T τ

theorem integral_envelope_le {σ : ℝ} (hσ0 : 0 < σ) (T : ℝ) :
    ∫ τ : ℝ, Real.exp (-((|τ| - T) ^ 2) / (4 * σ ^ 2)) ≤ 4 * σ * Real.sqrt Real.pi := by
  have hg1 := integrable_shifted_gauss hσ0 T
  have hg2 := integrable_shifted_gauss hσ0 (-T)
  calc ∫ τ : ℝ, Real.exp (-((|τ| - T) ^ 2) / (4 * σ ^ 2))
      ≤ ∫ τ : ℝ, (Real.exp (-((τ - T) ^ 2) / (4 * σ ^ 2)) +
          Real.exp (-((τ - -T) ^ 2) / (4 * σ ^ 2))) := by
        apply integral_mono (integrable_envelope hσ0 T) (hg1.add hg2)
        intro τ
        simp only [sub_neg_eq_add]
        exact envelope_le σ T τ
    _ = 4 * σ * Real.sqrt Real.pi := by
        rw [integral_add hg1 hg2, integral_shifted_gauss hσ0, integral_shifted_gauss hσ0]
        ring

/-! ## Lemma 2.3(f), first clause -/

/-- The tail set {τ : |τ| > T + 1}. -/
def tailSet (T : ℝ) : Set ℝ := {τ | T + 1 < |τ|}

theorem measurableSet_tailSet (T : ℝ) : MeasurableSet (tailSet T) :=
  measurableSet_lt measurable_const (measurable_id.norm)

theorem tailSet_compl (T : ℝ) : (tailSet T)ᶜ = Icc (-(T + 1)) (T + 1) := by
  ext τ
  change ¬ (T + 1 < |τ|) ↔ τ ∈ Icc (-(T + 1)) (T + 1)
  rw [not_lt, mem_Icc, abs_le]

/-- The envelope for (1+|τ|)^j w on the tail set. -/
theorem integrableOn_moment_tail {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (j : ℕ) :
    IntegrableOn (fun τ => (1 + |τ|) ^ j * wR σ T τ) (tailSet T) := by
  have henv : Integrable fun τ : ℝ => 8 * tailC (4 + j) * (1 + T) ^ (4 + j) *
      Real.exp (-1 / (2 * σ ^ 2)) * Real.exp (-((|τ| - T) ^ 2) / (4 * σ ^ 2)) :=
    (integrable_envelope hσ0 T).const_mul _
  have hcont : Continuous fun τ => (1 + |τ|) ^ j * wR σ T τ :=
    (by fun_prop : Continuous fun τ : ℝ => (1 + |τ|) ^ j).mul (continuous_wR σ T)
  refine henv.integrableOn.mono' hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' (measurableSet_tailSet T)).mpr
    (Filter.Eventually.of_forall fun τ hτ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (wR_nonneg hσ0 hT τ))]
  exact moment_pointwise_le hσ0 hσ1 hT (le_of_lt hτ) j

/-- **Lemma 2.3(f), first clause** (line 274-275): for 0 < σ ≤ 1 and T > 0,
    ∫_{|τ|>T+1} (1+|τ|)^j w(τ) dτ ≤ 32√π · tailC(4+j) · (1+T)^{4+j} σ e^{-1/(2σ²)}. -/
theorem tail_moment_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (j : ℕ) :
    ∫ τ in tailSet T, (1 + |τ|) ^ j * wR σ T τ ≤
      32 * Real.sqrt Real.pi * tailC (4 + j) * (1 + T) ^ (4 + j) * σ *
        Real.exp (-1 / (2 * σ ^ 2)) := by
  have henv : Integrable fun τ : ℝ => 8 * tailC (4 + j) * (1 + T) ^ (4 + j) *
      Real.exp (-1 / (2 * σ ^ 2)) * Real.exp (-((|τ| - T) ^ 2) / (4 * σ ^ 2)) :=
    (integrable_envelope hσ0 T).const_mul _
  have hC : 0 ≤ 8 * tailC (4 + j) * (1 + T) ^ (4 + j) * Real.exp (-1 / (2 * σ ^ 2)) := by
    have := tailC_pos (4 + j); positivity
  calc ∫ τ in tailSet T, (1 + |τ|) ^ j * wR σ T τ
      ≤ ∫ τ in tailSet T, 8 * tailC (4 + j) * (1 + T) ^ (4 + j) *
          Real.exp (-1 / (2 * σ ^ 2)) * Real.exp (-((|τ| - T) ^ 2) / (4 * σ ^ 2)) := by
        apply setIntegral_mono_on (integrableOn_moment_tail hσ0 hσ1 hT j) henv.integrableOn
          (measurableSet_tailSet T)
        intro τ hτ
        exact moment_pointwise_le hσ0 hσ1 hT (le_of_lt hτ) j
    _ ≤ ∫ τ : ℝ, 8 * tailC (4 + j) * (1 + T) ^ (4 + j) *
          Real.exp (-1 / (2 * σ ^ 2)) * Real.exp (-((|τ| - T) ^ 2) / (4 * σ ^ 2)) :=
        setIntegral_le_integral henv (Filter.Eventually.of_forall fun τ => by positivity)
    _ = 8 * tailC (4 + j) * (1 + T) ^ (4 + j) * Real.exp (-1 / (2 * σ ^ 2)) *
          ∫ τ : ℝ, Real.exp (-((|τ| - T) ^ 2) / (4 * σ ^ 2)) := integral_const_mul _ _
    _ ≤ 8 * tailC (4 + j) * (1 + T) ^ (4 + j) * Real.exp (-1 / (2 * σ ^ 2)) *
          (4 * σ * Real.sqrt Real.pi) := mul_le_mul_of_nonneg_left (integral_envelope_le hσ0 T) hC
    _ = 32 * Real.sqrt Real.pi * tailC (4 + j) * (1 + T) ^ (4 + j) * σ *
          Real.exp (-1 / (2 * σ ^ 2)) := by ring

/-! ## Admissibility and Lemma 2.3(f), second clause -/

/-- "σ admissible for T" (Definition 2.2, lines 240-242): σ ≤ min(1/2, 1/(4c₂), 2T/5)
    and (1+T)⁴ e^{-1/(2σ²)} ≤ 1, with the explicit c₂ = 600. Since the paper's c₂ (about
    29.3) is smaller, this hypothesis is stronger than the paper's admissibility, so the
    theorems below that assume it are weaker than the paper's, not wrong. -/
def Admissible (σ T : ℝ) : Prop :=
  σ ≤ 1 / 2 ∧ σ ≤ 1 / (4 * cTwo) ∧ σ ≤ 2 * T / 5 ∧ (1 + T) ^ 4 * Real.exp (-1 / (2 * σ ^ 2)) ≤ 1

/-- For admissible σ: ∫_ℝ w ≤ 3T (from Lemma 2.3(d), line 318-320: ∫ w ≤ 2T + 2Tc₂σ ≤ 5T/2). -/
theorem integral_wR_le_of_admissible {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) :
    ∫ t, wR σ T t ≤ 3 * T := by
  obtain ⟨hσ1, hσc, _, _⟩ := hadm
  have h := abs_integral_wR_sub_le hσ0 (by linarith) hT
  have hc : cTwo * σ ≤ 1 / 4 := by
    have hc0 : (0 : ℝ) < 4 * cTwo := by unfold cTwo; norm_num
    rw [le_div_iff₀ hc0] at hσc
    linarith
  have := (abs_le.mp h).2
  nlinarith

/-- Lemma 2.3(d), first clause, upper half (line 264): 𝔪(w) ≤ 3T/(2π) for admissible σ. -/
theorem mw_le_of_admissible {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) :
    mw σ T ≤ 3 * T / (2 * Real.pi) := by
  unfold mw
  have hπ := Real.pi_pos
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (integral_wR_le_of_admissible hσ0 hT hadm) (by positivity)

/-- Lemma 2.3(d), first clause, lower half (line 264): T/(2π) ≤ 𝔪(w) for admissible σ. -/
theorem le_mw_of_admissible {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) :
    T / (2 * Real.pi) ≤ mw σ T := by
  obtain ⟨hσ1, hσc, _, _⟩ := hadm
  have h := abs_integral_wR_sub_le hσ0 (by linarith) hT
  have hc : cTwo * σ ≤ 1 / 4 := by
    have hc0 : (0 : ℝ) < 4 * cTwo := by unfold cTwo; norm_num
    rw [le_div_iff₀ hc0] at hσc
    linarith
  have h1 := (abs_le.mp h).1
  have hint : T ≤ ∫ t, wR σ T t := by nlinarith
  unfold mw
  have hπ := Real.pi_pos
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hint (by positivity)

/-- (1+|τ|)^j w is integrable on ℝ for 0 < σ ≤ 1, T > 0. -/
theorem integrable_moment {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (j : ℕ) :
    Integrable fun τ => (1 + |τ|) ^ j * wR σ T τ := by
  have hcont : Continuous fun τ => (1 + |τ|) ^ j * wR σ T τ :=
    (by fun_prop : Continuous fun τ : ℝ => (1 + |τ|) ^ j).mul (continuous_wR σ T)
  have h1 := integrableOn_moment_tail hσ0 hσ1 hT j
  have h2 : IntegrableOn (fun τ => (1 + |τ|) ^ j * wR σ T τ) (tailSet T)ᶜ := by
    rw [tailSet_compl]; exact hcont.integrableOn_Icc
  have := h1.union h2
  rwa [union_compl_self, integrableOn_univ] at this

/-- **Lemma 2.3(f), second clause** (line 275-276): if σ is admissible for T,
    ∫_ℝ (1+|τ|)^j w(τ) dτ ≤ (3·2^j + 32√π · tailC(4+j)) (1+T)^j T. -/
theorem moment_le_of_admissible {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    (j : ℕ) :
    ∫ τ, (1 + |τ|) ^ j * wR σ T τ ≤
      (3 * 2 ^ j + 32 * Real.sqrt Real.pi * tailC (4 + j)) * (1 + T) ^ j * T := by
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hint := integrable_moment hσ0 hσ1 hT j
  have hsplit := integral_add_compl (measurableSet_tailSet T) hint
  rw [← hsplit]
  -- the bounded range |τ| ≤ T + 1
  have hbdd : ∫ τ in (tailSet T)ᶜ, (1 + |τ|) ^ j * wR σ T τ ≤ (2 + T) ^ j * (3 * T) := by
    have hw := integrable_wR hσ0 hσ1 hT
    calc ∫ τ in (tailSet T)ᶜ, (1 + |τ|) ^ j * wR σ T τ
        ≤ ∫ τ in (tailSet T)ᶜ, (2 + T) ^ j * wR σ T τ := by
          apply setIntegral_mono_on hint.integrableOn (hw.const_mul _).integrableOn
            (measurableSet_tailSet T).compl
          intro τ hτ
          rw [tailSet_compl] at hτ
          have : |τ| ≤ T + 1 := abs_le.mpr hτ
          apply mul_le_mul_of_nonneg_right _ (wR_nonneg hσ0 hT τ)
          exact pow_le_pow_left₀ (by positivity) (by linarith) j
      _ = (2 + T) ^ j * ∫ τ in (tailSet T)ᶜ, wR σ T τ := integral_const_mul _ _
      _ ≤ (2 + T) ^ j * ∫ τ, wR σ T τ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact setIntegral_le_integral hw (Filter.Eventually.of_forall fun τ => wR_nonneg hσ0 hT τ)
      _ ≤ (2 + T) ^ j * (3 * T) := by
          apply mul_le_mul_of_nonneg_left (integral_wR_le_of_admissible hσ0 hT hadm) (by positivity)
  have htail := tail_moment_le hσ0 hσ1 hT j
  obtain ⟨_, _, hσT, hexp⟩ := hadm
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hC := tailC_pos (4 + j)
  -- (1+T)^{4+j} σ e^{-1/(2σ²)} ≤ (1+T)^j σ ≤ (1+T)^j T
  have htail2 : (1 + T) ^ (4 + j) * σ * Real.exp (-1 / (2 * σ ^ 2)) ≤ (1 + T) ^ j * T := by
    have e : (1 + T) ^ (4 + j) * σ * Real.exp (-1 / (2 * σ ^ 2))
        = (1 + T) ^ j * σ * ((1 + T) ^ 4 * Real.exp (-1 / (2 * σ ^ 2))) := by ring
    rw [e]
    calc (1 + T) ^ j * σ * ((1 + T) ^ 4 * Real.exp (-1 / (2 * σ ^ 2)))
        ≤ (1 + T) ^ j * σ * 1 := by
          apply mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ (1 + T) ^ j * T := by
          rw [mul_one]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  have h2T : (2 + T) ^ j ≤ 2 ^ j * (1 + T) ^ j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) j
  calc (∫ τ in tailSet T, (1 + |τ|) ^ j * wR σ T τ) +
        ∫ τ in (tailSet T)ᶜ, (1 + |τ|) ^ j * wR σ T τ
      ≤ 32 * Real.sqrt Real.pi * tailC (4 + j) * (1 + T) ^ (4 + j) * σ *
          Real.exp (-1 / (2 * σ ^ 2)) + (2 + T) ^ j * (3 * T) := add_le_add htail hbdd
    _ ≤ 32 * Real.sqrt Real.pi * tailC (4 + j) * ((1 + T) ^ j * T) +
          2 ^ j * (1 + T) ^ j * (3 * T) := by
        apply add_le_add
        · rw [show 32 * Real.sqrt Real.pi * tailC (4 + j) * (1 + T) ^ (4 + j) * σ *
              Real.exp (-1 / (2 * σ ^ 2)) = 32 * Real.sqrt Real.pi * tailC (4 + j) *
              ((1 + T) ^ (4 + j) * σ * Real.exp (-1 / (2 * σ ^ 2))) by ring]
          exact mul_le_mul_of_nonneg_left htail2 (by positivity)
        · exact mul_le_mul_of_nonneg_right h2T (by positivity)
    _ = (3 * 2 ^ j + 32 * Real.sqrt Real.pi * tailC (4 + j)) * (1 + T) ^ j * T := by ring

/-! ## The objects of Lemma 2.3(e) (definitions only; (e) is not proved in M3a) -/

/-- φ_S(u) := (2π)⁻¹ ∫_S e^{-ivu} (1/4+v²)^{-2} dv (line 267-268), S = [−T, T]. -/
noncomputable def phiS (T : ℝ) (u : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ * ∫ v in (-T)..T, Complex.exp (-(I * v * u)) * ((1 / 4 + (v : ℂ) ^ 2) ^ 2)⁻¹

/-- D_σ(u) := exp(−σ²(|u| − 1/σ)₊²/4) (line 254). -/
noncomputable def Dsigma (σ : ℝ) (u : ℝ) : ℝ :=
  Real.exp (-(σ ^ 2 * (max (|u| - 1 / σ) 0) ^ 2) / 4)

end ZetaGap.Paper1
