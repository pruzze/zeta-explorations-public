/-
  ZetaGap/Paper1/S5SsumAKitB.lean -- two line-integral identities for the contour proof of
  Lemma lem:Ssum(a) of paper 1 (milestone M5e), lines 1574-1646 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.

  * `lineInt_Phat_div_eq_zero_sak`: for G holomorphic on Re w > 1/2 with
    |G(w)| ≪ (|Im w|+3)^{1/16} on Re w ≥ 1 and Re z ≥ 1,
        (2πi)^{−1}∫_{(1)} P̂(w) G(w)/(z+w) dw = 0.
    The line is moved to Re w = c for every c ≥ 1 (no pole: P̂ has its only pole at 0 and
    Re(z+w) > 0), and the integral on Re w = c is O(1/c) since |P̂(w)| ≤ K_P/(Ly|w|²) and
    |z+w| ≥ c. This is the paper's "the second part vanishes" (line 1640): an integrand that is
    O(w^{−2}) at infinity with all its poles on one side of the line.
  * `lineInt_lineInt_integral_swap_sak`: Fubini in three variables for
    (2πi)^{−2}∫_{(1)}∫_{(1)} (Ly∫_0^1 e^{(1−x)Ly z} e^{(1−x)Ly w} dx) G(z,w) dw dz, with G jointly
    continuous on the two lines and dominated by a product g₁(Im z) g₂(Im w) of integrable
    functions (the separation of "the first part", line 1640).
-/
import ZetaGap.Paper1.S5SsumAKit

open Complex Filter Topology Set MeasureTheory

namespace ZetaGap.Paper1

/-! ## The second part vanishes -/

/-- The pointwise bound |P̂(w)G(w)/(z+w)| ≤ (K/x)(1+|v|)^{−(2−1/16)} on w = x + iv, x ≥ 1. -/
theorem norm_Phat_mul_div_le_sak (P : Polynomial ℝ) {Ly : ℝ} (hLy : 1 ≤ Ly)
    {G : ℂ → ℂ} {KG : ℝ}
    (hGb : ∀ w : ℂ, 1 ≤ w.re → ‖G w‖ ≤ KG * (|w.im| + 3) ^ (1 / 16 : ℝ))
    {z : ℂ} (hz : 1 ≤ z.re) {x : ℝ} (hx : 1 ≤ x) (v : ℝ) :
    ‖Phat P Ly ((x : ℂ) + v * I) * G ((x : ℂ) + v * I) / (z + ((x : ℂ) + v * I))‖ ≤
      KPh P / Ly * max KG 0 * 6 / x * (1 + |v|) ^ (-(2 - 1 / 16 : ℝ)) := by
  set w : ℂ := (x : ℂ) + v * I with hw
  have hwre : w.re = x := by simp [hw]
  have hwim : w.im = v := by simp [hw]
  have hLy0 : 0 < Ly := by linarith
  have hx0 : 0 < x := by linarith
  have hnw : 1 + v ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwre, hwim]
    nlinarith
  have hwge : x ≤ ‖w‖ := hwre ▸ Complex.re_le_norm w
  have hP : ‖Phat P Ly w‖ ≤ KPh P / Ly * (1 + v ^ 2)⁻¹ := by
    refine (norm_Phat_le_sak P hLy (z := w) ?_).trans ?_
    · have : 1 / Ly ≤ 1 := by rw [div_le_one hLy0]; exact hLy
      linarith
    · rw [show KPh P / Ly * (1 + v ^ 2)⁻¹ = KPh P / (Ly * (1 + v ^ 2)) by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]]
      exact div_le_div_of_nonneg_left (KPh_nonneg_sak P) (by positivity)
        (mul_le_mul_of_nonneg_left hnw hLy0.le)
  have hG : ‖G w‖ ≤ max KG 0 * (|v| + 3) ^ (1 / 16 : ℝ) := by
    have := hGb w (by rw [hwre]; exact hx)
    rw [hwim] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hzw : x ≤ ‖z + w‖ := by
    have h1 := Complex.re_le_norm (z + w)
    rw [add_re, hwre] at h1
    linarith
  have hpow := rpow_mul_inv_le (δ := 1 / 16) (by norm_num) (by norm_num) v
  rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
  have hKP := KPh_nonneg_sak P
  have hM : 0 ≤ max KG 0 := le_max_right _ _
  calc ‖Phat P Ly w‖ * ‖G w‖
      ≤ (KPh P / Ly * (1 + v ^ 2)⁻¹) * (max KG 0 * (|v| + 3) ^ (1 / 16 : ℝ)) :=
        mul_le_mul hP hG (norm_nonneg _) (by positivity)
    _ = KPh P / Ly * max KG 0 * ((|v| + 3) ^ (1 / 16 : ℝ) * (1 + v ^ 2)⁻¹) := by ring
    _ ≤ KPh P / Ly * max KG 0 * (6 * (1 + |v|) ^ (-(2 - 1 / 16 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = KPh P / Ly * max KG 0 * 6 / x * (1 + |v|) ^ (-(2 - 1 / 16 : ℝ)) * x := by
        field_simp
    _ ≤ KPh P / Ly * max KG 0 * 6 / x * (1 + |v|) ^ (-(2 - 1 / 16 : ℝ)) * ‖z + w‖ :=
        mul_le_mul_of_nonneg_left hzw (by positivity)

/-- **(2πi)^{−1}∫_{(1)} P̂(w)G(w)/(z+w) dw = 0** for Re z ≥ 1 ("the second part vanishes",
    line 1640): the line moves to Re w = c → ∞. -/
theorem lineInt_Phat_div_eq_zero_sak {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {Ly : ℝ}
    (hLy : 1 ≤ Ly) {G : ℂ → ℂ} {KG : ℝ} (hG : ∀ w : ℂ, 1 / 2 < w.re → DifferentiableAt ℂ G w)
    (hGb : ∀ w : ℂ, 1 ≤ w.re → ‖G w‖ ≤ KG * (|w.im| + 3) ^ (1 / 16 : ℝ))
    {z : ℂ} (hz : 1 ≤ z.re) :
    lineInt (fun w => Phat P Ly w * G w / (z + w)) 1 = 0 := by
  set F : ℂ → ℂ := fun w => Phat P Ly w * G w / (z + w) with hF
  set K : ℝ := KPh P / Ly * max KG 0 * 6 with hK
  set r : ℝ := 2 - 1 / 16 with hr
  have hLy0 : 0 < Ly := by linarith
  have hK0 : 0 ≤ K := by
    have := KPh_nonneg_sak P
    have : 0 ≤ max KG 0 := le_max_right _ _
    positivity
  have hpt : ∀ x v : ℝ, 1 ≤ x → ‖F ((x : ℂ) + v * I)‖ ≤ K / x * (1 + |v|) ^ (-r) :=
    fun x v hx => norm_Phat_mul_div_le_sak P hLy hGb hz hx v
  have hint : Integrable (fun v : ℝ => (1 + |v|) ^ (-r)) :=
    integrable_one_add_abs_rpow_neg (by norm_num [hr])
  -- differentiability on Re w ≥ 1
  have hdiff : DifferentiableOn ℂ F {s : ℂ | 1 ≤ s.re} := by
    intro s hs
    have hs' : (1 : ℝ) ≤ s.re := hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs'; linarith
    have hzs : z + s ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rw [add_re, zero_re] at this
      linarith
    exact (((differentiableAt_Phat P Ly hs0).mul (hG s (by linarith))).div
      ((differentiableAt_const z).add differentiableAt_id) hzs).differentiableWithinAt
  -- the shift 1 → c
  have hshift : ∀ c : ℝ, 1 ≤ c →
      ∫ v : ℝ, F ((1 : ℝ) + v * I) = ∫ v : ℝ, F ((c : ℂ) + v * I) := by
    intro c hc
    have hB : ∀ x y : ℝ, 1 ≤ x → x ≤ c → ‖F ((x : ℂ) + y * I)‖ ≤ K * (1 + |y|) ^ (-r) := by
      intro x y hx _
      refine (hpt x y hx).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact div_le_self hK0 hx
    have htop : Tendsto (fun v : ℝ => K * (1 + |v|) ^ (-r)) atTop (𝓝 0) := by
      have := (tendsto_one_add_abs_rpow_neg_atTop (r := r) (by norm_num [hr])).const_mul K
      rwa [mul_zero] at this
    have hbot : Tendsto (fun v : ℝ => K * (1 + |v|) ^ (-r)) atBot (𝓝 0) := by
      have := (tendsto_one_add_abs_rpow_neg_atBot (r := r) (by norm_num [hr])).const_mul K
      rwa [mul_zero] at this
    exact lineIntegral_shift (G := F) (a := 1) (b := c) hc hdiff (fun s hs _ => hs) hB
      (hint.const_mul K) htop hbot
  -- the integral on Re w = c is O(1/c)
  set I0 : ℝ := ∫ v : ℝ, (1 + |v|) ^ (-r) with hI0
  have hle : ∀ c : ℝ, 1 ≤ c → ‖∫ v : ℝ, F ((1 : ℝ) + v * I)‖ ≤ K * I0 / c := by
    intro c hc
    rw [hshift c hc]
    have hc0 : 0 < c := by linarith
    refine (norm_integral_le_of_norm_le (hint.const_mul (K / c))
      (Eventually.of_forall fun v => hpt c v hc)).trans (le_of_eq ?_)
    rw [integral_const_mul]
    ring
  have hlim : Tendsto (fun c : ℝ => K * I0 / c) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h0 : ‖∫ v : ℝ, F ((1 : ℝ) + v * I)‖ ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun c hc => hle c hc⟩)
  have h00 : ∫ v : ℝ, F ((1 : ℝ) + v * I) = 0 := norm_le_zero_iff.1 h0
  unfold lineInt
  rw [h00, mul_zero]

/-! ## Fubini in three variables -/

/-- **Fubini for the first part** (line 1640): with E_x(z) := e^{(1−x)Ly z},
    (2πi)^{−2}∫_{(1)}∫_{(1)} (Ly∫_0^1 E_x(z)E_x(w) dx) G(z,w) dw dz
      = Ly ∫_0^1 (2πi)^{−2}∫_{(1)}∫_{(1)} E_x(z)E_x(w) G(z,w) dw dz dx,
    for G jointly continuous on the two lines with |G(1+iv, 1+iv')| ≤ g₁(v) g₂(v'),
    g₁, g₂ integrable. -/
theorem lineInt_lineInt_integral_swap_sak (Ly : ℝ) {G : ℂ → ℂ → ℂ} {g₁ g₂ : ℝ → ℝ}
    (hGc : Continuous (fun p : ℝ × ℝ => G (1 + p.1 * I) (1 + p.2 * I)))
    (hg₁ : MeasureTheory.Integrable g₁) (hg₂ : MeasureTheory.Integrable g₂)
    (hGb : ∀ v v' : ℝ, ‖G (1 + v * I) (1 + v' * I)‖ ≤ g₁ v * g₂ v') :
    lineInt (fun z => lineInt (fun w =>
        ((Ly : ℂ) * ∫ x in (0 : ℝ)..1, cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) *
          cexp ((((1 - x) * Ly : ℝ) : ℂ) * w)) * G z w) 1) 1 =
      (Ly : ℂ) * ∫ x in (0 : ℝ)..1, lineInt (fun z => lineInt (fun w =>
        cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) * cexp ((((1 - x) * Ly : ℝ) : ℂ) * w) * G z w) 1)
          1 := by
  set E : ℝ → ℂ → ℂ := fun x z => cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) with hE
  set f : ℝ → ℝ → ℝ → ℂ := fun x v v' =>
    E x (1 + v * I) * E x (1 + v' * I) * G (1 + v * I) (1 + v' * I) with hf
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hμ
  set φ : ℝ → ℝ := fun x => Real.exp ((1 - x) * Ly) with hφ
  -- |E_x(1+iv)| = φ(x)
  have hEn : ∀ x v : ℝ, ‖E x (1 + v * I)‖ = φ x := by
    intro x v
    simp only [hE, hφ, Complex.norm_exp]
    congr 1
    simp
  have hfc : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2) := by
    have hG' : Continuous (fun p : (ℝ × ℝ) × ℝ => G (1 + p.1.2 * I) (1 + p.2 * I)) :=
      hGc.comp (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2)))
    simp only [hf, hE]
    exact (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      cexp ((((1 - p.1.1) * Ly : ℝ) : ℂ) * (1 + p.1.2 * I)) *
        cexp ((((1 - p.1.1) * Ly : ℝ) : ℂ) * (1 + p.2 * I)))).mul hG'
  have hfb : ∀ x v v' : ℝ, ‖f x v v'‖ ≤ φ x ^ 2 * |g₁ v| * |g₂ v'| := by
    intro x v v'
    simp only [hf]
    rw [norm_mul, norm_mul, hEn, hEn]
    have h1 : ‖G (1 + v * I) (1 + v' * I)‖ ≤ |g₁ v| * |g₂ v'| :=
      (hGb v v').trans (by rw [← abs_mul]; exact le_abs_self _)
    have hφ0 : 0 ≤ φ x := (Real.exp_pos _).le
    calc φ x * φ x * ‖G (1 + v * I) (1 + v' * I)‖ ≤ φ x * φ x * (|g₁ v| * |g₂ v'|) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = φ x ^ 2 * |g₁ v| * |g₂ v'| := by ring
  have hφi : Integrable (fun x => φ x ^ 2) μ := by
    have hc : Continuous (fun x => φ x ^ 2) := by simp only [hφ]; fun_prop
    exact (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  -- step 1: the inner swap (x ↔ v'), for each v
  have key1 : ∀ v : ℝ, ∫ v' : ℝ, ((Ly : ℂ) * ∫ x in (0 : ℝ)..1, E x (1 + v * I) *
      E x (1 + v' * I)) * G (1 + v * I) (1 + v' * I) =
      (Ly : ℂ) * ∫ x in (0 : ℝ)..1, ∫ v' : ℝ, f x v v' := by
    intro v
    have hcong : ∀ v' : ℝ, ((Ly : ℂ) * ∫ x in (0 : ℝ)..1, E x (1 + v * I) *
        E x (1 + v' * I)) * G (1 + v * I) (1 + v' * I) =
        (Ly : ℂ) * ∫ x in (0 : ℝ)..1, f x v v' := by
      intro v'
      rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    simp_rw [hcong]
    rw [integral_const_mul]
    congr 1
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hint : Integrable (fun p : ℝ × ℝ => f p.1 v p.2) (μ.prod volume) := by
      refine Integrable.mono' ((hφi.mul_const |g₁ v|).mul_prod hg₂.abs) ?_
        (Eventually.of_forall fun p => ?_)
      · exact (hfc.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => ((p.1, v), p.2)))
          ).aestronglyMeasurable
      · exact hfb p.1 v p.2
    exact (integral_integral_swap (f := fun x v' => f x v v') hint).symm
  -- step 2: the outer swap (x ↔ v)
  have key2 : ∫ v : ℝ, ∫ x in (0 : ℝ)..1, ∫ v' : ℝ, f x v v' =
      ∫ x in (0 : ℝ)..1, ∫ v : ℝ, ∫ v' : ℝ, f x v v' := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    set C₂ : ℝ := ∫ v' : ℝ, |g₂ v'| with hC₂
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ => ∫ v' : ℝ, f p.1 p.2 v') :=
      StronglyMeasurable.integral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.1.2 q.2)
        hfc.stronglyMeasurable
    have hH : Integrable (fun p : ℝ × ℝ => ∫ v' : ℝ, f p.1 p.2 v') (μ.prod volume) := by
      refine Integrable.mono' (hφi.mul_prod (hg₁.abs.mul_const C₂)) hmeas.aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      refine (norm_integral_le_of_norm_le (hg₂.abs.const_mul (φ p.1 ^ 2 * |g₁ p.2|))
        (Eventually.of_forall fun v' => hfb p.1 p.2 v')).trans (le_of_eq ?_)
      rw [integral_const_mul, hC₂]
      ring
    exact (integral_integral_swap (f := fun x v => ∫ v' : ℝ, f x v v') hH).symm
  unfold lineInt
  change (2 * Real.pi)⁻¹ * ∫ t : ℝ, (2 * Real.pi)⁻¹ * ∫ t' : ℝ, ((Ly : ℂ) * ∫ x in (0 : ℝ)..1,
      E x (1 + t * I) * E x (1 + t' * I)) * G (1 + t * I) (1 + t' * I) =
    (Ly : ℂ) * ∫ x in (0 : ℝ)..1, (2 * Real.pi)⁻¹ * ∫ t : ℝ, (2 * Real.pi)⁻¹ *
      ∫ t' : ℝ, f x t t'
  simp_rw [key1, MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul, key2]
  ring

/-- **x ↦ (2πi)^{−2}∫_{(1)}∫_{(1)} E_x(z)E_x(w) G(z,w) dw dz is integrable on [0,1]**, under the
    hypotheses of `lineInt_lineInt_integral_swap_sak` (the Fubini majorant, integrated in v'). -/
theorem intervalIntegrable_lineInt_lineInt_sak (Ly : ℝ) {G : ℂ → ℂ → ℂ} {g₁ g₂ : ℝ → ℝ}
    (hGc : Continuous (fun p : ℝ × ℝ => G (1 + p.1 * I) (1 + p.2 * I)))
    (hg₁ : MeasureTheory.Integrable g₁) (hg₂ : MeasureTheory.Integrable g₂)
    (hGb : ∀ v v' : ℝ, ‖G (1 + v * I) (1 + v' * I)‖ ≤ g₁ v * g₂ v') :
    IntervalIntegrable (fun x : ℝ => lineInt (fun z => lineInt (fun w =>
      cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) * cexp ((((1 - x) * Ly : ℝ) : ℂ) * w) * G z w) 1) 1)
      MeasureTheory.volume 0 1 := by
  set E : ℝ → ℂ → ℂ := fun x z => cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) with hE
  set f : ℝ → ℝ → ℝ → ℂ := fun x v v' =>
    E x (1 + v * I) * E x (1 + v' * I) * G (1 + v * I) (1 + v' * I) with hf
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hμ
  set φ : ℝ → ℝ := fun x => Real.exp ((1 - x) * Ly) with hφ
  have hEn : ∀ x v : ℝ, ‖E x (1 + v * I)‖ = φ x := by
    intro x v
    simp only [hE, hφ, Complex.norm_exp]
    congr 1
    simp
  have hfc : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2) := by
    have hG' : Continuous (fun p : (ℝ × ℝ) × ℝ => G (1 + p.1.2 * I) (1 + p.2 * I)) :=
      hGc.comp (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2)))
    simp only [hf, hE]
    exact (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      cexp ((((1 - p.1.1) * Ly : ℝ) : ℂ) * (1 + p.1.2 * I)) *
        cexp ((((1 - p.1.1) * Ly : ℝ) : ℂ) * (1 + p.2 * I)))).mul hG'
  have hfb : ∀ x v v' : ℝ, ‖f x v v'‖ ≤ φ x ^ 2 * |g₁ v| * |g₂ v'| := by
    intro x v v'
    simp only [hf]
    rw [norm_mul, norm_mul, hEn, hEn]
    have h1 : ‖G (1 + v * I) (1 + v' * I)‖ ≤ |g₁ v| * |g₂ v'| :=
      (hGb v v').trans (by rw [← abs_mul]; exact le_abs_self _)
    have hφ0 : 0 ≤ φ x := (Real.exp_pos _).le
    calc φ x * φ x * ‖G (1 + v * I) (1 + v' * I)‖ ≤ φ x * φ x * (|g₁ v| * |g₂ v'|) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = φ x ^ 2 * |g₁ v| * |g₂ v'| := by ring
  have hφi : Integrable (fun x => φ x ^ 2) μ := by
    have hc : Continuous (fun x => φ x ^ 2) := by simp only [hφ]; fun_prop
    exact (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  set C₂ : ℝ := ∫ v' : ℝ, |g₂ v'| with hC₂
  have hmeas : StronglyMeasurable (fun p : ℝ × ℝ => ∫ v' : ℝ, f p.1 p.2 v') :=
    StronglyMeasurable.integral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.1.2 q.2)
      hfc.stronglyMeasurable
  have hH : Integrable (fun p : ℝ × ℝ => ∫ v' : ℝ, f p.1 p.2 v') (μ.prod volume) := by
    refine Integrable.mono' (hφi.mul_prod (hg₁.abs.mul_const C₂)) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    refine (norm_integral_le_of_norm_le (hg₂.abs.const_mul (φ p.1 ^ 2 * |g₁ p.2|))
      (Eventually.of_forall fun v' => hfb p.1 p.2 v')).trans (le_of_eq ?_)
    rw [integral_const_mul, hC₂]
    ring
  have hX : Integrable (fun x : ℝ => ∫ v : ℝ, ∫ v' : ℝ, f x v v') μ := hH.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hX' := (hX.const_mul (((2 * Real.pi)⁻¹ : ℝ) : ℂ)).const_mul (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
  refine hX'.congr (Eventually.of_forall fun x => ?_)
  unfold lineInt
  change (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ v : ℝ, ∫ v' : ℝ, f x v v') =
    (2 * Real.pi)⁻¹ * ∫ t : ℝ, (2 * Real.pi)⁻¹ * ∫ t' : ℝ, f x t t'
  rw [MeasureTheory.integral_const_mul]

end ZetaGap.Paper1
