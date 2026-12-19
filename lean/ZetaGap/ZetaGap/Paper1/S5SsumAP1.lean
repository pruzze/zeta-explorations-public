/-
  ZetaGap/Paper1/S5SsumAP1.lean -- the main term of Lemma lem:Ssum(a) of paper 1 (milestone M5e),
  lines 1620-1646 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:

      (2πi)^{−2}∫_{(1)}∫_{(1)} y^z y^w P̂(z)P̂(w) ζ(1+ξ+z)^{−1}ζ(1+η+w)^{−1} A(ξ,η,z,w)/(z+w) dw dz
        = (log y)^{−1}∫_0^1 (ξ log y P(x) + P'(x))(η log y P(x) + P'(x)) dx + O((log y)^{−2}),

  uniformly for |ξ|, |η| ≤ C₁/log y, with y^z = e^{Ly z}, Ly = log y a free parameter
  (`lineInt_div_sub_main_sp1`). The proof follows the paper:

  * steps 1-2 (`lineInt_inner_split_sp1`): on Re z = Re w = 1,
    e^{Ly(z+w)}/(z+w) = Ly∫_0^1 e^{(1−x)Ly(z+w)} dx + 1/(z+w) (`exp_div_eq_sak`), and the part
    with 1/(z+w) vanishes after the w-integration (`lineInt_Phat_div_eq_zero_sak`, line 1640);
  * step 3 (`lineInt_lineInt_div_eq_sp1`): Fubini in x (`lineInt_lineInt_integral_swap_sak`)
    gives Ly∫_0^1 LL(x) dx, LL(x) the double line integral with e^{κz}e^{κw}, κ = (1−x)Ly;
  * step 4: the double contour shift `double_shift_sds` (S5SsumShift.lean) replaces LL(x) by
    the double circle integral at radius 1/Ly, with error O(e^{−κ/8}/Ly²);
  * step 5 (`norm_RR_sub_M_sp1`): on the circles 1/ζ(1+ξ+z) = (ξ+z) + O(Ly^{−2}) and
    A = 1 + O(Ly^{−1}), so the double circle integral is the product of the residues of
    e^{κz}P̂(z)(ξ+z) and e^{κw}P̂(w)(η+w) up to O(Ly^{−3});
  * step 6: these residues are ξP(1−x) + P'(1−x)/Ly and ηP(1−x) + P'(1−x)/Ly
    (`resCirc_exp_Phat_sak`, line 1643), and Ly∫_0^1 of their product is the main term
    (`SmainLy_eq_sp1`, x ↦ 1−x);
  * step 7: the errors integrate to Ly∫_0^1 (K e^{−(1−x)Ly/8}/Ly² + K'/Ly³) dx ≤ (8K + K')/Ly².
-/
import ZetaGap.Paper1.S5SsumAKitB
import ZetaGap.Paper1.S5SsumShift

open Complex Filter Topology Set MeasureTheory

namespace ZetaGap.Paper1

/-! ## Double circle integrals -/

theorem continuous_resCirc_circleMap_sp1 {H : ℂ → ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hH : ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2) (Metric.sphere 0 r ×ˢ Metric.sphere 0 r)) :
    Continuous (fun θ : ℝ => resCirc (H (circleMap 0 r θ)) 0 r) := by
  unfold resCirc circleIntegral
  have hc : Continuous (fun p : ℝ × ℝ => H (circleMap 0 r p.1) (circleMap 0 r p.2)) := by
    have hm : Continuous (fun p : ℝ × ℝ => (circleMap (0 : ℂ) r p.1, circleMap (0 : ℂ) r p.2)) :=
      ((continuous_circleMap 0 r).comp continuous_fst).prodMk
        ((continuous_circleMap 0 r).comp continuous_snd)
    exact hH.comp_continuous hm fun p =>
      ⟨circleMap_mem_sphere (0 : ℂ) hr p.1, circleMap_mem_sphere (0 : ℂ) hr p.2⟩
  refine continuous_const.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun θ φ => deriv (circleMap 0 r) φ • H (circleMap 0 r θ) (circleMap 0 r φ)) ?_ 0
    (2 * Real.pi)
  simp only [deriv_circleMap, smul_eq_mul]
  exact (((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const).mul hc

theorem norm_two_pi_I_inv_sp1 : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_two, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

theorem norm_resCirc_sub_le_sp1 {F₁ F₂ : ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (h1 : CircleIntegrable F₁ 0 r) (h2 : CircleIntegrable F₂ 0 r)
    (hB : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖F₁ z - F₂ z‖ ≤ B) :
    ‖resCirc F₁ 0 r - resCirc F₂ 0 r‖ ≤ r * B := by
  unfold resCirc
  rw [← mul_sub, ← circleIntegral.integral_sub h1 h2, norm_mul, norm_two_pi_I_inv_sp1]
  have := circleIntegral.norm_integral_le_of_norm_le_const hr.le hB
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), F₁ z - F₂ z‖ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * B) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = r * B := by field_simp

theorem continuousOn_slice_sp1 {H : ℂ → ℂ → ℂ} {r : ℝ}
    (hH : ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2) (Metric.sphere 0 r ×ˢ Metric.sphere 0 r))
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) r) : ContinuousOn (H z) (Metric.sphere 0 r) :=
  hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ hw => ⟨hz, hw⟩

/-- Two double circle integrals at radius r differ by at most r² B when the integrands
    differ by at most B on the torus. -/
theorem norm_resCirc_resCirc_sub_le_sp1 {H₁ H₂ : ℂ → ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (h1 : ContinuousOn (fun p : ℂ × ℂ => H₁ p.1 p.2) (Metric.sphere 0 r ×ˢ Metric.sphere 0 r))
    (h2 : ContinuousOn (fun p : ℂ × ℂ => H₂ p.1 p.2) (Metric.sphere 0 r ×ˢ Metric.sphere 0 r))
    (hB : ∀ z ∈ Metric.sphere (0 : ℂ) r, ∀ w ∈ Metric.sphere (0 : ℂ) r, ‖H₁ z w - H₂ z w‖ ≤ B) :
    ‖resCirc (fun z => resCirc (H₁ z) 0 r) 0 r - resCirc (fun z => resCirc (H₂ z) 0 r) 0 r‖ ≤
      r ^ 2 * B := by
  have hci : ∀ {H : ℂ → ℂ → ℂ}, ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2)
      (Metric.sphere 0 r ×ˢ Metric.sphere 0 r) →
        CircleIntegrable (fun z => resCirc (H z) 0 r) 0 r :=
    fun hH => (continuous_resCirc_circleMap_sp1 hr.le hH).intervalIntegrable _ _
  refine (norm_resCirc_sub_le_sp1 (B := r * B) hr (hci h1) (hci h2) fun z hz => ?_).trans
    (le_of_eq (by ring))
  exact norm_resCirc_sub_le_sp1 hr ((continuousOn_slice_sp1 h1 hz).circleIntegrable hr.le)
    ((continuousOn_slice_sp1 h2 hz).circleIntegrable hr.le) (hB z hz)


/-! ## Steps 1-3: the double line integral -/

/-- The hypotheses on Q(z), R(w), A2(z,w) used by steps 1-4 (those of `double_shift_sds`, with
    A2 bounded by a constant): holomorphy on Re > −7/32, |Q|, |R| ≪ (|Im|+3)^{1/16} and
    |A2| ≤ K_A on Re ≥ −3/16, joint continuity of A2. -/
structure QRAHyp_sp1 (Q R : ℂ → ℂ) (A2 : ℂ → ℂ → ℂ) (KQ KA : ℝ) : Prop where
  KQ0 : 0 ≤ KQ
  KA0 : 0 ≤ KA
  Qd : ∀ z : ℂ, -7 / 32 < z.re → DifferentiableAt ℂ Q z
  Rd : ∀ w : ℂ, -7 / 32 < w.re → DifferentiableAt ℂ R w
  Qb : ∀ z : ℂ, -3 / 16 ≤ z.re → ‖Q z‖ ≤ KQ * (|z.im| + 3) ^ (1 / 16 : ℝ)
  Rb : ∀ w : ℂ, -3 / 16 ≤ w.re → ‖R w‖ ≤ KQ * (|w.im| + 3) ^ (1 / 16 : ℝ)
  Adz : ∀ z w : ℂ, -7 / 32 < z.re → -7 / 32 < w.re → DifferentiableAt ℂ (fun z' => A2 z' w) z
  Adw : ∀ z w : ℂ, -7 / 32 < z.re → -7 / 32 < w.re → DifferentiableAt ℂ (fun w' => A2 z w') w
  Ac : ContinuousOn (fun p : ℂ × ℂ => A2 p.1 p.2) {p | -7 / 32 < p.1.re ∧ -7 / 32 < p.2.re}
  Ab : ∀ z w : ℂ, -3 / 16 ≤ z.re → -3 / 16 ≤ w.re → ‖A2 z w‖ ≤ KA

theorem continuous_line_sp1 {h : ℂ → ℂ} (hd : ∀ t : ℝ, ContinuousAt h ((1 : ℝ) + t * I)) :
    Continuous (fun t : ℝ => h ((1 : ℝ) + t * I)) :=
  continuous_iff_continuousAt.2 fun t =>
    (hd t).comp (f := fun t : ℝ => ((1 : ℝ) : ℂ) + t * I) (by fun_prop)

theorem integrable_line_sp1 {h : ℂ → ℂ} {C : ℝ} (hd : ∀ t : ℝ, ContinuousAt h ((1 : ℝ) + t * I))
    (hb : ∀ t : ℝ, ‖h ((1 : ℝ) + t * I)‖ ≤ C * (1 + |t|) ^ (-(2 - 1 / 16 : ℝ))) :
    Integrable (fun t : ℝ => h ((1 : ℝ) + t * I)) :=
  Integrable.mono' ((integrable_one_add_abs_rpow_neg (by norm_num)).const_mul C)
    (continuous_line_sp1 hd).aestronglyMeasurable (Eventually.of_forall hb)

theorem lineInt_sub_sp1 {f g : ℂ → ℂ} (hf : Integrable (fun t : ℝ => f ((1 : ℝ) + t * I)))
    (hg : Integrable (fun t : ℝ => g ((1 : ℝ) + t * I))) :
    lineInt (fun w => f w - g w) 1 = lineInt f 1 - lineInt g 1 := by
  unfold lineInt
  rw [integral_sub hf hg, mul_sub]

theorem lineInt_const_mul_sp1 (f : ℂ → ℂ) (c : ℂ) :
    lineInt (fun w => c * f w) 1 = c * lineInt f 1 := by
  unfold lineInt
  rw [integral_const_mul]; ring

theorem norm_cexp_line_sp1 (Ly t : ℝ) : ‖cexp ((Ly : ℂ) * ((1 : ℝ) + t * I))‖ = Real.exp Ly := by
  rw [Complex.norm_exp]; congr 1; simp

/-- Steps 1-2: on Re z = 1, the inner integral of e^{Ly z}e^{Ly w}G/(z+w) equals the inner integral
    of (Ly∫_0^1 e^{(1−x)Ly z}e^{(1−x)Ly w}dx) G (the second part vanishes). -/
theorem lineInt_inner_split_sp1 {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {Ly : ℝ} (hLy : 1 ≤ Ly)
    {Q R : ℂ → ℂ} {A2 : ℂ → ℂ → ℂ} {KQ KA : ℝ} (h : QRAHyp_sp1 Q R A2 KQ KA)
    {z : ℂ} (hz : z.re = 1) :
    lineInt (fun w => cexp ((Ly : ℂ) * z) * cexp ((Ly : ℂ) * w) *
        Phat P Ly z * Phat P Ly w * Q z * R w * A2 z w / (z + w)) 1 =
      lineInt (fun w => ((Ly : ℂ) * ∫ x in (0 : ℝ)..1, cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) *
          cexp ((((1 - x) * Ly : ℝ) : ℂ) * w)) *
        (Phat P Ly z * Phat P Ly w * Q z * R w * A2 z w)) 1 := by
  set g2 : ℂ → ℂ := fun w => Phat P Ly w * (R w * A2 z w) / (z + w) with hg2
  set c0 : ℂ := Phat P Ly z * Q z with hc0
  set f : ℂ → ℂ := fun w => cexp ((Ly : ℂ) * z) * cexp ((Ly : ℂ) * w) *
        Phat P Ly z * Phat P Ly w * Q z * R w * A2 z w / (z + w) with hf
  have hzre : -7 / 32 < z.re := by rw [hz]; norm_num
  have hline : ∀ t : ℝ, ((1 : ℝ) + t * I : ℂ).re = 1 := fun t => by simp
  have hne : ∀ t : ℝ, z + ((1 : ℝ) + t * I) ≠ 0 := by
    intro t h0
    have := congrArg Complex.re h0
    rw [add_re, hline, hz, zero_re] at this
    norm_num at this
  have hne0 : ∀ t : ℝ, ((1 : ℝ) + t * I : ℂ) ≠ 0 := by
    intro t h0
    have := congrArg Complex.re h0
    rw [hline, zero_re] at this
    norm_num at this
  -- the bound for G := R·A2 on Re w ≥ 1
  have hGb : ∀ w : ℂ, 1 ≤ w.re → ‖R w * A2 z w‖ ≤ (KQ * KA) * (|w.im| + 3) ^ (1 / 16 : ℝ) := by
    intro w hw
    rw [norm_mul]
    calc ‖R w‖ * ‖A2 z w‖ ≤ (KQ * (|w.im| + 3) ^ (1 / 16 : ℝ)) * KA :=
          mul_le_mul (h.Rb w (by linarith)) (h.Ab z w (by linarith) (by linarith))
            (norm_nonneg _) (by have := h.KQ0; positivity)
      _ = (KQ * KA) * (|w.im| + 3) ^ (1 / 16 : ℝ) := by ring
  have hg2d : ∀ t : ℝ, DifferentiableAt ℂ g2 ((1 : ℝ) + t * I) := by
    intro t
    have hw : -7 / 32 < ((1 : ℝ) + t * I : ℂ).re := by rw [hline]; norm_num
    exact ((differentiableAt_Phat P Ly (hne0 t)).mul ((h.Rd _ hw).mul (h.Adw z _ hzre hw))).div
      ((differentiableAt_const z).add differentiableAt_id) (hne t)
  have hg2b : ∀ t : ℝ, ‖g2 ((1 : ℝ) + t * I)‖ ≤
      KPh P / Ly * max (KQ * KA) 0 * 6 / 1 * (1 + |t|) ^ (-(2 - 1 / 16 : ℝ)) :=
    fun t => norm_Phat_mul_div_le_sak P hLy hGb (by rw [hz]) le_rfl t
  have hg2i : Integrable (fun t : ℝ => g2 ((1 : ℝ) + t * I)) :=
    integrable_line_sp1 (fun t => (hg2d t).continuousAt) hg2b
  have hfg : ∀ w, f w = (cexp ((Ly : ℂ) * z) * c0) * (cexp ((Ly : ℂ) * w) * g2 w) := by
    intro w; simp only [hf, hg2, hc0]; ring
  have hfi : Integrable (fun t : ℝ => f ((1 : ℝ) + t * I)) := by
    simp_rw [hfg]
    refine Integrable.const_mul ?_ _
    refine integrable_line_sp1 (h := fun w => cexp ((Ly : ℂ) * w) * g2 w)
      (C := Real.exp Ly * (KPh P / Ly * max (KQ * KA) 0 * 6 / 1))
      (fun t => ((by fun_prop : Differentiable ℂ fun w : ℂ => cexp ((Ly : ℂ) * w)) _ |>.mul
        (hg2d t)).continuousAt) fun t => ?_
    rw [norm_mul, norm_cexp_line_sp1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg2b t) (Real.exp_pos _).le
  have hg2z : lineInt g2 1 = 0 := by
    have := lineInt_Phat_div_eq_zero_sak hP0 hLy (G := fun w => R w * A2 z w) (KG := KQ * KA)
      (fun w hw => (h.Rd w (by linarith)).mul (h.Adw z w hzre (by linarith))) hGb
      (z := z) (by rw [hz])
    simpa [hg2, mul_assoc] using this
  -- pointwise: g1 = f - c0 g2 on the line
  have hpt : ∀ t : ℝ, ((Ly : ℂ) * ∫ x in (0 : ℝ)..1, cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) *
          cexp ((((1 - x) * Ly : ℝ) : ℂ) * ((1 : ℝ) + t * I))) *
        (Phat P Ly z * Phat P Ly ((1 : ℝ) + t * I) * Q z * R ((1 : ℝ) + t * I) *
          A2 z ((1 : ℝ) + t * I)) = f ((1 : ℝ) + t * I) - c0 * g2 ((1 : ℝ) + t * I) := by
    intro t
    set w : ℂ := (1 : ℝ) + t * I
    have hs := exp_div_eq_sak Ly (hne t)
    have hint : (∫ x in (0 : ℝ)..1, cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) *
          cexp ((((1 - x) * Ly : ℝ) : ℂ) * w)) =
        ∫ x in (0 : ℝ)..1, cexp ((((1 - x) * Ly : ℝ) : ℂ) * (z + w)) := by
      congr 1; funext x; rw [← Complex.exp_add]; ring_nf
    rw [hint]
    have hL : (Ly : ℂ) * ∫ x in (0 : ℝ)..1, cexp ((((1 - x) * Ly : ℝ) : ℂ) * (z + w)) =
        cexp ((Ly : ℂ) * (z + w)) / (z + w) - 1 / (z + w) := by rw [hs]; ring
    rw [hL]
    simp only [hf, hg2, hc0]
    rw [mul_add, Complex.exp_add]
    field_simp [hne t]
  calc lineInt f 1 = lineInt f 1 - c0 * lineInt g2 1 := by rw [hg2z]; ring
    _ = lineInt (fun w => f w - c0 * g2 w) 1 := by
        rw [lineInt_sub_sp1 (f := f) (g := fun w => c0 * g2 w) hfi (hg2i.const_mul c0),
          lineInt_const_mul_sp1]
    _ = _ := by
        unfold lineInt
        congr 2
        funext t
        exact (hpt t).symm

theorem lineInt_congr_sp1 {f g : ℂ → ℂ} (h : ∀ t : ℝ, f ((1 : ℝ) + t * I) = g ((1 : ℝ) + t * I)) :
    lineInt f 1 = lineInt g 1 := by
  unfold lineInt; congr 2; funext t; exact h t

/-- |P̂(1+iv) G(1+iv)| ≤ (K_P/Ly) max(K_G,0) 6 (1+|v|)^{−(2−1/16)}. -/
theorem norm_Phat_mul_line_le_sp1 (P : Polynomial ℝ) {Ly : ℝ} (hLy : 1 ≤ Ly)
    {G : ℂ → ℂ} {KG : ℝ} (v : ℝ)
    (hGb : ‖G (1 + v * I)‖ ≤ KG * (|v| + 3) ^ (1 / 16 : ℝ)) :
    ‖Phat P Ly (1 + v * I) * G (1 + v * I)‖ ≤
      KPh P / Ly * max KG 0 * 6 * (1 + |v|) ^ (-(2 - 1 / 16 : ℝ)) := by
  set w : ℂ := 1 + v * I with hw
  have hwre : w.re = 1 := by simp [hw]
  have hwim : w.im = v := by simp [hw]
  have hLy0 : 0 < Ly := by linarith
  have hnw : 1 + v ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwre, hwim]
    nlinarith
  have hwge : 1 ≤ ‖w‖ := hwre ▸ Complex.re_le_norm w
  have hP : ‖Phat P Ly w‖ ≤ KPh P / Ly * (1 + v ^ 2)⁻¹ := by
    refine (norm_Phat_le_sak P hLy (z := w) ?_).trans ?_
    · have : 1 / Ly ≤ 1 := by rw [div_le_one hLy0]; exact hLy
      linarith
    · rw [show KPh P / Ly * (1 + v ^ 2)⁻¹ = KPh P / (Ly * (1 + v ^ 2)) by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]]
      exact div_le_div_of_nonneg_left (KPh_nonneg_sak P) (by positivity)
        (mul_le_mul_of_nonneg_left hnw hLy0.le)
  have hG : ‖G w‖ ≤ max KG 0 * (|v| + 3) ^ (1 / 16 : ℝ) :=
    hGb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpow := rpow_mul_inv_le (δ := 1 / 16) (by norm_num) (by norm_num) v
  rw [norm_mul]
  have hKP := KPh_nonneg_sak P
  have hM : 0 ≤ max KG 0 := le_max_right _ _
  calc ‖Phat P Ly w‖ * ‖G w‖
      ≤ (KPh P / Ly * (1 + v ^ 2)⁻¹) * (max KG 0 * (|v| + 3) ^ (1 / 16 : ℝ)) :=
        mul_le_mul hP hG (norm_nonneg _) (by positivity)
    _ = KPh P / Ly * max KG 0 * ((|v| + 3) ^ (1 / 16 : ℝ) * (1 + v ^ 2)⁻¹) := by ring
    _ ≤ KPh P / Ly * max KG 0 * (6 * (1 + |v|) ^ (-(2 - 1 / 16 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

theorem continuous_G_sp1 (P : Polynomial ℝ) (Ly : ℝ) {Q R : ℂ → ℂ} {A2 : ℂ → ℂ → ℂ} {KQ KA : ℝ}
    (h : QRAHyp_sp1 Q R A2 KQ KA) :
    Continuous (fun p : ℝ × ℝ => Phat P Ly (1 + p.1 * I) * Phat P Ly (1 + p.2 * I) *
      Q (1 + p.1 * I) * R (1 + p.2 * I) * A2 (1 + p.1 * I) (1 + p.2 * I)) := by
  have hre : ∀ v : ℝ, ((1 : ℂ) + v * I).re = 1 := fun v => by simp
  have hne : ∀ v : ℝ, ((1 : ℂ) + v * I) ≠ 0 := fun v h0 => by
    have := congrArg Complex.re h0; rw [hre, zero_re] at this; norm_num at this
  have hc1 : Continuous (fun v : ℝ => (1 : ℂ) + v * I) := by fun_prop
  have hPc : Continuous (fun v : ℝ => Phat P Ly (1 + v * I)) :=
    continuous_iff_continuousAt.2 fun v =>
      (differentiableAt_Phat P Ly (hne v)).continuousAt.comp
        (f := fun v : ℝ => (1 : ℂ) + v * I) hc1.continuousAt
  have hQc : Continuous (fun v : ℝ => Q (1 + v * I)) :=
    continuous_iff_continuousAt.2 fun v =>
      (h.Qd _ (by rw [hre]; norm_num)).continuousAt.comp
        (f := fun v : ℝ => (1 : ℂ) + v * I) hc1.continuousAt
  have hRc : Continuous (fun v : ℝ => R (1 + v * I)) :=
    continuous_iff_continuousAt.2 fun v =>
      (h.Rd _ (by rw [hre]; norm_num)).continuousAt.comp
        (f := fun v : ℝ => (1 : ℂ) + v * I) hc1.continuousAt
  have hAc : Continuous (fun p : ℝ × ℝ => A2 (1 + p.1 * I) (1 + p.2 * I)) :=
    h.Ac.comp_continuous (f := fun p : ℝ × ℝ => ((1 : ℂ) + p.1 * I, (1 : ℂ) + p.2 * I))
      (by fun_prop) fun p => ⟨by simp; norm_num, by simp; norm_num⟩
  exact ((((hPc.comp continuous_fst).mul (hPc.comp continuous_snd)).mul
    (hQc.comp continuous_fst)).mul (hRc.comp continuous_snd)).mul hAc

theorem norm_G_le_sp1 (P : Polynomial ℝ) {Ly : ℝ} (hLy : 1 ≤ Ly) {Q R : ℂ → ℂ}
    {A2 : ℂ → ℂ → ℂ} {KQ KA : ℝ} (h : QRAHyp_sp1 Q R A2 KQ KA) (v v' : ℝ) :
    ‖Phat P Ly (1 + v * I) * Phat P Ly (1 + v' * I) * Q (1 + v * I) * R (1 + v' * I) *
        A2 (1 + v * I) (1 + v' * I)‖ ≤
      (KPh P / Ly * max KQ 0 * 6 * (1 + |v|) ^ (-(2 - 1 / 16 : ℝ))) *
        (KPh P / Ly * max (KQ * KA) 0 * 6 * (1 + |v'|) ^ (-(2 - 1 / 16 : ℝ))) := by
  have hre : ∀ v : ℝ, ((1 : ℂ) + v * I).re = 1 := fun v => by simp
  have him : ∀ v : ℝ, ((1 : ℂ) + v * I).im = v := fun v => by simp
  set z : ℂ := 1 + v * I with hz
  set w : ℂ := 1 + v' * I with hw
  have e : Phat P Ly z * Phat P Ly w * Q z * R w * A2 z w =
      (Phat P Ly z * Q z) * (Phat P Ly w * (R w * A2 z w)) := by ring
  have hQ : ‖Q z‖ ≤ KQ * (|v| + 3) ^ (1 / 16 : ℝ) := by
    have := h.Qb z (by rw [hz, hre]; norm_num)
    rwa [hz, him] at this
  have hRA : ‖R w * A2 z w‖ ≤ KQ * KA * (|v'| + 3) ^ (1 / 16 : ℝ) := by
    rw [norm_mul]
    have h1 := h.Rb w (by rw [hw, hre]; norm_num)
    rw [hw, him] at h1
    have h2 := h.Ab z w (by rw [hz, hre]; norm_num) (by rw [hw, hre]; norm_num)
    calc ‖R w‖ * ‖A2 z w‖ ≤ (KQ * (|v'| + 3) ^ (1 / 16 : ℝ)) * KA :=
          mul_le_mul h1 h2 (norm_nonneg _) (by have := h.KQ0; positivity)
      _ = KQ * KA * (|v'| + 3) ^ (1 / 16 : ℝ) := by ring
  rw [e, norm_mul]
  refine mul_le_mul (norm_Phat_mul_line_le_sp1 P hLy (G := Q) v hQ)
    (norm_Phat_mul_line_le_sp1 P hLy (G := fun w => R w * A2 z w) v' hRA) (norm_nonneg _) ?_
  have := KPh_nonneg_sak P; have : 0 ≤ max KQ 0 := le_max_right _ _
  have : 0 < Ly := by linarith
  positivity

theorem lineInt_congr_re_sp1 {f g : ℂ → ℂ} (h : ∀ z : ℂ, z.re = 1 → f z = g z) :
    lineInt f 1 = lineInt g 1 :=
  lineInt_congr_sp1 fun t => h _ (by simp)

/-- Steps 1-3: the double line integral of e^{Ly z}e^{Ly w}G/(z+w) is Ly∫_0^1 LL(x) dx. -/
theorem lineInt_lineInt_div_eq_sp1 {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {Ly : ℝ} (hLy : 1 ≤ Ly)
    {Q R : ℂ → ℂ} {A2 : ℂ → ℂ → ℂ} {KQ KA : ℝ} (h : QRAHyp_sp1 Q R A2 KQ KA) :
    lineInt (fun z => lineInt (fun w => cexp ((Ly : ℂ) * z) * cexp ((Ly : ℂ) * w) *
        Phat P Ly z * Phat P Ly w * Q z * R w * A2 z w / (z + w)) 1) 1 =
      (Ly : ℂ) * ∫ x in (0 : ℝ)..1, lineInt (fun z => lineInt (fun w =>
        cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) * cexp ((((1 - x) * Ly : ℝ) : ℂ) * w) *
          (Phat P Ly z * Phat P Ly w * Q z * R w * A2 z w)) 1) 1 := by
  refine (lineInt_congr_re_sp1 fun z hz => lineInt_inner_split_sp1 hP0 hLy h hz).trans ?_
  exact lineInt_lineInt_integral_swap_sak Ly
    (G := fun z w => Phat P Ly z * Phat P Ly w * Q z * R w * A2 z w)
    (continuous_G_sp1 P Ly h) ((integrable_one_add_abs_rpow_neg (by norm_num)).const_mul _)
    ((integrable_one_add_abs_rpow_neg (by norm_num)).const_mul _) (norm_G_le_sp1 P hLy h)

theorem intervalIntegrable_LL_sp1 (P : Polynomial ℝ) {Ly : ℝ} (hLy : 1 ≤ Ly)
    {Q R : ℂ → ℂ} {A2 : ℂ → ℂ → ℂ} {KQ KA : ℝ} (h : QRAHyp_sp1 Q R A2 KQ KA) :
    IntervalIntegrable (fun x : ℝ => lineInt (fun z => lineInt (fun w =>
        cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) * cexp ((((1 - x) * Ly : ℝ) : ℂ) * w) *
          (Phat P Ly z * Phat P Ly w * Q z * R w * A2 z w)) 1) 1) volume 0 1 :=
  intervalIntegrable_lineInt_lineInt_sak Ly
    (G := fun z w => Phat P Ly z * Phat P Ly w * Q z * R w * A2 z w)
    (continuous_G_sp1 P Ly h) ((integrable_one_add_abs_rpow_neg (by norm_num)).const_mul _)
    ((integrable_one_add_abs_rpow_neg (by norm_num)).const_mul _) (norm_G_le_sp1 P hLy h)


/-! ## Step 5: the double circle integral against the product of the two residues -/

theorem norm_mul_mul_sub_le_sp1 {Q R A s u : ℂ} {a b d : ℝ} (hs : ‖s‖ ≤ a) (hu : ‖u‖ ≤ a)
    (hQ : ‖Q - s‖ ≤ b) (hR : ‖R - u‖ ≤ b) (hA : ‖A - 1‖ ≤ d) :
    ‖Q * R * A - s * u‖ ≤ b * (a + b) * (1 + d) + a * b * (1 + d) + a ^ 2 * d := by
  have hRn : ‖R‖ ≤ a + b := by
    have := norm_add_le u (R - u); rw [add_sub_cancel] at this; linarith
  have hAn : ‖A‖ ≤ 1 + d := by
    have := norm_add_le 1 (A - 1); rw [add_sub_cancel, norm_one] at this; linarith
  have e : Q * R * A - s * u = (Q - s) * R * A + s * (R - u) * A + s * u * (A - 1) := by ring
  rw [e]
  have a0 : 0 ≤ a := (norm_nonneg _).trans hs
  have b0 : 0 ≤ b := (norm_nonneg _).trans hQ
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hQ hRn (norm_nonneg _) b0) hAn (norm_nonneg _) (by positivity)
  · rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hs hR (norm_nonneg _) a0) hAn (norm_nonneg _) (by positivity)
  · rw [norm_mul, norm_mul, sq]
    exact mul_le_mul (mul_le_mul hs hu (norm_nonneg _) a0) hA (norm_nonneg _) (by positivity)

theorem ne_zero_of_mem_sphere_sp1 {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) r) :
    z ≠ 0 := by
  rintro rfl; rw [mem_sphere_zero_iff_norm, norm_zero] at hz; linarith

theorem continuousOn_Phat_sphere_sp1 (P : Polynomial ℝ) (Ly : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (Phat P Ly) (Metric.sphere 0 r) := fun _ hz =>
  (differentiableAt_Phat P Ly (ne_zero_of_mem_sphere_sp1 hr hz)).continuousAt.continuousWithinAt

theorem resCirc_mul_resCirc_sp1 (f g : ℂ → ℂ) (r : ℝ) :
    resCirc f 0 r * resCirc g 0 r = resCirc (fun z => resCirc (fun w => f z * g w) 0 r) 0 r := by
  simp_rw [resCirc_const_mul]
  rw [show (fun z => f z * resCirc g 0 r) = fun z => resCirc g 0 r * f z by funext z; ring,
    resCirc_const_mul]
  ring

/-- **Step 5** (line 1643): on the circles |z| = |w| = 1/Ly, with Q(z) = (ξ+z) + O(Ly^{−2}),
    R(w) = (η+w) + O(Ly^{−2}), A = 1 + O(Ly^{−1}), the double circle integral equals the product of
    the two residues of e^{κz}P̂(z)(ξ+z) and e^{κw}P̂(w)(η+w) up to O(Ly^{−3}). -/
theorem norm_RR_sub_M_sp1 (P : Polynomial ℝ) {Ly : ℝ} (hLy : 1 ≤ Ly) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ Ly) {Q R : ℂ → ℂ} {A2 : ℂ → ℂ → ℂ} {ξ η : ℂ} {c b d : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hd : 0 ≤ d)
    (hQc : ContinuousOn Q (Metric.sphere 0 (1 / Ly)))
    (hRc : ContinuousOn R (Metric.sphere 0 (1 / Ly)))
    (hAc : ContinuousOn (fun p : ℂ × ℂ => A2 p.1 p.2)
      (Metric.sphere 0 (1 / Ly) ×ˢ Metric.sphere 0 (1 / Ly)))
    (hs : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / Ly), ‖ξ + z‖ ≤ c / Ly)
    (hu : ∀ w ∈ Metric.sphere (0 : ℂ) (1 / Ly), ‖η + w‖ ≤ c / Ly)
    (hQ : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / Ly), ‖Q z - (ξ + z)‖ ≤ b / Ly ^ 2)
    (hR : ∀ w ∈ Metric.sphere (0 : ℂ) (1 / Ly), ‖R w - (η + w)‖ ≤ b / Ly ^ 2)
    (hA : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / Ly), ∀ w ∈ Metric.sphere (0 : ℂ) (1 / Ly),
      ‖A2 z w - 1‖ ≤ d / Ly) :
    ‖resCirc (fun z => resCirc (fun w =>
        cexp ((κ : ℂ) * z) * Phat P Ly z * Q z * (cexp ((κ : ℂ) * w) * Phat P Ly w * R w) * A2 z w)
        0 (1 / Ly)) 0 (1 / Ly) -
      resCirc (fun z => cexp ((κ : ℂ) * z) * Phat P Ly z * (ξ + z)) 0 (1 / Ly) *
        resCirc (fun w => cexp ((κ : ℂ) * w) * Phat P Ly w * (η + w)) 0 (1 / Ly)‖ ≤
      (Real.exp 1 * KPh P) ^ 2 * (b * (c + b) * (1 + d) + c * b * (1 + d) + c ^ 2 * d) /
        Ly ^ 3 := by
  have hLy0 : 0 < Ly := by linarith
  set r : ℝ := 1 / Ly with hr
  have hr0 : 0 < r := by positivity
  set M : ℝ := b * (c + b) * (1 + d) + c * b * (1 + d) + c ^ 2 * d with hM
  rw [resCirc_mul_resCirc_sp1]
  set S : Set ℂ := Metric.sphere 0 r with hS
  have hPc := continuousOn_Phat_sphere_sp1 P Ly hr0
  have hEc : ContinuousOn (fun z : ℂ => cexp ((κ : ℂ) * z)) S := by fun_prop
  have hfst : MapsTo (fun p : ℂ × ℂ => p.1) (S ×ˢ S) S := fun p hp => hp.1
  have hsnd : MapsTo (fun p : ℂ × ℂ => p.2) (S ×ˢ S) S := fun p hp => hp.2
  have c1 : ∀ {f : ℂ → ℂ}, ContinuousOn f S → ContinuousOn (fun p : ℂ × ℂ => f p.1) (S ×ˢ S) :=
    fun hf => hf.comp continuousOn_fst hfst
  have c2 : ∀ {f : ℂ → ℂ}, ContinuousOn f S → ContinuousOn (fun p : ℂ × ℂ => f p.2) (S ×ˢ S) :=
    fun hf => hf.comp continuousOn_snd hsnd
  have hH1 : ContinuousOn (fun p : ℂ × ℂ => cexp ((κ : ℂ) * p.1) * Phat P Ly p.1 * Q p.1 *
      (cexp ((κ : ℂ) * p.2) * Phat P Ly p.2 * R p.2) * A2 p.1 p.2) (S ×ˢ S) :=
    ((((c1 hEc).mul (c1 hPc)).mul (c1 hQc)).mul (((c2 hEc).mul (c2 hPc)).mul (c2 hRc))).mul hAc
  have hH2 : ContinuousOn (fun p : ℂ × ℂ => cexp ((κ : ℂ) * p.1) * Phat P Ly p.1 * (ξ + p.1) *
      (cexp ((κ : ℂ) * p.2) * Phat P Ly p.2 * (η + p.2))) (S ×ˢ S) :=
    (((c1 hEc).mul (c1 hPc)).mul (c1 (by fun_prop))).mul
      (((c2 hEc).mul (c2 hPc)).mul (c2 (by fun_prop)))
  -- the pointwise bound
  have hX : ∀ z ∈ S, ‖cexp ((κ : ℂ) * z) * Phat P Ly z‖ ≤ Real.exp 1 * KPh P * Ly := by
    intro z hz
    have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.1 hz
    rw [norm_mul, Complex.norm_exp]
    have h1 : ((κ : ℂ) * z).re ≤ 1 := by
      rw [re_ofReal_mul]
      calc κ * z.re ≤ κ * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hκ0
        _ ≤ Ly * r := by rw [hzn]; exact mul_le_mul_of_nonneg_right hκ hr0.le
        _ = 1 := by rw [hr]; field_simp
    have h2 : ‖Phat P Ly z‖ ≤ KPh P * Ly := by
      refine (norm_Phat_le_sak P hLy (z := z) (by rw [hzn])).trans (le_of_eq ?_)
      rw [hzn, hr]; field_simp
    exact mul_le_mul (Real.exp_le_exp.2 h1) h2 (norm_nonneg _) (Real.exp_pos _).le |>.trans
      (le_of_eq (by ring))
  have hD : ∀ z ∈ S, ∀ w ∈ S, ‖Q z * R w * A2 z w - (ξ + z) * (η + w)‖ ≤ M / Ly ^ 3 := by
    intro z hz w hw
    refine (norm_mul_mul_sub_le_sp1 (hs z hz) (hu w hw) (hQ z hz) (hR w hw) (hA z hz w hw)).trans ?_
    have hε : Ly⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLy
    have hε0 : 0 ≤ Ly⁻¹ := by positivity
    have e1 : b / Ly ^ 2 * (c / Ly + b / Ly ^ 2) * (1 + d / Ly) +
        c / Ly * (b / Ly ^ 2) * (1 + d / Ly) + (c / Ly) ^ 2 * (d / Ly) =
        Ly⁻¹ ^ 3 * (b * (c + b * Ly⁻¹) * (1 + d * Ly⁻¹) + c * b * (1 + d * Ly⁻¹) + c ^ 2 * d) := by
      ring
    rw [e1, show M / Ly ^ 3 = Ly⁻¹ ^ 3 * M by ring, hM]
    have hb1 : b * Ly⁻¹ ≤ b := mul_le_of_le_one_right hb hε
    have hd1 : d * Ly⁻¹ ≤ d := mul_le_of_le_one_right hd hε
    gcongr
  refine (norm_resCirc_resCirc_sub_le_sp1 (B := (Real.exp 1 * KPh P) ^ 2 * M / Ly) hr0 hH1 hH2
    fun z hz w hw => ?_).trans (le_of_eq ?_)
  · have e : cexp ((κ : ℂ) * z) * Phat P Ly z * Q z * (cexp ((κ : ℂ) * w) * Phat P Ly w * R w) *
          A2 z w - cexp ((κ : ℂ) * z) * Phat P Ly z * (ξ + z) *
          (cexp ((κ : ℂ) * w) * Phat P Ly w * (η + w)) =
        (cexp ((κ : ℂ) * z) * Phat P Ly z) * (cexp ((κ : ℂ) * w) * Phat P Ly w) *
          (Q z * R w * A2 z w - (ξ + z) * (η + w)) := by ring
    rw [e, norm_mul, norm_mul]
    have hK := KPh_nonneg_sak P
    calc ‖cexp ((κ : ℂ) * z) * Phat P Ly z‖ * ‖cexp ((κ : ℂ) * w) * Phat P Ly w‖ *
          ‖Q z * R w * A2 z w - (ξ + z) * (η + w)‖ ≤
        (Real.exp 1 * KPh P * Ly) * (Real.exp 1 * KPh P * Ly) * (M / Ly ^ 3) := by
          gcongr
          · exact hX z hz
          · exact hX w hw
          · exact hD z hz w hw
      _ = (Real.exp 1 * KPh P) ^ 2 * M / Ly := by field_simp
  · rw [hr]; field_simp

/-! ## The specialisation Q(z) = 1/ζ(1+ξ+z), R(w) = 1/ζ(1+η+w), A2 = A(ξ,η,·,·) -/

theorem neg_le_re_sp1 {ξ : ℂ} {a : ℝ} (hξ : ‖ξ‖ ≤ a) : -a ≤ ξ.re :=
  (abs_le.1 ((Complex.abs_re_le_norm ξ).trans hξ)).1

theorem rpow_im_add_le_sp1 {ξ z : ℂ} (hξ : ‖ξ‖ ≤ 1 / 16) :
    (|(ξ + z).im| + 3) ^ (1 / 16 : ℝ) ≤ 2 * (|z.im| + 3) ^ (1 / 16 : ℝ) := by
  have h1 : |(ξ + z).im| ≤ 1 / 16 + |z.im| := by
    rw [add_im]
    linarith [(Complex.abs_im_le_norm ξ).trans hξ, abs_add_le ξ.im z.im]
  calc (|(ξ + z).im| + 3) ^ (1 / 16 : ℝ) ≤ (2 * (|z.im| + 3)) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg z.im]) (by norm_num)
    _ = 2 ^ (1 / 16 : ℝ) * (|z.im| + 3) ^ (1 / 16 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 * (|z.im| + 3) ^ (1 / 16 : ℝ) := by
        gcongr
        calc (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2

/-- |1/ζ(1+ξ+z)| ≪ (|Im z|+3)^{1/16} on Re z ≥ −3/16, uniformly in ‖ξ‖ ≤ 1/16. -/
theorem exists_norm_zetaInv_shift_le_sp1 (hZ : ZetaRHBounds) : ∃ KQ : ℝ, 0 ≤ KQ ∧
    ∀ ξ : ℂ, ‖ξ‖ ≤ 1 / 16 → ∀ z : ℂ, -3 / 16 ≤ z.re →
      ‖zetaInv (1 + ξ + z)‖ ≤ KQ * (|z.im| + 3) ^ (1 / 16 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_zetaInv_one_add_le hZ
  refine ⟨2 * K, by positivity, fun ξ hξ z hz => ?_⟩
  have hre := neg_le_re_sp1 hξ
  have := hK (ξ + z) (by rw [add_re]; linarith)
  rw [← add_assoc] at this
  refine this.trans ?_
  calc K * (|(ξ + z).im| + 3) ^ (1 / 16 : ℝ) ≤ K * (2 * (|z.im| + 3) ^ (1 / 16 : ℝ)) :=
        mul_le_mul_of_nonneg_left (rpow_im_add_le_sp1 hξ) hK0
    _ = 2 * K * (|z.im| + 3) ^ (1 / 16 : ℝ) := by ring

theorem differentiableAt_zetaInv_shift_sp1 (hZ : ZetaRHBounds) {ξ z : ℂ} (hξ : ‖ξ‖ ≤ 1 / 16)
    (hz : -7 / 32 < z.re) : DifferentiableAt ℂ (fun z => zetaInv (1 + ξ + z)) z := by
  have hre := neg_le_re_sp1 hξ
  have h : 1 / 2 < (1 + ξ + z).re := by simp only [add_re, one_re]; linarith
  exact (differentiableAt_zetaInv hZ h).comp z
    ((differentiableAt_const (1 + ξ)).add differentiableAt_id)

theorem qraHyp_sp1 (hZ : ZetaRHBounds) {A : ℂ → ℂ → ℂ → ℂ → ℂ} (hA : AProps A) {KQ KA : ℝ}
    (hKQ0 : 0 ≤ KQ) (hKQ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 / 16 → ∀ z : ℂ, -3 / 16 ≤ z.re →
      ‖zetaInv (1 + ξ + z)‖ ≤ KQ * (|z.im| + 3) ^ (1 / 16 : ℝ))
    (hKA : ∀ ξ η z w : ℂ, ‖ξ‖ ≤ 1 / 8 → ‖η‖ ≤ 1 / 8 → AClosed ξ η z w → ‖A ξ η z w‖ ≤ KA)
    {ξ η : ℂ} (hξ : ‖ξ‖ ≤ 1 / 16) (hη : ‖η‖ ≤ 1 / 16) :
    QRAHyp_sp1 (fun z => zetaInv (1 + ξ + z)) (fun w => zetaInv (1 + η + w)) (A ξ η) KQ
      (max KA 0) := by
  have hξ8 : ‖ξ‖ ≤ 1 / 8 := hξ.trans (by norm_num)
  have hη8 : ‖η‖ ≤ 1 / 8 := hη.trans (by norm_num)
  have hξr := neg_le_re_sp1 hξ
  have hηr := neg_le_re_sp1 hη
  have hopen : ∀ z w : ℂ, -7 / 32 < z.re → -7 / 32 < w.re → AOpen ξ η z w := fun z w hz hw =>
    ⟨by rw [add_re]; linarith, by rw [add_re]; linarith, by rw [add_re]; linarith⟩
  refine ⟨hKQ0, le_max_right _ _, fun z hz => differentiableAt_zetaInv_shift_sp1 hZ hξ hz,
    fun w hw => differentiableAt_zetaInv_shift_sp1 hZ hη hw, fun z hz => hKQ ξ hξ z hz,
    fun w hw => hKQ η hη w hw, fun z w hz hw => hA.diff_z ξ η z w hξ8 hη8 (hopen z w hz hw),
    fun z w hz hw => hA.diff_w ξ η z w hξ8 hη8 (hopen z w hz hw),
    (hA.cont ξ η hξ8 hη8).mono fun p hp => hopen p.1 p.2 hp.1 hp.2,
    fun z w hz hw => (hKA ξ η z w hξ8 hη8 ?_).trans (le_max_left _ _)⟩
  exact ⟨by rw [add_re]; linarith, by rw [add_re]; linarith, by rw [add_re]; linarith⟩

/-- On the circle |z| = 1/Ly with ‖ξ‖ ≤ C/Ly: ‖ξ+z‖ ≤ (C+1)/Ly. -/
theorem norm_add_circle_le_sp1 {Ly C : ℝ} {ξ z : ℂ} (hξ : ‖ξ‖ ≤ C / Ly)
    (hz : z ∈ Metric.sphere (0 : ℂ) (1 / Ly)) : ‖ξ + z‖ ≤ (C + 1) / Ly := by
  have hzn : ‖z‖ = 1 / Ly := mem_sphere_zero_iff_norm.1 hz
  calc ‖ξ + z‖ ≤ ‖ξ‖ + ‖z‖ := norm_add_le _ _
    _ ≤ C / Ly + 1 / Ly := by rw [hzn]; linarith
    _ = (C + 1) / Ly := by ring

theorem zetaInv_circle_sp1 {ρ Kρ : ℝ} (hKρ : 0 ≤ Kρ)
    (hρb : ∀ s : ℂ, ‖s‖ < ρ → DifferentiableAt ℂ zetaInv (1 + s) ∧
      ‖zetaInv (1 + s) - s‖ ≤ Kρ * ‖s‖ ^ 2)
    {c Ly : ℝ} (hcρ : c / Ly < ρ) {s : ℂ} (hs : ‖s‖ ≤ c / Ly) :
    ‖zetaInv (1 + s) - s‖ ≤ Kρ * c ^ 2 / Ly ^ 2 ∧
      ‖zetaInv (1 + s)‖ ≤ c * (1 + Kρ * ρ) / Ly := by
  have h := (hρb s (lt_of_le_of_lt hs hcρ)).2
  have hs0 := norm_nonneg s
  have hsq : ‖s‖ ^ 2 ≤ (c / Ly) ^ 2 := pow_le_pow_left₀ hs0 hs 2
  constructor
  · refine h.trans ?_
    calc Kρ * ‖s‖ ^ 2 ≤ Kρ * (c / Ly) ^ 2 := mul_le_mul_of_nonneg_left hsq hKρ
      _ = Kρ * c ^ 2 / Ly ^ 2 := by ring
  · have h1 : ‖zetaInv (1 + s)‖ ≤ ‖s‖ + Kρ * ‖s‖ ^ 2 := by
      have := norm_add_le s (zetaInv (1 + s) - s)
      rw [add_sub_cancel] at this; linarith
    have hsρ : ‖s‖ ≤ ρ := (hs.trans hcρ.le)
    have h2 : Kρ * ‖s‖ ^ 2 ≤ Kρ * ρ * ‖s‖ := by
      calc Kρ * ‖s‖ ^ 2 = Kρ * ‖s‖ * ‖s‖ := by ring
        _ ≤ Kρ * ‖s‖ * ρ := mul_le_mul_of_nonneg_left hsρ (by positivity)
        _ = Kρ * ρ * ‖s‖ := by ring
    have hρ0 : 0 ≤ ρ := hs0.trans hsρ
    calc ‖zetaInv (1 + s)‖ ≤ ‖s‖ * (1 + Kρ * ρ) := by linarith
      _ ≤ c / Ly * (1 + Kρ * ρ) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = c * (1 + Kρ * ρ) / Ly := by ring


/-! ## Step 6-7: the x-integral -/

theorem integral_exp_le_sp1 {Ly : ℝ} (hLy : 0 < Ly) :
    ∫ x in (0 : ℝ)..1, Real.exp (-((1 - x) * Ly) / 8) ≤ 8 / Ly := by
  have hc : Ly / 8 ≠ 0 := by positivity
  have hfun : (fun x : ℝ => Real.exp (-((1 - x) * Ly) / 8)) =
      fun x : ℝ => Real.exp (Ly / 8 * x + -(Ly / 8)) := by
    funext x; congr 1; ring
  rw [hfun, intervalIntegral.integral_comp_mul_add (fun x => Real.exp x) hc, integral_exp]
  simp only [mul_one, mul_zero, zero_add, add_neg_cancel, Real.exp_zero, smul_eq_mul]
  rw [inv_div]
  have := Real.exp_pos (-(Ly / 8))
  calc 8 / Ly * (1 - Real.exp (-(Ly / 8))) ≤ 8 / Ly * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 8 / Ly := mul_one _

/-- The main term as Ly ∫_0^1 of the product of the two residues at u = 1−x. -/
theorem SmainLy_eq_sp1 (P : Polynomial ℝ) {Ly : ℝ} (hLy : Ly ≠ 0) (ξ η : ℂ) :
    SmainLy P Ly ξ η = (Ly : ℂ) * ∫ x in (0 : ℝ)..1,
      (ξ * ((P.eval (1 - x) : ℝ) : ℂ) + ((P.derivative.eval (1 - x) : ℝ) : ℂ) / (Ly : ℂ)) *
        (η * ((P.eval (1 - x) : ℝ) : ℂ) + ((P.derivative.eval (1 - x) : ℝ) : ℂ) / (Ly : ℂ)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ =>
    (ξ * ((P.eval y : ℝ) : ℂ) + ((P.derivative.eval y : ℝ) : ℂ) / (Ly : ℂ)) *
        (η * ((P.eval y : ℝ) : ℂ) + ((P.derivative.eval y : ℝ) : ℂ) / (Ly : ℂ))) 1]
  norm_num only [sub_self, sub_zero]
  unfold SmainLy
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  have hL : (Ly : ℂ) ≠ 0 := by exact_mod_cast hLy
  field_simp

theorem continuous_main_sp1 (P : Polynomial ℝ) (Ly : ℝ) (ξ η : ℂ) :
    Continuous (fun x : ℝ =>
      (ξ * ((P.eval (1 - x) : ℝ) : ℂ) + ((P.derivative.eval (1 - x) : ℝ) : ℂ) / (Ly : ℂ)) *
        (η * ((P.eval (1 - x) : ℝ) : ℂ) + ((P.derivative.eval (1 - x) : ℝ) : ℂ) / (Ly : ℂ))) := by
  have h1 : Continuous (fun x : ℝ => ((P.eval (1 - x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Polynomial.continuous P).comp (by fun_prop))
  have h2 : Continuous (fun x : ℝ => ((P.derivative.eval (1 - x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Polynomial.continuous _).comp (by fun_prop))
  fun_prop


/-! ## Lemma lem:Ssum(a), the main term -/

/-- **The main term of Lemma lem:Ssum(a)** (lines 1620-1646): uniformly for
    ‖ξ‖, ‖η‖ ≤ C₁/Ly and Ly large,
      (2πi)^{−2}∫_{(1)}∫_{(1)} e^{Ly z}e^{Ly w} P̂(z)P̂(w) ζ(1+ξ+z)^{−1}ζ(1+η+w)^{−1}
        A(ξ,η,z,w)/(z+w) dw dz
        = Ly^{−1}∫_0^1 (ξ Ly P(x) + P'(x))(η Ly P(x) + P'(x)) dx + O(Ly^{−2}). -/
theorem lineInt_div_sub_main_sp1 (hZ : ZetaRHBounds) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0)
    {A : ℂ → ℂ → ℂ → ℂ → ℂ} (hA : AProps A) (C₁ : ℝ) :
    ∃ K L0 : ℝ, ∀ Ly : ℝ, L0 ≤ Ly → ∀ ξ η : ℂ, ‖ξ‖ ≤ C₁ / Ly → ‖η‖ ≤ C₁ / Ly →
      ‖lineInt (fun z => lineInt (fun w => cexp ((Ly : ℂ) * z) * cexp ((Ly : ℂ) * w) *
          Phat P Ly z * Phat P Ly w * zetaInv (1 + ξ + z) * zetaInv (1 + η + w) * A ξ η z w /
            (z + w)) 1) 1 -
        SmainLy P Ly ξ η‖ ≤ K / Ly ^ 2 := by
  obtain ⟨KQl, hKQl0, hKQl⟩ := exists_norm_zetaInv_shift_le_sp1 hZ
  obtain ⟨ρ, Kρ, hρ, hKρ, hρb⟩ := exists_zetaInv_one_add_sak
  obtain ⟨KA, hKA⟩ := hA.bound
  obtain ⟨KL, hKL⟩ := hA.lip
  set c : ℝ := |C₁| + 1 with hc
  have hc1 : 1 ≤ c := by have := abs_nonneg C₁; linarith
  have hC₁c : C₁ + 1 ≤ c := by have := le_abs_self C₁; linarith
  set KQ : ℝ := max KQl (c * (1 + Kρ * ρ)) with hKQ
  set KN : ℝ := max KA 0 with hKN
  obtain ⟨K4, hK4⟩ := double_shift_sds hP0 KQ KN
  set b : ℝ := Kρ * c ^ 2 with hb
  set d : ℝ := 2 * c * max KL 0 with hd
  set K5 : ℝ := (Real.exp 1 * KPh P) ^ 2 * (b * (c + b) * (1 + d) + c * b * (1 + d) + c ^ 2 * d)
    with hK5
  refine ⟨8 * max K4 0 + K5, max 16 (max (16 * c) (2 * c / ρ)), ?_⟩
  intro Ly hL0 ξ η hξ hη
  have hLy16 : 16 ≤ Ly := (le_max_left _ _).trans hL0
  have hLyc : 16 * c ≤ Ly := ((le_max_left _ _).trans (le_max_right _ _)).trans hL0
  have hLyρ : 2 * c / ρ ≤ Ly := ((le_max_right _ _).trans (le_max_right _ _)).trans hL0
  have hLy0 : 0 < Ly := by linarith
  have hLy1 : 1 ≤ Ly := by linarith
  have hξc : ‖ξ‖ ≤ c / Ly := hξ.trans (div_le_div_of_nonneg_right (by linarith) hLy0.le)
  have hηc : ‖η‖ ≤ c / Ly := hη.trans (div_le_div_of_nonneg_right (by linarith) hLy0.le)
  have hc16 : c / Ly ≤ 1 / 16 := by rw [div_le_div_iff₀ hLy0 (by norm_num)]; linarith
  have hcρ : c / Ly < ρ := by
    have h2 : 2 * c ≤ Ly * ρ := by rw [div_le_iff₀ hρ] at hLyρ; linarith
    have : c / Ly ≤ ρ / 2 := by rw [div_le_div_iff₀ hLy0 (by norm_num)]; linarith
    linarith
  have hξ16 : ‖ξ‖ ≤ 1 / 16 := hξc.trans hc16
  have hη16 : ‖η‖ ≤ 1 / 16 := hηc.trans hc16
  have hKQ0 : 0 ≤ KQ := hKQl0.trans (le_max_left _ _)
  have hKQb : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 / 16 → ∀ z : ℂ, -3 / 16 ≤ z.re →
      ‖zetaInv (1 + ξ + z)‖ ≤ KQ * (|z.im| + 3) ^ (1 / 16 : ℝ) := fun ξ hξ z hz =>
    (hKQl ξ hξ z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h := qraHyp_sp1 hZ hA hKQ0 hKQb hKA hξ16 hη16
  have hII := intervalIntegrable_LL_sp1 P hLy1 h
  have h3 := lineInt_lineInt_div_eq_sp1 hP0 hLy1 h
  have hMi := (continuous_main_sp1 P Ly ξ η).intervalIntegrable (μ := volume) 0 1
  -- facts on the circles
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / Ly), -7 / 32 < z.re ∧ ‖z‖ ≤ 1 / 16 := by
    intro z hz
    have hzn : ‖z‖ = 1 / Ly := mem_sphere_zero_iff_norm.1 hz
    have h1 : 1 / Ly ≤ 1 / 16 := by rw [div_le_div_iff₀ hLy0 (by norm_num)]; linarith
    have := neg_le_re_sp1 (hzn.le.trans h1)
    exact ⟨by linarith, hzn.le.trans h1⟩
  have hsc : ∀ {ζ : ℂ}, ‖ζ‖ ≤ C₁ / Ly → ∀ z ∈ Metric.sphere (0 : ℂ) (1 / Ly), ‖ζ + z‖ ≤ c / Ly :=
    fun hζ z hz => (norm_add_circle_le_sp1 hζ hz).trans
      (div_le_div_of_nonneg_right hC₁c hLy0.le)
  have hQcirc : ∀ {ζ : ℂ}, ‖ζ‖ ≤ C₁ / Ly → ∀ z ∈ Metric.sphere (0 : ℂ) (1 / Ly),
      ‖zetaInv (1 + ζ + z) - (ζ + z)‖ ≤ b / Ly ^ 2 ∧ ‖zetaInv (1 + ζ + z)‖ ≤ KQ / Ly := by
    intro ζ hζ z hz
    have := zetaInv_circle_sp1 hKρ hρb hcρ (hsc hζ z hz)
    rw [← add_assoc] at this
    exact ⟨this.1, this.2.trans (div_le_div_of_nonneg_right (le_max_right _ _) hLy0.le)⟩
  -- the pointwise bound in x
  have key : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖lineInt (fun z => lineInt (fun w =>
          cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) * cexp ((((1 - x) * Ly : ℝ) : ℂ) * w) *
            (Phat P Ly z * Phat P Ly w * zetaInv (1 + ξ + z) * zetaInv (1 + η + w) *
              A ξ η z w)) 1) 1 -
        (ξ * ((P.eval (1 - x) : ℝ) : ℂ) + ((P.derivative.eval (1 - x) : ℝ) : ℂ) / (Ly : ℂ)) *
          (η * ((P.eval (1 - x) : ℝ) : ℂ) + ((P.derivative.eval (1 - x) : ℝ) : ℂ) / (Ly : ℂ))‖ ≤
        max K4 0 / Ly ^ 2 * Real.exp (-((1 - x) * Ly) / 8) + K5 / Ly ^ 3 := by
    intro x hx
    have hκ0 : 0 ≤ (1 - x) * Ly := mul_nonneg (by linarith [hx.2]) hLy0.le
    have hκ : (1 - x) * Ly ≤ Ly := by nlinarith [hx.1]
    have hDS := hK4 Ly hLy16 ((1 - x) * Ly) hκ0 hκ (fun z => zetaInv (1 + ξ + z))
      (fun w => zetaInv (1 + η + w)) (A ξ η) h.Qd h.Rd h.Qb h.Rb
      (fun z hz => (hQcirc hξ z (mem_sphere_zero_iff_norm.2 hz)).2)
      (fun w hw => (hQcirc hη w (mem_sphere_zero_iff_norm.2 hw)).2) h.Adz h.Adw h.Ac
      (fun z w hz hw => (h.Ab z w hz hw).trans (by
        have h1 : 1 ≤ (|z.im| + 3) ^ (1 / 16 : ℝ) :=
          Real.one_le_rpow (by linarith [abs_nonneg z.im]) (by norm_num)
        have h2 : 1 ≤ (|w.im| + 3) ^ (1 / 16 : ℝ) :=
          Real.one_le_rpow (by linarith [abs_nonneg w.im]) (by norm_num)
        have h0 : 0 ≤ max KA 0 := le_max_right _ _
        calc max KA 0 = max KA 0 * 1 * 1 := by ring
          _ ≤ KN * (|z.im| + 3) ^ (1 / 16 : ℝ) * (|w.im| + 3) ^ (1 / 16 : ℝ) := by
              gcongr))
    have h5 := norm_RR_sub_M_sp1 P hLy1 hκ0 hκ (Q := fun z => zetaInv (1 + ξ + z))
      (R := fun w => zetaInv (1 + η + w)) (A2 := A ξ η) (ξ := ξ) (η := η) (c := c) (b := b)
      (d := d) (by linarith) (by positivity) (by positivity)
      (fun z hz => (h.Qd z (hsph z hz).1).continuousAt.continuousWithinAt)
      (fun w hw => (h.Rd w (hsph w hw).1).continuousAt.continuousWithinAt)
      (h.Ac.mono fun p hp => ⟨(hsph p.1 hp.1).1, (hsph p.2 hp.2).1⟩)
      (hsc hξ) (hsc hη) (fun z hz => (hQcirc hξ z hz).1) (fun w hw => (hQcirc hη w hw).1)
      (fun z hz w hw => by
        refine (hKL ξ η z w hξ16 hη16 (hsph z hz).2 (hsph w hw).2).trans ?_
        have hs1 : ‖ξ‖ + ‖z‖ ≤ c / Ly := by
          rw [mem_sphere_zero_iff_norm.1 hz]
          calc ‖ξ‖ + 1 / Ly ≤ C₁ / Ly + 1 / Ly := by linarith
            _ = (C₁ + 1) / Ly := by ring
            _ ≤ c / Ly := div_le_div_of_nonneg_right hC₁c hLy0.le
        have hs2 : ‖η‖ + ‖w‖ ≤ c / Ly := by
          rw [mem_sphere_zero_iff_norm.1 hw]
          calc ‖η‖ + 1 / Ly ≤ C₁ / Ly + 1 / Ly := by linarith
            _ = (C₁ + 1) / Ly := by ring
            _ ≤ c / Ly := div_le_div_of_nonneg_right hC₁c hLy0.le
        have hS0 : 0 ≤ ‖ξ‖ + ‖η‖ + ‖z‖ + ‖w‖ := by positivity
        calc KL * (‖ξ‖ + ‖η‖ + ‖z‖ + ‖w‖) ≤ max KL 0 * (‖ξ‖ + ‖η‖ + ‖z‖ + ‖w‖) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
          _ ≤ max KL 0 * (2 * c / Ly) := by
              refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
              have : 2 * c / Ly = c / Ly + c / Ly := by ring
              linarith
          _ = d / Ly := by rw [hd]; ring)
    rw [resCirc_exp_Phat_sak hP0 hLy0 ξ (1 - x) (by positivity),
      resCirc_exp_Phat_sak hP0 hLy0 η (1 - x) (by positivity)] at h5
    have hLL : lineInt (fun z => lineInt (fun w =>
          cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) * cexp ((((1 - x) * Ly : ℝ) : ℂ) * w) *
            (Phat P Ly z * Phat P Ly w * zetaInv (1 + ξ + z) * zetaInv (1 + η + w) *
              A ξ η z w)) 1) 1 =
        lineInt (fun z => lineInt (fun w =>
          cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) * Phat P Ly z * zetaInv (1 + ξ + z) *
            (cexp ((((1 - x) * Ly : ℝ) : ℂ) * w) * Phat P Ly w * zetaInv (1 + η + w)) *
            A ξ η z w) 1) 1 := by
      congr 1; funext z; congr 1; funext w; ring
    rw [hLL]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hDS.trans ?_) h5)
    have he := (Real.exp_pos (-((1 - x) * Ly) / 8)).le
    calc K4 * Real.exp (-((1 - x) * Ly) / 8) / Ly ^ 2 ≤
        max K4 0 * Real.exp (-((1 - x) * Ly) / 8) / Ly ^ 2 := by
          gcongr; exact le_max_left _ _
      _ = max K4 0 / Ly ^ 2 * Real.exp (-((1 - x) * Ly) / 8) := by ring
  -- assembly
  have h3' : lineInt (fun z => lineInt (fun w => cexp ((Ly : ℂ) * z) * cexp ((Ly : ℂ) * w) *
      Phat P Ly z * Phat P Ly w * zetaInv (1 + ξ + z) * zetaInv (1 + η + w) * A ξ η z w / (z + w))
        1) 1 = (Ly : ℂ) * ∫ x in (0 : ℝ)..1, lineInt (fun z => lineInt (fun w =>
          cexp ((((1 - x) * Ly : ℝ) : ℂ) * z) * cexp ((((1 - x) * Ly : ℝ) : ℂ) * w) *
            (Phat P Ly z * Phat P Ly w * zetaInv (1 + ξ + z) * zetaInv (1 + η + w) *
              A ξ η z w)) 1) 1 := h3
  rw [h3', SmainLy_eq_sp1 P hLy0.ne' ξ η, ← mul_sub, ← intervalIntegral.integral_sub hII hMi,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hLy0.le]
  have hg : IntervalIntegrable (fun x : ℝ =>
      max K4 0 / Ly ^ 2 * Real.exp (-((1 - x) * Ly) / 8) + K5 / Ly ^ 3) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ =>
      max K4 0 / Ly ^ 2 * Real.exp (-((1 - x) * Ly) / 8) + K5 / Ly ^ 3)).intervalIntegrable 0 1
  have hint := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun x hx => key x (Ioc_subset_Icc_self hx)) hg
  have hexp := integral_exp_le_sp1 hLy0
  have hge : (∫ x in (0 : ℝ)..1, max K4 0 / Ly ^ 2 * Real.exp (-((1 - x) * Ly) / 8) + K5 / Ly ^ 3)
      = max K4 0 / Ly ^ 2 * (∫ x in (0 : ℝ)..1, Real.exp (-((1 - x) * Ly) / 8)) + K5 / Ly ^ 3 := by
    rw [intervalIntegral.integral_add (by
        exact ((by fun_prop : Continuous (fun x : ℝ =>
          max K4 0 / Ly ^ 2 * Real.exp (-((1 - x) * Ly) / 8))).intervalIntegrable 0 1))
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp
  have hK40 : 0 ≤ max K4 0 / Ly ^ 2 := by have := le_max_right K4 0; positivity
  calc Ly * ‖∫ x in (0 : ℝ)..1, _‖ ≤ Ly * (∫ x in (0 : ℝ)..1,
        max K4 0 / Ly ^ 2 * Real.exp (-((1 - x) * Ly) / 8) + K5 / Ly ^ 3) :=
        mul_le_mul_of_nonneg_left hint hLy0.le
    _ ≤ Ly * (max K4 0 / Ly ^ 2 * (8 / Ly) + K5 / Ly ^ 3) := by
        rw [hge]; gcongr
    _ = (8 * max K4 0 + K5) / Ly ^ 2 := by field_simp

end ZetaGap.Paper1
