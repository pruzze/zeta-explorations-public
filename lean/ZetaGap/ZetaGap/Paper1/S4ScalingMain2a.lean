/-
  ZetaGap/Paper1/S4ScalingMain2a.lean -- the contour shifts of Lemma lem:scaling of paper 1 for
  ν = 2 (lines 1306-1319; milestone M6f): the w'-shift for Re w = 1 (`lineInt_Phi2Sc_shift_w'`),
  the w-shift of the term with the w'-circle (`lineInt_GBSc_shift`, `differentiableAt_GBSc`,
  `norm_GBSc_le`), and the w-shift for Re w' = −1/20 crossing the pole w = −w'
  (`lineInt_Phi2Sc_shift_w_pole`); kernel bounds on the lines and circles
  (`norm_K_le_strip`, `norm_K_le_one`, `norm_K_le_m20`, `norm_K_mul_K_neg_le`, `kcircmSc`).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingCirc2
import ZetaGap.Paper1.S4ScalingMain1
import ZetaGap.Paper1.S4ScalingTools2
import ZetaGap.Paper1.S4ScalingShift2

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1


/-! ## Kernel bounds -/

/-- On the circle |w| = 1/(mL): |K(w)| ≤ m e^{θ/m} Σ_j |p_j| j! (m/θ)^j · L. -/
noncomputable def kcircmSc (θ : ℝ) (P : Polynomial ℝ) (m : ℝ) : ℝ :=
  m * Real.exp (θ / m) * ∑ j ∈ Finset.range (P.natDegree + 1),
    |P.coeff j| * (j.factorial : ℝ) * (m / θ) ^ j

theorem kcircmSc_nonneg {θ m : ℝ} (hθ : 0 < θ) (hm : 0 < m) (P : Polynomial ℝ) :
    0 ≤ kcircmSc θ P m := by unfold kcircmSc; positivity

theorem norm_perronKerS4_circlem_le {θ L m : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hm : 0 < m)
    (P : Polynomial ℝ) {w : ℂ} (hw : ‖w‖ = 1 / (m * L)) :
    ‖perronKerS4 θ L P w‖ ≤ kcircmSc θ P m * L := by
  have hθL : 0 < θ * L := mul_pos hθ hL
  refine (norm_perronKerS4_le_sum hθL P w).trans ?_
  have hre : θ * L * w.re ≤ θ / m := by
    have := Complex.re_le_norm w
    rw [hw] at this
    calc θ * L * w.re ≤ θ * L * (1 / (m * L)) := mul_le_mul_of_nonneg_left this hθL.le
      _ = θ / m := by field_simp
  have hwinv : ‖w‖⁻¹ = m * L := by rw [hw]; field_simp
  unfold kcircmSc
  rw [hwinv, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : |P.coeff j| * (j.factorial : ℝ) / (θ * L) ^ j * (m * L) ^ (j + 1) =
      m * L * (|P.coeff j| * (j.factorial : ℝ) * (m / θ) ^ j) := by
    rw [div_pow, mul_pow, pow_succ, mul_pow]; field_simp
  rw [e]
  have hc : 0 ≤ m * L * (|P.coeff j| * (j.factorial : ℝ) * (m / θ) ^ j) := by positivity
  calc Real.exp (θ * L * w.re) * (m * L * (|P.coeff j| * (j.factorial : ℝ) * (m / θ) ^ j))
      ≤ Real.exp (θ / m) * (m * L * (|P.coeff j| * (j.factorial : ℝ) * (m / θ) ^ j)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) hc
    _ = _ := by ring

/-- κ(θ,L,P,η) ≤ κ(θ,1,P,η)/L for L ≥ 1 and P(0) = 0 (every term has j ≥ 1). -/
theorem kapSc_le_div {θ L η : ℝ} (hθ : 0 < θ) (hL : 1 ≤ L) (hη : 0 < η) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) : kapSc θ L P η ≤ kapSc θ 1 P η / L := by
  have hL0 : 0 < L := by linarith
  unfold kapSc
  rw [mul_div_assoc, Finset.sum_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hη.le
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : P.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hP0]
    simp [this]
  · have h1 : 0 < θ * η := by positivity
    rw [mul_one, div_div, mul_pow, mul_pow, mul_pow]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : L ≤ L ^ j := le_self_pow₀ hL (by omega)
    calc (θ ^ j * η ^ j) * L ≤ (θ ^ j * η ^ j) * L ^ j :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = θ ^ j * L ^ j * η ^ j := by ring

/-! ## Line integrals with the standard majorant -/

/-- If |f(c+it)| ≤ A (|t|+4)^a (1+t²)⁻¹ then |lineInt f c| ≤ A I_a/(2π),
    I_a = ∫ (|t|+4)^a (1+t²)⁻¹. -/
theorem norm_lineInt_le_majSc {f : ℂ → ℂ} {c A a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hf : ∀ t : ℝ, ‖f (c + t * I)‖ ≤ A * ((|t| + 4) ^ a * (1 + t ^ 2)⁻¹)) :
    ‖lineInt f c‖ ≤ (2 * Real.pi)⁻¹ * A *
      ∫ t : ℝ, (|t| + 4) ^ a * (1 + t ^ 2)⁻¹ := by
  have hi := (integrable_rpow_div_sqSc (A := 4) (by norm_num) ha ha1).const_mul A
  refine (norm_lineInt_le f c).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hi
    (Eventually.of_forall hf)

theorem integral_maj_nonneg (a : ℝ) :
    0 ≤ ∫ t : ℝ, (|t| + 4) ^ a * (1 + t ^ 2)⁻¹ :=
  integral_nonneg fun t => mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg t]) _)
    (by positivity)

/-- The Φ₂ bound from the Ψ₂ strip bound, with d₅ ≤ |w + w'|. -/
theorem exists_norm_Phi2Sc_strip_le (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ x w w' : ℂ, ‖x‖ = 2 * (1 / (8 * Lq q)) →
      -(1 / 16) ≤ w.re → -(1 / 16) ≤ w'.re → -(1 / 10) ≤ (w + w').re →
      ∀ d₃ d₄ d₅ : ℝ, 0 < d₃ → 2 * (1 / (8 * Lq q)) < d₄ → 0 < d₅ → d₃ ≤ ‖w - x‖ →
      d₄ ≤ ‖w‖ → d₅ ≤ ‖w + w'‖ →
      ‖Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w'‖ ≤
        C * Lq q ^ 6 * (1 + d₃⁻¹) * (1 + d₄⁻¹) * (1 + d₅⁻¹) *
          ((|w.im| + 4) ^ (73 / 80 : ℝ) * (|w'.im| + 4) ^ (73 / 80 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_Psi2Sc_strip_le hZ
  refine ⟨C, hC, fun q hq hL x w w' hx h1 h2 h3 d₃ d₄ d₅ e3 e4 e5 f3 f4 f5 => ?_⟩
  have hu : 0 < ‖w + w'‖ := e5.trans_le f5
  have hP := h q hq hL x w w' hx h1 h2 h3 d₃ d₄ e3 e4 f3 f4
  unfold Phi2Sc
  rw [norm_div]
  rw [div_le_iff₀ hu]
  have hd5 : 1 + ‖w + w'‖ ≤ (1 + d₅⁻¹) * ‖w + w'‖ := by
    have : 1 ≤ d₅⁻¹ * ‖w + w'‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ e5]; linarith
    linarith
  have hL0 : 0 < Lq q := by linarith
  have hd4 : 0 < d₄ := lt_trans (by positivity) e4
  have hnn : 0 ≤ C * Lq q ^ 6 * (1 + d₃⁻¹) * (1 + d₄⁻¹) := by positivity
  calc ‖Psi2Sc q (1 / (8 * Lq q)) (1 + x) w w'‖ ≤ _ := hP
    _ ≤ C * Lq q ^ 6 * (1 + d₃⁻¹) * (1 + d₄⁻¹) * ((1 + d₅⁻¹) * ‖w + w'‖) *
          ((|w.im| + 4) ^ (73 / 80 : ℝ) * (|w'.im| + 4) ^ (73 / 80 : ℝ)) := by
        gcongr
    _ = _ := by ring

/-! ## Kernel bounds on the lines -/

theorem norm_K_le_strip {θ L : ℝ} (hθL : 0 < θ * L) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0)
    {w : ℂ} (hre : w.re ≤ 1) (him : 1 ≤ |w.im|) :
    ‖perronKerS4 θ L P w‖ ≤ Real.exp (θ * L) * kapSc θ L P 1 * (2 * (1 + w.im ^ 2)⁻¹) := by
  have hwn : 1 ≤ ‖w‖ := him.trans (abs_im_le_norm w)
  have hK := norm_perronKerS4_le hθL hP0 one_pos hwn
  have hk := kapSc_nonneg hθL one_pos P
  have hw2 : ‖w‖⁻¹ ^ 2 ≤ 2 * (1 + w.im ^ 2)⁻¹ := by
    have h1 : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_im_le_norm w) 2
    have h2 : 1 ≤ w.im ^ 2 := by nlinarith [sq_abs w.im, abs_nonneg w.im]
    rw [inv_pow, inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
    nlinarith
  have he : Real.exp (θ * L * w.re) ≤ Real.exp (θ * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc _ ≤ Real.exp (θ * L * w.re) * kapSc θ L P 1 * ‖w‖⁻¹ ^ 2 := hK
    _ ≤ Real.exp (θ * L) * kapSc θ L P 1 * (2 * (1 + w.im ^ 2)⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_right he hk) hw2 (by positivity) (by positivity)

theorem norm_K_le_one {θ L : ℝ} (hθL : 0 < θ * L) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0)
    (t : ℝ) : ‖perronKerS4 θ L P (((1 : ℝ) : ℂ) + t * I)‖ ≤
      Real.exp (θ * L) * kapSc θ L P 1 * (1 + t ^ 2)⁻¹ := by
  have hre : ((((1 : ℝ) : ℂ) + t * I)).re = 1 := by simp
  have hwn : 1 ≤ ‖(((1 : ℝ) : ℂ) + t * I)‖ := by
    have := re_le_norm (((1 : ℝ) : ℂ) + t * I); rwa [hre] at this
  have hK := norm_perronKerS4_le hθL hP0 one_pos hwn
  rw [hre, mul_one, norm_line_inv_sq, one_pow] at hK
  exact hK

theorem norm_K_le_m20 {θ L : ℝ} (hθ : 0 < θ) (hL : 40 ≤ L) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (t : ℝ) : ‖perronKerS4 θ L P (((-(1 / 20) : ℝ) : ℂ) + t * I)‖ ≤
      Real.exp (θ * L * (-(1 / 20))) * kapSc θ 40 P (1 / 20) * (400 * (1 + t ^ 2)⁻¹) := by
  have hθL : 0 < θ * L := mul_pos hθ (by linarith)
  set w : ℂ := ((-(1 / 20) : ℝ) : ℂ) + t * I with hw
  have hre : w.re = -(1 / 20) := by simp [hw]
  have hwn : 1 / 20 ≤ ‖w‖ := by
    have := abs_re_le_norm w; rw [hre] at this; norm_num at this; linarith
  have hK := norm_perronKerS4_le hθL hP0 (by norm_num : (0 : ℝ) < 1 / 20) hwn
  rw [hre] at hK
  have hkL : kapSc θ L P (1 / 20) ≤ kapSc θ 40 P (1 / 20) :=
    kapSc_anti hθ (by norm_num) hL (by norm_num) P
  have hw2 : ‖w‖⁻¹ ^ 2 ≤ 400 * (1 + t ^ 2)⁻¹ := by
    rw [hw, norm_line_inv_sq, inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
    nlinarith [sq_nonneg t]
  have hk0 := kapSc_nonneg hθL (by norm_num : (0 : ℝ) < 1 / 20) P
  calc _ ≤ _ := hK
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hkL (Real.exp_pos _).le) hw2
        (by positivity) (mul_nonneg (Real.exp_pos _).le
          (kapSc_nonneg (by positivity) (by norm_num) P))

/-- The product K(w')K(−w') on Re w' = −1/20 carries no power of y and is ≪ L⁻². -/
theorem norm_K_mul_K_neg_le {θ L : ℝ} (hθ : 0 < θ) (hL : 40 ≤ L) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (t : ℝ) :
    ‖perronKerS4 θ L P (((-(1 / 20) : ℝ) : ℂ) + t * I)‖ *
        ‖perronKerS4 θ L P (-(((-(1 / 20) : ℝ) : ℂ) + t * I))‖ ≤
      (kapSc θ 1 P (1 / 20)) ^ 2 * 160000 / L ^ 2 * (1 + t ^ 2)⁻¹ := by
  have hL0 : 0 < L := by linarith
  have hθL : 0 < θ * L := mul_pos hθ hL0
  set w : ℂ := ((-(1 / 20) : ℝ) : ℂ) + t * I with hw
  have hre : w.re = -(1 / 20) := by simp [hw]
  have hwn : 1 / 20 ≤ ‖w‖ := by
    have := abs_re_le_norm w; rw [hre] at this; norm_num at this; linarith
  have hwn' : 1 / 20 ≤ ‖-w‖ := by rw [norm_neg]; exact hwn
  have hK1 := norm_perronKerS4_le hθL hP0 (by norm_num : (0 : ℝ) < 1 / 20) hwn
  have hK2 := norm_perronKerS4_le hθL hP0 (by norm_num : (0 : ℝ) < 1 / 20) hwn'
  rw [norm_neg, neg_re] at hK2
  have hk := kapSc_le_div hθ (by linarith : (1 : ℝ) ≤ L) (by norm_num : (0 : ℝ) < 1 / 20) hP0
  have hk0 := kapSc_nonneg hθL (by norm_num : (0 : ℝ) < 1 / 20) P
  have hw2 : ‖w‖⁻¹ ^ 2 ≤ 400 * (1 + t ^ 2)⁻¹ := by
    rw [hw, norm_line_inv_sq, inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
    nlinarith [sq_nonneg t]
  have ht1 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
  have hexp : Real.exp (θ * L * w.re) * Real.exp (θ * L * -w.re) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  calc _ ≤ (Real.exp (θ * L * w.re) * kapSc θ L P (1 / 20) * ‖w‖⁻¹ ^ 2) *
        (Real.exp (θ * L * -w.re) * kapSc θ L P (1 / 20) * ‖w‖⁻¹ ^ 2) :=
        mul_le_mul hK1 hK2 (norm_nonneg _) (by positivity)
    _ = kapSc θ L P (1 / 20) ^ 2 * (‖w‖⁻¹ ^ 2) ^ 2 *
          (Real.exp (θ * L * w.re) * Real.exp (θ * L * -w.re)) := by ring
    _ = kapSc θ L P (1 / 20) ^ 2 * (‖w‖⁻¹ ^ 2) ^ 2 := by rw [hexp, mul_one]
    _ ≤ (kapSc θ 1 P (1 / 20) / L) ^ 2 * (400 * (1 + t ^ 2)⁻¹) ^ 2 := by gcongr
    _ ≤ (kapSc θ 1 P (1 / 20) / L) ^ 2 * (160000 * (1 + t ^ 2)⁻¹) := by
        gcongr
        nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
    _ = _ := by field_simp

/-! ## The shifts -/

/-- **The w'-shift** (lines 1306-1310): for Re w = 1 and |x| = 2ρ, ρ = 1/(8L),
    (2πi)⁻¹∫_{(1)} K Φ₂(1+x,w,·) = (2πi)⁻¹∫_{(−1/20)} K Φ₂(1+x,w,·) + (2πi)⁻¹∮_{|w'|=2ρ}: only
    w' = 0 is crossed. -/
theorem lineInt_Phi2Sc_shift_w' (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ}
    (hq : q.Prime) (hL40 : 40 ≤ Lq q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {x w : ℂ}
    (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) (hw : w.re = 1) :
    lineInt (fun w' => perronKerS4 θ (Lq q) P w' * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 1 =
      lineInt (fun w' => perronKerS4 θ (Lq q) P w' * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w')
        (-(1 / 20)) +
      resCirc (fun w' => perronKerS4 θ (Lq q) P w' * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0
        (2 * (1 / (8 * Lq q))) := by
  set L := Lq q with hLdef
  have hL : 0 < L := by linarith
  have hθL : 0 < θ * L := mul_pos hθ hL
  set ρ := 1 / (8 * L) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρs : ρ ≤ 1 / 320 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨C, hC, hM⟩ := exists_norm_Phi2Sc_strip_le hZ
  have hwn : 1 ≤ ‖w‖ := by have := re_le_norm w; rwa [hw] at this
  have hxre := abs_re_le_norm x
  rw [hx] at hxre
  have hwx : 1 / 2 ≤ ‖w - x‖ := by
    have := re_le_norm (w - x); simp only [sub_re, hw] at this; linarith [(abs_le.mp hxre).2]
  set B0 := Real.exp (θ * L) * kapSc θ L P 1 * 2 *
    (C * L ^ 6 * (1 + (1 / 2 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) * (1 + (1 / 2 : ℝ)⁻¹) *
      (|w.im| + 4) ^ (73 / 80 : ℝ)) with hB0
  have hB0n : 0 ≤ B0 := by
    have := kapSc_nonneg hθL one_pos P
    rw [hB0]; exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by positivity) _))
  have key := lineInt_sub_eq_resCirc_annulusSc
    (F := fun w' => perronKerS4 θ L P w' * Phi2Sc q ρ (1 + x) w w') (a := -(1 / 20)) (b := 1)
    (c := 0) (ρ := ρ) (r := 2 * ρ) hρ.le (by linarith) (by simp; linarith) (by simp; linarith)
    ?hF (Y := 1) (B := fun y => B0 * ((|y| + 4) ^ (73 / 80 : ℝ) * (1 + y ^ 2)⁻¹)) ?hB
    ((integrable_rpow_div_sqSc (by norm_num) (by norm_num) (by norm_num)).const_mul B0)
    (by simpa using ((tendsto_rpow_div_sqSc (A := 4) (a := 73 / 80) (by norm_num) (by norm_num)
      (by norm_num)).mono_left atTop_le_cocompact).const_mul B0)
    (by simpa using ((tendsto_rpow_div_sqSc (A := 4) (a := 73 / 80) (by norm_num) (by norm_num)
      (by norm_num)).mono_left atBot_le_cocompact).const_mul B0)
  · rw [← key]; ring
  case hF =>
    intro w' hw'1 hw'2 hw'
    rw [sub_zero] at hw'
    have hw'0 : w' ≠ 0 := by intro h; rw [h, norm_zero] at hw'; linarith
    have hww : w + w' ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp only [add_re, hw, zero_re] at this; linarith
    refine (differentiableAt_perronKerS4 _ _ P hw'0).mul ?_
    exact (differentiableAt_Psi2Sc_strip_w' hZ hq hρ hρs hx (by rw [hw]; norm_num)
      (by linarith) (by linarith)).div ((differentiableAt_const w).add differentiableAt_id) hww
  case hB =>
    intro u y hu1 hu2 hy
    set w' : ℂ := u + y * I with hw'
    have hw're : w'.re = u := by simp [hw']
    have hw'im : w'.im = y := by simp [hw']
    have hK := norm_K_le_strip hθL hP0 (w := w') (by rw [hw're]; exact hu2)
      (by rw [hw'im]; exact hy)
    rw [hw'im] at hK
    have hwws : 1 / 2 ≤ ‖w + w'‖ := by
      have := re_le_norm (w + w'); simp only [add_re, hw, hw're] at this; linarith
    have hP := hM q hq hL40 x w w' hx (by rw [hw]; norm_num) (by rw [hw're]; linarith)
      (by simp only [add_re, hw, hw're]; linarith) (1 / 2) 1 (1 / 2) (by norm_num) (by linarith)
      (by norm_num) hwx hwn hwws
    rw [hw'im] at hP
    rw [norm_mul]
    have hk := kapSc_nonneg hθL one_pos P
    calc ‖perronKerS4 θ L P w'‖ * ‖Phi2Sc q ρ (1 + x) w w'‖
        ≤ (Real.exp (θ * L) * kapSc θ L P 1 * (2 * (1 + y ^ 2)⁻¹)) *
          (C * L ^ 6 * (1 + (1 / 2 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) * (1 + (1 / 2 : ℝ)⁻¹) *
            ((|w.im| + 4) ^ (73 / 80 : ℝ) * (|y| + 4) ^ (73 / 80 : ℝ))) :=
          mul_le_mul hK hP (norm_nonneg _) (by positivity)
      _ = _ := by rw [hB0]; ring

/-- Points of the w'-circle |w'| = 2ρ. -/
theorem circ_facts {ρ : ℝ} {w' : ℂ} (hw' : w' ∈ Metric.sphere (0 : ℂ) (2 * ρ)) :
    ‖w'‖ = 2 * ρ ∧ -(2 * ρ) ≤ w'.re ∧ |w'.im| ≤ 2 * ρ := by
  have h := mem_sphere_zero_iff_norm.mp hw'
  refine ⟨h, ?_, h ▸ abs_im_le_norm w'⟩
  have := abs_re_le_norm w'; rw [h] at this; linarith [(abs_le.mp this).1]

/-- The bound for the w'-circle integrand K(w')Φ₂(1+x,w,w'), |w'| = 2ρ, on a region of w. -/
theorem norm_KPhi2_circ_le (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ (P : Polynomial ℝ) (x w w' : ℂ),
      ‖x‖ = 2 * (1 / (8 * Lq q)) → ‖w'‖ = 2 * (1 / (8 * Lq q)) → -(1 / 16) ≤ w.re →
      ∀ d₃ d₄ d₅ : ℝ, 0 < d₃ → 2 * (1 / (8 * Lq q)) < d₄ → 0 < d₅ → d₃ ≤ ‖w - x‖ →
      d₄ ≤ ‖w‖ → d₅ ≤ ‖w + w'‖ →
      ‖perronKerS4 θ (Lq q) P w' * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w'‖ ≤
        kcircmSc θ P 4 * C * Lq q ^ 7 * (1 + d₃⁻¹) * (1 + d₄⁻¹) * (1 + d₅⁻¹) *
          (|w.im| + 4) ^ (73 / 80 : ℝ) := by
  obtain ⟨C, hC, hM⟩ := exists_norm_Phi2Sc_strip_le hZ
  refine ⟨C * 5, by positivity, fun q hq hL40 P x w w' hx hw' hwre d₃ d₄ d₅ e3 e4 e5 f3 f4 f5 => ?_⟩
  set L := Lq q
  have hL : 0 < L := by linarith
  have hρs : 1 / (8 * L) ≤ 1 / 320 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hw're : -(2 * (1 / (8 * L))) ≤ w'.re := by
    have := abs_re_le_norm w'; rw [hw'] at this; linarith [(abs_le.mp this).1]
  have hw'im : |w'.im| ≤ 1 := by
    have := abs_im_le_norm w'; rw [hw'] at this; linarith
  have hK := norm_perronKerS4_circlem_le hθ hL (by norm_num : (0 : ℝ) < 4) P
    (w := w') (by rw [hw']; field_simp; ring)
  have hP := hM q hq hL40 x w w' hx hwre (by linarith) (by simp only [add_re]; linarith)
    d₃ d₄ d₅ e3 e4 e5 f3 f4 f5
  have h5 : (|w'.im| + 4) ^ (73 / 80 : ℝ) ≤ 5 := by
    calc (|w'.im| + 4) ^ (73 / 80 : ℝ) ≤ (5 : ℝ) ^ (1 : ℝ) :=
          (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      _ = 5 := Real.rpow_one 5
  have hkc := kcircmSc_nonneg hθ (by norm_num : (0 : ℝ) < 4) P
  have hd4 : 0 < d₄ := lt_trans (by positivity) e4
  rw [norm_mul]
  calc ‖perronKerS4 θ L P w'‖ * ‖Phi2Sc q (1 / (8 * L)) (1 + x) w w'‖
      ≤ (kcircmSc θ P 4 * L) * (C * L ^ 6 * (1 + d₃⁻¹) * (1 + d₄⁻¹) * (1 + d₅⁻¹) *
          ((|w.im| + 4) ^ (73 / 80 : ℝ) * 5)) := by
        refine mul_le_mul hK (hP.trans ?_) (norm_nonneg _) (by positivity)
        gcongr
    _ = _ := by ring

/-- The inner circle integral G_B(w) = (2πi)⁻¹∮_{|w'|=2ρ} K(w')Φ₂(1+x,w,w') dw' is holomorphic in
    w on the strip Re w ≥ −1/20 outside |w| ≤ 2ρ. -/
theorem differentiableAt_GBSc (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ}
    (hq : q.Prime) (hL40 : 40 ≤ Lq q) (P : Polynomial ℝ) {x w : ℂ}
    (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) (hw1 : -(1 / 20) ≤ w.re)
    (hw : 2 * (1 / (8 * Lq q)) < ‖w‖) :
    DifferentiableAt ℂ (fun w => resCirc (fun w' => perronKerS4 θ (Lq q) P w' *
      Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0 (2 * (1 / (8 * Lq q)))) w := by
  obtain ⟨C, hC, hCb⟩ := norm_KPhi2_circ_le hZ hθ
  set L := Lq q with hLdef
  have hL : 0 < L := by linarith
  set ρ := 1 / (8 * L) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρs : ρ ≤ 1 / 320 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set δ := min ((‖w‖ - 2 * ρ) / 2) (1 / 80) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ (‖w‖ - 2 * ρ) / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 80 := min_le_right _ _
  have hzf : ∀ z ∈ Metric.ball w δ, -(1 / 16) ≤ z.re ∧ 2 * ρ + δ ≤ ‖z‖ ∧ |z.im| ≤ |w.im| + 1 := by
    intro z hz
    obtain ⟨hr, hi⟩ := re_im_of_mem_ball hz
    have hn : ‖z - w‖ < δ := by rw [← dist_eq_norm]; exact hz
    have := norm_sub_norm_le w (w - z)
    rw [show w - (w - z) = z by ring, norm_sub_rev] at this
    refine ⟨by linarith [(abs_lt.mp hr).1], by linarith, ?_⟩
    linarith [abs_sub_abs_le_abs_sub z.im w.im]
  set M := kcircmSc θ P 4 * C * L ^ 7 * (1 + δ⁻¹) * (1 + (2 * ρ + δ)⁻¹) * (1 + δ⁻¹) *
    (|w.im| + 1 + 4) ^ (73 / 80 : ℝ)
  have hD := differentiableOn_circleIntegral_paramSc (U := Metric.ball w δ) Metric.isOpen_ball
    (c := 0) (R := 2 * ρ) (by positivity)
    (F := fun z w' => perronKerS4 θ L P w' * Phi2Sc q ρ (1 + x) z w') (B := M) ?_ ?_ ?_
  · unfold resCirc
    exact ((differentiableAt_const _).mul (hD.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0))))
  · intro w' hw' z hz
    obtain ⟨hn, hre, -⟩ := circ_facts hw'
    obtain ⟨z1, z2, -⟩ := hzf z hz
    have hzw : z + w' ≠ 0 := by
      intro h; rw [show z = -w' by linear_combination h, norm_neg, hn] at z2; linarith
    refine (DifferentiableAt.differentiableWithinAt ?_)
    exact (differentiableAt_const _).mul ((differentiableAt_Psi2Sc_strip_w hZ hq hρ hρs hx z1
      (by linarith) (by linarith)).div (differentiableAt_id.add (differentiableAt_const _)) hzw)
  · intro z hz w' hw'
    obtain ⟨hn, hre, -⟩ := circ_facts hw'
    obtain ⟨z1, z2, -⟩ := hzf z hz
    have hw'0 : w' ≠ 0 := by intro h; rw [h, norm_zero] at hn; linarith
    have hzw : z + w' ≠ 0 := by
      intro h; rw [show z = -w' by linear_combination h, norm_neg, hn] at z2; linarith
    exact ((differentiableAt_perronKerS4 θ L P hw'0).mul ((differentiableAt_Psi2Sc_strip_w' hZ
      hq hρ hρs hx z1 (by linarith) (by linarith)).div
      ((differentiableAt_const _).add differentiableAt_id) hzw)).continuousAt.continuousWithinAt
  · intro z hz w' hw'
    obtain ⟨hn, hre, -⟩ := circ_facts hw'
    obtain ⟨z1, z2, z3⟩ := hzf z hz
    have e3 : δ ≤ ‖z - x‖ := by have := norm_sub_norm_le z x; rw [hx] at this; linarith
    have e5 : δ ≤ ‖z + w'‖ := by
      have := norm_sub_norm_le z (-w'); rw [norm_neg, sub_neg_eq_add, hn] at this; linarith
    have hkc := kcircmSc_nonneg hθ (by norm_num : (0 : ℝ) < 4) P
    refine (hCb q hq hL40 P x z w' hx hn z1 δ (2 * ρ + δ) δ hδ0 (by linarith) hδ0 e3 z2 e5).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
        ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hkc hC) (by positivity))
      (by positivity)) (by positivity)) (by positivity)

/-- Bound for G_B(w) = (2πi)⁻¹∮_{|w'|=2ρ} K(w')Φ₂(1+x,w,w') dw'. -/
theorem norm_GBSc_le (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ (P : Polynomial ℝ) (x w : ℂ),
      ‖x‖ = 2 * (1 / (8 * Lq q)) → -(1 / 16) ≤ w.re →
      ∀ d₃ d₄ d₅ : ℝ, 0 < d₃ → 2 * (1 / (8 * Lq q)) < d₄ → 0 < d₅ → d₃ ≤ ‖w - x‖ →
      d₄ ≤ ‖w‖ → d₅ ≤ ‖w‖ - 2 * (1 / (8 * Lq q)) →
      ‖resCirc (fun w' => perronKerS4 θ (Lq q) P w' * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0
          (2 * (1 / (8 * Lq q)))‖ ≤
        kcircmSc θ P 4 * C * Lq q ^ 6 * (1 + d₃⁻¹) * (1 + d₄⁻¹) * (1 + d₅⁻¹) *
          (|w.im| + 4) ^ (73 / 80 : ℝ) := by
  obtain ⟨C, hC, hCb⟩ := norm_KPhi2_circ_le hZ hθ
  refine ⟨C / 4, by positivity, fun q hq hL40 P x w hx hwre d₃ d₄ d₅ e3 e4 e5 f3 f4 f5 => ?_⟩
  have hL : 0 < Lq q := by linarith
  refine (norm_resCirc_le (B := kcircmSc θ P 4 * C * Lq q ^ 7 * (1 + d₃⁻¹) * (1 + d₄⁻¹) *
    (1 + d₅⁻¹) * (|w.im| + 4) ^ (73 / 80 : ℝ)) (by positivity) fun w' hw' => ?_).trans
    (le_of_eq ?_)
  · obtain ⟨hn, -, -⟩ := circ_facts hw'
    refine hCb q hq hL40 P x w w' hx hn hwre d₃ d₄ d₅ e3 e4 e5 f3 f4 ?_
    have := norm_sub_norm_le w (-w'); rw [norm_neg, sub_neg_eq_add, hn] at this; linarith
  · field_simp; ring

/-- **The w-shift of the term with the w'-circle** (lines 1311-1316): (2πi)⁻¹∫_{(1)} K G_B =
    (2πi)⁻¹∫_{(−1/20)} K G_B + (2πi)⁻¹∮_{|w|=4ρ} K G_B; the singularities of G_B lie in |w| ≤ 2ρ. -/
theorem lineInt_GBSc_shift (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ}
    (hq : q.Prime) (hL40 : 40 ≤ Lq q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {x : ℂ}
    (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) :
    lineInt (fun w => perronKerS4 θ (Lq q) P w * resCirc (fun w' => perronKerS4 θ (Lq q) P w' *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0 (2 * (1 / (8 * Lq q)))) 1 =
      lineInt (fun w => perronKerS4 θ (Lq q) P w * resCirc (fun w' => perronKerS4 θ (Lq q) P w' *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0 (2 * (1 / (8 * Lq q)))) (-(1 / 20)) +
      resCirc (fun w => perronKerS4 θ (Lq q) P w * resCirc (fun w' => perronKerS4 θ (Lq q) P w' *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0 (2 * (1 / (8 * Lq q)))) 0
        (4 * (1 / (8 * Lq q))) := by
  obtain ⟨C, hC, hCb⟩ := norm_GBSc_le hZ hθ
  set L := Lq q with hLdef
  have hL : 0 < L := by linarith
  have hθL : 0 < θ * L := mul_pos hθ hL
  set ρ := 1 / (8 * L) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρs : ρ ≤ 1 / 320 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hkc := kcircmSc_nonneg hθ (by norm_num : (0 : ℝ) < 4) P
  have hk := kapSc_nonneg hθL one_pos P
  set B0 := Real.exp (θ * L) * kapSc θ L P 1 * 2 *
    (kcircmSc θ P 4 * C * L ^ 6 * (1 + (1 / 2 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) * (1 + (1 / 2 : ℝ)⁻¹))
    with hB0
  have hB0n : 0 ≤ B0 := by rw [hB0]; positivity
  have key := lineInt_sub_eq_resCirc_annulusSc
    (F := fun w => perronKerS4 θ L P w * resCirc (fun w' => perronKerS4 θ L P w' *
      Phi2Sc q ρ (1 + x) w w') 0 (2 * ρ)) (a := -(1 / 20)) (b := 1)
    (c := 0) (ρ := 2 * ρ) (r := 4 * ρ) (by positivity) (by linarith) (by simp; linarith)
    (by simp; linarith)
    ?hF (Y := 1) (B := fun y => B0 * ((|y| + 4) ^ (73 / 80 : ℝ) * (1 + y ^ 2)⁻¹)) ?hB
    ((integrable_rpow_div_sqSc (by norm_num) (by norm_num) (by norm_num)).const_mul B0)
    (by simpa using ((tendsto_rpow_div_sqSc (A := 4) (a := 73 / 80) (by norm_num) (by norm_num)
      (by norm_num)).mono_left atTop_le_cocompact).const_mul B0)
    (by simpa using ((tendsto_rpow_div_sqSc (A := 4) (a := 73 / 80) (by norm_num) (by norm_num)
      (by norm_num)).mono_left atBot_le_cocompact).const_mul B0)
  · rw [← key]; ring
  case hF =>
    intro w hw1 hw2 hw
    rw [sub_zero] at hw
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
    exact (differentiableAt_perronKerS4 _ _ P hw0).mul
      (differentiableAt_GBSc hZ hθ hq hL40 P hx hw1 hw)
  case hB =>
    intro u y hu1 hu2 hy
    set w : ℂ := u + y * I with hw
    have hwre : w.re = u := by simp [hw]
    have hwim : w.im = y := by simp [hw]
    have hK := norm_K_le_strip hθL hP0 (w := w) (by rw [hwre]; exact hu2)
      (by rw [hwim]; exact hy)
    rw [hwim] at hK
    have hwn : 1 ≤ ‖w‖ := hy.trans (by have := abs_im_le_norm w; rwa [hwim] at this)
    have hxim := abs_im_le_norm x
    rw [hx] at hxim
    have e3 : 1 / 2 ≤ ‖w - x‖ := by
      have := abs_im_le_norm (w - x); simp only [sub_im, hwim] at this
      linarith [abs_sub_abs_le_abs_sub y x.im]
    have hG := hCb q hq hL40 P x w hx (by rw [hwre]; linarith) (1 / 2) 1 (1 / 2) (by norm_num)
      (by linarith) (by norm_num) e3 hwn (by linarith)
    rw [hwim] at hG
    rw [norm_mul]
    calc _ ≤ (Real.exp (θ * L) * kapSc θ L P 1 * (2 * (1 + y ^ 2)⁻¹)) *
          (kcircmSc θ P 4 * C * L ^ 6 * (1 + (1 / 2 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) *
            (1 + (1 / 2 : ℝ)⁻¹) * (|y| + 4) ^ (73 / 80 : ℝ)) :=
          mul_le_mul hK hG (norm_nonneg _) (by positivity)
      _ = _ := by rw [hB0]; ring

/-- **The w-shift in the term with Re w' = −1/20** (lines 1316-1319): it crosses w = 0, w = x
    (inside |w| ≤ 2ρ) and the pole w = −w' of ζ(1+w+w'), with residue K(−w')Ψ₂(1+x,−w',w'). -/
theorem lineInt_Phi2Sc_shift_w_pole (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ}
    (hq : q.Prime) (hL40 : 40 ≤ Lq q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {x w' : ℂ}
    (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) (hw' : w'.re = -(1 / 20)) :
    lineInt (fun w => perronKerS4 θ (Lq q) P w * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 1 =
      lineInt (fun w => perronKerS4 θ (Lq q) P w * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w')
        (-(1 / 20)) +
      resCirc (fun w => perronKerS4 θ (Lq q) P w * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0
        (4 * (1 / (8 * Lq q))) +
      perronKerS4 θ (Lq q) P (-w') * Psi2Sc q (1 / (8 * Lq q)) (1 + x) (-w') w' := by
  obtain ⟨C, hC, hM⟩ := exists_norm_Phi2Sc_strip_le hZ
  set L := Lq q with hLdef
  have hL : 0 < L := by linarith
  have hθL : 0 < θ * L := mul_pos hθ hL
  set ρ := 1 / (8 * L) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρs : ρ ≤ 1 / 320 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hw'n : 1 / 20 ≤ ‖w'‖ := by
    have := abs_re_le_norm w'; rw [hw'] at this; norm_num at this; linarith
  set Ξ : ℂ → ℂ := fun w => perronKerS4 θ L P w * Psi2Sc q ρ (1 + x) w w' with hΞ
  have hfun : (fun w => perronKerS4 θ L P w * Phi2Sc q ρ (1 + x) w w') =
      fun w => Ξ w / (w - -w') := by
    funext w; simp only [hΞ, Phi2Sc, sub_neg_eq_add, mul_div_assoc]
  have hk := kapSc_nonneg hθL one_pos P
  set B0 := Real.exp (θ * L) * kapSc θ L P 1 * 2 *
    (C * L ^ 6 * (1 + (1 / 2 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) *
      (|w'.im| + 4) ^ (73 / 80 : ℝ)) with hB0
  have hB0n : 0 ≤ B0 := by
    rw [hB0]; exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by positivity) _))
  have key := lineInt_sub_eq_resCirc_annulus_poleSc' (Ξ := Ξ) (a := -(1 / 20)) (b := 1) (c := 0)
    (p := -w') (ρ := 2 * ρ) (r := 4 * ρ) (by positivity) (by linarith) (by simp; linarith)
    (by simp; linarith) (by rw [neg_re, hw']; norm_num) (by rw [neg_re, hw']; norm_num)
    (by rw [sub_zero, norm_neg]; linarith) ?hΞ (Y := |w'.im| + 1)
    (B := fun y => B0 * ((|y| + 4) ^ (73 / 80 : ℝ) * (1 + y ^ 2)⁻¹)) ?hB
    ((integrable_rpow_div_sqSc (by norm_num) (by norm_num) (by norm_num)).const_mul B0)
    (by simpa using ((tendsto_rpow_div_sqSc (A := 4) (a := 73 / 80) (by norm_num) (by norm_num)
      (by norm_num)).mono_left atTop_le_cocompact).const_mul B0)
    (by simpa using ((tendsto_rpow_div_sqSc (A := 4) (a := 73 / 80) (by norm_num) (by norm_num)
      (by norm_num)).mono_left atBot_le_cocompact).const_mul B0)
  · rw [hfun]
    have key' := key
    simp only [hΞ] at key' ⊢
    linear_combination key'
  case hΞ =>
    intro w hw1 hw2 hw
    rw [sub_zero] at hw
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
    exact (differentiableAt_perronKerS4 _ _ P hw0).mul
      (differentiableAt_Psi2Sc_strip_w hZ hq hρ hρs hx (by linarith) hw (by rw [hw']; norm_num))
  case hB =>
    intro u y hu1 hu2 hy
    set w : ℂ := u + y * I with hw
    have hwre : w.re = u := by simp [hw]
    have hwim : w.im = y := by simp [hw]
    have hy1 : 1 ≤ |y| := by linarith [abs_nonneg w'.im]
    have hK := norm_K_le_strip hθL hP0 (w := w) (by rw [hwre]; exact hu2)
      (by rw [hwim]; exact hy1)
    rw [hwim] at hK
    have hwn : 1 ≤ ‖w‖ := hy1.trans (by have := abs_im_le_norm w; rwa [hwim] at this)
    have hxim := abs_im_le_norm x
    rw [hx] at hxim
    have e3 : 1 / 2 ≤ ‖w - x‖ := by
      have := abs_im_le_norm (w - x); simp only [sub_im, hwim] at this
      linarith [abs_sub_abs_le_abs_sub y x.im]
    have e5 : 1 ≤ ‖w + w'‖ := by
      have := abs_im_le_norm (w + w'); simp only [add_im, hwim] at this
      have h2 := abs_sub_abs_le_abs_sub y (-w'.im)
      rw [abs_neg, sub_neg_eq_add] at h2
      linarith
    have hP := hM q hq hL40 x w w' hx (by rw [hwre]; linarith) (by rw [hw']; norm_num)
      (by simp only [add_re, hwre, hw']; linarith) (1 / 2) 1 1 (by norm_num) (by linarith)
      (by norm_num) e3 hwn e5
    rw [hwim] at hP
    have hq : Ξ w / (w - -w') = perronKerS4 θ L P w * Phi2Sc q ρ (1 + x) w w' := by
      simp only [hΞ, Phi2Sc, sub_neg_eq_add, mul_div_assoc]
    rw [hq, norm_mul]
    calc _ ≤ (Real.exp (θ * L) * kapSc θ L P 1 * (2 * (1 + y ^ 2)⁻¹)) *
          (C * L ^ 6 * (1 + (1 / 2 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) *
            ((|y| + 4) ^ (73 / 80 : ℝ) * (|w'.im| + 4) ^ (73 / 80 : ℝ))) :=
          mul_le_mul hK hP (norm_nonneg _) (by positivity)
      _ = _ := by rw [hB0]; ring

end ZetaGap.Paper1
