/-
  ZetaGap/Paper1/S5SsumAP2.lean -- the regular part of the zeta factor in Lemma lem:Ssum(a)
  of paper 1 (milestone M5e), lines 1593-1620 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.

  In the double integral for S(ξ,η), ζ(1+z+w) = 1/(z+w) + ζ_reg(z+w) with ζ_reg = `zetaRegS5`
  entire. The ζ_reg part,

      (2πi)^{−2} ∫_{(1)} ∫_{(1)} y^z y^w P̂(z) P̂(w) ζ(1+ξ+z)^{−1} ζ(1+η+w)^{−1} A(ξ,η,z,w)
        ζ_reg(z+w) dw dz,

  is O((log y)^{−2}) uniformly for |ξ|, |η| ≤ C₁/log y (`lineInt_zetaReg_le_sp2`, with a free
  parameter Ly in place of log y). Proof: both lines are moved to Re = −3/16 by
  `double_shift_sds` (S5SsumShift.lean), with Q_z = 1/ζ(1+ξ+·), Q_w = 1/ζ(1+η+·) and
  N(z,w) = A(ξ,η,z,w) ζ_reg(z+w); what is left is the double residue at z = w = 0, written as
  the double circle integral over |z| = |w| = 1/Ly. There 1/ζ(1+ξ+z) = (ξ+z) + O(|ξ+z|²)
  = O(1/Ly) (`exists_zetaInv_one_add_sak`), |P̂(z)| ≪ Ly (`norm_Phat_le_sak`), |y^z| ≤ e, and N is
  bounded, so each circle contributes O(1/Ly) (its length) and the double residue is O(Ly^{−2}).

  Hypotheses of `double_shift_sds` checked here: 1/ζ(1+ξ+z) is holomorphic on Re z > −7/32
  under RH (`differentiableAt_zetaInv`) and ≪ (|Im z|+3)^{1/16} on Re z ≥ −3/16
  (`exists_norm_zetaInv_one_add_le`); N is holomorphic in each variable, jointly continuous and
  ≪ (|Im z|+3)^{1/16}(|Im w|+3)^{1/16} (`AProps`, `differentiable_zetaRegS5`,
  `exists_norm_zetaRegS5_le`, |Im(z+w)|+3 ≤ (|Im z|+3)(|Im w|+3)).
-/
import ZetaGap.Paper1.S5SsumAKit
import ZetaGap.Paper1.S5SsumShift

open Complex Filter Topology Set MeasureTheory

namespace ZetaGap.Paper1

/-- a^{1/16} ≤ 2 x^{1/16} when 0 ≤ a ≤ 2x. -/
theorem rpow_le_two_mul_sp2 {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ 2 * x) :
    a ^ (1 / 16 : ℝ) ≤ 2 * x ^ (1 / 16 : ℝ) := by
  have hx : 0 ≤ x := by linarith
  calc a ^ (1 / 16 : ℝ) ≤ (2 * x) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow ha hax (by norm_num)
    _ = (2 : ℝ) ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ) := Real.mul_rpow (by norm_num) hx
    _ ≤ 2 * x ^ (1 / 16 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx _)
        exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)

/-- (|t|+3)^{1/16} ≤ 4 for |t| ≤ 1. -/
theorem rpow_im_le_four_sp2 {t : ℝ} (ht : |t| ≤ 1) : (|t| + 3) ^ (1 / 16 : ℝ) ≤ 4 := by
  have := Real.rpow_le_self_of_one_le (x := |t| + 3) (y := 1 / 16)
    (by linarith [abs_nonneg t]) (by norm_num)
  linarith

/-- |(2πi)^{−1} ∮_{|z|=r} G| ≤ r M when |G| ≤ M on the circle. -/
theorem norm_resCirc_le_sp2 {G : ℂ → ℂ} {r M : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖G z‖ ≤ M) : ‖resCirc G 0 r‖ ≤ r * M := by
  unfold resCirc
  rw [norm_mul]
  have h1 := circleIntegral.norm_integral_le_of_norm_le_const hr h
  have h2 : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  rw [h2]
  have hpi : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), G z‖ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * M) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = r * M := by field_simp

/-- On |z| = 1/Ly: |e^{Ly z} P̂(z) Q(z)| ≤ e K_P K_Q when |Q(z)| ≤ K_Q/Ly. -/
theorem norm_exp_Phat_mul_le_sp2 (P : Polynomial ℝ) {Ly KQ : ℝ} (hLy : 1 ≤ Ly)
    {Q : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ = 1 / Ly) (hQ : ‖Q z‖ ≤ KQ / Ly) :
    ‖cexp ((Ly : ℂ) * z) * Phat P Ly z * Q z‖ ≤ Real.exp 1 * KPh P * KQ := by
  have hLy0 : 0 < Ly := by linarith
  have hP := norm_Phat_le_sak P hLy (z := z) hz.ge
  rw [hz] at hP
  have hP' : ‖Phat P Ly z‖ ≤ KPh P * Ly := by
    convert hP using 1; field_simp
  have hE : ‖cexp ((Ly : ℂ) * z)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul]
    refine Real.exp_le_exp.2 ?_
    have : Ly * z.re ≤ Ly * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hLy0.le
    rw [hz] at this
    calc Ly * z.re ≤ Ly * (1 / Ly) := this
      _ = 1 := by field_simp
  rw [norm_mul, norm_mul]
  have hKP := KPh_nonneg_sak P
  calc ‖cexp ((Ly : ℂ) * z)‖ * ‖Phat P Ly z‖ * ‖Q z‖
      ≤ Real.exp 1 * (KPh P * Ly) * (KQ / Ly) := by
        gcongr
    _ = Real.exp 1 * KPh P * KQ := by field_simp


/-- The zetaInv factor 1/ζ(1+ξ+z) satisfies the hypotheses of `double_shift_sds` on
    Re z > −7/32 and Re z ≥ −3/16 when ‖ξ‖ ≤ 1/16. -/
theorem zetaInv_shift_props_sp2 (hZ : ZetaRHBounds) {KI : ℝ}
    (hKI : ∀ s : ℂ, -3 / 8 ≤ s.re → ‖zetaInv (1 + s)‖ ≤ KI * (|s.im| + 3) ^ (1 / 16 : ℝ))
    (hKI0 : 0 ≤ KI) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1 / 16) :
    (∀ z : ℂ, -7 / 32 < z.re → DifferentiableAt ℂ (fun z => zetaInv (1 + ξ + z)) z) ∧
    (∀ z : ℂ, -3 / 16 ≤ z.re → ‖zetaInv (1 + ξ + z)‖ ≤ 2 * KI * (|z.im| + 3) ^ (1 / 16 : ℝ)) := by
  have hre : -(1 / 16) ≤ ξ.re := by
    have := Complex.abs_re_le_norm ξ; rw [abs_le] at this; linarith [this.1]
  have him : |ξ.im| ≤ 1 / 16 := (Complex.abs_im_le_norm ξ).trans hξ
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : 1 / 2 < (1 + ξ + z).re := by simp only [add_re, one_re]; linarith
    exact (differentiableAt_zetaInv hZ h1).comp z
      ((differentiableAt_const _).add differentiableAt_id)
  · have h1 := hKI (ξ + z) (by simp only [add_re]; linarith)
    rw [← add_assoc] at h1
    have h2 : |(ξ + z).im| + 3 ≤ 2 * (|z.im| + 3) := by
      have := abs_add_le ξ.im z.im
      simp only [add_im]; linarith [abs_nonneg z.im]
    have h3 := rpow_le_two_mul_sp2 (by positivity) h2
    calc ‖zetaInv (1 + ξ + z)‖ ≤ KI * (|(ξ + z).im| + 3) ^ (1 / 16 : ℝ) := h1
      _ ≤ KI * (2 * (|z.im| + 3) ^ (1 / 16 : ℝ)) := mul_le_mul_of_nonneg_left h3 hKI0
      _ = 2 * KI * (|z.im| + 3) ^ (1 / 16 : ℝ) := by ring

/-- On |z| = 1/Ly: |1/ζ(1+ξ+z)| ≤ 2c/Ly when ‖ξ‖ ≤ (c−1)/Ly, c/Ly < ρ and Kρ c/Ly ≤ 1. -/
theorem zetaInv_shift_circle_sp2 {ρ Kρ : ℝ} (hKρ0 : 0 ≤ Kρ)
    (hρ : ∀ s : ℂ, ‖s‖ < ρ → DifferentiableAt ℂ zetaInv (1 + s) ∧
      ‖zetaInv (1 + s) - s‖ ≤ Kρ * ‖s‖ ^ 2)
    {c Ly : ℝ} (hLy : 0 < Ly) (hcρ : c / Ly < ρ) (hKc : Kρ * (c / Ly) ≤ 1)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ (c - 1) / Ly) {z : ℂ} (hz : ‖z‖ = 1 / Ly) :
    ‖zetaInv (1 + ξ + z)‖ ≤ 2 * c / Ly := by
  have hs : ‖ξ + z‖ ≤ c / Ly := by
    calc ‖ξ + z‖ ≤ ‖ξ‖ + ‖z‖ := norm_add_le _ _
      _ ≤ (c - 1) / Ly + 1 / Ly := by rw [hz]; linarith
      _ = c / Ly := by field_simp; ring
  have h1 := (hρ (ξ + z) (lt_of_le_of_lt hs hcρ)).2
  rw [← add_assoc] at h1
  have h2 : ‖zetaInv (1 + ξ + z)‖ ≤ ‖ξ + z‖ + Kρ * ‖ξ + z‖ ^ 2 := by
    have := norm_sub_norm_le (zetaInv (1 + ξ + z)) (ξ + z); linarith
  have h3 : Kρ * ‖ξ + z‖ ≤ 1 := (mul_le_mul_of_nonneg_left hs hKρ0).trans hKc
  have h4 : Kρ * ‖ξ + z‖ ^ 2 ≤ ‖ξ + z‖ := by
    have := mul_le_mul_of_nonneg_right h3 (norm_nonneg (ξ + z)); nlinarith
  have : 2 * c / Ly = 2 * (c / Ly) := by ring
  rw [this]; linarith

/-- The factor N(z,w) = A(ξ,η,z,w) ζ_reg(z+w) satisfies the hypotheses of `double_shift_sds`. -/
theorem N_props_sp2 {A : ℂ → ℂ → ℂ → ℂ → ℂ} (hA : AProps A)
    {KA KR : ℝ} (hKA : ∀ ξ η z w : ℂ, ‖ξ‖ ≤ 1 / 8 → ‖η‖ ≤ 1 / 8 → AClosed ξ η z w →
      ‖A ξ η z w‖ ≤ KA)
    (hKR : ∀ s : ℂ, -3 / 8 ≤ s.re → ‖zetaRegS5 s‖ ≤ KR * (|s.im| + 3) ^ (1 / 16 : ℝ))
    (hKR0 : 0 ≤ KR) {ξ η : ℂ} (hξ : ‖ξ‖ ≤ 1 / 16) (hη : ‖η‖ ≤ 1 / 16) :
    (∀ z w : ℂ, -7 / 32 < z.re → -7 / 32 < w.re →
      DifferentiableAt ℂ (fun z' => A ξ η z' w * zetaRegS5 (z' + w)) z) ∧
    (∀ z w : ℂ, -7 / 32 < z.re → -7 / 32 < w.re →
      DifferentiableAt ℂ (fun w' => A ξ η z w' * zetaRegS5 (z + w')) w) ∧
    ContinuousOn (fun p : ℂ × ℂ => A ξ η p.1 p.2 * zetaRegS5 (p.1 + p.2))
      {p | -7 / 32 < p.1.re ∧ -7 / 32 < p.2.re} ∧
    (∀ z w : ℂ, -3 / 16 ≤ z.re → -3 / 16 ≤ w.re →
      ‖A ξ η z w * zetaRegS5 (z + w)‖ ≤
        max KA 0 * KR * (|z.im| + 3) ^ (1 / 16 : ℝ) * (|w.im| + 3) ^ (1 / 16 : ℝ)) := by
  have hξre : -(1 / 16) ≤ ξ.re := by
    have := Complex.abs_re_le_norm ξ; rw [abs_le] at this; linarith [this.1]
  have hηre : -(1 / 16) ≤ η.re := by
    have := Complex.abs_re_le_norm η; rw [abs_le] at this; linarith [this.1]
  have hξ8 : ‖ξ‖ ≤ 1 / 8 := by linarith
  have hη8 : ‖η‖ ≤ 1 / 8 := by linarith
  have hopen : ∀ z w : ℂ, -7 / 32 < z.re → -7 / 32 < w.re → AOpen ξ η z w := by
    intro z w hz hw
    refine ⟨?_, ?_, ?_⟩ <;> simp only [add_re] <;> linarith
  refine ⟨fun z w hz hw => ?_, fun z w hz hw => ?_, ?_, fun z w hz hw => ?_⟩
  · exact (hA.diff_z ξ η z w hξ8 hη8 (hopen z w hz hw)).mul
      ((differentiable_zetaRegS5 _).comp z (differentiableAt_id.add_const w))
  · exact (hA.diff_w ξ η z w hξ8 hη8 (hopen z w hz hw)).mul
      ((differentiable_zetaRegS5 _).comp w ((differentiableAt_const z).add differentiableAt_id))
  · refine ContinuousOn.mul ((hA.cont ξ η hξ8 hη8).mono fun p hp => hopen p.1 p.2 hp.1 hp.2) ?_
    exact (differentiable_zetaRegS5.continuous.comp
      (continuous_fst.add continuous_snd)).continuousOn
  · have hcl : AClosed ξ η z w := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [add_re] <;> linarith
    have h1 : ‖A ξ η z w‖ ≤ max KA 0 := (hKA ξ η z w hξ8 hη8 hcl).trans (le_max_left _ _)
    have h2 := hKR (z + w) (by simp only [add_re]; linarith)
    have h3 : |(z + w).im| + 3 ≤ (|z.im| + 3) * (|w.im| + 3) := by
      have := abs_add_le z.im w.im
      simp only [add_im]
      nlinarith [abs_nonneg z.im, abs_nonneg w.im, mul_nonneg (abs_nonneg z.im) (abs_nonneg w.im)]
    have h4 : (|(z + w).im| + 3) ^ (1 / 16 : ℝ) ≤
        (|z.im| + 3) ^ (1 / 16 : ℝ) * (|w.im| + 3) ^ (1 / 16 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    rw [norm_mul]
    calc ‖A ξ η z w‖ * ‖zetaRegS5 (z + w)‖
        ≤ max KA 0 * (KR * ((|z.im| + 3) ^ (1 / 16 : ℝ) * (|w.im| + 3) ^ (1 / 16 : ℝ))) := by
          refine mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left h4 hKR0)) (norm_nonneg _)
            (le_max_right _ _)
      _ = _ := by ring


/-- **The regular part of the zeta factor in Lemma lem:Ssum(a)** (lines 1593-1620): with
    ζ(1+z+w) = 1/(z+w) + ζ_reg(z+w), the contribution of ζ_reg(z+w) to the double integral
    for S(ξ,η) is O(Ly^{−2}), uniformly for |ξ|, |η| ≤ C₁/Ly (under `ZetaRHBounds`). Both
    lines are moved to Re = −3/16 (`double_shift_sds`); the only residue is the one at
    z = w = 0, where 1/ζ(1+ξ+z) 1/ζ(1+η+w) = O(Ly^{−2}) on the circles |z| = |w| = 1/Ly
    cancels the Ly² from P̂(z)P̂(w), and the two circles have length ≍ 1/Ly. -/
theorem lineInt_zetaReg_le_sp2 (hZ : ZetaRHBounds) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0)
    {A : ℂ → ℂ → ℂ → ℂ → ℂ} (hA : AProps A) (C₁ : ℝ) :
    ∃ K L0 : ℝ, ∀ Ly : ℝ, L0 ≤ Ly → ∀ ξ η : ℂ, ‖ξ‖ ≤ C₁ / Ly → ‖η‖ ≤ C₁ / Ly →
      ‖lineInt (fun z => lineInt (fun w => cexp ((Ly : ℂ) * z) * cexp ((Ly : ℂ) * w) *
          Phat P Ly z * Phat P Ly w * zetaInv (1 + ξ + z) * zetaInv (1 + η + w) * A ξ η z w *
            zetaRegS5 (z + w)) 1) 1‖ ≤ K / Ly ^ 2 := by
  obtain ⟨ρ, Kρ, hρ0, hKρ0, hρ⟩ := exists_zetaInv_one_add_sak
  obtain ⟨KI, hKI0, hKI⟩ := exists_norm_zetaInv_one_add_le hZ
  obtain ⟨KR, hKR0, hKR⟩ := exists_norm_zetaRegS5_le hZ
  obtain ⟨KA, hKA⟩ := hA.bound
  set c : ℝ := |C₁| + 1 with hc
  set KQ : ℝ := 2 * KI + 2 * c with hKQ
  set KN : ℝ := max KA 0 * KR with hKN
  obtain ⟨Kds, hds⟩ := double_shift_sds hP0 KQ KN
  set B : ℝ := Real.exp 1 * KPh P * KQ with hB
  have hc1 : 1 ≤ c := by rw [hc]; linarith [abs_nonneg C₁]
  have hKQ0 : 0 ≤ KQ := by rw [hKQ]; positivity
  have hKN0 : 0 ≤ KN := by rw [hKN]; exact mul_nonneg (le_max_right _ _) hKR0
  have hB0 : 0 ≤ B := by rw [hB]; have := KPh_nonneg_sak P; positivity
  refine ⟨|Kds| + B * B * (16 * KN), 16 + 16 * |C₁| + c / ρ + Kρ * c,
    fun Ly hLy ξ η hξ hη => ?_⟩
  have hcρ0 : 0 ≤ c / ρ := by positivity
  have hKρc : 0 ≤ Kρ * c := by positivity
  have hLy16 : 16 ≤ Ly := by linarith [abs_nonneg C₁]
  have hLy0 : 0 < Ly := by linarith
  have hC₁ : C₁ / Ly ≤ (c - 1) / Ly := by
    rw [hc, add_sub_cancel_right]
    exact div_le_div_of_nonneg_right (le_abs_self C₁) hLy0.le
  have h16 : (c - 1) / Ly ≤ 1 / 16 := by
    rw [hc, add_sub_cancel_right, div_le_div_iff₀ hLy0 (by norm_num)]; linarith
  have hξ1 := hξ.trans hC₁
  have hη1 := hη.trans hC₁
  have hξ16 : ‖ξ‖ ≤ 1 / 16 := hξ1.trans h16
  have hη16 : ‖η‖ ≤ 1 / 16 := hη1.trans h16
  have hcρ : c / Ly < ρ := by
    rw [div_lt_iff₀ hLy0]
    have : c / ρ < Ly := by linarith
    rw [div_lt_iff₀ hρ0] at this; linarith
  have hKc : Kρ * (c / Ly) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hLy0]; linarith
  -- the hypotheses of `double_shift_sds`
  obtain ⟨hQzd, hQzb⟩ := zetaInv_shift_props_sp2 hZ hKI hKI0 hξ16
  obtain ⟨hQwd, hQwb⟩ := zetaInv_shift_props_sp2 hZ hKI hKI0 hη16
  have hQb : ∀ z : ℂ, (2 * KI) * (|z.im| + 3) ^ (1 / 16 : ℝ) ≤ KQ * (|z.im| + 3) ^ (1 / 16 : ℝ) :=
    fun z => mul_le_mul_of_nonneg_right (by rw [hKQ]; linarith) (by positivity)
  have hQc : 2 * c / Ly ≤ KQ / Ly :=
    div_le_div_of_nonneg_right (by rw [hKQ]; linarith) hLy0.le
  have hQzc : ∀ z : ℂ, ‖z‖ = 1 / Ly → ‖zetaInv (1 + ξ + z)‖ ≤ KQ / Ly := fun z hz =>
    (zetaInv_shift_circle_sp2 hKρ0 hρ hLy0 hcρ hKc hξ1 hz).trans hQc
  have hQwc : ∀ w : ℂ, ‖w‖ = 1 / Ly → ‖zetaInv (1 + η + w)‖ ≤ KQ / Ly := fun w hw =>
    (zetaInv_shift_circle_sp2 hKρ0 hρ hLy0 hcρ hKc hη1 hw).trans hQc
  obtain ⟨hNz, hNw, hNc, hNb⟩ := N_props_sp2 hA hKA hKR hKR0 hξ16 hη16
  have hmain := hds Ly hLy16 Ly hLy0.le le_rfl (fun z => zetaInv (1 + ξ + z))
    (fun w => zetaInv (1 + η + w)) (fun z w => A ξ η z w * zetaRegS5 (z + w))
    hQzd hQwd (fun z hz => (hQzb z hz).trans (hQb z)) (fun w hw => (hQwb w hw).trans (hQb w))
    hQzc hQwc hNz hNw hNc hNb
  -- rewrite the integrand into the shape of `double_shift_sds`
  have heq : (fun z => lineInt (fun w => cexp ((Ly : ℂ) * z) * cexp ((Ly : ℂ) * w) *
          Phat P Ly z * Phat P Ly w * zetaInv (1 + ξ + z) * zetaInv (1 + η + w) * A ξ η z w *
            zetaRegS5 (z + w)) 1) =
      (fun z => lineInt (fun w => cexp ((Ly : ℂ) * z) * Phat P Ly z * zetaInv (1 + ξ + z) *
          (cexp ((Ly : ℂ) * w) * Phat P Ly w * zetaInv (1 + η + w)) *
            (A ξ η z w * zetaRegS5 (z + w))) 1) := by
    funext z; congr 1; funext w; ring
  rw [heq]
  set LI := lineInt (fun z => lineInt (fun w => cexp ((Ly : ℂ) * z) * Phat P Ly z *
      zetaInv (1 + ξ + z) * (cexp ((Ly : ℂ) * w) * Phat P Ly w * zetaInv (1 + η + w)) *
        (A ξ η z w * zetaRegS5 (z + w))) 1) 1 with hLI
  set RC := resCirc (fun z => resCirc (fun w => cexp ((Ly : ℂ) * z) * Phat P Ly z *
      zetaInv (1 + ξ + z) * (cexp ((Ly : ℂ) * w) * Phat P Ly w * zetaInv (1 + η + w)) *
        (A ξ η z w * zetaRegS5 (z + w))) 0 (1 / Ly)) 0 (1 / Ly) with hRC
  -- the double circle integral
  have hr0 : 0 ≤ 1 / Ly := by positivity
  have hr16 : 1 / Ly ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hLy0 (by norm_num)]; linarith
  have hLy1 : 1 ≤ Ly := by linarith
  have hNcirc : ∀ z w : ℂ, ‖z‖ = 1 / Ly → ‖w‖ = 1 / Ly →
      ‖A ξ η z w * zetaRegS5 (z + w)‖ ≤ 16 * KN := by
    intro z w hz hw
    have hzre : -3 / 16 ≤ z.re := by
      have := Complex.abs_re_le_norm z; rw [abs_le] at this; linarith [this.1]
    have hwre : -3 / 16 ≤ w.re := by
      have := Complex.abs_re_le_norm w; rw [abs_le] at this; linarith [this.1]
    have hzim : |z.im| ≤ 1 := by linarith [Complex.abs_im_le_norm z]
    have hwim : |w.im| ≤ 1 := by linarith [Complex.abs_im_le_norm w]
    have h1 := hNb z w hzre hwre
    have h2 := rpow_im_le_four_sp2 hzim
    have h3 := rpow_im_le_four_sp2 hwim
    have h4 : 0 ≤ (|z.im| + 3) ^ (1 / 16 : ℝ) := by positivity
    calc ‖A ξ η z w * zetaRegS5 (z + w)‖
        ≤ KN * (|z.im| + 3) ^ (1 / 16 : ℝ) * (|w.im| + 3) ^ (1 / 16 : ℝ) := h1
      _ ≤ KN * 4 * 4 := by gcongr
      _ = 16 * KN := by ring
  have hRCle : ‖RC‖ ≤ B * B * (16 * KN) / Ly ^ 2 := by
    have hout := norm_resCirc_le_sp2 (r := 1 / Ly) (M := 1 / Ly * (B * B * (16 * KN))) hr0
      (G := fun z => resCirc (fun w => cexp ((Ly : ℂ) * z) * Phat P Ly z *
        zetaInv (1 + ξ + z) * (cexp ((Ly : ℂ) * w) * Phat P Ly w * zetaInv (1 + η + w)) *
          (A ξ η z w * zetaRegS5 (z + w))) 0 (1 / Ly)) (fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz
        refine norm_resCirc_le_sp2 hr0 fun w hw => ?_
        rw [mem_sphere_zero_iff_norm] at hw
        have ha := norm_exp_Phat_mul_le_sp2 P hLy1 (Q := fun z => zetaInv (1 + ξ + z))
          hz (hQzc z hz)
        have hb := norm_exp_Phat_mul_le_sp2 P hLy1 (Q := fun w => zetaInv (1 + η + w))
          hw (hQwc w hw)
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul ha hb (norm_nonneg _) hB0)) (hNcirc z w hz hw) (norm_nonneg _)
          (mul_nonneg hB0 hB0)))
    rw [hRC]
    refine hout.trans (le_of_eq ?_)
    field_simp
  have hdsle : ‖LI - RC‖ ≤ |Kds| / Ly ^ 2 := by
    refine hmain.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have he : Real.exp (-Ly / 8) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc Kds * Real.exp (-Ly / 8) ≤ |Kds| * Real.exp (-Ly / 8) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ |Kds| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = |Kds| := mul_one _
  calc ‖LI‖ = ‖(LI - RC) + RC‖ := by rw [sub_add_cancel]
    _ ≤ ‖LI - RC‖ + ‖RC‖ := norm_add_le _ _
    _ ≤ |Kds| / Ly ^ 2 + B * B * (16 * KN) / Ly ^ 2 := add_le_add hdsle hRCle
    _ = (|Kds| + B * B * (16 * KN)) / Ly ^ 2 := by rw [add_div]

end ZetaGap.Paper1
