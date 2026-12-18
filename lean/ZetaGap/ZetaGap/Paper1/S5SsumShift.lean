/-
  ZetaGap/Paper1/S5SsumShift.lean -- the double contour shift in the proof of Lemma
  lem:Ssum(a) of paper 1 (lines 1593-1620 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`;
  milestone M5e): both lines of the double Mellin integral move from Re z = Re w = 1 to
  Re z = Re w = −1/8. The only poles crossed are at z = 0 and w = 0 (from P̂, of order
  ≤ deg P + 1); their contributions are written as circle integrals of radius r = 1/Ly.

  With F(z,w) = e^{κz} P̂(z) Q_z(z) · e^{κw} P̂(w) Q_w(w) · N(z,w), a = −1/8, L_c the line
  integral (2πi)⁻¹∫_{(c)} and R the circle integral (2πi)⁻¹∮_{|·|=r} (`double_shift_sds`):

      L_1^z L_1^w F − R^z R^w F = L_a^w L_a^z F + L_a^w R^z F + R^w L_a^z F
                                = O(e^{−κ/8} / Ly²)      (16 ≤ Ly, 0 ≤ κ ≤ Ly),

  the constant depending only on P, K_Q, K_N. Route (as in the paper): shift w for each z on
  Re z = 1; Fubini (line × line, line × circle); shift z for each w on Re w = a and on
  |w| = r; Fubini (circle × circle) to bring the double residue into the order R^z R^w.
  Bounds: on Re z = a, |e^{κz}| = e^{−κ/8} and the majorant integrates to ≪ 1/Ly; on
  |z| = 1/Ly, |e^{κz}| ≤ e (κ ≤ Ly), |P̂(z)| ≤ C₀ Ly, |Q(z)| ≤ K_Q/Ly and the circle has
  length 2π/Ly, so the circle integral of the majorant is ≪ 1/Ly. The tools are in
  S5SsumShiftB.lean. The hypothesis P(0) = 0 of the statement is not used.
-/
import ZetaGap.Paper1.S5SsumShiftB

open Complex MeasureTheory Set Filter Topology

namespace ZetaGap.Paper1

/-! ## Assembly -/

theorem arith_sds {KN C KQ Gi p x Ly : ℝ} (hKN : 0 ≤ KN) (hGi : 0 ≤ Gi) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    KN * (p * (x * (256 * C * KQ / Ly)) * Gi) * (p * (x * (256 * C * KQ / Ly)) * Gi) +
        KN * (p * (x * (256 * C * KQ / Ly)) * Gi) * (12 * C * KQ / Ly) +
        KN * (12 * C * KQ / Ly) * (p * (x * (256 * C * KQ / Ly)) * Gi) ≤
      KN * (256 * C * KQ) ^ 2 * (Gi ^ 2 + 2 * Gi) * x / Ly ^ 2 := by
  have key : KN * (256 * C * KQ) ^ 2 * (Gi ^ 2 + 2 * Gi) * x / Ly ^ 2 -
      (KN * (p * (x * (256 * C * KQ / Ly)) * Gi) * (p * (x * (256 * C * KQ / Ly)) * Gi) +
        KN * (p * (x * (256 * C * KQ / Ly)) * Gi) * (12 * C * KQ / Ly) +
        KN * (12 * C * KQ / Ly) * (p * (x * (256 * C * KQ / Ly)) * Gi)) =
      KN * x * (C * KQ / Ly) ^ 2 *
        (256 ^ 2 * Gi ^ 2 * (1 - p ^ 2 * x) + 2 * 256 * Gi * (256 - 12 * p)) := by
    ring
  have hpx : p ^ 2 * x ≤ 1 := by
    have : p ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hnn : 0 ≤ KN * x * (C * KQ / Ly) ^ 2 *
      (256 ^ 2 * Gi ^ 2 * (1 - p ^ 2 * x) + 2 * 256 * Gi * (256 - 12 * p)) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg hKN hx0) (sq_nonneg _))
    apply add_nonneg
    · exact mul_nonneg (by positivity) (by linarith)
    · exact mul_nonneg (by positivity) (by linarith)
  linarith

theorem final_sds {LL CC X1 X2 X3 X4 : ℂ} {b1 b2 b3 R : ℝ}
    (hLL : LL = X1 + X2 + (X3 + X4)) (hCC : CC = X4) (h1 : ‖X1‖ ≤ b1) (h2 : ‖X2‖ ≤ b2)
    (h3 : ‖X3‖ ≤ b3) (hR : b1 + b2 + b3 ≤ R) : ‖LL - CC‖ ≤ R := by
  have e : LL - CC = X1 + X2 + X3 := by rw [hLL, hCC]; ring
  rw [e]
  exact (norm_add₃_le).trans (by linarith)

theorem rho_sq_sds (w : ℂ) : rho_sds w * rho_sds w = (|w.im| + 3) ^ (1 / 8 : ℝ) := by
  unfold rho_sds
  rw [← Real.rpow_add (by positivity)]
  norm_num

set_option linter.unusedVariables false in
/-- **The double contour shift of Lemma lem:Ssum(a)** (lines 1593-1620): moving both lines
    of the double Mellin integral from Re z = Re w = 1 to Re z = Re w = −1/8 leaves the double
    residue at z = w = 0 (as two circle integrals of radius 1/Ly) up to O(e^{−κ/8}/Ly²), the
    constant depending only on P, K_Q, K_N. -/
theorem double_shift_sds {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) (KQ KN : ℝ) :
    ∃ K : ℝ, ∀ Ly : ℝ, 16 ≤ Ly → ∀ κ : ℝ, 0 ≤ κ → κ ≤ Ly →
      ∀ (Qz Qw : ℂ → ℂ) (N : ℂ → ℂ → ℂ),
      (∀ z : ℂ, -7 / 32 < z.re → DifferentiableAt ℂ Qz z) →
      (∀ w : ℂ, -7 / 32 < w.re → DifferentiableAt ℂ Qw w) →
      (∀ z : ℂ, -3 / 16 ≤ z.re → ‖Qz z‖ ≤ KQ * (|z.im| + 3) ^ (1 / 16 : ℝ)) →
      (∀ w : ℂ, -3 / 16 ≤ w.re → ‖Qw w‖ ≤ KQ * (|w.im| + 3) ^ (1 / 16 : ℝ)) →
      (∀ z : ℂ, ‖z‖ = 1 / Ly → ‖Qz z‖ ≤ KQ / Ly) →
      (∀ w : ℂ, ‖w‖ = 1 / Ly → ‖Qw w‖ ≤ KQ / Ly) →
      (∀ z w : ℂ, -7 / 32 < z.re → -7 / 32 < w.re → DifferentiableAt ℂ (fun z' => N z' w) z) →
      (∀ z w : ℂ, -7 / 32 < z.re → -7 / 32 < w.re → DifferentiableAt ℂ (fun w' => N z w') w) →
      ContinuousOn (fun p : ℂ × ℂ => N p.1 p.2) {p | -7 / 32 < p.1.re ∧ -7 / 32 < p.2.re} →
      (∀ z w : ℂ, -3 / 16 ≤ z.re → -3 / 16 ≤ w.re →
        ‖N z w‖ ≤ KN * (|z.im| + 3) ^ (1 / 16 : ℝ) * (|w.im| + 3) ^ (1 / 16 : ℝ)) →
      ‖lineInt (fun z => lineInt (fun w =>
          cexp ((κ : ℂ) * z) * Phat P Ly z * Qz z * (cexp ((κ : ℂ) * w) * Phat P Ly w * Qw w) *
            N z w) 1) 1 -
        resCirc (fun z => resCirc (fun w =>
          cexp ((κ : ℂ) * z) * Phat P Ly z * Qz z * (cexp ((κ : ℂ) * w) * Phat P Ly w * Qw w) *
            N z w)
          0 (1 / Ly)) 0 (1 / Ly)‖ ≤ K * Real.exp (-κ / 8) / Ly ^ 2 := by
  set Gi : ℝ := ∫ t, g_sds t with hGi
  refine ⟨KN * (256 * C0_sds P * KQ) ^ 2 * (Gi ^ 2 + 2 * Gi), ?_⟩
  intro Ly hLy κ hκ0 hκ Qz Qw N hQzd hQwd hQzb hQwb hQzc hQwc hNz hNw hNc hNb
  have hLy0 : 0 < Ly := by linarith
  have hNb' : ∀ z w : ℂ, -3 / 16 ≤ z.re → -3 / 16 ≤ w.re →
      ‖N z w‖ ≤ KN * rho_sds z * rho_sds w := hNb
  have hKN : 0 ≤ KN := KN_nonneg_sds hNb'
  have hKQ : 0 ≤ KQ := const_nonneg_sds hQzb
  have hC0 := C0_nonneg_sds P
  have hGi0 : 0 ≤ Gi := integral_nonneg g_nonneg_sds
  -- the contours
  have gz1 := goodLine_sds P hLy κ (c := 1) (by norm_num) (by norm_num) hQzd hQzb
  have gza := goodLine_sds P hLy κ (c := -1 / 8) (by norm_num [abs_of_neg]) (by norm_num)
    hQzd hQzb
  have gzc := goodCirc_sds P hLy hκ0 hκ hQzd hQzc
  have gwa := goodLine_sds P hLy κ (c := -1 / 8) (by norm_num [abs_of_neg]) (by norm_num)
    hQwd hQwb
  have gwc := goodCirc_sds P hLy hκ0 hκ hQwd hQwc
  -- the integrand
  set Ez : ℂ → ℂ := fun z => cexp ((κ : ℂ) * z) * Phat P Ly z * Qz z with hEz
  set Ew : ℂ → ℂ := fun w => cexp ((κ : ℂ) * w) * Phat P Ly w * Qw w with hEw
  set F : ℂ → ℂ → ℂ := fun z w => Ez z * Ew w * N z w with hF
  -- the single shifts
  have hshw : ∀ z : ℂ, -3 / 16 ≤ z.re → -7 / 32 < z.re →
      cop_sds volume (φL_sds 1) ωL_sds (fun w => F z w) =
        cop_sds volume (φL_sds (-1 / 8)) ωL_sds (fun w => F z w) +
          cop_sds μC_sds (circleMap 0 (1 / Ly)) (ωC_sds (1 / Ly)) (fun w => F z w) := by
    intro z hz3 hz7
    have e : (fun w => F z w) =
        fun w => cexp ((κ : ℂ) * w) * Phat P Ly w * (Ez z * Qw w * N z w) := by
      funext w
      simp only [hF, hEw]
      ring
    rw [e]
    refine shift_cop_sds P hLy κ (Bg := ‖Ez z‖ * KQ * KN * rho_sds z)
      (fun w hw => ((differentiableAt_const _).mul (hQwd w hw)).mul (hNw z w hz7 hw))
      (fun w hw => ?_)
    have h1 := hQwb w hw
    have h2 := hNb' z w hz3 hw
    rw [← rho_sq_sds, norm_mul, norm_mul]
    have hr := rho_pos_sds w
    have hrz := rho_pos_sds z
    calc ‖Ez z‖ * ‖Qw w‖ * ‖N z w‖ ≤ ‖Ez z‖ * (KQ * rho_sds w) * (KN * rho_sds z * rho_sds w) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _)
            (by positivity)
      _ = ‖Ez z‖ * KQ * KN * rho_sds z * (rho_sds w * rho_sds w) := by ring
  have hshz : ∀ w : ℂ, -3 / 16 ≤ w.re → -7 / 32 < w.re →
      cop_sds volume (φL_sds 1) ωL_sds (fun z => F z w) =
        cop_sds volume (φL_sds (-1 / 8)) ωL_sds (fun z => F z w) +
          cop_sds μC_sds (circleMap 0 (1 / Ly)) (ωC_sds (1 / Ly)) (fun z => F z w) := by
    intro w hw3 hw7
    have e : (fun z => F z w) =
        fun z => cexp ((κ : ℂ) * z) * Phat P Ly z * (Qz z * Ew w * N z w) := by
      funext z
      simp only [hF, hEz]
      ring
    rw [e]
    refine shift_cop_sds P hLy κ (Bg := KQ * ‖Ew w‖ * KN * rho_sds w)
      (fun z hz => ((hQzd z hz).mul (differentiableAt_const _)).mul (hNz z w hz hw7))
      (fun z hz => ?_)
    have h1 := hQzb z hz
    have h2 := hNb' z w hz hw3
    rw [← rho_sq_sds, norm_mul, norm_mul]
    have hr := rho_pos_sds w
    have hrz := rho_pos_sds z
    calc ‖Qz z‖ * ‖Ew w‖ * ‖N z w‖ ≤ (KQ * rho_sds z) * ‖Ew w‖ * (KN * rho_sds z * rho_sds w) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
            (by positivity)
      _ = KQ * ‖Ew w‖ * KN * rho_sds w * (rho_sds z * rho_sds z) := by ring
  -- product integrability on the six pairs (z-contour first)
  have i1a := pair_integrable_sds gz1 gwa hNc hNb'
  have i1c := pair_integrable_sds gz1 gwc hNc hNb'
  have iaa := pair_integrable_sds gza gwa hNc hNb'
  have ica := pair_integrable_sds gzc gwa hNc hNb'
  have iac := pair_integrable_sds gza gwc hNc hNb'
  have icc := pair_integrable_sds gzc gwc hNc hNb'
  -- the pointwise bound of F
  have hFb : ∀ z w : ℂ, -3 / 16 ≤ z.re → -3 / 16 ≤ w.re →
      ‖F z w‖ ≤ KN * (‖Ew w‖ * rho_sds w) * (‖Ez z‖ * rho_sds z) := by
    intro z w hz hw
    have h := hNb' z w hz hw
    simp only [hF, norm_mul]
    calc ‖Ez z‖ * ‖Ew w‖ * ‖N z w‖ ≤ ‖Ez z‖ * ‖Ew w‖ * (KN * rho_sds z * rho_sds w) := by gcongr
      _ = KN * (‖Ew w‖ * rho_sds w) * (‖Ez z‖ * rho_sds z) := by ring
  -- the chain of shifts and swaps
  simp only [lineInt_eq_cop_sds, resCirc_eq_cop_sds]
  change ‖cop_sds volume (φL_sds 1) ωL_sds
      (fun z => cop_sds volume (φL_sds 1) ωL_sds (fun w => F z w)) -
    cop_sds μC_sds (circleMap 0 (1 / Ly)) (ωC_sds (1 / Ly))
      (fun z => cop_sds μC_sds (circleMap 0 (1 / Ly)) (ωC_sds (1 / Ly)) (fun w => F z w))‖ ≤ _
  have j1a := cop_int_left_sds (H := F) i1a
  have j1c := cop_int_left_sds (H := F) i1c
  have jaa := cop_int_right_sds (H := F) iaa
  have jca := cop_int_right_sds (H := F) ica
  have jac := cop_int_right_sds (H := F) iac
  have jcc := cop_int_right_sds (H := F) icc
  have e1 := cop_congr_sds (μ := volume) (φ := φL_sds 1) (ω := ωL_sds)
    (f := fun z => cop_sds volume (φL_sds 1) ωL_sds (fun w => F z w))
    (g := fun z => cop_sds volume (φL_sds (-1 / 8)) ωL_sds (fun w => F z w) +
      cop_sds μC_sds (circleMap 0 (1 / Ly)) (ωC_sds (1 / Ly)) (fun w => F z w))
    (fun t => hshw _ (gz1.re3 t) (gz1.re7 t))
  have e2 := cop_add_sds (μ := volume) (φ := φL_sds 1) (ω := ωL_sds)
    (f := fun z => cop_sds volume (φL_sds (-1 / 8)) ωL_sds (fun w => F z w))
    (g := fun z => cop_sds μC_sds (circleMap 0 (1 / Ly)) (ωC_sds (1 / Ly)) (fun w => F z w))
    j1a j1c
  have e3a := cop_swap_sds (H := F) i1a
  have e3c := cop_swap_sds (H := F) i1c
  have e4a := cop_congr_sds (μ := volume) (φ := φL_sds (-1 / 8)) (ω := ωL_sds)
    (f := fun w => cop_sds volume (φL_sds 1) ωL_sds (fun z => F z w))
    (g := fun w => cop_sds volume (φL_sds (-1 / 8)) ωL_sds (fun z => F z w) +
      cop_sds μC_sds (circleMap 0 (1 / Ly)) (ωC_sds (1 / Ly)) (fun z => F z w))
    (fun t => hshz _ (gwa.re3 t) (gwa.re7 t))
  have e4c := cop_congr_sds (μ := μC_sds) (φ := circleMap 0 (1 / Ly)) (ω := ωC_sds (1 / Ly))
    (f := fun w => cop_sds volume (φL_sds 1) ωL_sds (fun z => F z w))
    (g := fun w => cop_sds volume (φL_sds (-1 / 8)) ωL_sds (fun z => F z w) +
      cop_sds μC_sds (circleMap 0 (1 / Ly)) (ωC_sds (1 / Ly)) (fun z => F z w))
    (fun t => hshz _ (gwc.re3 t) (gwc.re7 t))
  have e5a := cop_add_sds (μ := volume) (φ := φL_sds (-1 / 8)) (ω := ωL_sds)
    (f := fun w => cop_sds volume (φL_sds (-1 / 8)) ωL_sds (fun z => F z w))
    (g := fun w => cop_sds μC_sds (circleMap 0 (1 / Ly)) (ωC_sds (1 / Ly)) (fun z => F z w))
    jaa jca
  have e5c := cop_add_sds (μ := μC_sds) (φ := circleMap 0 (1 / Ly)) (ω := ωC_sds (1 / Ly))
    (f := fun w => cop_sds volume (φL_sds (-1 / 8)) ωL_sds (fun z => F z w))
    (g := fun w => cop_sds μC_sds (circleMap 0 (1 / Ly)) (ωC_sds (1 / Ly)) (fun z => F z w))
    jac jcc
  have hLL := e1.trans (e2.trans (congrArg₂ (· + ·) (e3a.trans (e4a.trans e5a))
    (e3c.trans (e4c.trans e5c))))
  have hCC := cop_swap_sds (H := F) icc
  -- the three remaining terms
  have b1 := cop_double_bound_sds (H := fun w z => F z w) gwa gza hKN
    (fun s t => hFb _ _ (gza.re3 t) (gwa.re3 s))
  have b2 := cop_double_bound_sds (H := fun w z => F z w) gwa gzc hKN
    (fun s t => hFb _ _ (gzc.re3 t) (gwa.re3 s))
  have b3 := cop_double_bound_sds (H := fun w z => F z w) gwc gza hKN
    (fun s t => hFb _ _ (gza.re3 t) (gwc.re3 s))
  have hIa : ∫ t, (2 * Real.pi)⁻¹ * (Real.exp (κ * (-1 / 8)) * (256 * C0_sds P * KQ / Ly) *
      g_sds t) = (2 * Real.pi)⁻¹ * (Real.exp (κ * (-1 / 8)) * (256 * C0_sds P * KQ / Ly)) * Gi := by
    rw [integral_const_mul, integral_const_mul, ← hGi]
    ring
  have hIc : ∫ _ : ℝ, (2 * Real.pi)⁻¹ * (1 / Ly) * (12 * C0_sds P * KQ) ∂μC_sds =
      12 * C0_sds P * KQ / Ly := by
    rw [integral_const]
    simp [Measure.real, Real.volume_Ioc, Real.pi_pos.le]
    field_simp
  rw [hIa] at b1
  rw [hIa, hIc] at b2 b3
  have hx : Real.exp (-κ / 8) = Real.exp (κ * (-1 / 8)) := by
    congr 1
    ring
  rw [hx]
  refine final_sds hLL hCC b1 b2 b3 ?_
  have hp1 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hx1 : Real.exp (κ * (-1 / 8)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have := arith_sds (C := C0_sds P) (KQ := KQ) (Ly := Ly) hKN hGi0 (by positivity) hp1
    (Real.exp_pos _).le hx1
  linarith

end ZetaGap.Paper1
