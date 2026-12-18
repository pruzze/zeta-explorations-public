/-
  ZetaGap/Paper1/S4ScalingInt2.lean -- the ν = 2 integrand and (eq:D2int) of paper 1
  (lines 1256-1268; milestone M6f; Opus helper, statements fixed by the prover).

  * `G2Sc`, `R2Sc`, `Y2tSc_div_eq_Z2Eu`, `Y2tSc_div_eq_Z0m2_mul`;
  * holomorphy of (w+w')Z^{(2)}A^{(2)} along curves, the master bound `exists_norm_Y2A2Sc_le`,
    `exists_norm_zetaReg_one_add_le`, three-level Cauchy integrals, regularity of Ψ₂;
  * `calD_D2c_eq_Dser`, `calD_D2c_eq_lineInt_strip`, and the continuation `calD_D2c_eq_lineInt`
    (under RH, on `VSc ρ`).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingCont1
import ZetaGap.Paper1.S4ScalingCauchy2

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Z^{(2)} with regularised reciprocals -/

/-- The open set where (w+w')Z^{(2)}A^{(2)} is holomorphic in each variable. -/
def G2Sc (s w w' α β γ : ℂ) : Prop :=
  9 / 10 < s.re ∧ -(1 / 10) < w.re ∧ -(1 / 10) < w'.re ∧ (s - 1 - w).re < 1 / 5 ∧
    |α.re| < 1 / 10 ∧ |β.re| < 1 / 10 ∧ |γ.re| < 1 / 10 ∧ s - 1 + α ≠ 0 ∧ s - 1 + β ≠ 0 ∧
    s - 1 + γ ≠ 0 ∧ w - (s - 1) ≠ 0 ∧ w ≠ 0

/-- The quotient of regular parts: Z^{(2)} = Z₀^{(2)} R₂. -/
noncomputable def R2Sc (x w w' α β γ : ℂ) : ℂ :=
  zetaReg (1 + x + α) * zetaReg (1 + x + β) * zetaReg (1 + x + γ) * zetaReg (1 + w - x) *
    zetaReg (1 + w) * zetaReg (1 + w + w') /
  (zetaReg (1 + x) * zetaReg (1 + x + w') * zetaReg (1 + w + α) * zetaReg (1 + w + β) *
    zetaReg (1 + w + γ))

/-- (w+w')Z^{(2)}, divided by w + w', is Z^{(2)} where no reciprocal is taken at 1. -/
theorem Y2tSc_div_eq_Z2Eu {s w w' α β γ : ℂ} (hs : s ≠ 1) (hw' : s + w' ≠ 1)
    (hα : 1 + w + α ≠ 1) (hβ : 1 + w + β ≠ 1) (hγ : 1 + w + γ ≠ 1) (hww : w + w' ≠ 0) :
    Y2tSc (s - 1) w w' α β γ / (w + w') = Z2Eu s w w' α β γ := by
  unfold Y2tSc Z2Eu
  have e0 : (1 : ℂ) + (s - 1) = s := by ring
  have e5 : (1 : ℂ) + w + w' = 1 + (w + w') := by ring
  rw [e0, zetaInv_of_ne hs, zetaInv_of_ne hw', zetaInv_of_ne hα,
    zetaInv_of_ne hβ, zetaInv_of_ne hγ, e5]
  rw [show zetaReg (1 + (w + w')) = (w + w') * riemannZeta (1 + (w + w')) by
    rw [riemannZeta_one_add_eq hww]; field_simp]
  have hc := mul_inv_cancel₀ hww
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (riemannZeta (s + α) * riemannZeta (s + β) * riemannZeta (s + γ) *
    riemannZeta (1 + w - (s - 1)) * riemannZeta (1 + w) * riemannZeta (1 + (w + w')) *
    ((riemannZeta s)⁻¹ * (riemannZeta (s + w'))⁻¹ * (riemannZeta (1 + w + α))⁻¹ *
      (riemannZeta (1 + w + β))⁻¹ * (riemannZeta (1 + w + γ))⁻¹)) * hc

/-- (w+w')Z^{(2)}/(w + w') = Z₀^{(2)} R₂ (replacing ζ(1+z) by 1/z gives the model). -/
theorem Y2tSc_div_eq_Z0m2_mul {x w w' α β γ : ℂ} (h1 : x + α ≠ 0) (h2 : x + β ≠ 0)
    (h3 : x + γ ≠ 0) (h4 : w - x ≠ 0) (h5 : w ≠ 0) (h6 : w + w' ≠ 0) :
    Y2tSc x w w' α β γ / (w + w') = Z0m2 x w w' α β γ * R2Sc x w w' α β γ := by
  clear h6
  unfold Y2tSc Z0m2 R2Sc
  have a1 : (1 : ℂ) + x + α = 1 + (x + α) := by ring
  have a2 : (1 : ℂ) + x + β = 1 + (x + β) := by ring
  have a3 : (1 : ℂ) + x + γ = 1 + (x + γ) := by ring
  have a4 : (1 : ℂ) + w - x = 1 + (w - x) := by ring
  have a5 : (1 : ℂ) + w + α = 1 + (w + α) := by ring
  have a6 : (1 : ℂ) + w + β = 1 + (w + β) := by ring
  have a7 : (1 : ℂ) + w + γ = 1 + (w + γ) := by ring
  have a8 : (1 : ℂ) + x + w' = 1 + (x + w') := by ring
  rw [a1, a2, a3, a4, a5, a6, a7, a8, riemannZeta_one_add_eq h1, riemannZeta_one_add_eq h2,
    riemannZeta_one_add_eq h3, riemannZeta_one_add_eq h4, riemannZeta_one_add_eq h5,
    zetaInvReg_one_add, zetaInvReg_one_add, zetaInvReg_one_add, zetaInvReg_one_add,
    zetaInvReg_one_add]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ## Holomorphy of the integrand -/

/-- `G2Sc` along continuous curves defines an open set. -/
theorem isOpen_G2Sc_comp {s w w' α β γ : ℂ → ℂ} (hs : Continuous s) (hw : Continuous w)
    (hw' : Continuous w') (hα : Continuous α) (hβ : Continuous β) (hγ : Continuous γ) :
    IsOpen {z | G2Sc (s z) (w z) (w' z) (α z) (β z) (γ z)} := by
  unfold G2Sc
  refine (isOpen_lt continuous_const (continuous_re.comp hs)).inter
    ((isOpen_lt continuous_const (continuous_re.comp hw)).inter
    ((isOpen_lt continuous_const (continuous_re.comp hw')).inter
    ((isOpen_lt (continuous_re.comp ((hs.sub continuous_const).sub hw)) continuous_const).inter
    ((isOpen_lt (continuous_re.comp hα).abs continuous_const).inter
    ((isOpen_lt (continuous_re.comp hβ).abs continuous_const).inter
    ((isOpen_lt (continuous_re.comp hγ).abs continuous_const).inter
    ((isOpen_ne_fun ((hs.sub continuous_const).add hα) continuous_const).inter
    ((isOpen_ne_fun ((hs.sub continuous_const).add hβ) continuous_const).inter
    ((isOpen_ne_fun ((hs.sub continuous_const).add hγ) continuous_const).inter
    ((isOpen_ne_fun (hw.sub (hs.sub continuous_const)) continuous_const).inter
    (isOpen_ne_fun hw continuous_const)))))))))))

/-- Holomorphy of (w+w')Z^{(2)}A^{(2)} on an open set inside `G2Sc`. -/
private theorem scI2_differentiableOn_Y2A2 (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime)
    {U : Set ℂ} (hU : IsOpen U) {s w w' α β γ : ℂ → ℂ} (hs : DifferentiableOn ℂ s U)
    (hw : DifferentiableOn ℂ w U) (hw' : DifferentiableOn ℂ w' U)
    (hα : DifferentiableOn ℂ α U) (hβ : DifferentiableOn ℂ β U) (hγ : DifferentiableOn ℂ γ U)
    (hG : ∀ z ∈ U, G2Sc (s z) (w z) (w' z) (α z) (β z) (γ z)) :
    DifferentiableOn ℂ (fun z => Y2tSc (s z - 1) (w z) (w' z) (α z) (β z) (γ z) *
      A2Eu q (s z) (w z) (w' z) (α z) (β z) (γ z)) U := by
  have hA := differentiableOn_A2Eu hq hU hs hw hw' hα hβ hγ (fun z hz => by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, -⟩ := hG z hz
    exact ⟨⟨g1.le, g2.le, g4.le, g5.le, g6.le⟩, g3.le, g7.le⟩)
  intro z hz
  have hn := hU.mem_nhds hz
  have ds := (hs z hz).differentiableAt hn
  have dw := (hw z hz).differentiableAt hn
  have dw' := (hw' z hz).differentiableAt hn
  have dα := (hα z hz).differentiableAt hn
  have dβ := (hβ z hz).differentiableAt hn
  have dγ := (hγ z hz).differentiableAt hn
  obtain ⟨r1, r2, r3, -, r5, r6, r7, n1, n2, n3, n4, n5⟩ := hG z hz
  have ha := abs_lt.mp r5
  have hb := abs_lt.mp r6
  have hc := abs_lt.mp r7
  have zeta_at : ∀ (u : ℂ → ℂ), DifferentiableAt ℂ u z → u z ≠ 0 →
      DifferentiableAt ℂ (fun z => riemannZeta (1 + u z)) z := fun u hu hu0 =>
    (differentiableAt_riemannZeta (by simpa using hu0)).comp z
      ((differentiableAt_const _).add hu)
  have inv_at : ∀ (u : ℂ → ℂ), DifferentiableAt ℂ u z → -(1 / 2) < (u z).re →
      DifferentiableAt ℂ (fun z => zetaInvReg (1 + u z)) z := fun u hu hre =>
    (differentiableAt_zetaInvReg hZ (by simp; linarith)).comp z
      ((differentiableAt_const _).add hu)
  have f1 := zeta_at (fun z => s z - 1 + α z) ((ds.sub_const 1).add dα) n1
  have f2 := zeta_at (fun z => s z - 1 + β z) ((ds.sub_const 1).add dβ) n2
  have f3 := zeta_at (fun z => s z - 1 + γ z) ((ds.sub_const 1).add dγ) n3
  have f4 := zeta_at (fun z => w z - (s z - 1)) (dw.sub (ds.sub_const 1)) n4
  have f5 := zeta_at w dw n5
  have f6 : DifferentiableAt ℂ (fun z => zetaReg (1 + (w z + w' z))) z :=
    (differentiable_zetaReg _).comp z ((differentiableAt_const _).add (dw.add dw'))
  have g1 := inv_at (fun z => s z - 1) (ds.sub_const 1) (by simp; linarith)
  have g2 := inv_at (fun z => s z - 1 + w' z) ((ds.sub_const 1).add dw') (by simp; linarith)
  have g3 := inv_at (fun z => w z + α z) (dw.add dα) (by simp; linarith)
  have g4 := inv_at (fun z => w z + β z) (dw.add dβ) (by simp; linarith)
  have g5 := inv_at (fun z => w z + γ z) (dw.add dγ) (by simp; linarith)
  have hAz := (hA z hz).differentiableAt hn
  have e : (fun z => Y2tSc (s z - 1) (w z) (w' z) (α z) (β z) (γ z) *
      A2Eu q (s z) (w z) (w' z) (α z) (β z) (γ z)) =
      fun z => riemannZeta (1 + (s z - 1 + α z)) * riemannZeta (1 + (s z - 1 + β z)) *
        riemannZeta (1 + (s z - 1 + γ z)) * riemannZeta (1 + (w z - (s z - 1))) *
        riemannZeta (1 + w z) * zetaReg (1 + (w z + w' z)) *
        (zetaInvReg (1 + (s z - 1)) * zetaInvReg (1 + (s z - 1 + w' z)) *
          zetaInvReg (1 + (w z + α z)) * zetaInvReg (1 + (w z + β z)) *
          zetaInvReg (1 + (w z + γ z))) * A2Eu q (s z) (w z) (w' z) (α z) (β z) (γ z) := by
    funext z
    unfold Y2tSc
    ring_nf
  rw [e]
  exact ((((((f1.mul f2).mul f3).mul f4).mul f5).mul f6).mul
    ((((g1.mul g2).mul g3).mul g4).mul g5)).mul hAz |>.differentiableWithinAt

/-- Holomorphy of (w+w')Z^{(2)}A^{(2)} along entire curves at a point of `G2Sc`. -/
theorem differentiableAt_Y2A2Sc_comp (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime)
    {s w w' α β γ : ℂ → ℂ} (hs : Differentiable ℂ s) (hw : Differentiable ℂ w)
    (hw' : Differentiable ℂ w') (hα : Differentiable ℂ α) (hβ : Differentiable ℂ β)
    (hγ : Differentiable ℂ γ) {z₀ : ℂ}
    (hG : G2Sc (s z₀) (w z₀) (w' z₀) (α z₀) (β z₀) (γ z₀)) :
    DifferentiableAt ℂ (fun z => Y2tSc (s z - 1) (w z) (w' z) (α z) (β z) (γ z) *
      A2Eu q (s z) (w z) (w' z) (α z) (β z) (γ z)) z₀ := by
  set U := {z | G2Sc (s z) (w z) (w' z) (α z) (β z) (γ z)}
  have hU : IsOpen U := isOpen_G2Sc_comp hs.continuous hw.continuous hw'.continuous
    hα.continuous hβ.continuous hγ.continuous
  exact (scI2_differentiableOn_Y2A2 hZ hq hU hs.differentiableOn hw.differentiableOn
    hw'.differentiableOn hα.differentiableOn hβ.differentiableOn hγ.differentiableOn
    (fun z hz => hz)).differentiableAt (hU.mem_nhds hG)

/-! ## Bounds for the integrand -/

/-- A product of five nonnegative factors is monotone in each factor. -/
private theorem scI2_mul5_le {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℝ} (h0 : 0 ≤ a1) (h1 : a1 ≤ b1)
    (g0 : 0 ≤ a2) (g1 : a2 ≤ b2) (k0 : 0 ≤ a3) (k1 : a3 ≤ b3) (l0 : 0 ≤ a4) (l1 : a4 ≤ b4)
    (m0 : 0 ≤ a5) (m1 : a5 ≤ b5) : a1 * a2 * a3 * a4 * a5 ≤ b1 * b2 * b3 * b4 * b5 := by
  have hb1 : 0 ≤ b1 := h0.trans h1
  have hb2 : 0 ≤ b2 := g0.trans g1
  have hb3 : 0 ≤ b3 := k0.trans k1
  have hb4 : 0 ≤ b4 := l0.trans l1
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 g1 g0 hb1) k1 k0
    (mul_nonneg hb1 hb2)) l1 l0 (mul_nonneg (mul_nonneg hb1 hb2) hb3)) m1 m0
    (mul_nonneg (mul_nonneg (mul_nonneg hb1 hb2) hb3) hb4)

/-- The norm of (w+w')Z^{(2)}A^{(2)} as a product of norms. -/
private theorem scI2_norm_split (q : ℕ) (s w w' α β γ : ℂ) :
    ‖Y2tSc (s - 1) w w' α β γ * A2Eu q s w w' α β γ‖ =
      ‖riemannZeta (1 + (s - 1 + α))‖ * ‖riemannZeta (1 + (s - 1 + β))‖ *
        ‖riemannZeta (1 + (s - 1 + γ))‖ * ‖riemannZeta (1 + (w - (s - 1)))‖ *
        ‖riemannZeta (1 + w)‖ * ‖zetaReg (1 + w + w')‖ *
        (‖zetaInvReg (1 + (s - 1))‖ * ‖zetaInvReg (1 + (s - 1) + w')‖ *
          ‖zetaInvReg (1 + w + α)‖ * ‖zetaInvReg (1 + w + β)‖ * ‖zetaInvReg (1 + w + γ)‖) *
        ‖A2Eu q s w w' α β γ‖ := by
  have e1 : (1 : ℂ) + (s - 1) + α = 1 + (s - 1 + α) := by ring
  have e2 : (1 : ℂ) + (s - 1) + β = 1 + (s - 1 + β) := by ring
  have e3 : (1 : ℂ) + (s - 1) + γ = 1 + (s - 1 + γ) := by ring
  have e4 : (1 : ℂ) + w - (s - 1) = 1 + (w - (s - 1)) := by ring
  unfold Y2tSc
  rw [e1, e2, e3, e4]
  simp only [norm_mul]

/-- The master bound for (w+w')Z^{(2)}A^{(2)}: five zeta factors ≪ (1 + |u|⁻¹)T^{1/10}, five
    reciprocals ≪ T^{1/16}, the factor (w+w')ζ(1+w+w') = zetaReg(1+w+w') kept explicit. -/
theorem exists_norm_Y2A2Sc_le (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime →
    ∀ s w w' α β γ : ℂ, G2Sc s w w' α β γ →
      -(1 / 10) ≤ (s - 1 + α).re → -(1 / 10) ≤ (s - 1 + β).re → -(1 / 10) ≤ (s - 1 + γ).re →
      -(1 / 10) ≤ (w - (s - 1)).re → -(1 / 10) ≤ (w + α).re → -(1 / 10) ≤ (w + β).re →
      -(1 / 10) ≤ (w + γ).re → -(1 / 10) ≤ (s - 1 + w').re →
      ‖Y2tSc (s - 1) w w' α β γ * A2Eu q s w w' α β γ‖ ≤
        C * (1 + ‖s - 1 + α‖⁻¹) * (1 + ‖s - 1 + β‖⁻¹) * (1 + ‖s - 1 + γ‖⁻¹) *
          (1 + ‖w - (s - 1)‖⁻¹) * (1 + ‖w‖⁻¹) * ‖zetaReg (1 + w + w')‖ *
          (|s.im| + |w.im| + |w'.im| + |α.im| + |β.im| + |γ.im| + 3) ^ (13 / 16 : ℝ) := by
  obtain ⟨Cz, hCz, hz⟩ := exists_norm_zeta_one_add_leSc
  obtain ⟨Ci, hCi, hi⟩ := exists_norm_zetaInvReg_le hZ
  obtain ⟨B, hB⟩ := exists_norm_A2Eu_le
  refine ⟨Cz ^ 5 * Ci ^ 5 * max B 0, by positivity, ?_⟩
  intro q hq s w w' α β γ hG r1 r2 r3 r4 r6 r7 r8 r9
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, h1, h2, h3, h4, h5⟩ := hG
  set T := |s.im| + |w.im| + |w'.im| + |α.im| + |β.im| + |γ.im| + 3 with hT
  have aS := abs_nonneg s.im
  have aW := abs_nonneg w.im
  have aW' := abs_nonneg w'.im
  have aA := abs_nonneg α.im
  have aB := abs_nonneg β.im
  have aC := abs_nonneg γ.im
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have hR : InR2Eu s w w' α β γ := ⟨⟨g1.le, g2.le, g4.le, g5.le, g6.le⟩, g3.le, g7.le⟩
  have hA : ‖A2Eu q s w w' α β γ‖ ≤ max B 0 := (hB q hq s w w' α β γ hR).trans (le_max_left _ _)
  have im1 : |(s - 1 + α).im| ≤ |s.im| + |α.im| := by simpa using abs_add_le s.im α.im
  have im2 : |(s - 1 + β).im| ≤ |s.im| + |β.im| := by simpa using abs_add_le s.im β.im
  have im3 : |(s - 1 + γ).im| ≤ |s.im| + |γ.im| := by simpa using abs_add_le s.im γ.im
  have im4 : |(w - (s - 1)).im| ≤ |w.im| + |s.im| := by simpa using abs_sub w.im s.im
  have im6 : |(1 + (s - 1) + w').im| ≤ |s.im| + |w'.im| := by simpa using abs_add_le s.im w'.im
  have im7 : |(1 + w + α).im| ≤ |w.im| + |α.im| := by simpa using abs_add_le w.im α.im
  have im8 : |(1 + w + β).im| ≤ |w.im| + |β.im| := by simpa using abs_add_le w.im β.im
  have im9 : |(1 + w + γ).im| ≤ |w.im| + |γ.im| := by simpa using abs_add_le w.im γ.im
  have tz : ∀ u : ℂ, |u.im| ≤ T - 3 → (|u.im| + 3) ^ (1 / 10 : ℝ) ≤ T ^ (1 / 10 : ℝ) :=
    fun u hu => Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have ti : ∀ u : ℂ, |u.im| ≤ T - 3 → (|u.im| + 3) ^ (1 / 16 : ℝ) ≤ T ^ (1 / 16 : ℝ) :=
    fun u hu => Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hz' : ∀ u : ℂ, u ≠ 0 → -(1 / 10) ≤ u.re → |u.im| ≤ T - 3 →
      ‖riemannZeta (1 + u)‖ ≤ Cz * (1 + ‖u‖⁻¹) * T ^ (1 / 10 : ℝ) := fun u hu hre him =>
    (hz u hu hre).trans (mul_le_mul_of_nonneg_left (tz u him) (by positivity))
  have hi' : ∀ z : ℂ, 9 / 10 ≤ z.re → |z.im| ≤ T - 3 →
      ‖zetaInvReg z‖ ≤ Ci * T ^ (1 / 16 : ℝ) := fun z hre him =>
    (hi z hre).trans (mul_le_mul_of_nonneg_left (ti z him) hCi)
  have f1 := hz' (s - 1 + α) h1 r1 (by linarith)
  have f2 := hz' (s - 1 + β) h2 r2 (by linarith)
  have f3 := hz' (s - 1 + γ) h3 r3 (by linarith)
  have f4 := hz' (w - (s - 1)) h4 r4 (by linarith)
  have f5 := hz' w h5 g2.le (by linarith)
  have k1 := hi' (1 + (s - 1)) (by simp; linarith) (by simp; linarith)
  have k2 := hi' (1 + (s - 1) + w') (by simp at r9 ⊢; linarith) (by linarith)
  have k3 := hi' (1 + w + α) (by simp at r6 ⊢; linarith) (by linarith)
  have k4 := hi' (1 + w + β) (by simp at r7 ⊢; linarith) (by linarith)
  have k5 := hi' (1 + w + γ) (by simp at r8 ⊢; linarith) (by linarith)
  have hsplit := scI2_norm_split q s w w' α β γ
  have hT0 : (0 : ℝ) < T := by linarith
  have hpow : T ^ (13 / 16 : ℝ) = T ^ (1 / 10 : ℝ) * T ^ (1 / 10 : ℝ) * T ^ (1 / 10 : ℝ) *
      T ^ (1 / 10 : ℝ) * T ^ (1 / 10 : ℝ) * (T ^ (1 / 16 : ℝ) * T ^ (1 / 16 : ℝ) *
        T ^ (1 / 16 : ℝ) * T ^ (1 / 16 : ℝ) * T ^ (1 / 16 : ℝ)) := by
    simp only [← Real.rpow_add hT0]
    norm_num
  rw [hsplit, hpow]
  have n1 := norm_nonneg (riemannZeta (1 + (s - 1 + α)))
  have n2 := norm_nonneg (riemannZeta (1 + (s - 1 + β)))
  have n3 := norm_nonneg (riemannZeta (1 + (s - 1 + γ)))
  have n4 := norm_nonneg (riemannZeta (1 + (w - (s - 1))))
  have n5 := norm_nonneg (riemannZeta (1 + w))
  have n6 := norm_nonneg (zetaReg (1 + w + w'))
  have m1 := norm_nonneg (zetaInvReg (1 + (s - 1)))
  have m2 := norm_nonneg (zetaInvReg (1 + (s - 1) + w'))
  have m3 := norm_nonneg (zetaInvReg (1 + w + α))
  have m4 := norm_nonneg (zetaInvReg (1 + w + β))
  have m5 := norm_nonneg (zetaInvReg (1 + w + γ))
  have nA := norm_nonneg (A2Eu q s w w' α β γ)
  have hT10 : 0 ≤ T ^ (1 / 10 : ℝ) := by positivity
  have hT16 : 0 ≤ T ^ (1 / 16 : ℝ) := by positivity
  have hP1 : ‖riemannZeta (1 + (s - 1 + α))‖ * ‖riemannZeta (1 + (s - 1 + β))‖ *
        ‖riemannZeta (1 + (s - 1 + γ))‖ * ‖riemannZeta (1 + (w - (s - 1)))‖ *
        ‖riemannZeta (1 + w)‖ ≤
      (Cz * (1 + ‖s - 1 + α‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖s - 1 + β‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖s - 1 + γ‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖w - (s - 1)‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖w‖⁻¹) * T ^ (1 / 10 : ℝ)) := by
    exact scI2_mul5_le n1 f1 n2 f2 n3 f3 n4 f4 n5 f5
  have hc : 0 ≤ Ci * T ^ (1 / 16 : ℝ) := by positivity
  have hP2 : ‖zetaInvReg (1 + (s - 1))‖ * ‖zetaInvReg (1 + (s - 1) + w')‖ *
        ‖zetaInvReg (1 + w + α)‖ * ‖zetaInvReg (1 + w + β)‖ * ‖zetaInvReg (1 + w + γ)‖ ≤
      (Ci * T ^ (1 / 16 : ℝ)) * (Ci * T ^ (1 / 16 : ℝ)) * (Ci * T ^ (1 / 16 : ℝ)) *
        (Ci * T ^ (1 / 16 : ℝ)) * (Ci * T ^ (1 / 16 : ℝ)) :=
    scI2_mul5_le m1 k1 m2 k2 m3 k3 m4 k4 m5 k5
  have hQ1 : 0 ≤ (Cz * (1 + ‖s - 1 + α‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖s - 1 + β‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖s - 1 + γ‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖w - (s - 1)‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖w‖⁻¹) * T ^ (1 / 10 : ℝ)) := by positivity
  have hQ2 : 0 ≤ (Ci * T ^ (1 / 16 : ℝ)) * (Ci * T ^ (1 / 16 : ℝ)) * (Ci * T ^ (1 / 16 : ℝ)) *
        (Ci * T ^ (1 / 16 : ℝ)) * (Ci * T ^ (1 / 16 : ℝ)) := by positivity
  have hp2 : 0 ≤ ‖zetaInvReg (1 + (s - 1))‖ * ‖zetaInvReg (1 + (s - 1) + w')‖ *
        ‖zetaInvReg (1 + w + α)‖ * ‖zetaInvReg (1 + w + β)‖ * ‖zetaInvReg (1 + w + γ)‖ := by
    positivity
  have hp1 : 0 ≤ ‖riemannZeta (1 + (s - 1 + α))‖ * ‖riemannZeta (1 + (s - 1 + β))‖ *
        ‖riemannZeta (1 + (s - 1 + γ))‖ * ‖riemannZeta (1 + (w - (s - 1)))‖ *
        ‖riemannZeta (1 + w)‖ := by positivity
  calc _ ≤ (Cz * (1 + ‖s - 1 + α‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖s - 1 + β‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖s - 1 + γ‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖w - (s - 1)‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖w‖⁻¹) * T ^ (1 / 10 : ℝ)) * ‖zetaReg (1 + w + w')‖ *
        ((Ci * T ^ (1 / 16 : ℝ)) * (Ci * T ^ (1 / 16 : ℝ)) * (Ci * T ^ (1 / 16 : ℝ)) *
          (Ci * T ^ (1 / 16 : ℝ)) * (Ci * T ^ (1 / 16 : ℝ))) * max B 0 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hP1 n6) hP2 hp2
          (mul_nonneg hQ1 n6)) hA nA (mul_nonneg (mul_nonneg hQ1 n6) hQ2)
    _ = _ := by ring

/-- |(z−1)ζ(z)| as |u| |ζ(1+u)|: for u with Re u ≥ −1/10,
    |zetaReg(1+u)| ≤ C (1 + |u|) (|Im u| + 3)^{1/10}. -/
theorem exists_norm_zetaReg_one_add_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, -(1 / 10) ≤ u.re →
    ‖zetaReg (1 + u)‖ ≤ C * (1 + ‖u‖) * (|u.im| + 3) ^ (1 / 10 : ℝ) := by
  obtain ⟨C1, hC1, h1⟩ := exists_norm_zetaReg_le
  obtain ⟨C2, h2⟩ := (isCompact_closedBall (1 : ℂ) (1 / 80)).exists_bound_of_continuousOn
    differentiable_zetaReg.continuous.continuousOn
  refine ⟨C1 + max C2 0, by positivity, fun u hu => ?_⟩
  have hT : 1 ≤ (|u.im| + 3) ^ (1 / 10 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg u.im]) (by norm_num)
  have hn := norm_nonneg u
  have hC2 : 0 ≤ max C2 0 := le_max_right _ _
  have him : (1 + u).im = u.im := by simp
  rcases lt_or_ge ‖u‖ (1 / 80) with hs | hs
  · have hm : 1 + u ∈ Metric.closedBall (1 : ℂ) (1 / 80) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hs.le
    calc ‖zetaReg (1 + u)‖ ≤ max C2 0 := (h2 _ hm).trans (le_max_left _ _)
      _ ≤ (C1 + max C2 0) * (1 + ‖u‖) * 1 := by nlinarith
      _ ≤ _ := by gcongr
  · have := h1 (1 + u) (by simp; linarith) (by rw [add_sub_cancel_left]; exact hs)
    rw [add_sub_cancel_left, him] at this
    refine this.trans ?_
    have hp : 0 ≤ (|u.im| + 3) ^ (1 / 10 : ℝ) := by positivity
    gcongr
    · linarith
    · linarith

/-! ## Three-level Cauchy integrals in a parameter -/

/-- Three-level iterated Cauchy integrals in a parameter (inner α, then β, outer γ). -/
theorem norm_ccSc3_le {ρ : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ → ℂ → ℂ} {M : ℝ}
    (hb : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, ‖F α β γ‖ ≤ M) :
    ‖ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => F α β γ)))‖ ≤ M / ρ / ρ / ρ :=
  norm_ccSc_le hρ fun γ hγ => norm_ccSc_le hρ fun β hβ => norm_ccSc_le hρ fun α hα =>
    hb α hα β hβ γ hγ

/-- Holomorphy in a parameter of a three-level iterated Cauchy integral. -/
theorem scI2_differentiableOn_ccSc3 {U : Set ℂ} (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ)
    {F : ℂ → ℂ → ℂ → ℂ → ℂ} {M : ℝ}
    (hd : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun z => F z α β γ) U)
    (hcα : ∀ z ∈ U, ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun α => F z α β γ) (Metric.sphere 0 ρ))
    (hcβ : ∀ z ∈ U, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun β => F z α β γ) (Metric.sphere 0 ρ))
    (hcγ : ∀ z ∈ U, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun γ => F z α β γ) (Metric.sphere 0 ρ))
    (hb : ∀ z ∈ U, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, ‖F z α β γ‖ ≤ M) :
    DifferentiableOn ℂ
      (fun z => ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => F z α β γ)))) U := by
  refine differentiableOn_ccSc_paramSc
    (F := fun z γ => ccSc ρ (fun β => ccSc ρ (fun α => F z α β γ))) hU hρ
    (B := M / ρ / ρ) (fun γ hγ => ?_) (fun z hz => ?_) (fun z hz γ hγ => ?_)
  · exact differentiableOn_ccSc2 (F := fun z α β => F z α β γ) hU hρ
      (fun α hα β hβ => hd α hα β hβ γ hγ) (fun z hz β hβ => hcα z hz β hβ γ hγ)
      (fun z hz α hα => hcβ z hz α hα γ hγ) (fun z hz α hα β hβ => hb z hz α hα β hβ γ hγ)
  · exact continuousOn_ccSc2 (S := Metric.sphere 0 ρ) (F := fun γ α β => F z α β γ) hρ
      (fun α hα β hβ => hcγ z hz α hα β hβ) (fun γ hγ β hβ => hcα z hz β hβ γ hγ)
      (fun γ hγ α hα => hcβ z hz α hα γ hγ) (fun γ hγ α hα β hβ => hb z hz α hα β hβ γ hγ)
  · exact norm_ccSc2_le hρ fun α hα β hβ => hb z hz α hα β hβ γ hγ

/-- Continuity in a parameter of a three-level iterated Cauchy integral. -/
theorem scI2_continuousOn_ccSc3 {S : Set ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {F : ℂ → ℂ → ℂ → ℂ → ℂ} {M : ℝ}
    (hc : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, ContinuousOn (fun z => F z α β γ) S)
    (hcα : ∀ z ∈ S, ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun α => F z α β γ) (Metric.sphere 0 ρ))
    (hcβ : ∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun β => F z α β γ) (Metric.sphere 0 ρ))
    (hcγ : ∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun γ => F z α β γ) (Metric.sphere 0 ρ))
    (hb : ∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, ‖F z α β γ‖ ≤ M) :
    ContinuousOn
      (fun z => ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => F z α β γ)))) S := by
  refine continuousOn_ccSc_paramSc
    (F := fun z γ => ccSc ρ (fun β => ccSc ρ (fun α => F z α β γ))) hρ
    (B := M / ρ / ρ) (fun γ hγ => ?_) (fun z hz => ?_) (fun z hz γ hγ => ?_)
  · exact continuousOn_ccSc2 (F := fun z α β => F z α β γ) hρ
      (fun α hα β hβ => hc α hα β hβ γ hγ) (fun z hz β hβ => hcα z hz β hβ γ hγ)
      (fun z hz α hα => hcβ z hz α hα γ hγ) (fun z hz α hα β hβ => hb z hz α hα β hβ γ hγ)
  · exact continuousOn_ccSc2 (S := Metric.sphere 0 ρ) (F := fun γ α β => F z α β γ) hρ
      (fun α hα β hβ => hcγ z hz α hα β hβ) (fun γ hγ β hβ => hcα z hz β hβ γ hγ)
      (fun γ hγ α hα => hcβ z hz α hα γ hγ) (fun γ hγ α hα β hβ => hb z hz α hα β hβ γ hγ)
  · exact norm_ccSc2_le hρ fun α hα β hβ => hb z hz α hα β hβ γ hγ

/-! ## Regularity of Ψ₂ -/

/-- Separate regularity of the integrand on `G2Sc` along curves s(z), w(z), w'(z). -/
private theorem scI2_regular (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {ρ : ℝ}
    {s w w' : ℂ → ℂ} (hs : Differentiable ℂ s) (hw : Differentiable ℂ w)
    (hw' : Differentiable ℂ w') {S : Set ℂ}
    (hG : ∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, G2Sc (s z) (w z) (w' z) α β γ) :
    (∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, ∀ z ∈ S, DifferentiableAt ℂ (fun z =>
        Y2tSc (s z - 1) (w z) (w' z) α β γ * A2Eu q (s z) (w z) (w' z) α β γ) z) ∧
    (∀ z ∈ S, ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, ContinuousOn
      (fun α => Y2tSc (s z - 1) (w z) (w' z) α β γ * A2Eu q (s z) (w z) (w' z) α β γ)
      (Metric.sphere 0 ρ)) ∧
    (∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, ContinuousOn
      (fun β => Y2tSc (s z - 1) (w z) (w' z) α β γ * A2Eu q (s z) (w z) (w' z) α β γ)
      (Metric.sphere 0 ρ)) ∧
    (∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ContinuousOn
      (fun γ => Y2tSc (s z - 1) (w z) (w' z) α β γ * A2Eu q (s z) (w z) (w' z) α β γ)
      (Metric.sphere 0 ρ)) := by
  refine ⟨fun α hα β hβ γ hγ z hz => ?_, fun z hz β hβ γ hγ => ?_, fun z hz α hα γ hγ => ?_,
    fun z hz α hα β hβ => ?_⟩
  · exact differentiableAt_Y2A2Sc_comp hZ hq hs hw hw' (differentiable_const α)
      (differentiable_const β) (differentiable_const γ) (hG z hz α hα β hβ γ hγ)
  · intro α hα
    exact (differentiableAt_Y2A2Sc_comp hZ hq (differentiable_const (s z))
      (differentiable_const (w z)) (differentiable_const (w' z)) differentiable_id
      (differentiable_const β) (differentiable_const γ)
      (hG z hz α hα β hβ γ hγ)).continuousAt.continuousWithinAt
  · intro β hβ
    exact (differentiableAt_Y2A2Sc_comp hZ hq (differentiable_const (s z))
      (differentiable_const (w z)) (differentiable_const (w' z)) (differentiable_const α)
      differentiable_id (differentiable_const γ)
      (hG z hz α hα β hβ γ hγ)).continuousAt.continuousWithinAt
  · intro γ hγ
    exact (differentiableAt_Y2A2Sc_comp hZ hq (differentiable_const (s z))
      (differentiable_const (w z)) (differentiable_const (w' z)) (differentiable_const α)
      (differentiable_const β) differentiable_id
      (hG z hz α hα β hβ γ hγ)).continuousAt.continuousWithinAt

/-- Holomorphy of Ψ₂ along curves s(z), w(z), w'(z), given a bound for the integrand. -/
theorem differentiableOn_Psi2Sc_comp (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {ρ : ℝ}
    (hρ : 0 < ρ) {s w w' : ℂ → ℂ} (hs : Differentiable ℂ s) (hw : Differentiable ℂ w)
    (hw' : Differentiable ℂ w') {U : Set ℂ} (hU : IsOpen U)
    (hG : ∀ z ∈ U, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, G2Sc (s z) (w z) (w' z) α β γ) {M : ℝ}
    (hb : ∀ z ∈ U, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ‖Y2tSc (s z - 1) (w z) (w' z) α β γ * A2Eu q (s z) (w z) (w' z) α β γ‖ ≤ M) :
    DifferentiableOn ℂ (fun z => Psi2Sc q ρ (s z) (w z) (w' z)) U := by
  obtain ⟨hd, hcα, hcβ, hcγ⟩ := scI2_regular hZ hq hs hw hw' hG
  exact scI2_differentiableOn_ccSc3 (F := fun z α β γ => Y2tSc (s z - 1) (w z) (w' z) α β γ *
    A2Eu q (s z) (w z) (w' z) α β γ) hU hρ
    (fun α hα β hβ γ hγ z hz => (hd α hα β hβ γ hγ z hz).differentiableWithinAt)
    hcα hcβ hcγ hb

/-- Continuity of Ψ₂ along curves, given a bound for the integrand. -/
theorem continuousOn_Psi2Sc_comp (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {ρ : ℝ}
    (hρ : 0 < ρ) {s w w' : ℂ → ℂ} (hs : Differentiable ℂ s) (hw : Differentiable ℂ w)
    (hw' : Differentiable ℂ w') {S : Set ℂ}
    (hG : ∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, G2Sc (s z) (w z) (w' z) α β γ) {M : ℝ}
    (hb : ∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ‖Y2tSc (s z - 1) (w z) (w' z) α β γ * A2Eu q (s z) (w z) (w' z) α β γ‖ ≤ M) :
    ContinuousOn (fun z => Psi2Sc q ρ (s z) (w z) (w' z)) S := by
  obtain ⟨hd, hcα, hcβ, hcγ⟩ := scI2_regular hZ hq hs hw hw' hG
  exact scI2_continuousOn_ccSc3 (F := fun z α β γ => Y2tSc (s z - 1) (w z) (w' z) α β γ *
    A2Eu q (s z) (w z) (w' z) α β γ) hρ
    (fun α hα β hβ γ hγ z hz => (hd α hα β hβ γ hγ z hz).continuousAt.continuousWithinAt)
    hcα hcβ hcγ hb

/-- Bound for Ψ₂ from a bound of the integrand on the torus. -/
theorem norm_Psi2Sc_le {q : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {s w w' : ℂ} {M : ℝ}
    (hb : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, ‖Y2tSc (s - 1) w w' α β γ * A2Eu q s w w' α β γ‖ ≤ M) :
    ‖Psi2Sc q ρ s w w'‖ ≤ M / ρ / ρ / ρ :=
  norm_ccSc3_le (F := fun α β γ => Y2tSc (s - 1) w w' α β γ * A2Eu q s w w' α β γ) hρ hb

/-! ## (eq:D2int) on the strip 6/5 ≤ Re s ≤ 3/2 -/

/-- 𝒟₂ built from the continuation D2c equals 𝒟₂ built from the series on Re s > 1 (y < q). -/
theorem calD_D2c_eq_Dser {θ : ℝ} {P : Polynomial ℝ} {q : ℕ} (hq : q.Prime)
    (hyq : ylen θ q < q) {s : ℂ} (hs : 1 < s.re) :
    calD θ P q (D2c θ P q) s = calD θ P q (Dser (cplxAF (a2 θ P q))) s := by
  unfold calD
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
  split_ifs with hc
  · have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hl0 : 0 < l := (Finset.mem_Icc.mp hl).1
    have hlq : l < q := by
      have h1 : (l : ℝ) ≤ ylen θ q :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hl).2).trans (Nat.floor_le (ylen_nonneg θ q))
      exact_mod_cast h1.trans_lt hyq
    have hcop : Nat.Coprime l (k * q) :=
      Nat.Coprime.mul_right hc.2.2.2.symm (Nat.coprime_of_lt_prime hl0.ne' hlq hq).symm
    have : NeZero (k * q) := ⟨(Nat.mul_pos hk0 hq.pos).ne'⟩
    rw [Dser_a2_eq θ P q hl0 hc.2.2.1 hcop hs]
  · rfl

/-- **(eq:D2int) on 6/5 ≤ Re s ≤ 3/2.** -/
theorem calD_D2c_eq_lineInt_strip {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime)
    (hyq : ylen θ q < q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 20) {s : ℂ} (h1 : 6 / 5 ≤ s.re) (h2 : s.re ≤ 3 / 2) :
    calD θ P q (D2c θ P q) s = lineInt (fun w => perronKerS4 θ (Lq q) P w *
      lineInt (fun w' => perronKerS4 θ (Lq q) P w' * Phi2Sc q ρ s w w') 1) 1 := by
  obtain ⟨Ca, hCa⟩ := exists_norm_a2_le θ P q
  rw [calD_D2c_eq_Dser hq hyq (by linarith), calD_Dser_eq_lineInt hθ hq hP0 hCa h1 h2]
  unfold lineInt
  congr 1
  congr 1
  funext t
  set w : ℂ := (1 : ℝ) + t * I
  have hw : w.re = 1 := by simp [w]
  show perronKerS4 θ (Lq q) P w * GfEu (cplxAF (a2 θ P q)) q s w =
    perronKerS4 θ (Lq q) P w * ((2 * Real.pi)⁻¹ * ∫ t' : ℝ,
      perronKerS4 θ (Lq q) P ((1 : ℝ) + t' * I) * Phi2Sc q ρ s w ((1 : ℝ) + t' * I))
  congr 1
  rw [GfEu_a2_eq_lineInt_ccSc hθ hq hP0 hρ hρ1 h1 h2 hw]
  unfold lineInt
  congr 1
  congr 1
  funext t'
  set w' : ℂ := (1 : ℝ) + t' * I
  have hw' : w'.re = 1 := by simp [w']
  beta_reduce
  congr 1
  have hs1 : s ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  have hsw' : s + w' ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp only [add_re, one_re, hw'] at this; linarith
  have hww : w + w' ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp only [add_re, zero_re, hw, hw'] at this
    norm_num at this
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, |z.re| ≤ 1 / 10 := fun z hz =>
    (abs_re_le_norm z).trans (by rw [mem_sphere_zero_iff_norm.mp hz]; linarith)
  have hne : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, 1 + w + z ≠ 1 := by
    intro z hz h; have := congrArg Complex.re h; simp only [add_re, one_re, hw] at this
    linarith [(abs_le.mp (hsph z hz)).1]
  have hsw : (s - 1 - w).re < 0 := by simp only [sub_re, one_re, hw]; linarith
  unfold Phi2Sc Psi2Sc
  rw [div_eq_inv_mul, ← ccSc_const_mul]
  refine ccSc_congr hρ.le fun γ hγ => ?_
  rw [← ccSc_const_mul]
  refine ccSc_congr hρ.le fun β hβ => ?_
  rw [← ccSc_const_mul]
  refine ccSc_congr hρ.le fun α hα => ?_
  rw [GfEu_f2_eq hq h1 hsw (by rw [hw']; norm_num) (hsph α hα) (hsph β hβ) (hsph γ hγ),
    ← Y2tSc_div_eq_Z2Eu hs1 hsw' (hne α hα) (hne β hβ) (hne γ hγ) hww]
  ring

/-! ## Bounds and regularity near Re w = Re w' = 1 -/

/-- The integrand bound used for the continuation: for 19/20 < Re z < 3/2, |z − 1| ≥ ρ + δ,
    Re w, Re w' ≥ 7/8 and α, β, γ on the circle of radius ρ < 1/40, the point lies in `G2Sc` and
    |(w+w')Z^{(2)}A^{(2)}| ≤ C (1 + δ⁻¹)³ |w + w'| (|Im w| + A)^{13/16} (|Im w'| + A)^{13/16}
    whenever |Im z| + 3ρ + 3 ≤ A. -/
private theorem scI2_key (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime →
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 40 → ∀ δ : ℝ, 0 < δ → ∀ A : ℝ, ∀ z w w' α β γ : ℂ,
      19 / 20 < z.re → z.re < 3 / 2 → ρ + δ ≤ ‖z - 1‖ → |z.im| + 3 * ρ + 3 ≤ A →
      7 / 8 ≤ w.re → 7 / 8 ≤ w'.re → ‖α‖ = ρ → ‖β‖ = ρ → ‖γ‖ = ρ →
      G2Sc z w w' α β γ ∧
      ‖Y2tSc (z - 1) w w' α β γ * A2Eu q z w w' α β γ‖ ≤
        C * (1 + δ⁻¹) ^ 3 * ‖w + w'‖ *
          ((|w.im| + A) ^ (13 / 16 : ℝ) * (|w'.im| + A) ^ (13 / 16 : ℝ)) := by
  obtain ⟨Cm, hCm, hM⟩ := exists_norm_Y2A2Sc_le hZ
  obtain ⟨Cz, hCz, hz⟩ := exists_norm_zeta_le_of_one_add_le_re (δ := 1) one_pos
  refine ⟨Cm * (1 + (3 / 8 : ℝ)⁻¹) * (1 + (7 / 8 : ℝ)⁻¹) * Cz, by positivity, ?_⟩
  intro q hq ρ hρ hρ1 δ hδ A z w w' α β γ hz1 hz2 hz3 hA hw hw' hα hβ hγ
  have aα := abs_re_le_norm α
  have aβ := abs_re_le_norm β
  have aγ := abs_re_le_norm γ
  have iα := abs_im_le_norm α
  have iβ := abs_im_le_norm β
  have iγ := abs_im_le_norm γ
  rw [hα] at aα iα
  rw [hβ] at aβ iβ
  rw [hγ] at aγ iγ
  have ra := abs_le.mp aα
  have rb := abs_le.mp aβ
  have rc := abs_le.mp aγ
  have e1 : ∀ u : ℂ, ‖u‖ = ρ → δ ≤ ‖z - 1 + u‖ := fun u hu => by
    have := norm_sub_norm_le (z - 1) (-u); rw [norm_neg, sub_neg_eq_add] at this; linarith
  have ne1 : ∀ u : ℂ, ‖u‖ = ρ → z - 1 + u ≠ 0 := fun u hu h => by
    have := e1 u hu; rw [h, norm_zero] at this; linarith
  have e3 : 3 / 8 ≤ ‖w - (z - 1)‖ := by
    have := re_le_norm (w - (z - 1)); simp only [sub_re, one_re] at this; linarith
  have e4 : 7 / 8 ≤ ‖w‖ := (by linarith : (7 / 8 : ℝ) ≤ w.re).trans (re_le_norm w)
  have hG : G2Sc z w w' α β γ := by
    refine ⟨by linarith, by linarith, by linarith, by simp only [sub_re, one_re]; linarith,
      by linarith, by linarith, by linarith, ne1 α hα, ne1 β hβ, ne1 γ hγ, fun h => ?_,
      fun h => ?_⟩
    · rw [h, norm_zero] at e3; linarith
    · rw [h, norm_zero] at e4; linarith
  refine ⟨hG, ?_⟩
  have hb := hM q hq z w w' α β γ hG (by simp only [add_re, sub_re, one_re]; linarith)
    (by simp only [add_re, sub_re, one_re]; linarith)
    (by simp only [add_re, sub_re, one_re]; linarith)
    (by simp only [sub_re, one_re]; linarith) (by simp only [add_re]; linarith)
    (by simp only [add_re]; linarith) (by simp only [add_re]; linarith)
    (by simp only [add_re, sub_re, one_re]; linarith)
  have hww : w + w' ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp only [add_re, zero_re] at this; linarith
  have hzr : ‖zetaReg (1 + w + w')‖ ≤ ‖w + w'‖ * Cz := by
    have e : zetaReg (1 + w + w') = (w + w') * riemannZeta (1 + (w + w')) := by
      rw [riemannZeta_one_add_eq hww, show (1 : ℂ) + w + w' = 1 + (w + w') by ring]
      field_simp
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_left (hz _ (by simp only [add_re, one_re]; linarith)).1
      (norm_nonneg _)
  have i1 : 1 + ‖z - 1 + α‖⁻¹ ≤ 1 + δ⁻¹ := by gcongr; exact e1 α hα
  have i2 : 1 + ‖z - 1 + β‖⁻¹ ≤ 1 + δ⁻¹ := by gcongr; exact e1 β hβ
  have i3 : 1 + ‖z - 1 + γ‖⁻¹ ≤ 1 + δ⁻¹ := by gcongr; exact e1 γ hγ
  have i4 : 1 + ‖w - (z - 1)‖⁻¹ ≤ 1 + (3 / 8 : ℝ)⁻¹ := by gcongr
  have i5 : 1 + ‖w‖⁻¹ ≤ 1 + (7 / 8 : ℝ)⁻¹ := by gcongr
  have hA1 : 1 ≤ A := by linarith [abs_nonneg z.im]
  have hT : (|z.im| + |w.im| + |w'.im| + |α.im| + |β.im| + |γ.im| + 3) ^ (13 / 16 : ℝ) ≤
      (|w.im| + A) ^ (13 / 16 : ℝ) * (|w'.im| + A) ^ (13 / 16 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    nlinarith [abs_nonneg w.im, abs_nonneg w'.im, abs_nonneg z.im,
      mul_nonneg (abs_nonneg w.im) (abs_nonneg w'.im)]
  have p1 : 0 ≤ 1 + ‖z - 1 + α‖⁻¹ := by positivity
  have p2 : 0 ≤ 1 + ‖z - 1 + β‖⁻¹ := by positivity
  have p3 : 0 ≤ 1 + ‖z - 1 + γ‖⁻¹ := by positivity
  have p4 : 0 ≤ 1 + ‖w - (z - 1)‖⁻¹ := by positivity
  have p5 : 0 ≤ 1 + ‖w‖⁻¹ := by positivity
  have hprod := scI2_mul5_le p1 i1 p2 i2 p3 i3 p4 i4 p5 i5
  have hT0 : 0 ≤ (|z.im| + |w.im| + |w'.im| + |α.im| + |β.im| + |γ.im| + 3) ^ (13 / 16 : ℝ) := by
    positivity
  have hq0 : 0 ≤ (1 + ‖z - 1 + α‖⁻¹) * (1 + ‖z - 1 + β‖⁻¹) * (1 + ‖z - 1 + γ‖⁻¹) *
      (1 + ‖w - (z - 1)‖⁻¹) * (1 + ‖w‖⁻¹) := by positivity
  have hQ0 : 0 ≤ (1 + δ⁻¹) * (1 + δ⁻¹) * (1 + δ⁻¹) * (1 + (3 / 8 : ℝ)⁻¹) * (1 + (7 / 8 : ℝ)⁻¹) := by
    positivity
  have hwn := norm_nonneg (w + w')
  calc _ ≤ Cm * ((1 + ‖z - 1 + α‖⁻¹) * (1 + ‖z - 1 + β‖⁻¹) * (1 + ‖z - 1 + γ‖⁻¹) *
        (1 + ‖w - (z - 1)‖⁻¹) * (1 + ‖w‖⁻¹)) * ‖zetaReg (1 + w + w')‖ *
        (|z.im| + |w.im| + |w'.im| + |α.im| + |β.im| + |γ.im| + 3) ^ (13 / 16 : ℝ) := by
        refine hb.trans (le_of_eq ?_); ring
    _ ≤ Cm * ((1 + δ⁻¹) * (1 + δ⁻¹) * (1 + δ⁻¹) * (1 + (3 / 8 : ℝ)⁻¹) * (1 + (7 / 8 : ℝ)⁻¹)) *
        (‖w + w'‖ * Cz) *
        ((|w.im| + A) ^ (13 / 16 : ℝ) * (|w'.im| + A) ^ (13 / 16 : ℝ)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hprod hCm) hzr (norm_nonneg _)
          (mul_nonneg hCm hQ0)) hT hT0 (mul_nonneg (mul_nonneg hCm hQ0) (mul_nonneg hwn hCz))
    _ = _ := by ring

/-- Holomorphy of Φ₂ in s on an open set of good points, for fixed w, w' with Re ≥ 7/8. -/
private theorem scI2_differentiableOn_Phi2 (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1 / 40) {δ A : ℝ} (hδ : 0 < δ) {U : Set ℂ} (hU : IsOpen U)
    (hUz : ∀ z ∈ U, 19 / 20 < z.re ∧ z.re < 3 / 2 ∧ ρ + δ ≤ ‖z - 1‖ ∧ |z.im| + 3 * ρ + 3 ≤ A)
    {w w' : ℂ} (hw : 7 / 8 ≤ w.re) (hw' : 7 / 8 ≤ w'.re) :
    DifferentiableOn ℂ (fun z => Phi2Sc q ρ z w w') U := by
  obtain ⟨C, -, hK⟩ := scI2_key hZ
  have h := differentiableOn_Psi2Sc_comp hZ hq hρ (s := id) (w := fun _ => w)
    (w' := fun _ => w') differentiable_id (differentiable_const _) (differentiable_const _) hU
    (fun z hz α hα β hβ γ hγ => by
      obtain ⟨z1, z2, z3, z4⟩ := hUz z hz
      exact (hK q hq ρ hρ hρ1 δ hδ A z w w' α β γ z1 z2 z3 z4 hw hw'
        (mem_sphere_zero_iff_norm.mp hα) (mem_sphere_zero_iff_norm.mp hβ)
        (mem_sphere_zero_iff_norm.mp hγ)).1)
    (M := C * (1 + δ⁻¹) ^ 3 * ‖w + w'‖ *
      ((|w.im| + A) ^ (13 / 16 : ℝ) * (|w'.im| + A) ^ (13 / 16 : ℝ)))
    (fun z hz α hα β hβ γ hγ => by
      obtain ⟨z1, z2, z3, z4⟩ := hUz z hz
      exact (hK q hq ρ hρ hρ1 δ hδ A z w w' α β γ z1 z2 z3 z4 hw hw'
        (mem_sphere_zero_iff_norm.mp hα) (mem_sphere_zero_iff_norm.mp hβ)
        (mem_sphere_zero_iff_norm.mp hγ)).2)
  exact h.div_const (w + w')

/-- Continuity of Φ₂ along curves u(x), v(x) in (w, w') with Re ≥ 7/8 and |u|, |v| ≤ N, for a
    fixed good s. -/
private theorem scI2_continuousOn_Phi2 (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1 / 40) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (z1 : 19 / 20 < z.re)
    (z2 : z.re < 3 / 2) (z3 : ρ + δ ≤ ‖z - 1‖) {u v : ℂ → ℂ} (hu : Differentiable ℂ u)
    (hv : Differentiable ℂ v) {S : Set ℂ} {N : ℝ}
    (hS : ∀ x ∈ S, 7 / 8 ≤ (u x).re ∧ 7 / 8 ≤ (v x).re ∧ ‖u x‖ ≤ N ∧ ‖v x‖ ≤ N) :
    ContinuousOn (fun x => Phi2Sc q ρ z (u x) (v x)) S := by
  obtain ⟨C, hC, hK⟩ := scI2_key hZ
  set A := |z.im| + 3 * ρ + 3
  have h := continuousOn_Psi2Sc_comp hZ hq hρ (s := fun _ => z) (w := u) (w' := v)
    (differentiable_const _) hu hv (S := S)
    (fun x hx α hα β hβ γ hγ => by
      obtain ⟨x1, x2, -, -⟩ := hS x hx
      exact (hK q hq ρ hρ hρ1 δ hδ A z (u x) (v x) α β γ z1 z2 z3 le_rfl x1 x2
        (mem_sphere_zero_iff_norm.mp hα) (mem_sphere_zero_iff_norm.mp hβ)
        (mem_sphere_zero_iff_norm.mp hγ)).1)
    (M := C * (1 + δ⁻¹) ^ 3 * (N + N) *
      ((N + A) ^ (13 / 16 : ℝ) * (N + A) ^ (13 / 16 : ℝ)))
    (fun x hx α hα β hβ γ hγ => by
      obtain ⟨x1, x2, x3, x4⟩ := hS x hx
      refine (hK q hq ρ hρ hρ1 δ hδ A z (u x) (v x) α β γ z1 z2 z3 le_rfl x1 x2
        (mem_sphere_zero_iff_norm.mp hα) (mem_sphere_zero_iff_norm.mp hβ)
        (mem_sphere_zero_iff_norm.mp hγ)).2.trans ?_
      have hA : 0 ≤ A := by positivity
      have j1 : |(u x).im| ≤ N := (abs_im_le_norm _).trans x3
      have j2 : |(v x).im| ≤ N := (abs_im_le_norm _).trans x4
      have j3 : ‖u x + v x‖ ≤ N + N := (norm_add_le _ _).trans (add_le_add x3 x4)
      have hN : 0 ≤ N := (norm_nonneg _).trans x3
      have r1 : (|(u x).im| + A) ^ (13 / 16 : ℝ) ≤ (N + A) ^ (13 / 16 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have r2 : (|(v x).im| + A) ^ (13 / 16 : ℝ) ≤ (N + A) ^ (13 / 16 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_left j3 (by positivity))
        (mul_le_mul r1 r2 (by positivity) (by positivity)) (by positivity)
        (mul_nonneg (by positivity) (by linarith)))
  refine h.div ((hu.continuous.add hv.continuous).continuousOn) fun x hx h0 => ?_
  obtain ⟨x1, x2, -, -⟩ := hS x hx
  have := congrArg Complex.re h0
  simp only [add_re, zero_re] at this
  linarith

/-- The bound for Φ₂ at good points s, Re w, Re w' ≥ 7/8. -/
private theorem scI2_norm_Phi2_le (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime →
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 40 → ∀ δ : ℝ, 0 < δ → ∀ A : ℝ, ∀ z w w' : ℂ,
      19 / 20 < z.re → z.re < 3 / 2 → ρ + δ ≤ ‖z - 1‖ → |z.im| + 3 * ρ + 3 ≤ A →
      7 / 8 ≤ w.re → 7 / 8 ≤ w'.re →
      ‖Phi2Sc q ρ z w w'‖ ≤ C * (1 + δ⁻¹) ^ 3 / ρ / ρ / ρ *
        ((|w.im| + A) ^ (13 / 16 : ℝ) * (|w'.im| + A) ^ (13 / 16 : ℝ)) := by
  obtain ⟨C, hC, hK⟩ := scI2_key hZ
  refine ⟨C, hC, fun q hq ρ hρ hρ1 δ hδ A z w w' z1 z2 z3 z4 hw hw' => ?_⟩
  have hP := norm_Psi2Sc_le (q := q) hρ (s := z) (w := w) (w' := w')
    (M := C * (1 + δ⁻¹) ^ 3 * ‖w + w'‖ *
      ((|w.im| + A) ^ (13 / 16 : ℝ) * (|w'.im| + A) ^ (13 / 16 : ℝ)))
    (fun α hα β hβ γ hγ => (hK q hq ρ hρ hρ1 δ hδ A z w w' α β γ z1 z2 z3 z4 hw hw'
        (mem_sphere_zero_iff_norm.mp hα) (mem_sphere_zero_iff_norm.mp hβ)
        (mem_sphere_zero_iff_norm.mp hγ)).2)
  have hww : 0 < ‖w + w'‖ := by
    refine lt_of_lt_of_le ?_ (re_le_norm (w + w'))
    simp only [add_re]; linarith
  unfold Phi2Sc
  rw [norm_div, div_le_iff₀ hww]
  refine hP.trans (le_of_eq ?_)
  field_simp

/-- |∫_{(1)} f| ≤ (2π)⁻¹ ∫ g for an integrable majorant g of f on Re w = 1. -/
private theorem scI2_norm_lineInt_le {f : ℂ → ℂ} {g : ℝ → ℝ} (hg : Integrable g)
    (hb : ∀ t : ℝ, ‖f ((1 : ℝ) + t * I)‖ ≤ g t) :
    ‖lineInt f 1‖ ≤ (2 * Real.pi)⁻¹ * ∫ t, g t := by
  unfold lineInt
  rw [norm_mul]
  have h2 : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hg (ae_of_all _ hb))
    (by positivity)

/-- Holomorphy in s of the double line integral of (eq:D2int) on an open set of good points. -/
private theorem scI2_rhs_differentiableOn (hZ : ZetaRHBounds) {θ : ℝ} {q : ℕ} (hq : q.Prime)
    (hθL : 0 < θ * Lq q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1 / 40) {δ A : ℝ} (hδ : 0 < δ) (hA1 : 1 ≤ A) {U : Set ℂ} (hU : IsOpen U)
    (hUz : ∀ z ∈ U, 19 / 20 < z.re ∧ z.re < 3 / 2 ∧ ρ + δ ≤ ‖z - 1‖ ∧ |z.im| + 3 * ρ + 3 ≤ A) :
    DifferentiableOn ℂ (fun s => lineInt (fun w => perronKerS4 θ (Lq q) P w *
      lineInt (fun w' => perronKerS4 θ (Lq q) P w' * Phi2Sc q ρ s w w') 1) 1) U := by
  set K := perronKerS4 θ (Lq q) P with hKdef
  set W : ℝ → ℂ := fun t => (1 : ℝ) + t * I with hW
  have hWre : ∀ t, (W t).re = 1 := fun t => by simp [hW]
  have hWim : ∀ t, (W t).im = t := fun t => by simp [hW]
  have hWc : Continuous W := by rw [hW]; fun_prop
  have hW0 : ∀ t, W t ≠ 0 := fun t h => by
    have := congrArg Complex.re h; rw [hWre] at this; simp at this
  set Kc := Real.exp (θ * Lq q) * kapSc θ (Lq q) P 1 with hKc
  have hKc0 : 0 ≤ Kc := mul_nonneg (Real.exp_pos _).le (kapSc_nonneg hθL one_pos P)
  have hKer : ∀ t : ℝ, ‖K (W t)‖ ≤ Kc * (1 + t ^ 2)⁻¹ := by
    intro t
    have hK := norm_perronKerS4_le hθL hP0 one_pos (w := W t)
      (by have := re_le_norm (W t); rw [hWre] at this; exact this)
    rw [hWre, mul_one, hW, norm_line_inv_sq, one_pow] at hK
    exact hK
  have hKcont : ∀ t, ContinuousAt (fun t => K (W t)) t := fun t =>
    (differentiableAt_perronKerS4 _ _ P (hW0 t)).continuousAt.comp hWc.continuousAt
  obtain ⟨C, hC, hPhi⟩ := scI2_norm_Phi2_le hZ
  set C' := C * (1 + δ⁻¹) ^ 3 / ρ / ρ / ρ with hC'
  have hC'0 : 0 ≤ C' := by positivity
  set e : ℝ := 13 / 16 with he
  set g : ℝ → ℝ → ℝ := fun a t' => Kc * C' * (a + A) ^ e * ((|t'| + A) ^ e * (1 + t' ^ 2)⁻¹)
    with hg
  have hgint : ∀ a, Integrable (g a) := fun a =>
    (integrable_rpow_div_sqSc hA1 (by norm_num) (by norm_num)).const_mul _
  -- the inner integrand: majorant, measurability, holomorphy in s
  have hinb : ∀ z ∈ U, ∀ w : ℂ, 7 / 8 ≤ w.re → ∀ a : ℝ, |w.im| ≤ a → ∀ t' : ℝ,
      ‖K (W t') * Phi2Sc q ρ z w (W t')‖ ≤ g a t' := by
    intro z hz w hw a ha t'
    obtain ⟨z1, z2, z3, z4⟩ := hUz z hz
    have hP := hPhi q hq ρ hρ hρ1 δ hδ A z w (W t') z1 z2 z3 z4 hw (by rw [hWre]; norm_num)
    rw [hWim] at hP
    have hr : (|w.im| + A) ^ e ≤ (a + A) ^ e :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    rw [norm_mul]
    calc ‖K (W t')‖ * ‖Phi2Sc q ρ z w (W t')‖
        ≤ (Kc * (1 + t' ^ 2)⁻¹) * (C' * ((a + A) ^ e * (|t'| + A) ^ e)) := by
          refine mul_le_mul (hKer t') (hP.trans ?_) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hr (by positivity)) hC'0
      _ = g a t' := by rw [hg]; ring
  have hinm : ∀ z ∈ U, ∀ w : ℂ, 7 / 8 ≤ w.re →
      Continuous (fun t' : ℝ => K (W t') * Phi2Sc q ρ z w (W t')) := by
    intro z hz w hw
    obtain ⟨z1, z2, z3, -⟩ := hUz z hz
    refine continuous_iff_continuousAt.mpr fun t' => (hKcont t').mul ?_
    refine ContinuousAt.comp (g := fun w' => Phi2Sc q ρ z w w') ?_ hWc.continuousAt
    have hc := scI2_continuousOn_Phi2 hZ hq hρ hρ1 hδ z1 z2 z3 (u := fun _ => w) (v := id)
      (differentiable_const _) differentiable_id (S := Metric.ball (W t') (1 / 8))
      (N := ‖w‖ + (‖W t'‖ + 1 / 8)) (fun x hx => by
        obtain ⟨hxr, -⟩ := re_im_of_mem_ball hx
        rw [hWre] at hxr
        have hxn : ‖x‖ ≤ ‖W t'‖ + 1 / 8 := by
          have := norm_le_norm_add_norm_sub' x (W t')
          rw [Metric.mem_ball, dist_eq_norm] at hx; linarith
        refine ⟨hw, by simp only [id]; linarith [(abs_lt.mp hxr).1],
          by linarith [norm_nonneg w, norm_nonneg (W t')],
          by simp only [id]; linarith [norm_nonneg w]⟩)
    exact hc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  have hinD : ∀ w : ℂ, 7 / 8 ≤ w.re → DifferentiableOn ℂ
      (fun z => lineInt (fun w' => K w' * Phi2Sc q ρ z w w') 1) U := by
    intro w hw
    exact differentiableOn_lineInt_paramSc (F := fun z w' => K w' * Phi2Sc q ρ z w w') hU
      (hgint |w.im|)
      (fun t' => (differentiableOn_const _).mul (scI2_differentiableOn_Phi2 hZ hq hρ hρ1 hδ hU
        hUz hw (by rw [hWre]; norm_num)))
      (fun z hz => (hinm z hz w hw).aestronglyMeasurable)
      (fun z hz t' => hinb z hz w hw _ le_rfl t')
  set J := ∫ t' : ℝ, (|t'| + A) ^ e * (1 + t' ^ 2)⁻¹ with hJ
  have hinN : ∀ z ∈ U, ∀ w : ℂ, 7 / 8 ≤ w.re →
      ‖lineInt (fun w' => K w' * Phi2Sc q ρ z w w') 1‖ ≤
        (2 * Real.pi)⁻¹ * (Kc * C' * (|w.im| + A) ^ e * J) := by
    intro z hz w hw
    have h := scI2_norm_lineInt_le (f := fun w' => K w' * Phi2Sc q ρ z w w') (hgint |w.im|)
      (fun t' => hinb z hz w hw _ le_rfl t')
    rwa [hg, integral_const_mul] at h
  -- continuity of the inner integral in w
  have hcontI : ∀ z ∈ U, ∀ t : ℝ,
      ContinuousAt (fun w => lineInt (fun w' => K w' * Phi2Sc q ρ z w w') 1) (W t) := by
    intro z hz t
    obtain ⟨z1, z2, z3, -⟩ := hUz z hz
    have hball : ∀ w ∈ Metric.ball (W t) (1 / 8), 7 / 8 ≤ w.re ∧ |w.im| ≤ |t| + 1 / 8 ∧
        ‖w‖ ≤ ‖W t‖ + 1 / 8 := by
      intro w hw
      obtain ⟨hr, hi⟩ := re_im_of_mem_ball hw
      rw [hWre] at hr
      rw [hWim] at hi
      have := norm_le_norm_add_norm_sub' w (W t)
      rw [Metric.mem_ball, dist_eq_norm] at hw
      refine ⟨by linarith [(abs_lt.mp hr).1], ?_, by linarith⟩
      linarith [abs_sub_abs_le_abs_sub w.im t]
    have hc := continuousOn_lineInt_paramSc (S := Metric.ball (W t) (1 / 8)) (c := 1)
      (F := fun w w' => K w' * Phi2Sc q ρ z w w') (hgint (|t| + 1 / 8))
      (fun t' => continuousOn_const.mul (scI2_continuousOn_Phi2 hZ hq hρ hρ1 hδ z1 z2 z3
        (u := id) (v := fun _ => W t') differentiable_id (differentiable_const _)
        (N := (‖W t‖ + 1 / 8) + ‖W t'‖) (fun x hx => by
          obtain ⟨b1, -, b3⟩ := hball x hx
          exact ⟨b1, by rw [hWre]; norm_num, by simp only [id]; linarith [norm_nonneg (W t')],
            by linarith [norm_nonneg (W t)]⟩)))
      (fun w hw => (hinm z hz w (hball w hw).1).aestronglyMeasurable)
      (fun w hw t' => hinb z hz w (hball w hw).1 _ (hball w hw).2.1 t')
    exact hc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  -- the outer integral
  set K1 := Kc * ((2 * Real.pi)⁻¹ * (Kc * C' * J)) with hK1
  have hJ0 : 0 ≤ J := integral_nonneg fun t' => by positivity
  have hK10 : 0 ≤ K1 := by positivity
  refine differentiableOn_lineInt_paramSc
    (F := fun z w => K w * lineInt (fun w' => K w' * Phi2Sc q ρ z w w') 1) (c := 1) hU
    (g := fun t => K1 * ((|t| + A) ^ e * (1 + t ^ 2)⁻¹))
    ((integrable_rpow_div_sqSc hA1 (by norm_num) (by norm_num)).const_mul _)
    (fun t => (differentiableOn_const _).mul (hinD (W t) (by rw [hWre]; norm_num)))
    (fun z hz => ?_) (fun z hz t => ?_)
  · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun t => ?_)
    exact (hKcont t).mul (ContinuousAt.comp
      (g := fun w => lineInt (fun w' => K w' * Phi2Sc q ρ z w w') 1) (hcontI z hz t)
      hWc.continuousAt)
  · show ‖K (W t) * lineInt (fun w' => K w' * Phi2Sc q ρ z (W t) w') 1‖ ≤ _
    have hN := hinN z hz (W t) (by rw [hWre]; norm_num)
    rw [hWim] at hN
    rw [norm_mul]
    calc ‖K (W t)‖ * ‖lineInt (fun w' => K w' * Phi2Sc q ρ z (W t) w') 1‖
        ≤ (Kc * (1 + t ^ 2)⁻¹) * ((2 * Real.pi)⁻¹ * (Kc * C' * (|t| + A) ^ e * J)) :=
          mul_le_mul (hKer t) hN (norm_nonneg _) (by positivity)
      _ = _ := by rw [hK1]; ring

/-- **(eq:D2int)**, continued analytically to `VSc ρ` under RH (as `calD_D1c_eq_lineInt`). -/
theorem calD_D2c_eq_lineInt (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime)
    (hyq : ylen θ q < q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1 / 40) {s : ℂ} (hs : s ∈ VSc ρ) :
    calD θ P q (D2c θ P q) s = lineInt (fun w => perronKerS4 θ (Lq q) P w *
      lineInt (fun w' => perronKerS4 θ (Lq q) P w' * Phi2Sc q ρ s w w') 1) 1 := by
  have hL : 0 < Lq q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hθL : 0 < θ * Lq q := mul_pos hθ hL
  refine eqOn_VSc hρ (by linarith) (fun z hz => ?_) (fun s0 hs0 => ?_)
    (fun z h1 h2 => calD_D2c_eq_lineInt_strip hθ hq hyq hP0 hρ (by linarith) h1.le h2.le) hs
  · have hz1 := norm_sub_one_gt_of_mem_VSc hz
    have hzne : z ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at hz1; linarith
    exact (differentiableAt_calD_of fun l k' =>
      differentiableAt_D2c hZ θ P q l k' (by linarith [hz.1]) hzne).differentiableWithinAt
  have hs01 := norm_sub_one_gt_of_mem_VSc hs0
  set δ := (‖s0 - 1‖ - ρ) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set U0 := VSc ρ ∩ Metric.ball s0 δ
  have hU0 : IsOpen U0 := (isOpen_VSc ρ).inter Metric.isOpen_ball
  have hs0U : s0 ∈ U0 := ⟨hs0, Metric.mem_ball_self hδ⟩
  set A := |s0.im| + δ + 3 * ρ + 3 with hAdef
  have hA1 : 1 ≤ A := by rw [hAdef]; linarith [abs_nonneg s0.im]
  have hzfacts : ∀ z ∈ U0, 19 / 20 < z.re ∧ z.re < 3 / 2 ∧ ρ + δ ≤ ‖z - 1‖ ∧
      |z.im| + 3 * ρ + 3 ≤ A := by
    intro z hz
    obtain ⟨hzV, hzb⟩ := hz
    have hzd : ‖z - s0‖ < δ := by rw [← dist_eq_norm]; exact hzb
    refine ⟨hzV.1, hzV.2.1, ?_, ?_⟩
    · have := norm_sub_norm_le (s0 - 1) (s0 - z)
      have h' : ‖s0 - z‖ = ‖z - s0‖ := norm_sub_rev _ _
      rw [show s0 - 1 - (s0 - z) = z - 1 by ring] at this; linarith
    · have := (re_im_of_mem_ball hzb).2
      rw [hAdef]
      linarith [abs_sub_abs_le_abs_sub z.im s0.im]
  exact ((scI2_rhs_differentiableOn hZ hq hθL hP0 hρ hρ1 hδ hA1 hU0 hzfacts).differentiableAt
    (hU0.mem_nhds hs0U)).differentiableWithinAt

end ZetaGap.Paper1
