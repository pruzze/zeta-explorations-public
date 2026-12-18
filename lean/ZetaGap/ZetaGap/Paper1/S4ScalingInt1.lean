/-
  ZetaGap/Paper1/S4ScalingInt1.lean -- the ν = 1 integrand of (eq:D1int) and of the proof of
  Lemma lem:scaling of paper 1 (lines 1256-1370; milestone M6f).

  * `Z1tSc_eq_Z1Eu`, `Z1tSc_eq_Z0m1_mul` (Z^{(1)} = Z₀^{(1)}R₁, `R1Sc`);
  * holomorphy of Z^{(1)}A^{(1)} along holomorphic curves (`differentiableOn_Z1A1Sc`, `G1Sc`);
  * the master bound `exists_norm_Z1A1Sc_le` (four ζ factors ≪ (1 + |u|⁻¹)T^{1/10} by
    `zetaStrip_bound`, three reciprocals ≪ T^{1/16} by lem:zetaRH, A^{(1)} bounded);
  * the majorant (|t|+A)^a(1+t²)⁻¹ (integrable, → 0), bounds for the Perron kernel K
    (`norm_perronKerS4_le`, `kapSc`, `norm_perronKerS4_circle_le`);
  * iterated Cauchy integrals in a parameter and the regularity of Φ₁ (`Phi1Sc`).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingParam
import ZetaGap.Paper1.S4ScalingRegion
import ZetaGap.Paper1.S4ScalingLocal

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1



/-! ## Z^{(1)} with regularised reciprocals -/

/-- Z^{(1)} agrees with `Z1tSc` where no reciprocal is taken at 1. -/
theorem Z1tSc_eq_Z1Eu {s w α β : ℂ} (hs : s ≠ 1) (hα : 1 + w + α ≠ 1) (hβ : 1 + w + β ≠ 1) :
    Z1tSc (s - 1) w α β = Z1Eu s w α β := by
  unfold Z1tSc Z1Eu
  rw [zetaInv_of_ne (by simpa using hs), zetaInv_of_ne hα, zetaInv_of_ne hβ]
  have e1 : 1 + (s - 1) + α = s + α := by ring
  have e2 : 1 + (s - 1) + β = s + β := by ring
  have e3 : (1 : ℂ) + (s - 1) = s := by ring
  rw [e1, e2, e3, div_eq_mul_inv, mul_inv, mul_inv]

/-- The factor R₁ of `Z1tSc` = Z₀^{(1)} R₁: the quotient of the regular parts (s−1)ζ(s). -/
noncomputable def R1Sc (x w α β : ℂ) : ℂ :=
  zetaReg (1 + x + α) * zetaReg (1 + x + β) * zetaReg (1 + w - x) * zetaReg (1 + w) /
    (zetaReg (1 + x) * zetaReg (1 + w + α) * zetaReg (1 + w + β))

theorem riemannZeta_one_add_eq {u : ℂ} (hu : u ≠ 0) :
    riemannZeta (1 + u) = zetaReg (1 + u) / u := by
  rw [zetaReg_of_ne (by simpa using hu)]
  field_simp
  ring

theorem zetaInvReg_one_add (u : ℂ) : zetaInvReg (1 + u) = u / zetaReg (1 + u) := by
  unfold zetaInvReg; ring_nf

/-- Z^{(1)} = Z₀^{(1)} R₁ (replacing ζ(1+z) by 1/z gives the model, lines 1269-1272). -/
theorem Z1tSc_eq_Z0m1_mul {x w α β : ℂ} (h1 : x + α ≠ 0) (h2 : x + β ≠ 0) (h3 : w - x ≠ 0)
    (h4 : w ≠ 0) : Z1tSc x w α β = Z0m1 x w α β * R1Sc x w α β := by
  unfold Z1tSc Z0m1 R1Sc
  have a1 : (1 : ℂ) + x + α = 1 + (x + α) := by ring
  have a2 : (1 : ℂ) + x + β = 1 + (x + β) := by ring
  have a3 : (1 : ℂ) + w - x = 1 + (w - x) := by ring
  have a5 : (1 : ℂ) + w + α = 1 + (w + α) := by ring
  have a6 : (1 : ℂ) + w + β = 1 + (w + β) := by ring
  rw [a1, a2, a3, a5, a6, riemannZeta_one_add_eq h1, riemannZeta_one_add_eq h2,
    riemannZeta_one_add_eq h3, riemannZeta_one_add_eq h4, zetaInvReg_one_add,
    zetaInvReg_one_add, zetaInvReg_one_add]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ## Holomorphy of the integrand -/

/-- The integrand Z^{(1)}A^{(1)} is holomorphic along holomorphic parametrisations with image in
    ℛ off the poles x + α = 0, x + β = 0, w = x, w = 0 (under RH, for the reciprocals). -/
theorem differentiableOn_Z1A1Sc (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {U : Set ℂ}
    (hU : IsOpen U) {s w α β : ℂ → ℂ} (hs : DifferentiableOn ℂ s U)
    (hw : DifferentiableOn ℂ w U) (hα : DifferentiableOn ℂ α U) (hβ : DifferentiableOn ℂ β U)
    (hR : ∀ z ∈ U, InR1Eu (s z) (w z) (α z) (β z))
    (h1 : ∀ z ∈ U, s z - 1 + α z ≠ 0) (h2 : ∀ z ∈ U, s z - 1 + β z ≠ 0)
    (h3 : ∀ z ∈ U, w z - (s z - 1) ≠ 0) (h4 : ∀ z ∈ U, w z ≠ 0) :
    DifferentiableOn ℂ
      (fun z => Z1tSc (s z - 1) (w z) (α z) (β z) * A1Eu q (s z) (w z) (α z) (β z)) U := by
  have hA := differentiableOn_A1Eu hq hU hs hw hα hβ hR
  intro z hz
  have hn := hU.mem_nhds hz
  have ds := (hs z hz).differentiableAt hn
  have dw := (hw z hz).differentiableAt hn
  have dα := (hα z hz).differentiableAt hn
  have dβ := (hβ z hz).differentiableAt hn
  obtain ⟨r1, r2, r3, r4, r5⟩ := hR z hz
  have ha := abs_le.mp r4
  have hb := abs_le.mp r5
  have zeta_at : ∀ (u : ℂ → ℂ), DifferentiableAt ℂ u z → u z ≠ 0 →
      DifferentiableAt ℂ (fun z => riemannZeta (1 + u z)) z := fun u hu hu0 =>
    (differentiableAt_riemannZeta (by simpa using hu0)).comp z
      ((differentiableAt_const _).add hu)
  have inv_at : ∀ (u : ℂ → ℂ), DifferentiableAt ℂ u z → -(1 / 2) < (u z).re →
      DifferentiableAt ℂ (fun z => zetaInvReg (1 + u z)) z := fun u hu hre =>
    (differentiableAt_zetaInvReg hZ (by simp; linarith)).comp z
      ((differentiableAt_const _).add hu)
  have f1 := zeta_at (fun z => s z - 1 + α z) ((ds.sub_const 1).add dα) (h1 z hz)
  have f2 := zeta_at (fun z => s z - 1 + β z) ((ds.sub_const 1).add dβ) (h2 z hz)
  have f3 := zeta_at (fun z => w z - (s z - 1)) (dw.sub (ds.sub_const 1)) (h3 z hz)
  have f4 := zeta_at w dw (h4 z hz)
  have g1 := inv_at (fun z => s z - 1) (ds.sub_const 1) (by simp; linarith)
  have g2 := inv_at (fun z => w z + α z) (dw.add dα) (by simp; linarith)
  have g3 := inv_at (fun z => w z + β z) (dw.add dβ) (by simp; linarith)
  have hAz := (hA z hz).differentiableAt hn
  have e : (fun z => Z1tSc (s z - 1) (w z) (α z) (β z) * A1Eu q (s z) (w z) (α z) (β z)) =
      fun z => riemannZeta (1 + (s z - 1 + α z)) * riemannZeta (1 + (s z - 1 + β z)) *
        riemannZeta (1 + (w z - (s z - 1))) * riemannZeta (1 + w z) *
        (zetaInvReg (1 + (s z - 1)) * zetaInvReg (1 + (w z + α z)) *
          zetaInvReg (1 + (w z + β z))) * A1Eu q (s z) (w z) (α z) (β z) := by
    funext z
    unfold Z1tSc
    ring_nf
  rw [e]
  exact (((((f1.mul f2).mul f3).mul f4).mul ((g1.mul g2).mul g3)).mul hAz).differentiableWithinAt

/-! ## Bounds for the integrand -/

/-- |ζ(1+u)| ≤ C(1 + |u|⁻¹)(|Im u| + 3)^{1/10} for u ≠ 0, Re u ≥ −1/10. -/
theorem exists_norm_zeta_one_add_leSc : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, u ≠ 0 → -(1 / 10) ≤ u.re →
    ‖riemannZeta (1 + u)‖ ≤ C * (1 + ‖u‖⁻¹) * (|u.im| + 3) ^ (1 / 10 : ℝ) := by
  obtain ⟨C1, hC1, h1⟩ := exists_norm_zeta_near_one_le
  obtain ⟨C2, hC2, h2⟩ := zetaStrip_bound (σ₀ := 9 / 10) (δ := 1 / 80) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C1 + C2, by positivity, fun u hu hre => ?_⟩
  have hT : 1 ≤ (|u.im| + 3) ^ (1 / 10 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg u.im]) (by norm_num)
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hinv : 0 ≤ ‖u‖⁻¹ := inv_nonneg.mpr hu0.le
  rcases le_or_gt ‖u‖ (1 / 40) with hs | hs
  · have := h1 u hu hs
    calc ‖riemannZeta (1 + u)‖ ≤ C1 / ‖u‖ := this
      _ = C1 * ‖u‖⁻¹ := div_eq_mul_inv _ _
      _ ≤ (C1 + C2) * (1 + ‖u‖⁻¹) * 1 := by nlinarith
      _ ≤ (C1 + C2) * (1 + ‖u‖⁻¹) * (|u.im| + 3) ^ (1 / 10 : ℝ) := by
        gcongr
  · have := h2 (1 + u) (by simp; linarith) (by simp; linarith)
    simp only [add_im, one_im, zero_add] at this
    rw [show (1 : ℝ) - 9 / 10 = 1 / 10 by norm_num] at this
    calc ‖riemannZeta (1 + u)‖ ≤ C2 * (|u.im| + 3) ^ (1 / 10 : ℝ) := this
      _ ≤ (C1 + C2) * (1 + ‖u‖⁻¹) * (|u.im| + 3) ^ (1 / 10 : ℝ) := by
        gcongr
        nlinarith

/-- The open set of points (s, w, α, β) where the integrand Z^{(1)}A^{(1)} is holomorphic in
    each variable: the interior of ℛ off the four polar divisors. -/
def G1Sc (s w α β : ℂ) : Prop :=
  9 / 10 < s.re ∧ -(1 / 10) < w.re ∧ (s - 1 - w).re < 1 / 5 ∧ |α.re| < 1 / 10 ∧
    |β.re| < 1 / 10 ∧ s - 1 + α ≠ 0 ∧ s - 1 + β ≠ 0 ∧ w - (s - 1) ≠ 0 ∧ w ≠ 0

theorem isOpen_G1Sc_comp {s w α β : ℂ → ℂ} (hs : Continuous s) (hw : Continuous w)
    (hα : Continuous α) (hβ : Continuous β) :
    IsOpen {z | G1Sc (s z) (w z) (α z) (β z)} := by
  unfold G1Sc
  refine (isOpen_lt continuous_const (continuous_re.comp hs)).inter
    ((isOpen_lt continuous_const (continuous_re.comp hw)).inter
    ((isOpen_lt (continuous_re.comp ((hs.sub continuous_const).sub hw)) continuous_const).inter
    ((isOpen_lt (continuous_re.comp hα).abs continuous_const).inter
    ((isOpen_lt (continuous_re.comp hβ).abs continuous_const).inter
    ((isOpen_ne_fun ((hs.sub continuous_const).add hα) continuous_const).inter
    ((isOpen_ne_fun ((hs.sub continuous_const).add hβ) continuous_const).inter
    ((isOpen_ne_fun (hw.sub (hs.sub continuous_const)) continuous_const).inter
    (isOpen_ne_fun hw continuous_const))))))))

/-- Holomorphy of the integrand along an entire curve at a point of `G1Sc`. -/
theorem differentiableAt_Z1A1Sc_comp (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime)
    {s w α β : ℂ → ℂ} (hs : Differentiable ℂ s) (hw : Differentiable ℂ w)
    (hα : Differentiable ℂ α) (hβ : Differentiable ℂ β) {z₀ : ℂ}
    (hG : G1Sc (s z₀) (w z₀) (α z₀) (β z₀)) :
    DifferentiableAt ℂ
      (fun z => Z1tSc (s z - 1) (w z) (α z) (β z) * A1Eu q (s z) (w z) (α z) (β z)) z₀ := by
  set U := {z | G1Sc (s z) (w z) (α z) (β z)}
  have hU : IsOpen U := isOpen_G1Sc_comp hs.continuous hw.continuous hα.continuous
    hβ.continuous
  have hd := differentiableOn_Z1A1Sc hZ hq hU hs.differentiableOn hw.differentiableOn
    hα.differentiableOn hβ.differentiableOn
    (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le, hz.2.2.2.2.1.le⟩)
    (fun z hz => hz.2.2.2.2.2.1) (fun z hz => hz.2.2.2.2.2.2.1)
    (fun z hz => hz.2.2.2.2.2.2.2.1) (fun z hz => hz.2.2.2.2.2.2.2.2)
  exact hd.differentiableAt (hU.mem_nhds hG)

/-- (|t| + A)^a ≤ A^a (1 + |t|)^a for A ≥ 1, a ≥ 0. -/
theorem rpow_abs_add_le {A a : ℝ} (hA : 1 ≤ A) (ha : 0 ≤ a) (t : ℝ) :
    (|t| + A) ^ a ≤ A ^ a * (1 + |t|) ^ a := by
  rw [← Real.mul_rpow (by linarith) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by nlinarith [abs_nonneg t]) ha

/-- (1 + t²)⁻¹ ≤ 2 (1 + |t|)^{−2}. -/
theorem inv_one_add_sq_le (t : ℝ) : (1 + t ^ 2)⁻¹ ≤ 2 * ((1 + |t|) ^ (2 : ℝ))⁻¹ := by
  rw [Real.rpow_two]
  have h1 : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by
    nlinarith [sq_abs t, abs_nonneg t, sq_nonneg (|t| - 1)]
  have h0 : 0 < (1 + |t|) ^ 2 := by positivity
  rw [inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
  nlinarith

/-- The majorant (|t| + A)^a / (1 + t²) is integrable for 0 ≤ a < 1, A ≥ 1. -/
theorem integrable_rpow_div_sqSc {A a : ℝ} (hA : 1 ≤ A) (ha : 0 ≤ a) (ha1 : a < 1) :
    Integrable (fun t : ℝ => (|t| + A) ^ a * (1 + t ^ 2)⁻¹) := by
  have hi : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 - a))) :=
    integrable_one_add_norm (by simp; linarith)
  refine (hi.const_mul (2 * A ^ a)).mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact ((continuous_abs.add continuous_const).rpow_const
      (fun _ => Or.inr ha)).mul ((by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).inv₀
        (fun t => by positivity)) |>.aestronglyMeasurable
  · have h0 : 0 ≤ (|t| + A) ^ a * (1 + t ^ 2)⁻¹ :=
      mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg t]) _) (by positivity)
    rw [Real.norm_of_nonneg h0, Real.norm_eq_abs]
    have h1 := rpow_abs_add_le hA ha t
    have h2 := inv_one_add_sq_le t
    have h3 : (1 + |t|) ^ a * ((1 + |t|) ^ (2 : ℝ))⁻¹ = (1 + |t|) ^ (-(2 - a)) := by
      rw [← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]; ring_nf
    calc (|t| + A) ^ a * (1 + t ^ 2)⁻¹ ≤ A ^ a * (1 + |t|) ^ a * (2 * ((1 + |t|) ^ (2 : ℝ))⁻¹) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * A ^ a * ((1 + |t|) ^ a * ((1 + |t|) ^ (2 : ℝ))⁻¹) := by ring
      _ = 2 * A ^ a * (1 + |t|) ^ (-(2 - a)) := by rw [h3]

/-- The majorant tends to 0 at ±∞. -/
theorem tendsto_rpow_div_sqSc {A a : ℝ} (hA : 1 ≤ A) (ha : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (fun t : ℝ => (|t| + A) ^ a * (1 + t ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
  have hb : Tendsto (fun t : ℝ => 2 * A ^ a * (1 + |t|) ^ (-(2 - a))) (cocompact ℝ) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 + |t|) (cocompact ℝ) atTop :=
      tendsto_atTop_add_const_left _ _
        ((tendsto_norm_cocompact_atTop (E := ℝ)).congr (fun t => Real.norm_eq_abs t))
    have h2 := (tendsto_rpow_neg_atTop (y := 2 - a) (by linarith)).comp h1
    simpa using h2.const_mul (2 * A ^ a)
  refine squeeze_zero (fun t => mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg t]) _)
    (by positivity)) (fun t => ?_) hb
  have h1 := rpow_abs_add_le hA ha t
  have h2 := inv_one_add_sq_le t
  have h3 : (1 + |t|) ^ a * ((1 + |t|) ^ (2 : ℝ))⁻¹ = (1 + |t|) ^ (-(2 - a)) := by
    rw [← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]; ring_nf
  calc (|t| + A) ^ a * (1 + t ^ 2)⁻¹ ≤ A ^ a * (1 + |t|) ^ a * (2 * ((1 + |t|) ^ (2 : ℝ))⁻¹) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 2 * A ^ a * ((1 + |t|) ^ a * ((1 + |t|) ^ (2 : ℝ))⁻¹) := by ring
    _ = 2 * A ^ a * (1 + |t|) ^ (-(2 - a)) := by rw [h3]

/-! ## The master bound for the integrand -/

/-- (|Im u| + 3)^e ≤ T^e when |Im u| + 3 ≤ T. -/
private theorem rpow_im_le {a T e : ℝ} (ha : 0 ≤ a) (haT : a + 3 ≤ T) (he : 0 ≤ e) :
    (a + 3) ^ e ≤ T ^ e := Real.rpow_le_rpow (by linarith) haT he

/-- **The master bound** for Z^{(1)}A^{(1)} on ℛ off the poles: with T = |Im s| + |Im w| +
    |Im α| + |Im β| + 3,
      |Z^{(1)}A^{(1)}| ≤ C (1 + |x+α|⁻¹)(1 + |x+β|⁻¹)(1 + |w−x|⁻¹)(1 + |w|⁻¹) T^{47/80}
    (four zeta factors ≪ (1 + |u|⁻¹)T^{1/10} by `zetaStrip_bound` and the pole, three reciprocals
    ≪ T^{1/16} by lem:zetaRH, A^{(1)} bounded). -/
theorem exists_norm_Z1A1Sc_le (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime →
    ∀ s w α β : ℂ, InR1Eu s w α β → s - 1 + α ≠ 0 → s - 1 + β ≠ 0 → w - (s - 1) ≠ 0 →
      w ≠ 0 → -(1 / 10) ≤ (s - 1 + α).re → -(1 / 10) ≤ (s - 1 + β).re →
      -(1 / 10) ≤ (w - (s - 1)).re → -(1 / 10) ≤ (w + α).re → -(1 / 10) ≤ (w + β).re →
      ‖Z1tSc (s - 1) w α β * A1Eu q s w α β‖ ≤
        C * (1 + ‖s - 1 + α‖⁻¹) * (1 + ‖s - 1 + β‖⁻¹) * (1 + ‖w - (s - 1)‖⁻¹) *
          (1 + ‖w‖⁻¹) * (|s.im| + |w.im| + |α.im| + |β.im| + 3) ^ (47 / 80 : ℝ) := by
  obtain ⟨Cz, hCz, hz⟩ := exists_norm_zeta_one_add_leSc
  obtain ⟨Ci, hCi, hi⟩ := exists_norm_zetaInvReg_le hZ
  obtain ⟨B, hB⟩ := exists_norm_A1Eu_le
  refine ⟨Cz ^ 4 * Ci ^ 3 * max B 0, by positivity, ?_⟩
  intro q hq s w α β hR h1 h2 h3 h4 r1 r2 r3 r5 r6
  set T := |s.im| + |w.im| + |α.im| + |β.im| + 3 with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith [abs_nonneg s.im, abs_nonneg w.im, abs_nonneg α.im, abs_nonneg β.im]
  have r4 : -(1 / 10) ≤ w.re := hR.2.1
  have hA : ‖A1Eu q s w α β‖ ≤ max B 0 := (hB q hq s w α β hR).trans (le_max_left _ _)
  have hT0 : 0 ≤ T := by linarith
  have im1 : |(s - 1 + α).im| ≤ |s.im| + |α.im| := by
    simpa using abs_add_le s.im α.im
  have im2 : |(s - 1 + β).im| ≤ |s.im| + |β.im| := by
    simpa using abs_add_le s.im β.im
  have im3 : |(w - (s - 1)).im| ≤ |w.im| + |s.im| := by
    simpa using abs_sub w.im s.im
  have im5 : |(1 + w + α).im| ≤ |w.im| + |α.im| := by
    simpa using abs_add_le w.im α.im
  have im6 : |(1 + w + β).im| ≤ |w.im| + |β.im| := by
    simpa using abs_add_le w.im β.im
  have e1 : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have e2 : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have tz : ∀ u : ℂ, |u.im| ≤ T - 3 → (|u.im| + 3) ^ (1 / 10 : ℝ) ≤ T ^ (1 / 10 : ℝ) :=
    fun u hu => rpow_im_le (abs_nonneg _) (by linarith) e1
  have ti : ∀ u : ℂ, |u.im| ≤ T - 3 → (|u.im| + 3) ^ (1 / 16 : ℝ) ≤ T ^ (1 / 16 : ℝ) :=
    fun u hu => rpow_im_le (abs_nonneg _) (by linarith) e2
  have hz' : ∀ u : ℂ, u ≠ 0 → -(1 / 10) ≤ u.re → |u.im| ≤ T - 3 →
      ‖riemannZeta (1 + u)‖ ≤ Cz * (1 + ‖u‖⁻¹) * T ^ (1 / 10 : ℝ) := fun u hu hre him =>
    (hz u hu hre).trans (mul_le_mul_of_nonneg_left (tz u him) (by positivity))
  have hi' : ∀ z : ℂ, 9 / 10 ≤ z.re → |z.im| ≤ T - 3 →
      ‖zetaInvReg z‖ ≤ Ci * T ^ (1 / 16 : ℝ) := fun z hre him =>
    (hi z hre).trans (mul_le_mul_of_nonneg_left (ti z him) hCi)
  have f1 := hz' (s - 1 + α) h1 r1 (by linarith [abs_nonneg w.im, abs_nonneg β.im])
  have f2 := hz' (s - 1 + β) h2 r2 (by linarith [abs_nonneg w.im, abs_nonneg α.im])
  have f3 := hz' (w - (s - 1)) h3 r3 (by linarith [abs_nonneg α.im, abs_nonneg β.im])
  have f4 := hz' w h4 r4 (by linarith [abs_nonneg s.im, abs_nonneg α.im, abs_nonneg β.im])
  have g1 := hi' (1 + (s - 1)) (by simp; exact hR.1)
    (by simp; linarith [abs_nonneg w.im, abs_nonneg α.im, abs_nonneg β.im])
  have g2 := hi' (1 + w + α) (by simp; simp at r5; linarith)
    (by linarith [abs_nonneg s.im, abs_nonneg β.im])
  have g3 := hi' (1 + w + β) (by simp; simp at r6; linarith)
    (by linarith [abs_nonneg s.im, abs_nonneg α.im])
  have hsplit : ‖Z1tSc (s - 1) w α β * A1Eu q s w α β‖ =
      ‖riemannZeta (1 + (s - 1 + α))‖ * ‖riemannZeta (1 + (s - 1 + β))‖ *
        ‖riemannZeta (1 + (w - (s - 1)))‖ * ‖riemannZeta (1 + w)‖ *
        (‖zetaInvReg (1 + (s - 1))‖ * ‖zetaInvReg (1 + w + α)‖ * ‖zetaInvReg (1 + w + β)‖) *
        ‖A1Eu q s w α β‖ := by
    unfold Z1tSc
    simp only [norm_mul]
    ring_nf
  have hpow : T ^ (47 / 80 : ℝ) = T ^ (1 / 10 : ℝ) * T ^ (1 / 10 : ℝ) * T ^ (1 / 10 : ℝ) *
      T ^ (1 / 10 : ℝ) * (T ^ (1 / 16 : ℝ) * T ^ (1 / 16 : ℝ) * T ^ (1 / 16 : ℝ)) := by
    simp only [← Real.rpow_add (by linarith : (0 : ℝ) < T)]
    norm_num
  rw [hsplit, hpow]
  have n1 := norm_nonneg (riemannZeta (1 + (s - 1 + α)))
  have n2 := norm_nonneg (riemannZeta (1 + (s - 1 + β)))
  have n3 := norm_nonneg (riemannZeta (1 + (w - (s - 1))))
  have n4 := norm_nonneg (riemannZeta (1 + w))
  have m1 := norm_nonneg (zetaInvReg (1 + (s - 1)))
  have m2 := norm_nonneg (zetaInvReg (1 + w + α))
  have m3 := norm_nonneg (zetaInvReg (1 + w + β))
  have nA := norm_nonneg (A1Eu q s w α β)
  calc _ ≤ (Cz * (1 + ‖s - 1 + α‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖s - 1 + β‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖w - (s - 1)‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        (Cz * (1 + ‖w‖⁻¹) * T ^ (1 / 10 : ℝ)) *
        ((Ci * T ^ (1 / 16 : ℝ)) * (Ci * T ^ (1 / 16 : ℝ)) * (Ci * T ^ (1 / 16 : ℝ))) *
        max B 0 := by
        gcongr
    _ = _ := by ring

/-! ## The Perron kernel -/

/-- |K(w)| ≤ e^{θL Re w} Σ_j |p_j| j! (θL)^{−j} |w|^{−j−1}. -/
theorem norm_perronKerS4_le_sum {θ L : ℝ} (hθL : 0 < θ * L) (P : Polynomial ℝ) (w : ℂ) :
    ‖perronKerS4 θ L P w‖ ≤ Real.exp (θ * L * w.re) *
      ∑ j ∈ Finset.range (P.natDegree + 1),
        |P.coeff j| * (j.factorial : ℝ) / (θ * L) ^ j * ‖w‖⁻¹ ^ (j + 1) := by
  unfold perronKerS4
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
  have : (((θ * L : ℝ) : ℂ) * w).re = θ * L * w.re := by simp
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real,
    Complex.norm_natCast, Real.norm_eq_abs, this, inv_pow]
  field_simp
  rw [← abs_mul, abs_of_pos hθL]
  field_simp

/-- For P(0) = 0 and |w| ≥ η > 0: |K(w)| ≤ e^{θL Re w} κ(η) |w|^{−2} with
    κ(η) = η Σ_j |p_j| j! (θLη)^{−j}. -/
noncomputable def kapSc (θ L : ℝ) (P : Polynomial ℝ) (η : ℝ) : ℝ :=
  η * ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (j.factorial : ℝ) / (θ * L * η) ^ j

theorem kapSc_nonneg {θ L η : ℝ} (hθL : 0 < θ * L) (hη : 0 < η) (P : Polynomial ℝ) :
    0 ≤ kapSc θ L P η := by
  unfold kapSc
  exact mul_nonneg hη.le (Finset.sum_nonneg fun j _ => by
    have : 0 < θ * L * η := mul_pos hθL hη
    positivity)

theorem norm_perronKerS4_le {θ L : ℝ} (hθL : 0 < θ * L) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : η ≤ ‖w‖) :
    ‖perronKerS4 θ L P w‖ ≤ Real.exp (θ * L * w.re) * kapSc θ L P η * ‖w‖⁻¹ ^ 2 := by
  have hw0 : 0 < ‖w‖ := hη.trans_le hw
  refine (norm_perronKerS4_le_sum hθL P w).trans ?_
  rw [mul_assoc (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  unfold kapSc
  rw [mul_comm η, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : P.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hP0]
    simp [this]
  · have h1 : ‖w‖⁻¹ ^ (j + 1) ≤ η * (η ^ j)⁻¹ * ‖w‖⁻¹ ^ 2 := by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hk : ‖w‖⁻¹ ^ k ≤ (η ^ k)⁻¹ := by
        rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hη hw) k
      have e : ‖w‖⁻¹ ^ (k + 1 + 1) = ‖w‖⁻¹ ^ k * ‖w‖⁻¹ ^ 2 := by ring
      have e2 : η * (η ^ (k + 1))⁻¹ = (η ^ k)⁻¹ := by
        rw [pow_succ]; field_simp
      rw [e, e2]
      exact mul_le_mul_of_nonneg_right hk (by positivity)
    have hc : 0 ≤ |P.coeff j| * (j.factorial : ℝ) / (θ * L) ^ j := by positivity
    calc |P.coeff j| * (j.factorial : ℝ) / (θ * L) ^ j * ‖w‖⁻¹ ^ (j + 1)
        ≤ |P.coeff j| * (j.factorial : ℝ) / (θ * L) ^ j * (η * (η ^ j)⁻¹ * ‖w‖⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hc
      _ = |P.coeff j| * (j.factorial : ℝ) / (θ * L * η) ^ j * η * ‖w‖⁻¹ ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow]; field_simp

/-- On the circle |w| = 1/(2L): |K(w)| ≤ 2 e^{θ/2} L Σ_j |p_j| j! (2/θ)^j. -/
noncomputable def kcircSc (θ : ℝ) (P : Polynomial ℝ) : ℝ :=
  2 * Real.exp (θ / 2) * ∑ j ∈ Finset.range (P.natDegree + 1),
    |P.coeff j| * (j.factorial : ℝ) * (2 / θ) ^ j

theorem norm_perronKerS4_circle_le {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (P : Polynomial ℝ)
    {w : ℂ} (hw : ‖w‖ = 1 / (2 * L)) : ‖perronKerS4 θ L P w‖ ≤ kcircSc θ P * L := by
  have hθL : 0 < θ * L := mul_pos hθ hL
  refine (norm_perronKerS4_le_sum hθL P w).trans ?_
  have hre : θ * L * w.re ≤ θ / 2 := by
    have := Complex.re_le_norm w
    rw [hw] at this
    calc θ * L * w.re ≤ θ * L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left this hθL.le
      _ = θ / 2 := by field_simp
  have hwinv : ‖w‖⁻¹ = 2 * L := by rw [hw]; field_simp
  unfold kcircSc
  rw [hwinv, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : |P.coeff j| * (j.factorial : ℝ) / (θ * L) ^ j * (2 * L) ^ (j + 1) =
      2 * L * (|P.coeff j| * (j.factorial : ℝ) * (2 / θ) ^ j) := by
    rw [div_pow, mul_pow, pow_succ, mul_pow]; field_simp
  rw [e]
  have hc : 0 ≤ 2 * L * (|P.coeff j| * (j.factorial : ℝ) * (2 / θ) ^ j) := by positivity
  calc Real.exp (θ * L * w.re) * (2 * L * (|P.coeff j| * (j.factorial : ℝ) * (2 / θ) ^ j))
      ≤ Real.exp (θ / 2) * (2 * L * (|P.coeff j| * (j.factorial : ℝ) * (2 / θ) ^ j)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) hc
    _ = _ := by ring

theorem kcircSc_nonneg {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) : 0 ≤ kcircSc θ P := by
  unfold kcircSc; positivity

/-! ## Iterated Cauchy integrals in a parameter -/

/-- The inner Cauchy integral is continuous in the outer variable. -/
theorem continuousOn_ccSc_inner {ρ : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ → ℂ} {M : ℝ}
    (hcα : ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ContinuousOn (fun α => F α β) (Metric.sphere 0 ρ))
    (hcβ : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ContinuousOn (fun β => F α β) (Metric.sphere 0 ρ))
    (hb : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ‖F α β‖ ≤ M) :
    ContinuousOn (fun β => ccSc ρ (fun α => F α β)) (Metric.sphere 0 ρ) :=
  continuousOn_ccSc_paramSc (F := fun β α => F α β) hρ hcβ hcα (fun β hβ α hα => hb α hα β hβ)

/-- Bound for an iterated Cauchy integral. -/
theorem norm_ccSc2_le {ρ : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ → ℂ} {M : ℝ}
    (hb : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ‖F α β‖ ≤ M) :
    ‖ccSc ρ (fun β => ccSc ρ (fun α => F α β))‖ ≤ M / ρ / ρ :=
  norm_ccSc_le hρ fun β hβ => norm_ccSc_le hρ fun α hα => hb α hα β hβ

/-- Holomorphy in a parameter of an iterated Cauchy integral. -/
theorem differentiableOn_ccSc2 {U : Set ℂ} (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ)
    {F : ℂ → ℂ → ℂ → ℂ} {M : ℝ}
    (hd : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      DifferentiableOn ℂ (fun z => F z α β) U)
    (hcα : ∀ z ∈ U, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun α => F z α β) (Metric.sphere 0 ρ))
    (hcβ : ∀ z ∈ U, ∀ α ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun β => F z α β) (Metric.sphere 0 ρ))
    (hb : ∀ z ∈ U, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ‖F z α β‖ ≤ M) :
    DifferentiableOn ℂ (fun z => ccSc ρ (fun β => ccSc ρ (fun α => F z α β))) U := by
  refine differentiableOn_ccSc_paramSc (F := fun z β => ccSc ρ (fun α => F z α β)) hU hρ
    (B := M / ρ) (fun β hβ => ?_) (fun z hz => ?_) (fun z hz β hβ => ?_)
  · exact differentiableOn_ccSc_paramSc (F := fun z α => F z α β) hU hρ
      (fun α hα => hd α hα β hβ) (fun z hz => hcα z hz β hβ) (fun z hz α hα => hb z hz α hα β hβ)
  · exact continuousOn_ccSc_inner hρ (hcα z hz) (hcβ z hz) (hb z hz)
  · exact norm_ccSc_le hρ fun α hα => hb z hz α hα β hβ

/-- Continuity in a parameter of an iterated Cauchy integral. -/
theorem continuousOn_ccSc2 {S : Set ℂ} {ρ : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ → ℂ → ℂ} {M : ℝ}
    (hc : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun z => F z α β) S)
    (hcα : ∀ z ∈ S, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun α => F z α β) (Metric.sphere 0 ρ))
    (hcβ : ∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun β => F z α β) (Metric.sphere 0 ρ))
    (hb : ∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ‖F z α β‖ ≤ M) :
    ContinuousOn (fun z => ccSc ρ (fun β => ccSc ρ (fun α => F z α β))) S := by
  refine continuousOn_ccSc_paramSc (F := fun z β => ccSc ρ (fun α => F z α β)) hρ
    (B := M / ρ) (fun β hβ => ?_) (fun z hz => ?_) (fun z hz β hβ => ?_)
  · exact continuousOn_ccSc_paramSc (F := fun z α => F z α β) hρ
      (fun α hα => hc α hα β hβ) (fun z hz => hcα z hz β hβ) (fun z hz α hα => hb z hz α hα β hβ)
  · exact continuousOn_ccSc_inner hρ (hcα z hz) (hcβ z hz) (hb z hz)
  · exact norm_ccSc_le hρ fun α hα => hb z hz α hα β hβ

/-! ## Regularity of Φ₁ -/

/-- Separate regularity of the integrand on `G1Sc` along curves s(z), w(z). -/
theorem regular_Z1A1Sc (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {ρ : ℝ}
    {s w : ℂ → ℂ} (hs : Differentiable ℂ s) (hw : Differentiable ℂ w) {S : Set ℂ}
    (hG : ∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      G1Sc (s z) (w z) α β) :
    (∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ∀ z ∈ S,
      DifferentiableAt ℂ (fun z => Z1tSc (s z - 1) (w z) α β * A1Eu q (s z) (w z) α β) z) ∧
    (∀ z ∈ S, ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ContinuousOn
      (fun α => Z1tSc (s z - 1) (w z) α β * A1Eu q (s z) (w z) α β) (Metric.sphere 0 ρ)) ∧
    (∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ContinuousOn
      (fun β => Z1tSc (s z - 1) (w z) α β * A1Eu q (s z) (w z) α β) (Metric.sphere 0 ρ)) := by
  refine ⟨fun α hα β hβ z hz => ?_, fun z hz β hβ => ?_, fun z hz α hα => ?_⟩
  · exact differentiableAt_Z1A1Sc_comp hZ hq hs hw (differentiable_const α)
      (differentiable_const β) (hG z hz α hα β hβ)
  · intro α hα
    exact (differentiableAt_Z1A1Sc_comp hZ hq (differentiable_const (s z))
      (differentiable_const (w z)) differentiable_id (differentiable_const β)
      (hG z hz α hα β hβ)).continuousAt.continuousWithinAt
  · intro β hβ
    exact (differentiableAt_Z1A1Sc_comp hZ hq (differentiable_const (s z))
      (differentiable_const (w z)) (differentiable_const α) differentiable_id
      (hG z hz α hα β hβ)).continuousAt.continuousWithinAt

/-- Holomorphy of Φ₁ along curves s(z), w(z), given a bound for the integrand. -/
theorem differentiableOn_Phi1Sc_comp (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {ρ : ℝ}
    (hρ : 0 < ρ) {s w : ℂ → ℂ} (hs : Differentiable ℂ s) (hw : Differentiable ℂ w)
    {U : Set ℂ} (hU : IsOpen U)
    (hG : ∀ z ∈ U, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      G1Sc (s z) (w z) α β) {M : ℝ}
    (hb : ∀ z ∈ U, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ‖Z1tSc (s z - 1) (w z) α β * A1Eu q (s z) (w z) α β‖ ≤ M) :
    DifferentiableOn ℂ (fun z => Phi1Sc q ρ (s z) (w z)) U := by
  obtain ⟨hd, hcα, hcβ⟩ := regular_Z1A1Sc hZ hq hs hw hG
  exact differentiableOn_ccSc2 (F := fun z α β => Z1tSc (s z - 1) (w z) α β *
    A1Eu q (s z) (w z) α β) hU hρ
    (fun α hα β hβ z hz => (hd α hα β hβ z hz).differentiableWithinAt) hcα hcβ hb

/-- Continuity of Φ₁ along curves s(z), w(z), given a bound for the integrand. -/
theorem continuousOn_Phi1Sc_comp (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {ρ : ℝ}
    (hρ : 0 < ρ) {s w : ℂ → ℂ} (hs : Differentiable ℂ s) (hw : Differentiable ℂ w)
    {S : Set ℂ}
    (hG : ∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      G1Sc (s z) (w z) α β) {M : ℝ}
    (hb : ∀ z ∈ S, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ‖Z1tSc (s z - 1) (w z) α β * A1Eu q (s z) (w z) α β‖ ≤ M) :
    ContinuousOn (fun z => Phi1Sc q ρ (s z) (w z)) S := by
  obtain ⟨hd, hcα, hcβ⟩ := regular_Z1A1Sc hZ hq hs hw hG
  exact continuousOn_ccSc2 (F := fun z α β => Z1tSc (s z - 1) (w z) α β *
    A1Eu q (s z) (w z) α β) hρ
    (fun α hα β hβ z hz => (hd α hα β hβ z hz).continuousAt.continuousWithinAt) hcα hcβ hb

/-- Bound for Φ₁ from a bound of the integrand on the torus. -/
theorem norm_Phi1Sc_le {q : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {s w : ℂ} {M : ℝ}
    (hb : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ‖Z1tSc (s - 1) w α β * A1Eu q s w α β‖ ≤ M) :
    ‖Phi1Sc q ρ s w‖ ≤ M / ρ / ρ :=
  norm_ccSc2_le (F := fun α β => Z1tSc (s - 1) w α β * A1Eu q s w α β) hρ hb

end ZetaGap.Paper1
