/-
  ZetaGap/Paper1/S4ScalingCont1.lean -- (eq:D1int) of paper 1 (lines 1256-1265; milestone M6f):
  𝒟₁(s) = (2πi)⁻¹∫_{(1)} K(w) ∂_β∂_α[Z^{(1)}A^{(1)}]_0 dw, first for 6/5 ≤ Re s ≤ 3/2
  (`calD_D1c_eq_lineInt_strip`: Perron formula, (eq:gen), prop:euler) and then, under RH, on
  `VSc ρ` by analytic continuation (`calD_D1c_eq_lineInt`, identity theorem; the right side is
  holomorphic in s by parameter integrals). Also `calD_D1c_eq_Dser`, `differentiableAt_calD_of`,
  `differentiableAt_Phi1Sc_w`, and the convenient form `exists_norm_Z1A1Sc_le'` of the master
  bound.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingInt1
import ZetaGap.Paper1.S4ScalingCauchy1
import ZetaGap.Paper1.S4ScalingPerron

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## A convenient form of the master bound -/

/-- The master bound with lower bounds d₁ for |x+α|, |x+β|, d₃ for |w−x|, d₄ for |w|, and
    |Im s| + |Im α| + |Im β| + 3 ≤ A. -/
theorem exists_norm_Z1A1Sc_le' (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime →
    ∀ s w α β : ℂ, G1Sc s w α β → -(1 / 10) ≤ (s - 1 + α).re → -(1 / 10) ≤ (s - 1 + β).re →
      -(1 / 10) ≤ (w - (s - 1)).re → -(1 / 10) ≤ (w + α).re → -(1 / 10) ≤ (w + β).re →
      ∀ d₁ d₃ d₄ A : ℝ, 0 < d₁ → 0 < d₃ → 0 < d₄ → d₁ ≤ ‖s - 1 + α‖ → d₁ ≤ ‖s - 1 + β‖ →
      d₃ ≤ ‖w - (s - 1)‖ → d₄ ≤ ‖w‖ → |s.im| + |α.im| + |β.im| + 3 ≤ A →
      ‖Z1tSc (s - 1) w α β * A1Eu q s w α β‖ ≤
        C * (1 + d₁⁻¹) ^ 2 * (1 + d₃⁻¹) * (1 + d₄⁻¹) * (|w.im| + A) ^ (47 / 80 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_norm_Z1A1Sc_le hZ
  refine ⟨C, hC, fun q hq s w α β hG r1 r2 r3 r5 r6 d₁ d₃ d₄ A h1 h3 h4 e1 e2 e3 e4 hA => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, n1, n2, n3, n4⟩ := hG
  refine (h q hq s w α β ⟨g1.le, g2.le, g3.le, g4.le, g5.le⟩ n1 n2 n3 n4 r1 r2 r3 r5 r6).trans ?_
  have i1 : 1 + ‖s - 1 + α‖⁻¹ ≤ 1 + d₁⁻¹ := by gcongr
  have i2 : 1 + ‖s - 1 + β‖⁻¹ ≤ 1 + d₁⁻¹ := by gcongr
  have i3 : 1 + ‖w - (s - 1)‖⁻¹ ≤ 1 + d₃⁻¹ := by gcongr
  have i4 : 1 + ‖w‖⁻¹ ≤ 1 + d₄⁻¹ := by gcongr
  have iT : (|s.im| + |w.im| + |α.im| + |β.im| + 3) ^ (47 / 80 : ℝ) ≤
      (|w.im| + A) ^ (47 / 80 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  calc C * (1 + ‖s - 1 + α‖⁻¹) * (1 + ‖s - 1 + β‖⁻¹) * (1 + ‖w - (s - 1)‖⁻¹) *
        (1 + ‖w‖⁻¹) * (|s.im| + |w.im| + |α.im| + |β.im| + 3) ^ (47 / 80 : ℝ)
      ≤ C * (1 + d₁⁻¹) * (1 + d₁⁻¹) * (1 + d₃⁻¹) * (1 + d₄⁻¹) *
        (|w.im| + A) ^ (47 / 80 : ℝ) := by gcongr
    _ = _ := by ring

/-! ## (eq:D1int) on the strip 6/5 ≤ Re s ≤ 3/2 -/

/-- 𝒟₁ built from the continuation D1c equals 𝒟₁ built from the series on Re s > 1 (y < q). -/
theorem calD_D1c_eq_Dser {θ : ℝ} {P : Polynomial ℝ} {q : ℕ} (hq : q.Prime)
    (hyq : ylen θ q < q) {s : ℂ} (hs : 1 < s.re) :
    calD θ P q D1c s = calD θ P q (Dser (cplxAF a1)) s := by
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
    rw [Dser_a1_eq hl0 hc.2.2.1 hcop hs]
  · rfl

/-- Holomorphy of 𝒟 for a family of holomorphic D(·; l, k'). -/
theorem differentiableAt_calD_of {θ : ℝ} {P : Polynomial ℝ} {q : ℕ} {Dc : ℕ → ℕ → ℂ → ℂ}
    {s : ℂ} (hDd : ∀ l k' : ℕ, DifferentiableAt ℂ (Dc l k') s) :
    DifferentiableAt ℂ (calD θ P q Dc) s := by
  unfold calD
  refine DifferentiableAt.fun_sum fun k hk => DifferentiableAt.fun_sum fun l _ => ?_
  split_ifs
  · have hk0 : (k : ℂ) ≠ 0 := by
      exact_mod_cast (show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega)
    exact ((((differentiableAt_const _).mul
      ((differentiableAt_id.sub_const 1).const_cpow (Or.inl hk0))).div_const _)).mul
      (hDd l (k * q))
  · exact differentiableAt_const _

/-- **(eq:D1int) on 6/5 ≤ Re s ≤ 3/2** (lines 1256-1265, before the continuation):
    𝒟₁(s) = (2πi)⁻¹∫_{(1)} K(w) ∂_β∂_α[Z^{(1)}A^{(1)}]_{α=β=0} dw, K = Σ_j p_j j!(log y)^{−j}
    y^w w^{−j−1}, the derivatives as Cauchy integrals on circles of radius ρ ≤ 1/20. -/
theorem calD_D1c_eq_lineInt_strip {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime)
    (hyq : ylen θ q < q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 20) {s : ℂ} (h1 : 6 / 5 ≤ s.re) (h2 : s.re ≤ 3 / 2) :
    calD θ P q D1c s = lineInt (fun w => perronKerS4 θ (Lq q) P w * Phi1Sc q ρ s w) 1 := by
  obtain ⟨Ca, hCa⟩ := exists_norm_a1_le
  rw [calD_D1c_eq_Dser hq hyq (by linarith), calD_Dser_eq_lineInt hθ hq hP0 hCa h1 h2]
  unfold lineInt
  congr 1
  congr 1
  funext t
  set w : ℂ := (1 : ℝ) + t * I
  have hw : w.re = 1 := by simp [w]
  show perronKerS4 θ (Lq q) P w * GfEu (cplxAF a1) q s w =
    perronKerS4 θ (Lq q) P w * Phi1Sc q ρ s w
  congr 1
  rw [GfEu_a1_eq_ccSc hq hρ hρ1 h1 h2 hw]
  unfold Phi1Sc
  refine ccSc_congr hρ.le fun β hβ => ccSc_congr hρ.le fun α hα => ?_
  have hα1 : |α.re| ≤ 1 / 10 := by
    have := abs_re_le_norm α; rw [mem_sphere_zero_iff_norm.mp hα] at this; linarith
  have hβ1 : |β.re| ≤ 1 / 10 := by
    have := abs_re_le_norm β; rw [mem_sphere_zero_iff_norm.mp hβ] at this; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  have hwa : 1 + w + α ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; rw [hw] at this
    linarith [(abs_le.mp hα1).1]
  have hwb : 1 + w + β ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; rw [hw] at this
    linarith [(abs_le.mp hβ1).1]
  rw [GfEu_f1_eq hq h1 (by simp; rw [hw]; linarith) hα1 hβ1, Z1tSc_eq_Z1Eu hs1 hwa hwb]

/-! ## Holomorphy of Φ₁ in w and of the w-integral in s -/

/-- A sufficient condition for `G1Sc`. -/
theorem G1Sc_of {s w α β : ℂ} (h1 : 9 / 10 < s.re) (h2 : -(1 / 10) < w.re)
    (h3 : (s - 1 - w).re < 1 / 5) (hα : ‖α‖ < 1 / 10) (hβ : ‖β‖ < 1 / 10)
    (hαs : ‖α‖ < ‖s - 1‖) (hβs : ‖β‖ < ‖s - 1‖) (hw : w ≠ s - 1) (hw0 : w ≠ 0) :
    G1Sc s w α β := by
  refine ⟨h1, h2, h3, (abs_re_le_norm α).trans_lt hα, (abs_re_le_norm β).trans_lt hβ, ?_, ?_,
    sub_ne_zero.mpr hw, hw0⟩
  · intro h; rw [show α = -(s - 1) by linear_combination h, norm_neg] at hαs; exact lt_irrefl _ hαs
  · intro h; rw [show β = -(s - 1) by linear_combination h, norm_neg] at hβs; exact lt_irrefl _ hβs

theorem differentiableAt_perronKerS4 (θ L : ℝ) (P : Polynomial ℝ) {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℂ (perronKerS4 θ L P) w := by
  unfold perronKerS4
  have : (fun w => ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℂ) * (j.factorial : ℂ) /
      ((θ * L : ℝ) : ℂ) ^ j * Complex.exp (((θ * L : ℝ) : ℂ) * w) / w ^ (j + 1)) =
      fun w => ∑ j ∈ Finset.range (P.natDegree + 1), ((P.coeff j : ℂ) * (j.factorial : ℂ) /
      ((θ * L : ℝ) : ℂ) ^ j * Complex.exp (((θ * L : ℝ) : ℂ) * w) / w ^ (j + 1)) := rfl
  refine DifferentiableAt.fun_sum fun j _ => ?_
  exact ((differentiableAt_const _).mul ((differentiableAt_const _).mul differentiableAt_id).cexp).div
    (differentiableAt_id.pow _) (pow_ne_zero _ hw)

/-- Φ₁(s,·) is holomorphic at w₀ if the conditions of `G1Sc` (and the real-part conditions of
    the master bound) hold on a disc of radius δ about w₀, with 2δ < |w₀ − x|, 2δ < |w₀|. -/
theorem differentiableAt_Phi1Sc_w (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {ρ : ℝ}
    (hρ : 0 < ρ) {s w₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hsρ : ρ < ‖s - 1‖)
    (hc : ∀ w ∈ Metric.ball w₀ δ, ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      G1Sc s w α β ∧ -(1 / 10) ≤ (s - 1 + α).re ∧ -(1 / 10) ≤ (s - 1 + β).re ∧
        -(1 / 10) ≤ (w - (s - 1)).re ∧ -(1 / 10) ≤ (w + α).re ∧ -(1 / 10) ≤ (w + β).re)
    (h3 : 2 * δ < ‖w₀ - (s - 1)‖) (h4 : 2 * δ < ‖w₀‖) :
    DifferentiableAt ℂ (fun w => Phi1Sc q ρ s w) w₀ := by
  obtain ⟨C, hC, hM⟩ := exists_norm_Z1A1Sc_le' hZ
  have hd := differentiableOn_Phi1Sc_comp hZ hq hρ (s := fun _ => s) (w := id)
    (differentiable_const s) differentiable_id (U := Metric.ball w₀ δ) Metric.isOpen_ball
    (fun w hw α hα β hβ => (hc w hw α hα β hβ).1)
    (M := C * (1 + (‖s - 1‖ - ρ)⁻¹) ^ 2 * (1 + δ⁻¹) * (1 + δ⁻¹) *
      ((|w₀.im| + δ) + (|s.im| + 2 * ρ + 3)) ^ (47 / 80 : ℝ)) ?_
  · exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  intro w hw α hα β hβ
  obtain ⟨hG, r1, r2, r3, r5, r6⟩ := hc w hw α hα β hβ
  have hα1 : ‖α‖ = ρ := mem_sphere_zero_iff_norm.mp hα
  have hβ1 : ‖β‖ = ρ := mem_sphere_zero_iff_norm.mp hβ
  have hwd : ‖w - w₀‖ < δ := by rw [← dist_eq_norm]; exact hw
  have e1 : ‖s - 1‖ - ρ ≤ ‖s - 1 + α‖ := by
    have := norm_sub_norm_le (s - 1) (-α); rw [norm_neg, sub_neg_eq_add] at this; linarith
  have e2 : ‖s - 1‖ - ρ ≤ ‖s - 1 + β‖ := by
    have := norm_sub_norm_le (s - 1) (-β); rw [norm_neg, sub_neg_eq_add] at this; linarith
  have e3 : δ ≤ ‖w - (s - 1)‖ := by
    have := norm_sub_norm_le (w₀ - (s - 1)) (w₀ - w)
    have h' : ‖w₀ - w‖ = ‖w - w₀‖ := norm_sub_rev _ _
    rw [show w₀ - (s - 1) - (w₀ - w) = w - (s - 1) by ring] at this; linarith
  have e4 : δ ≤ ‖w‖ := by
    have := norm_sub_norm_le w₀ (w₀ - w)
    have h' : ‖w₀ - w‖ = ‖w - w₀‖ := norm_sub_rev _ _
    rw [show w₀ - (w₀ - w) = w by ring] at this; linarith
  have hA : |s.im| + |α.im| + |β.im| + 3 ≤ |s.im| + 2 * ρ + 3 := by
    linarith [abs_im_le_norm α, abs_im_le_norm β]
  have hwi : |w.im| ≤ |w₀.im| + δ := by
    have := abs_im_le_norm (w - w₀); simp only [sub_im] at this
    linarith [abs_sub_abs_le_abs_sub w.im w₀.im]
  refine (hM q hq s w α β hG r1 r2 r3 r5 r6 _ _ _ _ (by linarith) hδ hδ e1 e2 e3 e4 hA).trans ?_
  gcongr

/-- Coordinates of a point of a ball. -/
theorem re_im_of_mem_ball {w w₀ : ℂ} {δ : ℝ} (h : w ∈ Metric.ball w₀ δ) :
    |w.re - w₀.re| < δ ∧ |w.im - w₀.im| < δ := by
  rw [Metric.mem_ball, dist_eq_norm] at h
  have h1 := abs_re_le_norm (w - w₀)
  have h2 := abs_im_le_norm (w - w₀)
  simp only [sub_re, sub_im] at h1 h2
  exact ⟨h1.trans_lt h, h2.trans_lt h⟩

/-- ‖c + it‖⁻² = (c² + t²)⁻¹. -/
theorem norm_line_inv_sq (c t : ℝ) : ‖(c : ℂ) + t * I‖⁻¹ ^ 2 = (c ^ 2 + t ^ 2)⁻¹ := by
  rw [inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring_nf

/-- y = q^θ = e^{θL}. -/
theorem ylen_eq_exp {θ : ℝ} {q : ℕ} (hq : 0 < q) : ylen θ q = Real.exp (θ * Lq q) := by
  unfold ylen Lq
  rw [Real.rpow_def_of_pos (by exact_mod_cast hq), mul_comm]

/-- **(eq:D1int)** (lines 1256-1265): under RH, for 0 < ρ < 1/40 and s in `VSc ρ` (in particular
    on the circle |s − 1| = 2ρ), 𝒟₁(s) = (2πi)⁻¹∫_{(1)} K(w) Φ₁(s,w) dw, Φ₁ = ∂_β∂_α[Z^{(1)}A^{(1)}]_0
    as Cauchy integrals of radius ρ. The continuation in s from 6/5 ≤ Re s ≤ 3/2 is the identity
    theorem on `VSc ρ`. -/
theorem calD_D1c_eq_lineInt (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime)
    (hyq : ylen θ q < q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1 / 40) {s : ℂ} (hs : s ∈ VSc ρ) :
    calD θ P q D1c s = lineInt (fun w => perronKerS4 θ (Lq q) P w * Phi1Sc q ρ s w) 1 := by
  have hL : 0 < Lq q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hθL : 0 < θ * Lq q := mul_pos hθ hL
  refine eqOn_VSc hρ (by linarith) (fun z hz => ?_) (fun s0 hs0 => ?_)
    (fun z h1 h2 => calD_D1c_eq_lineInt_strip hθ hq hyq hP0 hρ (by linarith) h1.le h2.le) hs
  · have hz1 := norm_sub_one_gt_of_mem_VSc hz
    have hzne : z ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at hz1; linarith
    exact (differentiableAt_calD_of fun l k' =>
      differentiableAt_D1c hZ l k' (by linarith [hz.1]) hzne).differentiableWithinAt
  -- holomorphy of the right side near s0
  have hs01 := norm_sub_one_gt_of_mem_VSc hs0
  set δ := (‖s0 - 1‖ - ρ) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set U0 := VSc ρ ∩ Metric.ball s0 δ
  have hU0 : IsOpen U0 := (isOpen_VSc ρ).inter Metric.isOpen_ball
  have hs0U : s0 ∈ U0 := ⟨hs0, Metric.mem_ball_self hδ⟩
  obtain ⟨C, hC, hM⟩ := exists_norm_Z1A1Sc_le' hZ
  set A := |s0.im| + δ + 2 * ρ + 3 with hAdef
  have hA1 : 1 ≤ A := by rw [hAdef]; linarith [abs_nonneg s0.im]
  have hzfacts : ∀ z ∈ U0, 19 / 20 < z.re ∧ z.re < 3 / 2 ∧ ρ + δ ≤ ‖z - 1‖ ∧
      |z.im| ≤ |s0.im| + δ := by
    intro z hz
    obtain ⟨hzV, hzb⟩ := hz
    have hzd : ‖z - s0‖ < δ := by rw [← dist_eq_norm]; exact hzb
    refine ⟨hzV.1, hzV.2.1, ?_, ?_⟩
    · have := norm_sub_norm_le (s0 - 1) (s0 - z)
      have h' : ‖s0 - z‖ = ‖z - s0‖ := norm_sub_rev _ _
      rw [show s0 - 1 - (s0 - z) = z - 1 by ring] at this; linarith
    · have := (re_im_of_mem_ball hzb).2
      linarith [abs_sub_abs_le_abs_sub z.im s0.im]
  set W : ℝ → ℂ := fun t => (1 : ℝ) + t * I with hW
  have hWre : ∀ t, (W t).re = 1 := fun t => by simp [hW]
  have hWim : ∀ t, (W t).im = t := fun t => by simp [hW]
  set M : ℝ → ℝ := fun t => C * (1 + δ⁻¹) ^ 2 * (1 + (1 / 2 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) *
    (|t| + A) ^ (47 / 80 : ℝ) with hMdef
  have hcond : ∀ z ∈ U0, ∀ t : ℝ, ∀ α ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ β ∈ Metric.sphere (0 : ℂ) ρ, G1Sc z (W t) α β ∧
        ‖Z1tSc (z - 1) (W t) α β * A1Eu q z (W t) α β‖ ≤ M t := by
    intro z hz t α hα β hβ
    obtain ⟨z1, z2, z3, z4⟩ := hzfacts z hz
    have hα1 : ‖α‖ = ρ := mem_sphere_zero_iff_norm.mp hα
    have hβ1 : ‖β‖ = ρ := mem_sphere_zero_iff_norm.mp hβ
    have aα := abs_re_le_norm α
    have aβ := abs_re_le_norm β
    have iα := abs_im_le_norm α
    have iβ := abs_im_le_norm β
    rw [hα1] at aα iα
    rw [hβ1] at aβ iβ
    have hG : G1Sc z (W t) α β := G1Sc_of (by linarith) (by rw [hWre]; norm_num)
      (by simp only [sub_re, one_re, hWre]; linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
      (fun h => by have := congrArg Complex.re h; simp only [sub_re, one_re, hWre] at this; linarith)
      (fun h => by have := congrArg Complex.re h; simp only [zero_re, hWre] at this; norm_num at this)
    refine ⟨hG, ?_⟩
    have r1 : -(1 / 10) ≤ (z - 1 + α).re := by
      simp only [add_re, sub_re, one_re]; linarith [(abs_le.mp aα).1]
    have r2 : -(1 / 10) ≤ (z - 1 + β).re := by
      simp only [add_re, sub_re, one_re]; linarith [(abs_le.mp aβ).1]
    have r3 : -(1 / 10) ≤ (W t - (z - 1)).re := by
      simp only [sub_re, one_re, hWre]; linarith
    have r5 : -(1 / 10) ≤ (W t + α).re := by
      simp only [add_re, hWre]; linarith [(abs_le.mp aα).1]
    have r6 : -(1 / 10) ≤ (W t + β).re := by
      simp only [add_re, hWre]; linarith [(abs_le.mp aβ).1]
    have e1 : δ ≤ ‖z - 1 + α‖ := by
      have := norm_sub_norm_le (z - 1) (-α); rw [norm_neg, sub_neg_eq_add] at this; linarith
    have e2 : δ ≤ ‖z - 1 + β‖ := by
      have := norm_sub_norm_le (z - 1) (-β); rw [norm_neg, sub_neg_eq_add] at this; linarith
    have e3 : 1 / 2 ≤ ‖W t - (z - 1)‖ := by
      have := re_le_norm (W t - (z - 1)); simp only [sub_re, one_re, hWre] at this; linarith
    have e4 : 1 ≤ ‖W t‖ := by
      have := re_le_norm (W t); rw [hWre] at this; exact this
    have hAA : |z.im| + |α.im| + |β.im| + 3 ≤ A := by rw [hAdef]; linarith
    have := hM q hq z (W t) α β hG r1 r2 r3 r5 r6 δ (1 / 2) 1 A hδ (by norm_num) one_pos
      e1 e2 e3 e4 hAA
    rwa [hWim] at this
  set K0 : ℝ := Real.exp (θ * Lq q) * kapSc θ (Lq q) P 1 *
    (C * (1 + δ⁻¹) ^ 2 * (1 + (1 / 2 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) / ρ / ρ) with hK0
  have hb : ∀ z ∈ U0, ∀ t : ℝ, ‖perronKerS4 θ (Lq q) P (W t) * Phi1Sc q ρ z (W t)‖ ≤
      K0 * ((|t| + A) ^ (47 / 80 : ℝ) * (1 + t ^ 2)⁻¹) := by
    intro z hz t
    have hK := norm_perronKerS4_le hθL hP0 one_pos (w := W t)
      (by have := re_le_norm (W t); rw [hWre] at this; exact this)
    rw [hWre, mul_one, hW, norm_line_inv_sq, one_pow] at hK
    have hP := norm_Phi1Sc_le (q := q) hρ (s := z) (w := W t) (M := M t)
      (fun α hα β hβ => (hcond z hz t α hα β hβ).2)
    rw [norm_mul]
    have hkap := kapSc_nonneg hθL one_pos P
    calc ‖perronKerS4 θ (Lq q) P (W t)‖ * ‖Phi1Sc q ρ z (W t)‖
        ≤ (Real.exp (θ * Lq q) * kapSc θ (Lq q) P 1 * (1 + t ^ 2)⁻¹) * (M t / ρ / ρ) :=
          mul_le_mul hK hP (norm_nonneg _) (by positivity)
      _ = _ := by rw [hK0, hMdef]; ring
  have hint : Integrable (fun t : ℝ => K0 * ((|t| + A) ^ (47 / 80 : ℝ) * (1 + t ^ 2)⁻¹)) :=
    (integrable_rpow_div_sqSc hA1 (by norm_num) (by norm_num)).const_mul K0
  have hd : ∀ t : ℝ, DifferentiableOn ℂ
      (fun z => perronKerS4 θ (Lq q) P (W t) * Phi1Sc q ρ z (W t)) U0 := fun t =>
    (differentiableOn_const _).mul (differentiableOn_Phi1Sc_comp hZ hq hρ (s := id)
      (w := fun _ => W t) differentiable_id (differentiable_const _) hU0
      (fun z hz α hα β hβ => (hcond z hz t α hα β hβ).1)
      (fun z hz α hα β hβ => (hcond z hz t α hα β hβ).2))
  have hm : ∀ z ∈ U0, AEStronglyMeasurable
      (fun t : ℝ => perronKerS4 θ (Lq q) P (W t) * Phi1Sc q ρ z (W t)) volume := by
    intro z hz
    obtain ⟨z1, z2, z3, z4⟩ := hzfacts z hz
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun t => ?_)
    have hWc : Continuous W := by rw [hW]; fun_prop
    have hW0 : W t ≠ 0 := fun h => by have := congrArg Complex.re h; rw [hWre] at this; simp at this
    refine ((differentiableAt_perronKerS4 _ _ P hW0).continuousAt.comp hWc.continuousAt).mul
      (ContinuousAt.comp (g := fun w => Phi1Sc q ρ z w) ?_ hWc.continuousAt)
    refine (differentiableAt_Phi1Sc_w hZ hq hρ (δ := 1 / 8) (by norm_num) (by linarith)
      (fun w hw α hα β hβ => ?_) ?_ ?_).continuousAt
    · obtain ⟨hwr, -⟩ := re_im_of_mem_ball hw
      rw [hWre] at hwr
      have hwr' := abs_lt.mp hwr
      have hα1 : ‖α‖ = ρ := mem_sphere_zero_iff_norm.mp hα
      have hβ1 : ‖β‖ = ρ := mem_sphere_zero_iff_norm.mp hβ
      have aα := abs_re_le_norm α
      have aβ := abs_re_le_norm β
      rw [hα1] at aα
      rw [hβ1] at aβ
      refine ⟨G1Sc_of (by linarith) (by linarith) (by simp only [sub_re, one_re]; linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (fun h => by have := congrArg Complex.re h; simp only [sub_re, one_re] at this; linarith)
        (fun h => by have := congrArg Complex.re h; simp only [zero_re] at this; linarith),
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [add_re, sub_re, one_re]; linarith [(abs_le.mp aα).1]
      · simp only [add_re, sub_re, one_re]; linarith [(abs_le.mp aβ).1]
      · simp only [sub_re, one_re]; linarith
      · simp only [add_re]; linarith [(abs_le.mp aα).1]
      · simp only [add_re]; linarith [(abs_le.mp aβ).1]
    · have := re_le_norm (W t - (z - 1)); simp only [sub_re, one_re, hWre] at this; linarith
    · have := re_le_norm (W t); rw [hWre] at this; linarith
  have key := differentiableOn_lineInt_paramSc (F := fun z w => perronKerS4 θ (Lq q) P w *
    Phi1Sc q ρ z w) (c := 1) hU0 hint (fun t => hd t) (fun z hz => hm z hz) (fun z hz t => hb z hz t)
  exact (key.differentiableAt (hU0.mem_nhds hs0U)).differentiableWithinAt

end ZetaGap.Paper1
