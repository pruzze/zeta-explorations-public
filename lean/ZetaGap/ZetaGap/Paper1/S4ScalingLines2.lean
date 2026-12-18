/-
  ZetaGap/Paper1/S4ScalingLines2.lean -- for Lemma lem:scaling of paper 1, ν = 2 (lines
  1316-1346; milestone M6f; Opus helper, statements fixed by the prover): Fubini for the term
  with Re w' = −1/20 (`lineInt_TASc_swap`), the integrability of the five line integrands
  (`integrable_TASc`, `integrable_TBSc`, `integrable_TAaSc`, `integrable_TAbSc`,
  `integrable_TAcSc`), and the bounds of the four line terms (`exists_norm_lines2Sc_le`:
  three O(y^{−1/20}L⁸), the residue at w = −w' O(L³)).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingMain2a

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Generic facts -/

private theorem scL2_rho {q : ℕ} (hL40 : 40 ≤ Lq q) :
    0 < 1 / (8 * Lq q) ∧ 1 / (8 * Lq q) ≤ 1 / 320 := by
  have hL : 0 < Lq q := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- A continuous function with the standard majorant A(|t|+4)^a(1+t²)⁻¹ (a < 1) is integrable. -/
theorem scL2_integrable_of_maj {f : ℝ → ℂ} {A a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ A * ((|t| + 4) ^ a * (1 + t ^ 2)⁻¹)) :
    Integrable f :=
  ((integrable_rpow_div_sqSc (A := 4) (by norm_num) ha ha1).const_mul A).mono'
    hc.aestronglyMeasurable (Eventually.of_forall hb)

/-- Continuity along a vertical line from continuity on a bounded piece of the line. -/
theorem scL2_continuousAt_line {G : ℂ → ℂ} {c t : ℝ}
    (h : ContinuousOn G {z : ℂ | z.re = c ∧ |z.im| < |t| + 1}) :
    ContinuousAt (fun s : ℝ => G ((c : ℂ) + s * I)) t := by
  have hW : Continuous (fun s : ℝ => (c : ℂ) + s * I) := by fun_prop
  have hm : MapsTo (fun s : ℝ => (c : ℂ) + s * I) (Ioo (t - 1) (t + 1))
      {z : ℂ | z.re = c ∧ |z.im| < |t| + 1} := by
    intro s hs
    refine ⟨by simp, ?_⟩
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
    have := abs_sub_abs_le_abs_sub s t
    have h1 : |s - t| < 1 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    linarith
  exact (h.comp hW.continuousOn hm).continuousAt (Ioo_mem_nhds (by linarith) (by linarith))

/-- Points of a vertical line. -/
private theorem scL2_line (c t : ℝ) : (((c : ℝ) : ℂ) + t * I).re = c ∧
    (((c : ℝ) : ℂ) + t * I).im = t := by
  constructor <;> simp

/-- |Re z| ≤ ‖z‖ on the line Re = −1/20: ‖z‖ ≥ 1/20. -/
private theorem scL2_norm_ge_of_re {z : ℂ} {c : ℝ} (hc : 0 ≤ c) (h : z.re = c ∨ z.re = -c) :
    c ≤ ‖z‖ := by
  have := abs_re_le_norm z
  rcases h with h | h <;> rw [h] at this
  · rwa [abs_of_nonneg hc] at this
  · rwa [abs_neg, abs_of_nonneg hc] at this

/-! ## Continuity of Φ₂ in each variable -/

/-- Continuity of Φ₂(1+x, w, w') in w (holomorphy on the strip, w + w' ≠ 0). -/
theorem scL2_continuousAt_Phi2_w (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) (hL40 : 40 ≤ Lq q)
    {x w w' : ℂ} (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) (h1 : -(1 / 16) ≤ w.re)
    (h2 : 2 * (1 / (8 * Lq q)) < ‖w‖) (h3 : -(1 / 16) ≤ w'.re) (h4 : w + w' ≠ 0) :
    ContinuousAt (fun w => Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') w := by
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  exact ((differentiableAt_Psi2Sc_strip_w hZ hq hρ hρs hx h1 h2 h3).div
    (differentiableAt_id.add (differentiableAt_const _)) h4).continuousAt

/-- Continuity of Φ₂(1+x, w, w') in w'. -/
theorem scL2_continuousAt_Phi2_w' (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) (hL40 : 40 ≤ Lq q)
    {x w w' : ℂ} (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) (h1 : -(1 / 16) ≤ w.re)
    (h2 : 2 * (1 / (8 * Lq q)) < ‖w‖) (h3 : -(1 / 16) ≤ w'.re) (h4 : w + w' ≠ 0) :
    ContinuousAt (fun w' => Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') w' := by
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  exact ((differentiableAt_Psi2Sc_strip_w' hZ hq hρ hρs hx h1 h2 h3).div
    ((differentiableAt_const _).add differentiableAt_id) h4).continuousAt

/-- Joint continuity of Ψ₂(1+x, w, w') near (a, b). -/
theorem scL2_continuousAt_Psi2_joint (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime)
    (hL40 : 40 ≤ Lq q) {x : ℂ} (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) {a b : ℂ}
    (ha : -(1 / 20) ≤ a.re) (ha' : 1 / 20 ≤ ‖a‖) (hb : -(1 / 20) ≤ b.re)
    (hab : -(3 / 40) ≤ (a + b).re) :
    ContinuousAt (fun p : ℂ × ℂ => Psi2Sc q (1 / (8 * Lq q)) (1 + x) p.1 p.2) (a, b) := by
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  obtain ⟨C, hC, hM⟩ := exists_norm_Psi2Sc_strip_le hZ
  have hball : ∀ z z₀ : ℂ, z ∈ Metric.ball z₀ (1 / 80 : ℝ) → z₀.re - (1 / 80 : ℝ) ≤ z.re ∧ z.re ≤ z₀.re + (1 / 80 : ℝ) ∧
      ‖z₀‖ - (1 / 80 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ ‖z₀‖ + (1 / 80 : ℝ) ∧ |z.im| ≤ |z₀.im| + (1 / 80 : ℝ) := by
    intro z z₀ hz
    obtain ⟨h1, h2⟩ := re_im_of_mem_ball hz
    have hn : ‖z - z₀‖ < (1 / 80 : ℝ) := by rw [← dist_eq_norm]; exact hz
    have n1 := norm_sub_norm_le z₀ (z₀ - z)
    rw [show z₀ - (z₀ - z) = z by ring, norm_sub_rev] at n1
    have n2 := norm_le_norm_add_norm_sub' z z₀
    refine ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2], by linarith,
      by linarith, by linarith [abs_sub_abs_le_abs_sub z.im z₀.im]⟩
  refine continuousAt_uncurry_of_holoSc (f := fun w w' => Psi2Sc q (1 / (8 * Lq q)) (1 + x) w w')
    (R := 1 / 80) (M := C * Lq q ^ 6 * (1 + (1 / 40 : ℝ)⁻¹) * (1 + (3 / 80 : ℝ)⁻¹) *
      (1 + (‖a‖ + (1 / 80 : ℝ) + (‖b‖ + (1 / 80 : ℝ)))) *
      ((|a.im| + (1 / 80 : ℝ) + 4) ^ (73 / 80 : ℝ) * (|b.im| + (1 / 80 : ℝ) + 4) ^ (73 / 80 : ℝ)))
    (by norm_num) ?_ ?_ ?_
  · intro w' hw' w hw
    obtain ⟨b1, -, -, -, -⟩ := hball w' b hw'
    obtain ⟨a1, -, a3, -, -⟩ := hball w a hw
    exact (differentiableAt_Psi2Sc_strip_w hZ hq hρ hρs hx (by linarith) (by linarith)
      (by linarith)).differentiableWithinAt
  · intro w' hw' w hw
    obtain ⟨b1, b2, -, b4, b5⟩ := hball w' b hw'
    obtain ⟨a1, a2, a3, a4, a5⟩ := hball w a hw
    have e3 : 1 / 40 ≤ ‖w - x‖ := by have := norm_sub_norm_le w x; rw [hx] at this; linarith
    have hs : -(1 / 10) ≤ (w + w').re := by simp only [add_re] at hab ⊢; linarith
    refine (hM q hq hL40 x w w' hx (by linarith) (by linarith) hs (1 / 40) (3 / 80)
      (by norm_num) (by linarith) e3 (by linarith)).trans ?_
    have hn : ‖w + w'‖ ≤ ‖a‖ + (1 / 80 : ℝ) + (‖b‖ + (1 / 80 : ℝ)) := (norm_add_le _ _).trans (by linarith)
    have r1 : (|w.im| + 4) ^ (73 / 80 : ℝ) ≤ (|a.im| + (1 / 80 : ℝ) + 4) ^ (73 / 80 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have r2 : (|w'.im| + 4) ^ (73 / 80 : ℝ) ≤ (|b.im| + (1 / 80 : ℝ) + 4) ^ (73 / 80 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hL : 0 < Lq q := by linarith
    have h0 : 0 ≤ C * Lq q ^ 6 * (1 + (1 / 40 : ℝ)⁻¹) * (1 + (3 / 80 : ℝ)⁻¹) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h0)
      (mul_le_mul r1 r2 (by positivity) (by positivity)) (by positivity)
      (mul_nonneg h0 (by positivity))
  · exact (differentiableAt_Psi2Sc_strip_w' hZ hq hρ hρs hx (by linarith) (by linarith)
      (by linarith)).continuousAt

/-! ## Φ₂ on the lines and the circle -/

private theorem scL2_xre {q : ℕ} (hL40 : 40 ≤ Lq q) {x : ℂ} (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) :
    |x.re| ≤ 1 / 160 ∧ |x.im| ≤ 1 / 160 ∧ ‖x‖ ≤ 1 / 160 := by
  obtain ⟨-, hρs⟩ := scL2_rho hL40
  have h1 := abs_re_le_norm x
  have h2 := abs_im_le_norm x
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Φ₂ on Re w = 1, Re w' = −1/20. -/
theorem scL2_Phi2_P1 (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → 40 ≤ Lq q →
    ∀ x w w' : ℂ, ‖x‖ = 2 * (1 / (8 * Lq q)) → w.re = 1 → w'.re = -(1 / 20) →
      ‖Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w'‖ ≤
        C * Lq q ^ 6 * ((|w.im| + 4) ^ (73 / 80 : ℝ) * (|w'.im| + 4) ^ (73 / 80 : ℝ)) := by
  obtain ⟨C, hC, hM⟩ := exists_norm_Phi2Sc_strip_le hZ
  refine ⟨C * 18, by positivity, fun q hq hL40 x w w' hx hw hw' => ?_⟩
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  obtain ⟨hxr, -, -⟩ := scL2_xre hL40 hx
  have e3 : 1 / 2 ≤ ‖w - x‖ := by
    have := re_le_norm (w - x); simp only [sub_re, hw] at this; linarith [(abs_le.mp hxr).2]
  have e4 : 1 ≤ ‖w‖ := by have := re_le_norm w; rwa [hw] at this
  have e5 : 1 / 2 ≤ ‖w + w'‖ := by
    have := re_le_norm (w + w'); simp only [add_re, hw, hw'] at this; linarith
  refine (hM q hq hL40 x w w' hx (by rw [hw]; norm_num) (by rw [hw']; norm_num)
    (by simp only [add_re, hw, hw']; norm_num) (1 / 2) 1 (1 / 2) (by norm_num) (by linarith)
    (by norm_num) e3 e4 e5).trans (le_of_eq ?_)
  rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, inv_one]
  ring

/-- Φ₂ on Re w = Re w' = −1/20. -/
theorem scL2_Phi2_P2 (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → 40 ≤ Lq q →
    ∀ x w w' : ℂ, ‖x‖ = 2 * (1 / (8 * Lq q)) → w.re = -(1 / 20) → w'.re = -(1 / 20) →
      ‖Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w'‖ ≤
        C * Lq q ^ 6 * ((|w.im| + 4) ^ (73 / 80 : ℝ) * (|w'.im| + 4) ^ (73 / 80 : ℝ)) := by
  obtain ⟨C, hC, hM⟩ := exists_norm_Phi2Sc_strip_le hZ
  refine ⟨C * 9471, by positivity, fun q hq hL40 x w w' hx hw hw' => ?_⟩
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  obtain ⟨hxr, -, -⟩ := scL2_xre hL40 hx
  have e3 : 1 / 40 ≤ ‖w - x‖ := by
    have := re_le_norm (x - w); rw [norm_sub_rev] at this; simp only [sub_re, hw] at this
    linarith [(abs_le.mp hxr).1]
  have e4 : 1 / 20 ≤ ‖w‖ := scL2_norm_ge_of_re (by norm_num) (Or.inr hw)
  have e5 : 1 / 10 ≤ ‖w + w'‖ := scL2_norm_ge_of_re (by norm_num)
    (Or.inr (by simp only [add_re, hw, hw']; norm_num))
  refine (hM q hq hL40 x w w' hx (by rw [hw]; norm_num) (by rw [hw']; norm_num)
    (by simp only [add_re, hw, hw']; norm_num) (1 / 40) (1 / 20) (1 / 10) (by norm_num)
    (by linarith) (by norm_num) e3 e4 e5).trans (le_of_eq ?_)
  rw [show (1 / 40 : ℝ)⁻¹ = 40 by norm_num, show (1 / 20 : ℝ)⁻¹ = 20 by norm_num,
    show (1 / 10 : ℝ)⁻¹ = 10 by norm_num]
  ring

/-- Φ₂ on |w| = 4ρ, Re w' = −1/20. -/
theorem scL2_Phi2_P3 (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → 40 ≤ Lq q →
    ∀ x w w' : ℂ, ‖x‖ = 2 * (1 / (8 * Lq q)) → ‖w‖ = 4 * (1 / (8 * Lq q)) →
      w'.re = -(1 / 20) →
      ‖Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w'‖ ≤ C * Lq q ^ 8 * (|w'.im| + 4) ^ (73 / 80 : ℝ) := by
  obtain ⟨C, hC, hM⟩ := exists_norm_Phi2Sc_strip_le hZ
  refine ⟨C * 15 * 41 * 5, by positivity, fun q hq hL40 x w w' hx hw hw' => ?_⟩
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  have hL : 0 < Lq q := by linarith
  have hwre := abs_re_le_norm w
  have hwim := abs_im_le_norm w
  rw [hw] at hwre hwim
  have e3 : 2 * (1 / (8 * Lq q)) ≤ ‖w - x‖ := by
    have := norm_sub_norm_le w x; rw [hx, hw] at this; linarith
  have hw'n : 1 / 20 ≤ ‖w'‖ := scL2_norm_ge_of_re (by norm_num) (Or.inr hw')
  have e5 : 1 / 40 ≤ ‖w + w'‖ := by
    have := norm_sub_norm_le w' (-w); rw [norm_neg, sub_neg_eq_add, hw, add_comm] at this
    linarith
  have h := hM q hq hL40 x w w' hx (by linarith [(abs_le.mp hwre).1]) (by rw [hw']; norm_num)
    (by simp only [add_re, hw']; linarith [(abs_le.mp hwre).1]) (2 * (1 / (8 * Lq q)))
    (4 * (1 / (8 * Lq q))) (1 / 40) (by positivity) (by linarith) (by norm_num) e3 hw.ge e5
  have i3 : (2 * (1 / (8 * Lq q)))⁻¹ = 4 * Lq q := by field_simp; ring
  have i4 : (4 * (1 / (8 * Lq q)))⁻¹ = 2 * Lq q := by field_simp; ring
  rw [i3, i4] at h
  have h15 : (1 + 4 * Lq q) * (1 + 2 * Lq q) ≤ 15 * Lq q ^ 2 := by nlinarith
  have h5 : (|w.im| + 4) ^ (73 / 80 : ℝ) ≤ 5 := by
    calc (|w.im| + 4) ^ (73 / 80 : ℝ) ≤ (5 : ℝ) ^ (1 : ℝ) :=
          (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      _ = 5 := Real.rpow_one 5
  have hp : 0 ≤ (|w'.im| + 4) ^ (73 / 80 : ℝ) := by positivity
  refine h.trans ?_
  calc C * Lq q ^ 6 * (1 + 4 * Lq q) * (1 + 2 * Lq q) * (1 + (1 / 40 : ℝ)⁻¹) *
        ((|w.im| + 4) ^ (73 / 80 : ℝ) * (|w'.im| + 4) ^ (73 / 80 : ℝ))
      = C * Lq q ^ 6 * ((1 + 4 * Lq q) * (1 + 2 * Lq q)) * 41 *
        ((|w.im| + 4) ^ (73 / 80 : ℝ) * (|w'.im| + 4) ^ (73 / 80 : ℝ)) := by
          rw [show (1 / 40 : ℝ)⁻¹ = 40 by norm_num]; ring
    _ ≤ C * Lq q ^ 6 * (15 * Lq q ^ 2) * 41 * (5 * (|w'.im| + 4) ^ (73 / 80 : ℝ)) := by
        gcongr
    _ = _ := by ring

/-! ## Small facts on the lines -/

private theorem scL2_ne_of_re {z : ℂ} {r : ℝ} (h : z.re = r) (hr : r ≠ 0) : z ≠ 0 := by
  intro h0; rw [h0, zero_re] at h; exact hr h.symm

private theorem scL2_contK (θ L : ℝ) (P : Polynomial ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ContinuousAt (fun t : ℝ => perronKerS4 θ L P ((c : ℂ) + t * I)) t :=
  ContinuousAt.comp (g := perronKerS4 θ L P)
    (differentiableAt_perronKerS4 θ L P (scL2_ne_of_re (scL2_line c t).1 hc)).continuousAt
    (by fun_prop : Continuous fun t : ℝ => (c : ℂ) + t * I).continuousAt

private theorem scL2_rpow_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (u + 4) ^ (73 / 80 : ℝ) ≤ (v + 4) ^ (73 / 80 : ℝ) :=
  Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)

/-! ## Integrability on the lines -/

/-- Integrability of K(w)G_B(w) on Re w = 1 (G_B the w'-circle integral). -/
theorem integrable_TBSc (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime)
    (hL40 : 40 ≤ Lq q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {x : ℂ}
    (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) :
    Integrable (fun t : ℝ => perronKerS4 θ (Lq q) P ((1 : ℝ) + t * I) *
      resCirc (fun w' => perronKerS4 θ (Lq q) P w' *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) ((1 : ℝ) + t * I) w') 0 (2 * (1 / (8 * Lq q)))) := by
  obtain ⟨C, hC, hG⟩ := norm_GBSc_le hZ hθ
  have hL : 0 < Lq q := by linarith
  have hθL : 0 < θ * Lq q := mul_pos hθ hL
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  have hk := kapSc_nonneg hθL one_pos P
  have hkc := kcircmSc_nonneg hθ (by norm_num : (0 : ℝ) < 4) P
  refine scL2_integrable_of_maj (A := Real.exp (θ * Lq q) * kapSc θ (Lq q) P 1 *
    (kcircmSc θ P 4 * C * Lq q ^ 6 * 18)) (a := 73 / 80) (by norm_num) (by norm_num) ?_ ?_
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨h1, -⟩ := scL2_line 1 t
    have hn : 1 ≤ ‖((1 : ℝ) : ℂ) + t * I‖ := by
      have := re_le_norm (((1 : ℝ) : ℂ) + t * I); rwa [h1] at this
    exact (scL2_contK θ (Lq q) P one_ne_zero t).mul (ContinuousAt.comp
      (g := fun w => resCirc (fun w' => perronKerS4 θ (Lq q) P w' *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0 (2 * (1 / (8 * Lq q))))
      (differentiableAt_GBSc hZ hθ hq hL40 P hx (by rw [h1]; norm_num) (by linarith)).continuousAt
      (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ) : ℂ) + t * I).continuousAt)
  · intro t
    obtain ⟨h1, h2⟩ := scL2_line 1 t
    obtain ⟨hxr, -, -⟩ := scL2_xre hL40 hx
    have e3 : 1 / 2 ≤ ‖((1 : ℝ) : ℂ) + t * I - x‖ := by
      have := re_le_norm (((1 : ℝ) : ℂ) + t * I - x); simp only [sub_re, h1] at this
      linarith [(abs_le.mp hxr).2]
    have e4 : 1 ≤ ‖((1 : ℝ) : ℂ) + t * I‖ := by
      have := re_le_norm (((1 : ℝ) : ℂ) + t * I); rwa [h1] at this
    have hb := hG q hq hL40 P x _ hx (by rw [h1]; norm_num) (1 / 2) 1 (1 / 2) (by norm_num)
      (by linarith) (by norm_num) e3 e4 (by linarith)
    rw [h2] at hb
    have hK := norm_K_le_one hθL hP0 t
    rw [norm_mul]
    calc _ ≤ (Real.exp (θ * Lq q) * kapSc θ (Lq q) P 1 * (1 + t ^ 2)⁻¹) *
          (kcircmSc θ P 4 * C * Lq q ^ 6 * (1 + (1 / 2 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) *
            (1 + (1 / 2 : ℝ)⁻¹) * (|t| + 4) ^ (73 / 80 : ℝ)) :=
          mul_le_mul hK hb (norm_nonneg _) (by positivity)
      _ = _ := by rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, inv_one]; ring

/-- Integrability facts on the lines. -/
theorem integrable_TASc (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime)
    (hL40 : 40 ≤ Lq q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {x : ℂ}
    (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) :
    Integrable (fun t : ℝ => perronKerS4 θ (Lq q) P ((1 : ℝ) + t * I) *
      lineInt (fun w' => perronKerS4 θ (Lq q) P w' *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) ((1 : ℝ) + t * I) w') (-(1 / 20))) := by
  obtain ⟨C1, hC1, hP1⟩ := scL2_Phi2_P1 hZ
  have hL : 0 < Lq q := by linarith
  have hθL : 0 < θ * Lq q := mul_pos hθ hL
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  have hk := kapSc_nonneg hθL one_pos P
  have hk40 := kapSc_nonneg (by positivity : (0 : ℝ) < θ * 40) (by norm_num : (0 : ℝ) < 1 / 20) P
  have hI := integral_maj_nonneg (73 / 80)
  set Y := Real.exp (θ * Lq q * (-(1 / 20))) with hY
  have hY0 : 0 ≤ Y := (Real.exp_pos _).le
  set k40 := kapSc θ 40 P (1 / 20) with hk40d
  set A0 := Y * k40 * 400 * C1 * Lq q ^ 6 with hA0
  have hA00 : 0 ≤ A0 := by positivity
  -- the inner integrand
  have hin : ∀ z : ℂ, z.re = 1 → ∀ s : ℝ,
      ‖perronKerS4 θ (Lq q) P (((-(1 / 20) : ℝ) : ℂ) + s * I) *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) z (((-(1 / 20) : ℝ) : ℂ) + s * I)‖ ≤
        (A0 * (|z.im| + 4) ^ (73 / 80 : ℝ)) * ((|s| + 4) ^ (73 / 80 : ℝ) * (1 + s ^ 2)⁻¹) := by
    intro z hz s
    obtain ⟨h1, h2⟩ := scL2_line (-(1 / 20)) s
    have hK := norm_K_le_m20 hθ hL40 hP0 s
    have hP := hP1 q hq hL40 x z _ hx hz h1
    rw [h2] at hP
    rw [norm_mul]
    calc _ ≤ (Y * k40 * (400 * (1 + s ^ 2)⁻¹)) *
          (C1 * Lq q ^ 6 * ((|z.im| + 4) ^ (73 / 80 : ℝ) * (|s| + 4) ^ (73 / 80 : ℝ))) :=
          mul_le_mul hK hP (norm_nonneg _) (by positivity)
      _ = _ := by rw [hA0]; ring
  have hcont : ∀ t : ℝ, ContinuousOn (fun z => lineInt (fun w' => perronKerS4 θ (Lq q) P w' *
      Phi2Sc q (1 / (8 * Lq q)) (1 + x) z w') (-(1 / 20)))
      {z : ℂ | z.re = 1 ∧ |z.im| < |t| + 1} := by
    intro t
    refine continuousOn_lineInt_paramSc
      (F := fun z w' => perronKerS4 θ (Lq q) P w' * Phi2Sc q (1 / (8 * Lq q)) (1 + x) z w')
      (g := fun s => (A0 * (|t| + 1 + 4) ^ (73 / 80 : ℝ)) *
        ((|s| + 4) ^ (73 / 80 : ℝ) * (1 + s ^ 2)⁻¹))
      ((integrable_rpow_div_sqSc (by norm_num) (by norm_num) (by norm_num)).const_mul _) ?_ ?_ ?_
    · intro s z hz
      obtain ⟨h1, -⟩ := scL2_line (-(1 / 20)) s
      have hzn : 1 ≤ ‖z‖ := by have := re_le_norm z; rwa [hz.1] at this
      exact (continuousAt_const.mul (scL2_continuousAt_Phi2_w hZ hq hL40 hx
        (by rw [hz.1]; norm_num) (by linarith) (by rw [h1]; norm_num)
        (scL2_ne_of_re (r := 1 + -(1 / 20)) (by simp only [add_re, hz.1, h1]) (by norm_num))
        )).continuousWithinAt
    · intro z hz
      refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun s => ?_)
      obtain ⟨h1, -⟩ := scL2_line (-(1 / 20)) s
      have hzn : 1 ≤ ‖z‖ := by have := re_le_norm z; rwa [hz.1] at this
      exact (scL2_contK θ (Lq q) P (by norm_num) s).mul (ContinuousAt.comp
        (g := fun w' => Phi2Sc q (1 / (8 * Lq q)) (1 + x) z w')
        (scL2_continuousAt_Phi2_w' hZ hq hL40 hx (by rw [hz.1]; norm_num) (by linarith)
          (by rw [h1]; norm_num)
          (scL2_ne_of_re (r := 1 + -(1 / 20)) (by simp only [add_re, hz.1, h1]) (by norm_num)))
        (by fun_prop : Continuous fun s : ℝ => (((-(1 / 20) : ℝ) : ℂ) + s * I)).continuousAt)
    · intro z hz s
      refine (hin z hz.1 s).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (scL2_rpow_mono (abs_nonneg _) (by linarith [hz.2])) hA00) (by positivity)
  refine scL2_integrable_of_maj (A := Real.exp (θ * Lq q) * kapSc θ (Lq q) P 1 *
    ((2 * Real.pi)⁻¹ * A0 * ∫ t : ℝ, (|t| + 4) ^ (73 / 80 : ℝ) * (1 + t ^ 2)⁻¹))
    (a := 73 / 80) (by norm_num) (by norm_num) ?_ ?_
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (scL2_contK θ (Lq q) P one_ne_zero t).mul (scL2_continuousAt_line (c := 1) (hcont t))
  · intro t
    obtain ⟨h1, h2⟩ := scL2_line 1 t
    have hN := norm_lineInt_le_majSc (c := -(1 / 20)) (a := 73 / 80) (by norm_num) (by norm_num)
      (f := fun w' => perronKerS4 θ (Lq q) P w' *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) (((1 : ℝ) : ℂ) + t * I) w')
      (A := A0 * (|t| + 4) ^ (73 / 80 : ℝ)) (fun s => by
        have := hin _ h1 s; rwa [h2] at this)
    have hK := norm_K_le_one hθL hP0 t
    rw [norm_mul]
    calc _ ≤ (Real.exp (θ * Lq q) * kapSc θ (Lq q) P 1 * (1 + t ^ 2)⁻¹) *
          ((2 * Real.pi)⁻¹ * (A0 * (|t| + 4) ^ (73 / 80 : ℝ)) *
            ∫ t : ℝ, (|t| + 4) ^ (73 / 80 : ℝ) * (1 + t ^ 2)⁻¹) :=
          mul_le_mul hK hN (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Integrability of K(w') (2πi)⁻¹∫_{(−1/20)} K(w)Φ₂ dw on Re w' = −1/20. -/
theorem integrable_TAaSc (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime)
    (hL40 : 40 ≤ Lq q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {x : ℂ}
    (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) :
    Integrable (fun t : ℝ => perronKerS4 θ (Lq q) P ((-(1 / 20) : ℝ) + t * I) *
      lineInt (fun w => perronKerS4 θ (Lq q) P w *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) w ((-(1 / 20) : ℝ) + t * I)) (-(1 / 20))) := by
  obtain ⟨C2, hC2, hP2⟩ := scL2_Phi2_P2 hZ
  have hL : 0 < Lq q := by linarith
  have hθL : 0 < θ * Lq q := mul_pos hθ hL
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  have hk40 := kapSc_nonneg (by positivity : (0 : ℝ) < θ * 40) (by norm_num : (0 : ℝ) < 1 / 20) P
  have hI := integral_maj_nonneg (73 / 80)
  set Y := Real.exp (θ * Lq q * (-(1 / 20))) with hY
  have hY0 : 0 ≤ Y := (Real.exp_pos _).le
  set k40 := kapSc θ 40 P (1 / 20) with hk40d
  set A0 := Y * k40 * 400 * C2 * Lq q ^ 6 with hA0
  have hA00 : 0 ≤ A0 := by positivity
  have hρ2 : 2 * (1 / (8 * Lq q)) < 1 / 20 := by linarith
  have hin : ∀ z : ℂ, z.re = -(1 / 20) → ∀ s : ℝ,
      ‖perronKerS4 θ (Lq q) P (((-(1 / 20) : ℝ) : ℂ) + s * I) *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) (((-(1 / 20) : ℝ) : ℂ) + s * I) z‖ ≤
        (A0 * (|z.im| + 4) ^ (73 / 80 : ℝ)) * ((|s| + 4) ^ (73 / 80 : ℝ) * (1 + s ^ 2)⁻¹) := by
    intro z hz s
    obtain ⟨h1, h2⟩ := scL2_line (-(1 / 20)) s
    have hK := norm_K_le_m20 hθ hL40 hP0 s
    have hP := hP2 q hq hL40 x _ z hx h1 hz
    rw [h2] at hP
    rw [norm_mul]
    calc _ ≤ (Y * k40 * (400 * (1 + s ^ 2)⁻¹)) *
          (C2 * Lq q ^ 6 * ((|s| + 4) ^ (73 / 80 : ℝ) * (|z.im| + 4) ^ (73 / 80 : ℝ))) :=
          mul_le_mul hK hP (norm_nonneg _) (by positivity)
      _ = _ := by rw [hA0]; ring
  have hcont : ∀ t : ℝ, ContinuousOn (fun z => lineInt (fun w => perronKerS4 θ (Lq q) P w *
      Phi2Sc q (1 / (8 * Lq q)) (1 + x) w z) (-(1 / 20)))
      {z : ℂ | z.re = -(1 / 20) ∧ |z.im| < |t| + 1} := by
    intro t
    refine continuousOn_lineInt_paramSc
      (F := fun z w => perronKerS4 θ (Lq q) P w * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w z)
      (g := fun s => (A0 * (|t| + 1 + 4) ^ (73 / 80 : ℝ)) *
        ((|s| + 4) ^ (73 / 80 : ℝ) * (1 + s ^ 2)⁻¹))
      ((integrable_rpow_div_sqSc (by norm_num) (by norm_num) (by norm_num)).const_mul _) ?_ ?_ ?_
    · intro s z hz
      obtain ⟨h1, -⟩ := scL2_line (-(1 / 20)) s
      have hn := scL2_norm_ge_of_re (c := 1 / 20) (by norm_num) (Or.inr h1)
      exact (continuousAt_const.mul (scL2_continuousAt_Phi2_w' hZ hq hL40 hx
        (by rw [h1]; norm_num) (by linarith) (by rw [hz.1]; norm_num)
        (scL2_ne_of_re (r := -(1 / 20) + -(1 / 20)) (by simp only [add_re, hz.1, h1])
          (by norm_num)))).continuousWithinAt
    · intro z hz
      refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun s => ?_)
      obtain ⟨h1, -⟩ := scL2_line (-(1 / 20)) s
      have hn := scL2_norm_ge_of_re (c := 1 / 20) (by norm_num) (Or.inr h1)
      exact (scL2_contK θ (Lq q) P (by norm_num) s).mul (ContinuousAt.comp
        (g := fun w => Phi2Sc q (1 / (8 * Lq q)) (1 + x) w z)
        (scL2_continuousAt_Phi2_w hZ hq hL40 hx (by rw [h1]; norm_num) (by linarith)
          (by rw [hz.1]; norm_num)
          (scL2_ne_of_re (r := -(1 / 20) + -(1 / 20)) (by simp only [add_re, hz.1, h1])
            (by norm_num)))
        (by fun_prop : Continuous fun s : ℝ => (((-(1 / 20) : ℝ) : ℂ) + s * I)).continuousAt)
    · intro z hz s
      refine (hin z hz.1 s).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (scL2_rpow_mono (abs_nonneg _) (by linarith [hz.2])) hA00) (by positivity)
  refine scL2_integrable_of_maj (A := Y * k40 * 400 *
    ((2 * Real.pi)⁻¹ * A0 * ∫ t : ℝ, (|t| + 4) ^ (73 / 80 : ℝ) * (1 + t ^ 2)⁻¹))
    (a := 73 / 80) (by norm_num) (by norm_num) ?_ ?_
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (scL2_contK θ (Lq q) P (by norm_num) t).mul
      (scL2_continuousAt_line (c := -(1 / 20)) (hcont t))
  · intro t
    obtain ⟨h1, h2⟩ := scL2_line (-(1 / 20)) t
    have hN := norm_lineInt_le_majSc (c := -(1 / 20)) (a := 73 / 80) (by norm_num) (by norm_num)
      (f := fun w => perronKerS4 θ (Lq q) P w *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) w (((-(1 / 20) : ℝ) : ℂ) + t * I))
      (A := A0 * (|t| + 4) ^ (73 / 80 : ℝ)) (fun s => by
        have := hin _ h1 s; rwa [h2] at this)
    have hK := norm_K_le_m20 hθ hL40 hP0 t
    rw [norm_mul]
    calc _ ≤ (Y * k40 * (400 * (1 + t ^ 2)⁻¹)) *
          ((2 * Real.pi)⁻¹ * (A0 * (|t| + 4) ^ (73 / 80 : ℝ)) *
            ∫ t : ℝ, (|t| + 4) ^ (73 / 80 : ℝ) * (1 + t ^ 2)⁻¹) :=
          mul_le_mul hK hN (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Integrability of K(w') (2πi)⁻¹∮_{|w|=4ρ} K(w)Φ₂ dw on Re w' = −1/20. -/
theorem integrable_TAbSc (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime)
    (hL40 : 40 ≤ Lq q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {x : ℂ}
    (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) :
    Integrable (fun t : ℝ => perronKerS4 θ (Lq q) P ((-(1 / 20) : ℝ) + t * I) *
      resCirc (fun w => perronKerS4 θ (Lq q) P w *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) w ((-(1 / 20) : ℝ) + t * I)) 0 (4 * (1 / (8 * Lq q)))) := by
  obtain ⟨C3, hC3, hP3⟩ := scL2_Phi2_P3 hZ
  have hL : 0 < Lq q := by linarith
  have hθL : 0 < θ * Lq q := mul_pos hθ hL
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  have hk40 := kapSc_nonneg (by positivity : (0 : ℝ) < θ * 40) (by norm_num : (0 : ℝ) < 1 / 20) P
  have hkc := kcircmSc_nonneg hθ (by norm_num : (0 : ℝ) < 2) P
  set Y := Real.exp (θ * Lq q * (-(1 / 20))) with hY
  have hY0 : 0 ≤ Y := (Real.exp_pos _).le
  set k40 := kapSc θ 40 P (1 / 20) with hk40d
  set B0 := kcircmSc θ P 2 * Lq q * (C3 * Lq q ^ 8) with hB0
  have hB00 : 0 ≤ B0 := by positivity
  -- the integrand on the circle
  have hcirc : ∀ z : ℂ, z.re = -(1 / 20) → ∀ ζ ∈ Metric.sphere (0 : ℂ) (4 * (1 / (8 * Lq q))),
      ‖perronKerS4 θ (Lq q) P ζ * Phi2Sc q (1 / (8 * Lq q)) (1 + x) ζ z‖ ≤
        B0 * (|z.im| + 4) ^ (73 / 80 : ℝ) := by
    intro z hz ζ hζ
    have hn := mem_sphere_zero_iff_norm.mp hζ
    have hK := norm_perronKerS4_circlem_le hθ hL (by norm_num : (0 : ℝ) < 2) P (w := ζ)
      (by rw [hn]; field_simp; ring)
    have hP := hP3 q hq hL40 x ζ z hx hn hz
    rw [norm_mul]
    calc _ ≤ (kcircmSc θ P 2 * Lq q) * (C3 * Lq q ^ 8 * (|z.im| + 4) ^ (73 / 80 : ℝ)) :=
          mul_le_mul hK hP (norm_nonneg _) (by positivity)
      _ = _ := by rw [hB0]; ring
  have hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) (4 * (1 / (8 * Lq q))),
      ‖ζ‖ = 4 * (1 / (8 * Lq q)) ∧ -(1 / 16) ≤ ζ.re ∧ ζ ≠ 0 := by
    intro ζ hζ
    have hn := mem_sphere_zero_iff_norm.mp hζ
    have := abs_re_le_norm ζ
    refine ⟨hn, by linarith [(abs_le.mp this).1], fun h => ?_⟩
    rw [h, norm_zero] at hn; linarith
  have hsum : ∀ z ζ : ℂ, z.re = -(1 / 20) → ‖ζ‖ = 4 * (1 / (8 * Lq q)) → ζ + z ≠ 0 := by
    intro z ζ hz hn h
    have hzn := scL2_norm_ge_of_re (c := 1 / 20) (by norm_num) (Or.inr hz)
    rw [show z = -ζ by linear_combination h, norm_neg, hn] at hzn; linarith
  have hcont : ∀ t : ℝ, ContinuousOn (fun z => resCirc (fun w => perronKerS4 θ (Lq q) P w *
      Phi2Sc q (1 / (8 * Lq q)) (1 + x) w z) 0 (4 * (1 / (8 * Lq q))))
      {z : ℂ | z.re = -(1 / 20) ∧ |z.im| < |t| + 1} := by
    intro t
    unfold resCirc
    refine continuousOn_const.mul (continuousOn_circleIntegral_paramSc (by positivity)
      (F := fun z w => perronKerS4 θ (Lq q) P w * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w z)
      (B := B0 * (|t| + 1 + 4) ^ (73 / 80 : ℝ)) ?_ ?_ ?_)
    · intro ζ hζ z hz
      obtain ⟨hn, hre, -⟩ := hsph ζ hζ
      exact (continuousAt_const.mul (scL2_continuousAt_Phi2_w' hZ hq hL40 hx hre
        (by rw [hn]; linarith) (by rw [hz.1]; norm_num) (hsum z ζ hz.1 hn))).continuousWithinAt
    · intro z hz ζ hζ
      obtain ⟨hn, hre, h0⟩ := hsph ζ hζ
      exact ((differentiableAt_perronKerS4 θ (Lq q) P h0).continuousAt.mul
        (scL2_continuousAt_Phi2_w hZ hq hL40 hx hre (by rw [hn]; linarith)
          (by rw [hz.1]; norm_num) (hsum z ζ hz.1 hn))).continuousWithinAt
    · intro z hz ζ hζ
      exact (hcirc z hz.1 ζ hζ).trans (mul_le_mul_of_nonneg_left
        (scL2_rpow_mono (abs_nonneg _) (by linarith [hz.2])) hB00)
  refine scL2_integrable_of_maj (A := Y * k40 * 400 * (4 * (1 / (8 * Lq q)) * B0))
    (a := 73 / 80) (by norm_num) (by norm_num) ?_ ?_
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (scL2_contK θ (Lq q) P (by norm_num) t).mul
      (scL2_continuousAt_line (c := -(1 / 20)) (hcont t))
  · intro t
    obtain ⟨h1, h2⟩ := scL2_line (-(1 / 20)) t
    have hN := norm_resCirc_le (c := 0) (r := 4 * (1 / (8 * Lq q))) (by positivity)
      (F := fun w => perronKerS4 θ (Lq q) P w *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) w (((-(1 / 20) : ℝ) : ℂ) + t * I))
      (B := B0 * (|t| + 4) ^ (73 / 80 : ℝ)) (fun ζ hζ => by
        have := hcirc _ h1 ζ hζ; rwa [h2] at this)
    have hK := norm_K_le_m20 hθ hL40 hP0 t
    rw [norm_mul]
    calc _ ≤ (Y * k40 * (400 * (1 + t ^ 2)⁻¹)) *
          (4 * (1 / (8 * Lq q)) * (B0 * (|t| + 4) ^ (73 / 80 : ℝ))) :=
          mul_le_mul hK hN (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Continuity of the integrand of the term (c). -/
private theorem scL2_cont_TAc (hZ : ZetaRHBounds) {θ : ℝ} {q : ℕ} (hq : q.Prime)
    (hL40 : 40 ≤ Lq q) {P : Polynomial ℝ} {x : ℂ} (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) :
    Continuous (fun t : ℝ => perronKerS4 θ (Lq q) P ((-(1 / 20) : ℝ) + t * I) *
      (perronKerS4 θ (Lq q) P (-((-(1 / 20) : ℝ) + t * I)) *
        Psi2Sc q (1 / (8 * Lq q)) (1 + x) (-((-(1 / 20) : ℝ) + t * I)) ((-(1 / 20) : ℝ) + t * I))) := by
  set V : ℝ → ℂ := fun t => ((-(1 / 20) : ℝ) : ℂ) + t * I with hVd
  have hV : Continuous V := by rw [hVd]; fun_prop
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨h1, h2⟩ := scL2_line (-(1 / 20)) t
  have hn := scL2_norm_ge_of_re (c := 1 / 20) (by norm_num) (Or.inr h1)
  have hneg0 : -(V t) ≠ 0 := by
    rw [neg_ne_zero]; exact scL2_ne_of_re h1 (by norm_num)
  have hj := scL2_continuousAt_Psi2_joint hZ hq hL40 hx (a := -(V t)) (b := V t)
    (by rw [neg_re]; simp only [hVd]; rw [h1]; norm_num) (by rw [norm_neg]; exact hn)
    (le_of_eq h1.symm) (by rw [neg_add_cancel, zero_re]; norm_num)
  have hc : ContinuousAt ((fun p : ℂ × ℂ => Psi2Sc q (1 / (8 * Lq q)) (1 + x) p.1 p.2) ∘
      (fun t : ℝ => (-(V t), V t))) t := ContinuousAt.comp hj (hV.neg.prodMk hV).continuousAt
  have hk : ContinuousAt (perronKerS4 θ (Lq q) P ∘ (fun t : ℝ => -(V t))) t :=
    ContinuousAt.comp (differentiableAt_perronKerS4 θ (Lq q) P hneg0).continuousAt
      hV.neg.continuousAt
  exact (scL2_contK θ (Lq q) P (by norm_num) t).mul (hk.mul hc)

/-- Integrability of the residue term K(w')K(−w')Ψ₂(1+x, −w', w') on Re w' = −1/20. -/
theorem integrable_TAcSc (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime)
    (hL40 : 40 ≤ Lq q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {x : ℂ}
    (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) :
    Integrable (fun t : ℝ => perronKerS4 θ (Lq q) P ((-(1 / 20) : ℝ) + t * I) *
      (perronKerS4 θ (Lq q) P (-((-(1 / 20) : ℝ) + t * I)) *
        Psi2Sc q (1 / (8 * Lq q)) (1 + x) (-((-(1 / 20) : ℝ) + t * I)) ((-(1 / 20) : ℝ) + t * I))) := by
  obtain ⟨Cd, hCd, hD⟩ := exists_norm_Y2A2Sc_diag_le hZ
  have hL : 0 < Lq q := by linarith
  have hθL : 0 < θ * Lq q := mul_pos hθ hL
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  have hk1 := kapSc_nonneg (by positivity : (0 : ℝ) < θ * 1) (by norm_num : (0 : ℝ) < 1 / 20) P
  have hV : Continuous fun t : ℝ => (((-(1 / 20) : ℝ) : ℂ) + t * I) := by fun_prop
  refine scL2_integrable_of_maj (a := 1 / 16) (A := kapSc θ 1 P (1 / 20) ^ 2 * 160000 *
    (Cd * 512) * Lq q ^ 3) (by norm_num) (by norm_num) ?_ ?_
  · exact scL2_cont_TAc hZ hq hL40 hx
  · intro t
    obtain ⟨h1, h2⟩ := scL2_line (-(1 / 20)) t
    have hKK := norm_K_mul_K_neg_le hθ hL40 hP0 t
    have hPsi := norm_Psi2Sc_le (q := q) hρ (s := 1 + x)
      (w := -(((-(1 / 20) : ℝ) : ℂ) + t * I)) (w' := ((-(1 / 20) : ℝ) : ℂ) + t * I)
      (M := Cd * Lq q ^ 2 * (|t| + 4) ^ (1 / 16 : ℝ)) (fun α hα β hβ γ hγ => by
        rw [add_sub_cancel_left]
        have := hD q hq hL40 x _ α β γ hx h1 (mem_sphere_zero_iff_norm.mp hα)
          (mem_sphere_zero_iff_norm.mp hβ) (mem_sphere_zero_iff_norm.mp hγ)
        rwa [h2] at this)
    have e : Cd * Lq q ^ 2 * (|t| + 4) ^ (1 / 16 : ℝ) / (1 / (8 * Lq q)) / (1 / (8 * Lq q)) /
        (1 / (8 * Lq q)) = Cd * 512 * Lq q ^ 5 * (|t| + 4) ^ (1 / 16 : ℝ) := by
      field_simp; ring
    rw [e] at hPsi
    rw [norm_mul, norm_mul, ← mul_assoc]
    calc _ ≤ (kapSc θ 1 P (1 / 20) ^ 2 * 160000 / Lq q ^ 2 * (1 + t ^ 2)⁻¹) *
          (Cd * 512 * Lq q ^ 5 * (|t| + 4) ^ (1 / 16 : ℝ)) :=
          mul_le_mul hKK hPsi (norm_nonneg _) (by positivity)
      _ = _ := by field_simp

/-! ## Fubini for the term with Re w' = −1/20 -/

/-- Joint continuity of K(w)K(w')Φ₂(1+x, w, w') on Re w = 1, Re w' = −1/20. -/
private theorem scL2_cont_swap (hZ : ZetaRHBounds) {θ : ℝ} {q : ℕ} (hq : q.Prime)
    (hL40 : 40 ≤ Lq q) {P : Polynomial ℝ} {x : ℂ} (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) :
    Continuous (fun p : ℝ × ℝ => perronKerS4 θ (Lq q) P (((1 : ℝ) : ℂ) + p.1 * I) *
      (perronKerS4 θ (Lq q) P (((-(1 / 20) : ℝ) : ℂ) + p.2 * I) *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) (((1 : ℝ) : ℂ) + p.1 * I)
          (((-(1 / 20) : ℝ) : ℂ) + p.2 * I))) := by
  set W : ℝ → ℂ := fun t => ((1 : ℝ) : ℂ) + t * I with hWd
  set V : ℝ → ℂ := fun t => ((-(1 / 20) : ℝ) : ℂ) + t * I with hVd
  have hW : Continuous W := by rw [hWd]; fun_prop
  have hV : Continuous V := by rw [hVd]; fun_prop
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have a1 : (W p.1).re = 1 := (scL2_line 1 p.1).1
  have b1 : (V p.2).re = -(1 / 20) := (scL2_line (-(1 / 20)) p.2).1
  have han : 1 ≤ ‖W p.1‖ := by have := re_le_norm (W p.1); rwa [a1] at this
  have hj := scL2_continuousAt_Psi2_joint hZ hq hL40 hx (a := W p.1) (b := V p.2)
    (by rw [a1]; norm_num) (by linarith) (le_of_eq b1.symm)
    (by simp only [add_re, a1, b1]; norm_num)
  have hc : ContinuousAt ((fun r : ℂ × ℂ => Psi2Sc q (1 / (8 * Lq q)) (1 + x) r.1 r.2) ∘
      (fun p : ℝ × ℝ => (W p.1, V p.2))) p :=
    ContinuousAt.comp hj ((hW.comp continuous_fst).prodMk (hV.comp continuous_snd)).continuousAt
  have hden : ContinuousAt (fun p : ℝ × ℝ => W p.1 + V p.2) p :=
    ((hW.comp continuous_fst).add (hV.comp continuous_snd)).continuousAt
  have hne : W p.1 + V p.2 ≠ 0 :=
    scL2_ne_of_re (r := 1 + -(1 / 20)) (by simp only [add_re, a1, b1]) (by norm_num)
  have hk1 : ContinuousAt ((fun t : ℝ => perronKerS4 θ (Lq q) P (W t)) ∘ Prod.fst) p :=
    ContinuousAt.comp (scL2_contK θ (Lq q) P one_ne_zero p.1) continuousAt_fst
  have hk2 : ContinuousAt ((fun t : ℝ => perronKerS4 θ (Lq q) P (V t)) ∘ Prod.snd) p :=
    ContinuousAt.comp (scL2_contK θ (Lq q) P (by norm_num) p.2) continuousAt_snd
  exact hk1.mul (hk2.mul (hc.div hden hne))

/-- Fubini for the term with Re w' = −1/20 (line 1316: "In the term with Re w' = −1/20 move the
    w-line ... as well": the two line integrals are interchanged first). -/
theorem lineInt_TASc_swap (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime)
    (hL40 : 40 ≤ Lq q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {x : ℂ}
    (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) :
    lineInt (fun w => perronKerS4 θ (Lq q) P w * lineInt (fun w' => perronKerS4 θ (Lq q) P w' *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') (-(1 / 20))) 1 =
      lineInt (fun w' => perronKerS4 θ (Lq q) P w' * lineInt (fun w => perronKerS4 θ (Lq q) P w *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 1) (-(1 / 20)) := by
  obtain ⟨C1, hC1, hP1⟩ := scL2_Phi2_P1 hZ
  have hL : 0 < Lq q := by linarith
  have hθL : 0 < θ * Lq q := mul_pos hθ hL
  have hk := kapSc_nonneg hθL one_pos P
  have hk40 := kapSc_nonneg (by positivity : (0 : ℝ) < θ * 40) (by norm_num : (0 : ℝ) < 1 / 20) P
  set Y := Real.exp (θ * Lq q * (-(1 / 20))) with hY
  have hY0 : 0 ≤ Y := (Real.exp_pos _).le
  set k40 := kapSc θ 40 P (1 / 20) with hk40d
  set F : ℂ → ℂ → ℂ := fun w w' => perronKerS4 θ (Lq q) P w *
    (perronKerS4 θ (Lq q) P w' * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') with hF
  have e1 : lineInt (fun w => perronKerS4 θ (Lq q) P w * lineInt (fun w' =>
      perronKerS4 θ (Lq q) P w' * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') (-(1 / 20))) 1 =
      lineInt (fun w => lineInt (fun w' => F w w') (-(1 / 20))) 1 := by
    congr 1; funext w; rw [hF, lineInt_const_mul]
  have e2 : lineInt (fun w' => perronKerS4 θ (Lq q) P w' * lineInt (fun w =>
      perronKerS4 θ (Lq q) P w * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 1) (-(1 / 20)) =
      lineInt (fun w' => lineInt (fun w => F w w') 1) (-(1 / 20)) := by
    congr 1; funext w'; rw [← lineInt_const_mul]; congr 1; funext w; rw [hF]; ring
  rw [e1, e2]
  refine lineInt_lineInt_swapSc (c := 1) (c' := -(1 / 20))
    (g := fun t => (Real.exp (θ * Lq q) * kapSc θ (Lq q) P 1) *
      ((|t| + 4) ^ (73 / 80 : ℝ) * (1 + t ^ 2)⁻¹))
    (h := fun t => (Y * k40 * 400 * C1 * Lq q ^ 6) *
      ((|t| + 4) ^ (73 / 80 : ℝ) * (1 + t ^ 2)⁻¹))
    ((integrable_rpow_div_sqSc (by norm_num) (by norm_num) (by norm_num)).const_mul _)
    ((integrable_rpow_div_sqSc (by norm_num) (by norm_num) (by norm_num)).const_mul _)
    (scL2_cont_swap hZ hq hL40 hx) ?_
  intro t t'
  obtain ⟨a1, a2⟩ := scL2_line 1 t
  obtain ⟨b1, b2⟩ := scL2_line (-(1 / 20)) t'
  have hK1 := norm_K_le_one hθL hP0 t
  have hK2 := norm_K_le_m20 hθ hL40 hP0 t'
  have hP := hP1 q hq hL40 x _ _ hx a1 b1
  rw [a2, b2] at hP
  simp only [hF]
  rw [norm_mul, norm_mul]
  calc _ ≤ (Real.exp (θ * Lq q) * kapSc θ (Lq q) P 1 * (1 + t ^ 2)⁻¹) *
        ((Y * k40 * (400 * (1 + t' ^ 2)⁻¹)) *
          (C1 * Lq q ^ 6 * ((|t| + 4) ^ (73 / 80 : ℝ) * (|t'| + 4) ^ (73 / 80 : ℝ)))) :=
        mul_le_mul hK1 (mul_le_mul hK2 hP (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = _ := by ring

/-! ## The four line terms -/

private theorem scL2_Y {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime) (hL40 : 40 ≤ Lq q) :
    ylen θ q ^ (-(1 / 20 : ℝ)) = Real.exp (θ * Lq q * (-(1 / 20))) ∧
      0 ≤ Real.exp (θ * Lq q * (-(1 / 20))) ∧ Real.exp (θ * Lq q * (-(1 / 20))) ≤ 1 := by
  have hL : 0 < Lq q := by linarith
  refine ⟨ylen_rpow_neg hq.pos _, (Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  have := mul_pos hθ hL
  nlinarith

/-- (a): both lines on Re = −1/20. -/
private theorem scL2_bd_a (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ x : ℂ,
      ‖x‖ = 2 * (1 / (8 * Lq q)) →
      ‖lineInt (fun w' => perronKerS4 θ (Lq q) P w' * lineInt (fun w => perronKerS4 θ (Lq q) P w *
          Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') (-(1 / 20))) (-(1 / 20))‖ ≤
        C * ylen θ q ^ (-(1 / 20 : ℝ)) * Lq q ^ 8 := by
  obtain ⟨C2, hC2, hP2⟩ := scL2_Phi2_P2 hZ
  have hk40 := kapSc_nonneg (by positivity : (0 : ℝ) < θ * 40) (by norm_num : (0 : ℝ) < 1 / 20) P
  set k40 := kapSc θ 40 P (1 / 20) with hk40d
  set I0 := ∫ t : ℝ, (|t| + 4) ^ (73 / 80 : ℝ) * (1 + t ^ 2)⁻¹ with hI0
  have hI := integral_maj_nonneg (73 / 80)
  refine ⟨(2 * Real.pi)⁻¹ * ((k40 * 400) * ((2 * Real.pi)⁻¹ * (k40 * 400 * C2) * I0)) * I0,
    by positivity, fun q hq hL40 x hx => ?_⟩
  have hL : 0 < Lq q := by linarith
  obtain ⟨hYe, hY0, hY1⟩ := scL2_Y hθ hq hL40
  rw [hYe]
  set Y := Real.exp (θ * Lq q * (-(1 / 20))) with hY
  have hin : ∀ t s : ℝ,
      ‖perronKerS4 θ (Lq q) P (((-(1 / 20) : ℝ) : ℂ) + s * I) *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) (((-(1 / 20) : ℝ) : ℂ) + s * I)
          (((-(1 / 20) : ℝ) : ℂ) + t * I)‖ ≤
        (Y * k40 * 400 * C2 * Lq q ^ 6 * (|t| + 4) ^ (73 / 80 : ℝ)) *
          ((|s| + 4) ^ (73 / 80 : ℝ) * (1 + s ^ 2)⁻¹) := by
    intro t s
    obtain ⟨h1, h2⟩ := scL2_line (-(1 / 20)) s
    obtain ⟨g1, g2⟩ := scL2_line (-(1 / 20)) t
    have hK := norm_K_le_m20 hθ hL40 hP0 s
    have hP := hP2 q hq hL40 x _ _ hx h1 g1
    rw [h2, g2] at hP
    rw [norm_mul]
    calc _ ≤ (Y * k40 * (400 * (1 + s ^ 2)⁻¹)) *
          (C2 * Lq q ^ 6 * ((|s| + 4) ^ (73 / 80 : ℝ) * (|t| + 4) ^ (73 / 80 : ℝ))) :=
          mul_le_mul hK hP (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hout : ∀ t : ℝ, ‖perronKerS4 θ (Lq q) P (((-(1 / 20) : ℝ) : ℂ) + t * I) *
      lineInt (fun w => perronKerS4 θ (Lq q) P w * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w
        (((-(1 / 20) : ℝ) : ℂ) + t * I)) (-(1 / 20))‖ ≤
      ((Y * k40 * 400) * ((2 * Real.pi)⁻¹ * (Y * k40 * 400 * C2 * Lq q ^ 6) * I0)) *
        ((|t| + 4) ^ (73 / 80 : ℝ) * (1 + t ^ 2)⁻¹) := by
    intro t
    have hN := norm_lineInt_le_majSc (c := -(1 / 20)) (a := 73 / 80) (by norm_num) (by norm_num)
      (f := fun w => perronKerS4 θ (Lq q) P w * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w
        (((-(1 / 20) : ℝ) : ℂ) + t * I))
      (A := Y * k40 * 400 * C2 * Lq q ^ 6 * (|t| + 4) ^ (73 / 80 : ℝ)) (hin t)
    have hK := norm_K_le_m20 hθ hL40 hP0 t
    rw [norm_mul]
    calc _ ≤ (Y * k40 * (400 * (1 + t ^ 2)⁻¹)) *
          ((2 * Real.pi)⁻¹ * (Y * k40 * 400 * C2 * Lq q ^ 6 * (|t| + 4) ^ (73 / 80 : ℝ)) * I0) :=
          mul_le_mul hK hN (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (norm_lineInt_le_majSc (c := -(1 / 20)) (a := 73 / 80) (by norm_num) (by norm_num)
    hout).trans ?_
  have hYY : Y * Y ≤ Y := by nlinarith
  have hL68 : Lq q ^ 6 ≤ Lq q ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hc0 : 0 ≤ (2 * Real.pi)⁻¹ * ((k40 * 400) * ((2 * Real.pi)⁻¹ * (k40 * 400 * C2) * I0)) * I0 :=
    by positivity
  calc (2 * Real.pi)⁻¹ * ((Y * k40 * 400) * ((2 * Real.pi)⁻¹ * (Y * k40 * 400 * C2 * Lq q ^ 6) *
        I0)) * I0
      = (2 * Real.pi)⁻¹ * ((k40 * 400) * ((2 * Real.pi)⁻¹ * (k40 * 400 * C2) * I0)) * I0 *
          (Y * Y) * Lq q ^ 6 := by ring
    _ ≤ (2 * Real.pi)⁻¹ * ((k40 * 400) * ((2 * Real.pi)⁻¹ * (k40 * 400 * C2) * I0)) * I0 *
          Y * Lq q ^ 8 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hYY hc0) hL68 (by positivity) (by positivity)

/-- (b): w' on the line, w on the circle |w| = 4ρ. -/
private theorem scL2_bd_b (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ x : ℂ,
      ‖x‖ = 2 * (1 / (8 * Lq q)) →
      ‖lineInt (fun w' => perronKerS4 θ (Lq q) P w' * resCirc (fun w => perronKerS4 θ (Lq q) P w *
          Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0 (4 * (1 / (8 * Lq q)))) (-(1 / 20))‖ ≤
        C * ylen θ q ^ (-(1 / 20 : ℝ)) * Lq q ^ 8 := by
  obtain ⟨C3, hC3, hP3⟩ := scL2_Phi2_P3 hZ
  have hk40 := kapSc_nonneg (by positivity : (0 : ℝ) < θ * 40) (by norm_num : (0 : ℝ) < 1 / 20) P
  have hkc := kcircmSc_nonneg hθ (by norm_num : (0 : ℝ) < 2) P
  set k40 := kapSc θ 40 P (1 / 20) with hk40d
  set I0 := ∫ t : ℝ, (|t| + 4) ^ (73 / 80 : ℝ) * (1 + t ^ 2)⁻¹ with hI0
  have hI := integral_maj_nonneg (73 / 80)
  refine ⟨(2 * Real.pi)⁻¹ * (k40 * 400 * (kcircmSc θ P 2 * C3 / 2)) * I0, by positivity,
    fun q hq hL40 x hx => ?_⟩
  have hL : 0 < Lq q := by linarith
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  obtain ⟨hYe, hY0, hY1⟩ := scL2_Y hθ hq hL40
  rw [hYe]
  set Y := Real.exp (θ * Lq q * (-(1 / 20))) with hY
  set B0 := kcircmSc θ P 2 * Lq q * (C3 * Lq q ^ 8) with hB0
  have hB00 : 0 ≤ B0 := by positivity
  have hout : ∀ t : ℝ, ‖perronKerS4 θ (Lq q) P (((-(1 / 20) : ℝ) : ℂ) + t * I) *
      resCirc (fun w => perronKerS4 θ (Lq q) P w * Phi2Sc q (1 / (8 * Lq q)) (1 + x) w
        (((-(1 / 20) : ℝ) : ℂ) + t * I)) 0 (4 * (1 / (8 * Lq q)))‖ ≤
      (Y * k40 * 400 * (4 * (1 / (8 * Lq q)) * B0)) *
        ((|t| + 4) ^ (73 / 80 : ℝ) * (1 + t ^ 2)⁻¹) := by
    intro t
    obtain ⟨h1, h2⟩ := scL2_line (-(1 / 20)) t
    have hN := norm_resCirc_le (c := 0) (r := 4 * (1 / (8 * Lq q))) (by positivity)
      (F := fun w => perronKerS4 θ (Lq q) P w *
        Phi2Sc q (1 / (8 * Lq q)) (1 + x) w (((-(1 / 20) : ℝ) : ℂ) + t * I))
      (B := B0 * (|t| + 4) ^ (73 / 80 : ℝ)) (fun ζ hζ => by
        have hn := mem_sphere_zero_iff_norm.mp hζ
        have hK := norm_perronKerS4_circlem_le hθ hL (by norm_num : (0 : ℝ) < 2) P (w := ζ)
          (by rw [hn]; field_simp; ring)
        have hP := hP3 q hq hL40 x ζ _ hx hn h1
        rw [h2] at hP
        rw [norm_mul]
        calc _ ≤ (kcircmSc θ P 2 * Lq q) * (C3 * Lq q ^ 8 * (|t| + 4) ^ (73 / 80 : ℝ)) :=
              mul_le_mul hK hP (norm_nonneg _) (by positivity)
          _ = _ := by rw [hB0]; ring)
    have hK := norm_K_le_m20 hθ hL40 hP0 t
    rw [norm_mul]
    calc _ ≤ (Y * k40 * (400 * (1 + t ^ 2)⁻¹)) *
          (4 * (1 / (8 * Lq q)) * (B0 * (|t| + 4) ^ (73 / 80 : ℝ))) :=
          mul_le_mul hK hN (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (norm_lineInt_le_majSc (c := -(1 / 20)) (a := 73 / 80) (by norm_num) (by norm_num)
    hout).trans (le_of_eq ?_)
  have e : 4 * (1 / (8 * Lq q)) * B0 = kcircmSc θ P 2 * C3 / 2 * Lq q ^ 8 := by
    rw [hB0]; field_simp; ring
  rw [e]
  ring

/-- (c): the residue at w = −w'. -/
private theorem scL2_bd_c (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ x : ℂ,
      ‖x‖ = 2 * (1 / (8 * Lq q)) →
      ‖lineInt (fun w' => perronKerS4 θ (Lq q) P w' * (perronKerS4 θ (Lq q) P (-w') *
          Psi2Sc q (1 / (8 * Lq q)) (1 + x) (-w') w')) (-(1 / 20))‖ ≤ C * Lq q ^ 3 := by
  obtain ⟨Cd, hCd, hD⟩ := exists_norm_Y2A2Sc_diag_le hZ
  have hk1 := kapSc_nonneg (by positivity : (0 : ℝ) < θ * 1) (by norm_num : (0 : ℝ) < 1 / 20) P
  have hI := integral_maj_nonneg (1 / 16)
  refine ⟨(2 * Real.pi)⁻¹ * (kapSc θ 1 P (1 / 20) ^ 2 * 160000 * (Cd * 512)) *
    ∫ t : ℝ, (|t| + 4) ^ (1 / 16 : ℝ) * (1 + t ^ 2)⁻¹, by positivity,
    fun q hq hL40 x hx => ?_⟩
  have hL : 0 < Lq q := by linarith
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  have hpt : ∀ t : ℝ, ‖perronKerS4 θ (Lq q) P (((-(1 / 20) : ℝ) : ℂ) + t * I) *
      (perronKerS4 θ (Lq q) P (-(((-(1 / 20) : ℝ) : ℂ) + t * I)) *
        Psi2Sc q (1 / (8 * Lq q)) (1 + x) (-(((-(1 / 20) : ℝ) : ℂ) + t * I))
          (((-(1 / 20) : ℝ) : ℂ) + t * I))‖ ≤
      (kapSc θ 1 P (1 / 20) ^ 2 * 160000 * (Cd * 512) * Lq q ^ 3) *
        ((|t| + 4) ^ (1 / 16 : ℝ) * (1 + t ^ 2)⁻¹) := by
    intro t
    obtain ⟨h1, h2⟩ := scL2_line (-(1 / 20)) t
    have hKK := norm_K_mul_K_neg_le hθ hL40 hP0 t
    have hPsi := norm_Psi2Sc_le (q := q) hρ (s := 1 + x)
      (w := -(((-(1 / 20) : ℝ) : ℂ) + t * I)) (w' := ((-(1 / 20) : ℝ) : ℂ) + t * I)
      (M := Cd * Lq q ^ 2 * (|t| + 4) ^ (1 / 16 : ℝ)) (fun α hα β hβ γ hγ => by
        rw [add_sub_cancel_left]
        have := hD q hq hL40 x _ α β γ hx h1 (mem_sphere_zero_iff_norm.mp hα)
          (mem_sphere_zero_iff_norm.mp hβ) (mem_sphere_zero_iff_norm.mp hγ)
        rwa [h2] at this)
    have e : Cd * Lq q ^ 2 * (|t| + 4) ^ (1 / 16 : ℝ) / (1 / (8 * Lq q)) / (1 / (8 * Lq q)) /
        (1 / (8 * Lq q)) = Cd * 512 * Lq q ^ 5 * (|t| + 4) ^ (1 / 16 : ℝ) := by
      field_simp; ring
    rw [e] at hPsi
    rw [norm_mul, norm_mul, ← mul_assoc]
    calc _ ≤ (kapSc θ 1 P (1 / 20) ^ 2 * 160000 / Lq q ^ 2 * (1 + t ^ 2)⁻¹) *
          (Cd * 512 * Lq q ^ 5 * (|t| + 4) ^ (1 / 16 : ℝ)) :=
          mul_le_mul hKK hPsi (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  refine (norm_lineInt_le_majSc (c := -(1 / 20)) (a := 1 / 16) (by norm_num) (by norm_num)
    hpt).trans (le_of_eq ?_)
  ring

/-- (d): w on the line, w' on the circle |w'| = 2ρ. -/
private theorem scL2_bd_d (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ x : ℂ,
      ‖x‖ = 2 * (1 / (8 * Lq q)) →
      ‖lineInt (fun w => perronKerS4 θ (Lq q) P w * resCirc (fun w' => perronKerS4 θ (Lq q) P w' *
          Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0 (2 * (1 / (8 * Lq q)))) (-(1 / 20))‖ ≤
        C * ylen θ q ^ (-(1 / 20 : ℝ)) * Lq q ^ 8 := by
  obtain ⟨CG, hCG, hG⟩ := norm_GBSc_le hZ hθ
  have hk40 := kapSc_nonneg (by positivity : (0 : ℝ) < θ * 40) (by norm_num : (0 : ℝ) < 1 / 20) P
  have hkc := kcircmSc_nonneg hθ (by norm_num : (0 : ℝ) < 4) P
  set k40 := kapSc θ 40 P (1 / 20) with hk40d
  set I0 := ∫ t : ℝ, (|t| + 4) ^ (73 / 80 : ℝ) * (1 + t ^ 2)⁻¹ with hI0
  have hI := integral_maj_nonneg (73 / 80)
  refine ⟨(2 * Real.pi)⁻¹ * (k40 * 400 * (kcircmSc θ P 4 * CG * 35301)) * I0, by positivity,
    fun q hq hL40 x hx => ?_⟩
  have hL : 0 < Lq q := by linarith
  obtain ⟨hρ, hρs⟩ := scL2_rho hL40
  obtain ⟨hxr, -, -⟩ := scL2_xre hL40 hx
  obtain ⟨hYe, hY0, hY1⟩ := scL2_Y hθ hq hL40
  rw [hYe]
  set Y := Real.exp (θ * Lq q * (-(1 / 20))) with hY
  have hout : ∀ t : ℝ, ‖perronKerS4 θ (Lq q) P (((-(1 / 20) : ℝ) : ℂ) + t * I) *
      resCirc (fun w' => perronKerS4 θ (Lq q) P w' * Phi2Sc q (1 / (8 * Lq q)) (1 + x)
        (((-(1 / 20) : ℝ) : ℂ) + t * I) w') 0 (2 * (1 / (8 * Lq q)))‖ ≤
      (Y * k40 * 400 * (kcircmSc θ P 4 * CG * 35301 * Lq q ^ 6)) *
        ((|t| + 4) ^ (73 / 80 : ℝ) * (1 + t ^ 2)⁻¹) := by
    intro t
    obtain ⟨h1, h2⟩ := scL2_line (-(1 / 20)) t
    have e3 : 1 / 40 ≤ ‖((-(1 / 20) : ℝ) : ℂ) + t * I - x‖ := by
      have := re_le_norm (x - (((-(1 / 20) : ℝ) : ℂ) + t * I)); rw [norm_sub_rev] at this
      simp only [sub_re, h1] at this
      linarith [(abs_le.mp hxr).1]
    have e4 : 1 / 20 ≤ ‖((-(1 / 20) : ℝ) : ℂ) + t * I‖ :=
      scL2_norm_ge_of_re (by norm_num) (Or.inr h1)
    have hb := hG q hq hL40 P x _ hx (by rw [h1]; norm_num) (1 / 40) (1 / 20) (1 / 40)
      (by norm_num) (by linarith) (by norm_num) e3 e4 (by linarith)
    rw [h2] at hb
    have hK := norm_K_le_m20 hθ hL40 hP0 t
    rw [norm_mul]
    calc _ ≤ (Y * k40 * (400 * (1 + t ^ 2)⁻¹)) *
          (kcircmSc θ P 4 * CG * Lq q ^ 6 * (1 + (1 / 40 : ℝ)⁻¹) * (1 + (1 / 20 : ℝ)⁻¹) *
            (1 + (1 / 40 : ℝ)⁻¹) * (|t| + 4) ^ (73 / 80 : ℝ)) :=
          mul_le_mul hK hb (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [show (1 / 40 : ℝ)⁻¹ = 40 by norm_num, show (1 / 20 : ℝ)⁻¹ = 20 by norm_num]
          ring
  refine (norm_lineInt_le_majSc (c := -(1 / 20)) (a := 73 / 80) (by norm_num) (by norm_num)
    hout).trans ?_
  have hL68 : Lq q ^ 6 ≤ Lq q ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hc0 : 0 ≤ (2 * Real.pi)⁻¹ * (k40 * 400 * (kcircmSc θ P 4 * CG * 35301)) * I0 := by
    positivity
  calc (2 * Real.pi)⁻¹ * (Y * k40 * 400 * (kcircmSc θ P 4 * CG * 35301 * Lq q ^ 6)) * I0
      = (2 * Real.pi)⁻¹ * (k40 * 400 * (kcircmSc θ P 4 * CG * 35301)) * I0 * Y * Lq q ^ 6 := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL68 (mul_nonneg hc0 hY0)

/-- The four line terms of the proof (all but the double circle integral):
    (a) both lines on Re = −1/20, (b) w' on the line and w on the circle, both O(y^{−1/20}L^C);
    (c) the residue at w = −w', O(L³) (no power of y, since y^{w+w'} = 1 there; lines 1331-1346);
    (d) w on the line, w' on the circle, O(y^{−1/20}L^C). -/
theorem exists_norm_lines2Sc_le (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ x : ℂ,
      ‖x‖ = 2 * (1 / (8 * Lq q)) →
      ‖lineInt (fun w' => perronKerS4 θ (Lq q) P w' * lineInt (fun w => perronKerS4 θ (Lq q) P w *
          Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') (-(1 / 20))) (-(1 / 20))‖ ≤
        C * ylen θ q ^ (-(1 / 20 : ℝ)) * Lq q ^ 8 ∧
      ‖lineInt (fun w' => perronKerS4 θ (Lq q) P w' * resCirc (fun w => perronKerS4 θ (Lq q) P w *
          Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0 (4 * (1 / (8 * Lq q)))) (-(1 / 20))‖ ≤
        C * ylen θ q ^ (-(1 / 20 : ℝ)) * Lq q ^ 8 ∧
      ‖lineInt (fun w' => perronKerS4 θ (Lq q) P w' * (perronKerS4 θ (Lq q) P (-w') *
          Psi2Sc q (1 / (8 * Lq q)) (1 + x) (-w') w')) (-(1 / 20))‖ ≤ C * Lq q ^ 3 ∧
      ‖lineInt (fun w => perronKerS4 θ (Lq q) P w * resCirc (fun w' => perronKerS4 θ (Lq q) P w' *
          Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0 (2 * (1 / (8 * Lq q)))) (-(1 / 20))‖ ≤
        C * ylen θ q ^ (-(1 / 20 : ℝ)) * Lq q ^ 8 := by
  obtain ⟨Ca, hCa, ha⟩ := scL2_bd_a hZ hθ hP0
  obtain ⟨Cb, hCb, hb⟩ := scL2_bd_b hZ hθ hP0
  obtain ⟨Cc, hCc, hc⟩ := scL2_bd_c hZ hθ hP0
  obtain ⟨Cd, hCd, hd⟩ := scL2_bd_d hZ hθ hP0
  refine ⟨Ca + Cb + Cc + Cd, by positivity, fun q hq hL40 x hx => ?_⟩
  have hL : 0 < Lq q := by linarith
  have hY0 : 0 ≤ ylen θ q ^ (-(1 / 20 : ℝ)) := by
    rw [(scL2_Y hθ hq hL40).1]; exact (Real.exp_pos _).le
  have h8 : 0 ≤ Lq q ^ 8 := by positivity
  have h3 : 0 ≤ Lq q ^ 3 := by positivity
  refine ⟨(ha q hq hL40 x hx).trans ?_, (hb q hq hL40 x hx).trans ?_,
    (hc q hq hL40 x hx).trans ?_, (hd q hq hL40 x hx).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hY0) h8
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hY0) h8
  · exact mul_le_mul_of_nonneg_right (by linarith) h3
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hY0) h8

end ZetaGap.Paper1
