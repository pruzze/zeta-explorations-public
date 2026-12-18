/-
  ZetaGap/Paper1/KernelInversion.lean -- Theorem 3.5(iii) of paper 1 (milestone M4d; paper
  lines 637-639, proof lines 698-701):

      W_±(r) = (2πi)^{−1} ∫_{(x)} Ŵ_±(z) r^{−z} dz   for 1/2 ≤ x ≤ 3/2 and r > 0,
      the integral converging absolutely.

  Proof as in the paper: Mellin inversion for the continuous integrable function
  u ↦ e^{xu} W_+(e^u) whose Fourier transform t ↦ Ŵ_+(x+it) is integrable by (ii). Here this
  is Mathlib's `mellinInv_mellin_eq` (Mellin inversion through Fourier inversion), whose
  hypotheses are Lemma 3.2's Mellin convergence (`mellinConvergent_W`), the continuity of W_±
  (`continuousOn_W`) and the vertical integrability of Ŵ_± on Re z = x, which is Theorem 3.5(ii)
  (`What_bound`) against (1+|t|)^{−2}.

  Forms provided: Mathlib's `mellinInv x (What σ T ε) r` (`W_eq_mellinInv`); the repo's
  `lineInt` form with r^{−z} = exp(−z log r) (`W_eq_lineInt`, the form Propositions 4.7 and
  4.9 consume at x = 3/2, with the `cpow` variant `W_eq_lineInt_cpow`); the absolute
  convergence (`integrable_What_mul_rpow`); and the sum W = W_+ + W_−, Ŵ = Ŵ_+ + Ŵ_−
  (`Wsum_eq_lineInt`, Proposition 4.9's form).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.KernelLargeT

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-- Ŵ_ε is continuous on every line Re z = x > 0 (Theorem 3.5(i)). -/
theorem continuous_What_line {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) {x : ℝ} (hx : 0 < x) :
    Continuous fun t : ℝ => What σ T ε ((x : ℂ) + (t : ℂ) * I) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h1 : ContinuousAt (What σ T ε) ((x : ℂ) + (t : ℂ) * I) :=
    (differentiableAt_What hσ0 hσ1 hT hε (by simp [hx])).continuousAt
  have h2 : ContinuousAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) t := by fun_prop
  exact ContinuousAt.comp (g := What σ T ε) (f := fun t : ℝ => (x : ℂ) + (t : ℂ) * I) h1 h2

/-- **Vertical integrability of Ŵ_ε on Re z = x ∈ [1/2, 3/2]** (line 699-700, "its Fourier
    transform t ↦ Ŵ_+(x+it) is integrable by (ii)"), for σ admissible for T. -/
theorem verticalIntegrable_What {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    {ε : ℝ} (hε : |ε| = 1) {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) :
    Complex.VerticalIntegrable (What σ T ε) x := by
  obtain ⟨C, hC, hb⟩ := What_bound
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hcont := continuous_What_line hσ0 hσ1 hT hε (by linarith : 0 < x)
  have hdom : Integrable fun t : ℝ => C * Kcal σ T * (1 + t ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul _
  unfold Complex.VerticalIntegrable
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hre : ((x : ℂ) + (t : ℂ) * I).re = x := by simp
  have him : ((x : ℂ) + (t : ℂ) * I).im = t := by simp
  have h := hb σ T hσ0 hT hadm ε hε ((x : ℂ) + (t : ℂ) * I) (by rw [hre]; exact hx1)
    (by rw [hre]; exact hx2)
  rw [him] at h
  have hA : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  have hK := Kcal_pos hσ0 hT.le
  calc ‖What σ T ε ((x : ℂ) + (t : ℂ) * I)‖ ≤ C * Kcal σ T / (1 + |t|) ^ 2 := h
    _ ≤ C * Kcal σ T / (1 + t ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hA
    _ = C * Kcal σ T * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _

/-- **Theorem 3.5(iii)** (lines 637-639), Mathlib's form: for σ admissible for T, ε = ±1,
    1/2 ≤ x ≤ 3/2 and r > 0, W_ε(r) = mellinInv x Ŵ_ε r = (2π)^{-1} ∫ r^{−(x+it)} Ŵ_ε(x+it) dt. -/
theorem W_eq_mellinInv {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) {ε : ℝ}
    (hε : |ε| = 1) {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) {r : ℝ} (hr : 0 < r) :
    W σ T ε r = mellinInv x (What σ T ε) r := by
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hconv : MellinConvergent (W σ T ε) (x : ℂ) :=
    mellinConvergent_W hσ0 hσ1 hT hε (by simp; linarith)
  have hcont : ContinuousAt (W σ T ε) r :=
    (continuousOn_W hσ0 hσ1 hT hε).continuousAt (Ioi_mem_nhds hr)
  have hvi : Complex.VerticalIntegrable (mellin (W σ T ε)) x :=
    verticalIntegrable_What hσ0 hT hadm hε hx1 hx2
  exact (mellinInv_mellin_eq x (W σ T ε) hr hconv hvi hcont).symm

theorem ofReal_cpow_neg_eq_exp {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((r : ℝ) : ℂ) ^ (-z) = Complex.exp (-z * (Real.log r : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_log hr.le,
    mul_comm]

/-- **Theorem 3.5(iii)** (lines 637-639), the paper's form: W_ε(r) = (2πi)^{−1}∫_{(x)} Ŵ_ε(z) r^{−z} dz
    with `lineInt f x = (2π)^{-1} ∫ f(x+it) dt` and r^{−z} = exp(−z log r). -/
theorem W_eq_lineInt {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) {ε : ℝ}
    (hε : |ε| = 1) {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) {r : ℝ} (hr : 0 < r) :
    W σ T ε r = lineInt (fun z => What σ T ε z * Complex.exp (-z * (Real.log r : ℂ))) x := by
  rw [W_eq_mellinInv hσ0 hT hadm hε hx1 hx2 hr]
  unfold mellinInv lineInt
  rw [Complex.real_smul, one_div]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [smul_eq_mul, ofReal_cpow_neg_eq_exp hr, mul_comm]

/-- Theorem 3.5(iii) with r^{−z} as `cpow`. -/
theorem W_eq_lineInt_cpow {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) {ε : ℝ}
    (hε : |ε| = 1) {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) {r : ℝ} (hr : 0 < r) :
    W σ T ε r = lineInt (fun z => What σ T ε z * ((r : ℝ) : ℂ) ^ (-z)) x := by
  rw [W_eq_lineInt hσ0 hT hadm hε hx1 hx2 hr]
  unfold lineInt
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [ofReal_cpow_neg_eq_exp hr]

/-- **Theorem 3.5(iii), absolute convergence** (line 638-639): t ↦ Ŵ_ε(x+it) r^{−(x+it)} is
    integrable (|r^{−(x+it)}| = r^{−x}). -/
theorem integrable_What_mul_rpow {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    {ε : ℝ} (hε : |ε| = 1) {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) (r : ℝ) :
    Integrable fun t : ℝ => What σ T ε ((x : ℂ) + (t : ℂ) * I) *
      Complex.exp (-((x : ℂ) + (t : ℂ) * I) * (Real.log r : ℂ)) := by
  have hvi : Integrable fun t : ℝ => What σ T ε ((x : ℂ) + (t : ℂ) * I) :=
    verticalIntegrable_What hσ0 hT hadm hε hx1 hx2
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hcont := continuous_What_line hσ0 hσ1 hT hε (by linarith : 0 < x)
  refine (hvi.norm.const_mul (Real.exp (-(x * Real.log r)))).mono'
    (hcont.mul (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (-((x : ℂ) + (t : ℂ) * I) * (Real.log r : ℂ)).re = -(x * Real.log r) := by
    simp [Complex.mul_re]
  rw [hre, mul_comm]

/-- Theorem 3.5(iii) for W = W_+ + W_−, Ŵ = Ŵ_+ + Ŵ_− (the form of Proposition 4.9, line 1148):
    W(r) = (2πi)^{−1}∫_{(x)} Ŵ(z) r^{−z} dz. -/
theorem Wsum_eq_lineInt {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) {x : ℝ}
    (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) {r : ℝ} (hr : 0 < r) :
    Wsum σ T r = lineInt (fun z => Whatsum σ T z * Complex.exp (-z * (Real.log r : ℂ))) x := by
  have h1 := W_eq_lineInt hσ0 hT hadm (ε := 1) (by simp) hx1 hx2 hr
  have h2 := W_eq_lineInt hσ0 hT hadm (ε := -1) (by simp) hx1 hx2 hr
  have i1 := integrable_What_mul_rpow hσ0 hT hadm (ε := 1) (by simp) hx1 hx2 r
  have i2 := integrable_What_mul_rpow hσ0 hT hadm (ε := -1) (by simp) hx1 hx2 r
  unfold Wsum
  rw [h1, h2]
  unfold lineInt Whatsum
  rw [← mul_add, ← integral_add i1 i2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  ring

end ZetaGap.Paper1
