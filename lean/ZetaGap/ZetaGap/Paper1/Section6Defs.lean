/-
  ZetaGap/Paper1/Section6Defs.lean -- the comparison weights of Section 6
  of paper 1 (milestone M2).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  Corollary 6.3 (lines 1961-1981) introduces, under the standing
  assumptions,

    δ_σ := σ (log(1/σ))^{1/2},
    W_in(t)  := ∫_{|u| ≤ T+δ_σ} G_σ(t−u) du / (1 − erfc(δ_σ/σ)),
    W_out(t) := b' ∫_{T ≤ |u| ≤ T+σ} G_{2σ}(t−u) du,

  with 𝔪(W) := (2π)^{-1} ∫_ℝ W. Here both are defined on the real line
  (the proof of Theorem 7.6 uses them only at γ real, lines 2199-2202),
  with 1 − erfc(δ/σ) written as the Gaussian mass ∫_{-δ}^{δ} G_σ, and
  W_out WITHOUT the constant b' (b' multiplies everything linearly; it
  enters only in the theorem `w_le_Wout_holds`, Section6Compare.lean).
  The definitions are the paper's for 0 < σ < 1 and T ≥ 0, the only range
  in which they are used (σ = σ(q) ≤ 1/2, T ≥ T₀ > 0); outside it they take
  junk values (for σ ≥ 1: δ_σ = 0 and W_in = 0).

  Proved here: positivity and continuity of the Gaussian, 0 ≤ W_in,
  W_in ≥ 1 on [−T,T] (lines 2229-2231: "W_in ≥ 1_{[−T,T]}, since for
  |t| ≤ T the interval |u| ≤ T+δ_σ contains |u−t| ≤ δ_σ"), 0 ≤ W_out,
  0 ≤ 𝔪(W_in), and the realness and positivity of the paper's weight w
  on ℝ (Lemma 2.3(a), line 256: "w is ... real and positive on ℝ").
-/
import ZetaGap.Paper1.Defs

open MeasureTheory intervalIntegral Complex

namespace ZetaGap.Paper1

/-! ## The Gaussian on the real line -/

/-- G_σ(v) = (σ√π)^{-1} e^{-v²/σ²} (line 231), for real v, as a real number. -/
noncomputable def gaussR (σ v : ℝ) : ℝ :=
  (σ * Real.sqrt Real.pi)⁻¹ * Real.exp (-(v ^ 2) / σ ^ 2)

theorem gaussR_pos {σ : ℝ} (hσ : 0 < σ) (v : ℝ) : 0 < gaussR σ v := by
  unfold gaussR
  have := Real.sqrt_pos.mpr Real.pi_pos
  positivity

theorem gaussR_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (v : ℝ) : 0 ≤ gaussR σ v := by
  unfold gaussR
  have := Real.sqrt_nonneg Real.pi
  positivity

theorem continuous_gaussR (σ : ℝ) : Continuous (gaussR σ) := by
  unfold gaussR
  fun_prop

/-- The complex Gaussian of Definition 2.2 at a real argument is the real one. -/
theorem Gauss_ofReal (σ v : ℝ) : Gauss σ (v : ℂ) = ((gaussR σ v : ℝ) : ℂ) := by
  unfold Gauss gaussR
  push_cast
  rfl

/-! ## δ_σ and the Gaussian mass -/

/-- δ_σ := σ (log(1/σ))^{1/2} (Corollary 6.3, line 1962). -/
noncomputable def deltaSigma (σ : ℝ) : ℝ := σ * Real.sqrt (Real.log (1 / σ))

theorem deltaSigma_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ deltaSigma σ :=
  mul_nonneg hσ (Real.sqrt_nonneg _)

/-- ∫_{-δ}^{δ} G_σ(v) dv = 1 − erfc(δ/σ): the normalising mass of W_in. -/
noncomputable def gaussMass (σ δ : ℝ) : ℝ := ∫ v in (-δ)..δ, gaussR σ v

theorem gaussMass_pos {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) : 0 < gaussMass σ δ := by
  unfold gaussMass
  apply intervalIntegral_pos_of_pos_on ((continuous_gaussR σ).intervalIntegrable _ _)
  · intro v _; exact gaussR_pos hσ v
  · linarith

/-! ## W_in and W_out (lines 1965-1967) -/

/-- W_in(t) = ∫_{|u| ≤ T+δ} G_σ(t−u) du / (1 − erfc(δ/σ)), on the real line. -/
noncomputable def Win (σ T δ : ℝ) (t : ℝ) : ℝ :=
  (∫ u in (-(T + δ))..(T + δ), gaussR σ (t - u)) / gaussMass σ δ

/-- W_out(t)/b' = ∫_{T ≤ |u| ≤ T+σ} G_{2σ}(t−u) du, on the real line. -/
noncomputable def Wout (σ T : ℝ) (t : ℝ) : ℝ :=
  (∫ u in T..(T + σ), gaussR (2 * σ) (t - u)) +
    ∫ u in (-(T + σ))..(-T), gaussR (2 * σ) (t - u)

/-- 𝔪(W_in) = (2π)^{-1} ∫_ℝ W_in. -/
noncomputable def mWin (σ T δ : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, Win σ T δ t

/-- 𝔪(W_out)/b' = (2π)^{-1} ∫_ℝ W_out. -/
noncomputable def mWout (σ T : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, Wout σ T t

theorem Win_nonneg {σ T δ : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) (hδ : 0 ≤ δ) (t : ℝ) :
    0 ≤ Win σ T δ t := by
  unfold Win
  apply div_nonneg
  · apply intervalIntegral.integral_nonneg (by linarith)
    intro u _; exact (gaussR_pos hσ _).le
  · unfold gaussMass
    apply intervalIntegral.integral_nonneg (by linarith)
    intro u _; exact (gaussR_pos hσ _).le

/-- "W_in ≥ 1_{[−T,T]}" (lines 2229-2231): for |t| ≤ T the interval
    [−T−δ, T+δ] contains [t−δ, t+δ], whose Gaussian mass is the normaliser. -/
theorem one_le_Win {σ T δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) {t : ℝ} (ht : |t| ≤ T) :
    1 ≤ Win σ T δ t := by
  unfold Win
  have hmass := gaussMass_pos hσ hδ
  rw [le_div_iff₀ hmass, one_mul]
  have habs := abs_le.mp ht
  rw [intervalIntegral.integral_comp_sub_left (gaussR σ) t]
  unfold gaussMass
  apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
  · exact Filter.Eventually.of_forall fun v => (gaussR_pos hσ v).le
  · exact (continuous_gaussR σ).intervalIntegrable _ _

theorem Wout_nonneg {σ T : ℝ} (hσ : 0 ≤ σ) (t : ℝ) : 0 ≤ Wout σ T t := by
  unfold Wout
  apply add_nonneg
  · apply intervalIntegral.integral_nonneg (by linarith)
    intro u _; exact gaussR_nonneg (by linarith) _
  · apply intervalIntegral.integral_nonneg (by linarith)
    intro u _; exact gaussR_nonneg (by linarith) _

theorem mWin_nonneg {σ T δ : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) (hδ : 0 ≤ δ) : 0 ≤ mWin σ T δ := by
  unfold mWin
  apply mul_nonneg (by positivity)
  exact MeasureTheory.integral_nonneg fun t => Win_nonneg hσ hT hδ t

/-! ## The weight w on the real line (Lemma 2.3(a), line 256) -/

/-- The real integrand of w(t) for real t and u. -/
noncomputable def wIntegrand (σ t : ℝ) (u : ℝ) : ℝ :=
  gaussR σ (t - u) * ((1 / 4 + u ^ 2) ^ 2)⁻¹

theorem continuous_wIntegrand (σ t : ℝ) : Continuous (wIntegrand σ t) := by
  unfold wIntegrand gaussR
  fun_prop (disch := intro u; positivity)

/-- w is real on ℝ: w(t) = (1/4 + t²)² ∫_{-T}^{T} G_σ(t−u) (1/4+u²)^{-2} du
    as a real number (Definition 2.2 with z = t real). -/
theorem w_ofReal (σ T t : ℝ) :
    w σ T (t : ℂ) = (((1 / 4 + t ^ 2) ^ 2 * ∫ u in (-T)..T, wIntegrand σ t u : ℝ) : ℂ) := by
  unfold w
  have h : ∀ u : ℝ, Gauss σ ((t : ℂ) - (u : ℂ)) * ((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹
      = ((wIntegrand σ t u : ℝ) : ℂ) := by
    intro u
    unfold wIntegrand
    rw [← Complex.ofReal_sub, Gauss_ofReal]
    push_cast
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_ofReal]
  push_cast
  ring

theorem wR_eq (σ T t : ℝ) :
    wR σ T t = (1 / 4 + t ^ 2) ^ 2 * ∫ u in (-T)..T, wIntegrand σ t u := by
  unfold wR
  rw [w_ofReal, Complex.ofReal_re]

/-- Lemma 2.3(a), line 256: "w is ... real and positive on ℝ" — positivity,
    for 0 < σ and T > 0 (positive integrand over an interval of positive length). -/
theorem wR_pos {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (t : ℝ) : 0 < wR σ T t := by
  rw [wR_eq]
  apply mul_pos (by positivity)
  apply intervalIntegral_pos_of_pos_on ((continuous_wIntegrand σ t).intervalIntegrable _ _)
  · intro u _
    unfold wIntegrand
    exact mul_pos (gaussR_pos hσ _) (by positivity)
  · linarith

theorem wR_nonneg {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (t : ℝ) : 0 ≤ wR σ T t :=
  (wR_pos hσ hT t).le

/-! ## Zero sums with real weights -/

/-- Σ_ρ m_ρ W(γ) over all zeros ρ = β + iγ of L(s,χ) in the open strip, with
    multiplicity, for a real weight W on ℝ. When every zero is on the line
    this is the paper's Σ_ρ W̃(ρ) (lines 2199-2202: "every zero is 1/2 + iγ
    with γ real; then W̃(ρ) = W(γ)"). -/
noncomputable def zeroSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (W : ℝ → ℝ) : ℝ :=
  ∑' ρ : zerosStrip χ, (mult χ ρ : ℝ) * W ρ.1.im

end ZetaGap.Paper1
