/-
  ZetaGap/Paper1/KernelRatio.lean -- towards Lemma 3.6 and Proposition 3.7 of
  paper 1 (milestone M4b): Lemma 3.6(a), the Stirling bound for the digamma
  function, from the vendored `Zeta23.StirlingVert.digamma_stirling`; the ratio
  ρ(u,τ) = Γ(1/2+u−iτ)/Γ(1/2−iτ) of Lemma 3.6(b); and the identity (eq:W1u) of
  Proposition 3.7,

      Ŵ_±(1+u) = (2π)^{-1} ∫ w(τ) (2π)^{−u} e^{±iπu/2} ρ(u,τ) dτ/(1+e^{∓2πτ}),

  as a corollary of Proposition 3.3 at c' = 1/2, z = 1+u, valid for −1/2 < Re u ≤ 1
  (the paper states it for |u| ≤ r_T ≤ 1/4).

  NOT here (left for the next session): the bound |ρ(u,τ)| ≤ C₁(1+|τ|)^{Re u}
  e^{π|Im u|/2} of Lemma 3.6(b), and the bounds |Ŵ_±(1+u)| ≤ C_W 𝔪(w),
  |Ŵ^{(i)}(1)| ≤ i! C_W 𝔪(w) (log(T+e⁴))^i of Proposition 3.7.

  Lemma 3.6(a) as stated in the paper has the constant 1 (|ψ(z) − log z| ≤ 1/|Im z|
  for 1/4 ≤ Re z ≤ 3/4, |Im z| ≥ 1). The vendored Stirling bound
  ‖ψ(w) − log w + 1/(2w)‖ ≤ 3/(Im w)² (0 < Re w, |Im w| ≥ 1/2) gives the constant
  7/2 on the larger region Re z > 0, |Im z| ≥ 1; the paper's constant is not
  reproduced (difference recorded in PAPER1-M4b.md).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.KernelBarnes
import ZetaGap.Upstream.GammaFacts.StirlingVert

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Lemma 3.6(a) (lines 705-706; proof lines 2474-2479) -/

/-- **Lemma 3.6(a), with the constant 7/2 in place of 1**: for Re z > 0 and |Im z| ≥ 1,
    ‖ψ(z) − log z‖ ≤ 7/(2|Im z|). From the vendored complex Stirling bound
    ‖ψ(w) − log w + 1/(2w)‖ ≤ 3/(Im w)². -/
theorem norm_digamma_sub_log_le {z : ℂ} (hz : 0 < z.re) (hiz : 1 ≤ |z.im|) :
    ‖Complex.digamma z - Complex.log z‖ ≤ 7 / (2 * |z.im|) := by
  have h := Zeta23.StirlingVert.digamma_stirling hz (by linarith)
  have hiz0 : 0 < |z.im| := by linarith
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0] at hiz; simp at hiz; linarith
  have hn : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have h1 : ‖(1 / 2 : ℂ) / z‖ ≤ 1 / (2 * |z.im|) := by
    rw [norm_div, norm_div, norm_one, Complex.norm_ofNat]
    rw [div_le_div_iff₀ (norm_pos_iff.mpr hz0) (by positivity)]
    nlinarith
  have h2 : 3 / z.im ^ 2 ≤ 3 / |z.im| := by
    rw [← sq_abs]
    apply div_le_div_of_nonneg_left (by norm_num) hiz0
    nlinarith
  calc ‖Complex.digamma z - Complex.log z‖
      = ‖(Complex.digamma z - Complex.log z + (1 / 2 : ℂ) / z) - (1 / 2 : ℂ) / z‖ := by ring_nf
    _ ≤ ‖Complex.digamma z - Complex.log z + (1 / 2 : ℂ) / z‖ + ‖(1 / 2 : ℂ) / z‖ := norm_sub_le _ _
    _ ≤ 3 / |z.im| + 1 / (2 * |z.im|) := add_le_add (h.trans h2) h1
    _ = 7 / (2 * |z.im|) := by field_simp; ring

/-! ## The ratio ρ(u,τ) (line 707-708) -/

/-- ρ(u,τ) := Γ(1/2+u−iτ)/Γ(1/2−iτ). -/
noncomputable def rhoG (u : ℂ) (τ : ℝ) : ℂ :=
  Complex.Gamma (1 / 2 + u - (τ : ℂ) * I) / Complex.Gamma (1 / 2 - (τ : ℂ) * I)

theorem Gamma_half_sub_ne_zero (τ : ℝ) : Complex.Gamma (1 / 2 - (τ : ℂ) * I) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by simp)

/-- Γ(1/2+u−iτ) = ρ(u,τ) Γ(1/2−iτ). -/
theorem Gamma_eq_rhoG_mul (u : ℂ) (τ : ℝ) :
    Complex.Gamma (1 / 2 + u - (τ : ℂ) * I) = rhoG u τ * Complex.Gamma (1 / 2 - (τ : ℂ) * I) := by
  unfold rhoG
  rw [div_mul_cancel₀ _ (Gamma_half_sub_ne_zero τ)]

/-- ρ(0,τ) = 1. -/
theorem rhoG_zero (τ : ℝ) : rhoG 0 τ = 1 := by
  unfold rhoG
  rw [add_zero, div_self (Gamma_half_sub_ne_zero τ)]

/-! ## The identity (eq:W1u) of Proposition 3.7 (lines 719-722; proof lines 729-732) -/

/-- The integrand of Proposition 3.3 at z = 1+u on Re s = 1/2:
    Γ(s)Γ(1+u−s)e^{−επis}w̃(s) = (π/cosh πτ) ρ(u,τ) e^{−επi/2} e^{επτ} w(τ). -/
theorem barnesKer_one_add_half (ε : ℝ) (σ T : ℝ) (u : ℂ) (τ : ℝ) :
    barnesKer σ T ε (1 + u) (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) =
      ((Real.pi / Real.cosh (Real.pi * τ) : ℝ) : ℂ) * rhoG u τ *
        Complex.exp (-(ε : ℂ) * Real.pi * I / 2) * ((Real.exp (ε * Real.pi * τ) : ℝ) : ℂ) *
        ((wR σ T τ : ℝ) : ℂ) := by
  unfold barnesKer
  have hs : (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) = 1 / 2 + (τ : ℂ) * I := by push_cast; ring
  rw [hs, show (1 + u) - (1 / 2 + (τ : ℂ) * I) = 1 / 2 + u - (τ : ℂ) * I by ring,
    Gamma_eq_rhoG_mul, wtilde_half, w_eq_wR_ofReal]
  have hΓ := Gamma_half_mul_Gamma_half_sub τ
  have hc : Complex.cosh ((Real.pi : ℂ) * τ) = ((Real.cosh (Real.pi * τ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cosh]; push_cast; ring_nf
  rw [hc] at hΓ
  have he : Complex.exp (-(ε : ℂ) * Real.pi * I * (1 / 2 + (τ : ℂ) * I)) =
      Complex.exp (-(ε : ℂ) * Real.pi * I / 2) * ((Real.exp (ε * Real.pi * τ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he]
  have : Complex.Gamma (1 / 2 + (τ : ℂ) * I) * (rhoG u τ * Complex.Gamma (1 / 2 - (τ : ℂ) * I)) =
      rhoG u τ * (Complex.Gamma (1 / 2 + (τ : ℂ) * I) * Complex.Gamma (1 / 2 - (τ : ℂ) * I)) := by
    ring
  rw [this, hΓ]
  push_cast
  ring

/-- **(eq:W1u), Proposition 3.7** (lines 719-722): for −1/2 < Re u ≤ 1 and ε = ±1,
    Ŵ_ε(1+u) = (2π)^{-1} ∫ w(τ) (2π)^{−u} e^{επiu/2} ρ(u,τ) /(1+e^{−2επτ}) dτ,
    with (2π)^{−u} = exp(−u log 2π). The paper states it for |u| ≤ r_T ≤ 1/4. -/
theorem What_one_add {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {u : ℂ} (hu1 : -1 / 2 < u.re) (hu2 : u.re ≤ 1) :
    What σ T ε (1 + u) = ((2 * Real.pi)⁻¹ : ℝ) * ∫ τ : ℝ,
      ((wR σ T τ : ℝ) : ℂ) * Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ)) *
        Complex.exp ((ε : ℂ) * Real.pi * I * u / 2) * rhoG u τ /
        (1 + ((Real.exp (-(2 * ε * (Real.pi * τ))) : ℝ) : ℂ)) := by
  have hre : (1 + u).re = 1 + u.re := by simp
  rw [What_eq_barnes hσ0 hσ1 hT hε (c' := 1 / 2) (by norm_num) (by rw [hre]; linarith)
    (by rw [hre]; linarith)]
  unfold lineInt
  simp_rw [barnesKer_one_add_half]
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the constants
  have hc1 : Complex.exp (-(1 + u) * (Real.log (2 * Real.pi) : ℂ)) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ)) := by
    rw [show -(1 + u) * (Real.log (2 * Real.pi) : ℂ) =
      -(Real.log (2 * Real.pi) : ℂ) + -u * (Real.log (2 * Real.pi) : ℂ) by ring, Complex.exp_add,
      Complex.exp_neg, Complex.ofReal_log hπ.le, Complex.exp_log (by exact_mod_cast hπ.ne')]
    push_cast; ring
  have hc2 : Complex.exp ((ε : ℂ) * Real.pi * I * (1 + u) / 2) =
      Complex.exp ((ε : ℂ) * Real.pi * I / 2) * Complex.exp ((ε : ℂ) * Real.pi * I * u / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hc3 : Complex.exp ((ε : ℂ) * Real.pi * I / 2) * Complex.exp (-(ε : ℂ) * Real.pi * I / 2) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  rw [hc1, hc2]
  -- the pointwise identity of the integrands, up to the constant factors
  have hpt : ∀ τ : ℝ, ((Real.pi / Real.cosh (Real.pi * τ) : ℝ) : ℂ) * rhoG u τ *
      Complex.exp (-(ε : ℂ) * Real.pi * I / 2) * ((Real.exp (ε * Real.pi * τ) : ℝ) : ℂ) *
      ((wR σ T τ : ℝ) : ℂ) = Complex.exp (-(ε : ℂ) * Real.pi * I / 2) * ((2 * Real.pi : ℝ) : ℂ) *
      (((wR σ T τ : ℝ) : ℂ) * rhoG u τ / (1 + ((Real.exp (-(2 * ε * (Real.pi * τ))) : ℝ) : ℂ))) := by
    intro τ
    have h := exp_div_two_cosh hε (Real.pi * τ)
    have hc : 0 < Real.cosh (Real.pi * τ) := Real.cosh_pos _
    have he : 0 < 1 + Real.exp (-(2 * ε * (Real.pi * τ))) := by positivity
    have hE : ((Real.pi / Real.cosh (Real.pi * τ) : ℝ) : ℂ) * ((Real.exp (ε * Real.pi * τ) : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) / (1 + ((Real.exp (-(2 * ε * (Real.pi * τ))) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div]
      congr 1
      rw [div_eq_div_iff (by positivity) he.ne'] at h
      rw [show ε * Real.pi * τ = ε * (Real.pi * τ) by ring, div_mul_eq_mul_div,
        div_eq_div_iff hc.ne' he.ne']
      linear_combination Real.pi * h
    have hne : (1 + ((Real.exp (-(2 * ε * (Real.pi * τ))) : ℝ) : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact_mod_cast he.ne'
    calc ((Real.pi / Real.cosh (Real.pi * τ) : ℝ) : ℂ) * rhoG u τ *
          Complex.exp (-(ε : ℂ) * Real.pi * I / 2) * ((Real.exp (ε * Real.pi * τ) : ℝ) : ℂ) *
          ((wR σ T τ : ℝ) : ℂ)
        = (((Real.pi / Real.cosh (Real.pi * τ) : ℝ) : ℂ) * ((Real.exp (ε * Real.pi * τ) : ℝ) : ℂ)) *
          rhoG u τ * Complex.exp (-(ε : ℂ) * Real.pi * I / 2) * ((wR σ T τ : ℝ) : ℂ) := by ring
      _ = _ := by rw [hE]; field_simp
  simp_rw [hpt]
  rw [integral_const_mul]
  have hint : ∫ τ : ℝ, ((wR σ T τ : ℝ) : ℂ) * Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp ((ε : ℂ) * Real.pi * I * u / 2) * rhoG u τ /
      (1 + ((Real.exp (-(2 * ε * (Real.pi * τ))) : ℝ) : ℂ)) =
      (Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ)) * Complex.exp ((ε : ℂ) * Real.pi * I * u / 2)) *
      ∫ τ : ℝ, ((wR σ T τ : ℝ) : ℂ) * rhoG u τ / (1 + ((Real.exp (-(2 * ε * (Real.pi * τ))) : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    congr 1; funext τ; ring
  rw [hint]
  have h2π : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hπ.ne', Complex.ofReal_one]
  calc (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ)) *
        (Complex.exp ((ε : ℂ) * Real.pi * I / 2) * Complex.exp ((ε : ℂ) * Real.pi * I * u / 2)) *
        ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (Complex.exp (-(ε : ℂ) * Real.pi * I / 2) *
          ((2 * Real.pi : ℝ) : ℂ) *
          ∫ τ : ℝ, ((wR σ T τ : ℝ) : ℂ) * rhoG u τ / (1 + ((Real.exp (-(2 * ε * (Real.pi * τ))) : ℝ) : ℂ))))
      = (Complex.exp ((ε : ℂ) * Real.pi * I / 2) * Complex.exp (-(ε : ℂ) * Real.pi * I / 2)) *
        ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) *
        ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((Complex.exp (-u * (Real.log (2 * Real.pi) : ℂ)) *
          Complex.exp ((ε : ℂ) * Real.pi * I * u / 2)) *
          ∫ τ : ℝ, ((wR σ T τ : ℝ) : ℂ) * rhoG u τ / (1 + ((Real.exp (-(2 * ε * (Real.pi * τ))) : ℝ) : ℂ)))) := by
        ring
    _ = _ := by rw [hc3, h2π, one_mul, one_mul]

end ZetaGap.Paper1
