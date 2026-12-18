/-
  ZetaGap/Paper1/WeightStrip.lean -- the weight w of Definition 2.2 in the
  strip |Im z| ≤ 3/2 (milestone M3c).

  For every σ > 0 and every real T (not only 0 < σ ≤ 1, T > 0: the fields
  `moments_summable` and `simple_form` quantify over all T, and σ(q) > 1
  for small q), w satisfies the (H)-type bound
    ‖w(x + iy)‖ ≤ wC(σ,T) (1 + |x|)^4 exp(−(|x| − |T|)₊² / σ²)   (|y| ≤ 3/2),
  directly from the definition: the Gaussian kernel on the strip is at most
  e^{9/(4σ²)} times its value on the real line, the interval has length
  2|T|, and (1/4 + u²)^{-2} ≤ 16 (Section 2.3, lines 371-376: "the series
  converge absolutely" rests on this decay and on the zero count).

  The second half packages M3b's summability over the zeros
  (`sum_zw_le`, EFSummable.lean) for weighted sums over any subset of the
  strip zeros whose terms are bounded by m_ρ · hmaj(Im ρ), and the
  absorption of a polynomial-exponential factor into the Gaussian.
-/
import ZetaGap.Paper1.EFSummable
import ZetaGap.Paper1.WeightEntire

open DirichletCharacter Complex Set MeasureTheory Filter Topology
open scoped Interval

namespace ZetaGap.Paper1

/-! ## The strip bound for w -/

/-- The constant of the strip bound: 200 |T| e^{9/(4σ²)} / (σ√π). -/
noncomputable def wC (σ T : ℝ) : ℝ :=
  200 * |T| * Real.exp (9 / (4 * σ ^ 2)) / (σ * Real.sqrt Real.pi)

theorem wC_nonneg {σ : ℝ} (hσ : 0 < σ) (T : ℝ) : 0 ≤ wC σ T := by
  unfold wC
  have := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- Re(−v²/σ²) = (Im v² − Re v²)/σ² for real σ. -/
theorem re_neg_sq_div (v : ℂ) (σ : ℝ) :
    (-(v ^ 2) / (σ : ℂ) ^ 2).re = (v.im ^ 2 - v.re ^ 2) / σ ^ 2 := by
  rw [show (σ : ℂ) ^ 2 = ((σ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re,
    Complex.neg_re, pow_two, Complex.mul_re]
  ring

/-- ‖G_σ(v)‖ = (σ√π)^{-1} exp((Im v² − Re v²)/σ²). -/
theorem norm_Gauss' {σ : ℝ} (hσ : 0 < σ) (v : ℂ) :
    ‖Gauss σ v‖ = (σ * Real.sqrt Real.pi)⁻¹ * Real.exp ((v.im ^ 2 - v.re ^ 2) / σ ^ 2) := by
  unfold Gauss
  rw [norm_mul, norm_inv, Complex.norm_exp, re_neg_sq_div]
  congr 2
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
  have := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- ‖1/4 + z²‖² ≤ (25/4)(1 + |Re z|)^4 for |Im z| ≤ 3/2. -/
theorem norm_quarter_add_sq_sq_le {z : ℂ} (hy : |z.im| ≤ 3 / 2) :
    ‖(1 / 4 + z ^ 2) ^ 2‖ ≤ 25 / 4 * (1 + |z.re|) ^ 4 := by
  rw [norm_pow]
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hy2 : z.im ^ 2 ≤ 9 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at this
    linarith
  have h1 : ‖1 / 4 + z ^ 2‖ ≤ 5 / 2 * (1 + |z.re|) ^ 2 := by
    calc ‖1 / 4 + z ^ 2‖ ≤ ‖(1 / 4 : ℂ)‖ + ‖z ^ 2‖ := norm_add_le _ _
      _ = 1 / 4 + ‖z‖ ^ 2 := by rw [norm_pow]; norm_num
      _ = 1 / 4 + (z.re ^ 2 + z.im ^ 2) := by rw [hz]
      _ ≤ 5 / 2 * (1 + |z.re|) ^ 2 := by
          have : z.re ^ 2 = |z.re| ^ 2 := (sq_abs _).symm
          nlinarith [abs_nonneg z.re]
  calc ‖1 / 4 + z ^ 2‖ ^ 2 ≤ (5 / 2 * (1 + |z.re|) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = 25 / 4 * (1 + |z.re|) ^ 4 := by ring

/-- (|x| − |T|)₊² ≤ (x − u)² for |u| ≤ |T|. -/
theorem max_sub_sq_le {x T u : ℝ} (hu : |u| ≤ |T|) :
    (max (|x| - |T|) 0) ^ 2 ≤ (x - u) ^ 2 := by
  rcases le_or_gt |x| |T| with h | h
  · rw [max_eq_right (by linarith)]
    simp only [zero_pow two_ne_zero]
    positivity
  · rw [max_eq_left (by linarith)]
    have h1 : |x| - |T| ≤ |x - u| := by
      have := abs_sub_abs_le_abs_sub x u
      linarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    rwa [sq_abs] at h2

/-- **The strip bound for w**: for σ > 0, every real T and |y| ≤ 3/2,
    ‖w(x + iy)‖ ≤ hmaj 4 (wC σ T) |T| σ x = wC (1+|x|)^4 exp(−(|x|−|T|)₊²/σ²). -/
theorem norm_w_strip_le {σ : ℝ} (hσ : 0 < σ) (T : ℝ) {x y : ℝ} (hy : |y| ≤ 3 / 2) :
    ‖w σ T (x + y * I)‖ ≤ hmaj 4 (wC σ T) |T| σ x := by
  set z : ℂ := x + y * I with hz
  have hzre : z.re = x := by simp [hz]
  have hzim : z.im = y := by simp [hz]
  set m : ℝ := max (|x| - |T|) 0 with hm
  have hsq := Real.sqrt_pos.mpr Real.pi_pos
  have hy2 : y ^ 2 ≤ 9 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at this
    linarith
  -- the integrand bound on the interval
  set B : ℝ := (σ * Real.sqrt Real.pi)⁻¹ * Real.exp (9 / (4 * σ ^ 2)) *
    Real.exp (-m ^ 2 / σ ^ 2) * 16 with hB
  have hint : ∀ u ∈ Ι (-T) T, ‖Gauss σ (z - u) * ((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹‖ ≤ B := by
    intro u hu
    have huT : |u| ≤ |T| := by
      rcases Set.mem_uIoc.mp hu with h | h
      · exact abs_le.mpr ⟨by linarith [neg_abs_le T, le_abs_self T, h.1],
          by linarith [neg_abs_le T, le_abs_self T, h.2]⟩
      · exact abs_le.mpr ⟨by linarith [neg_abs_le T, le_abs_self T, h.1],
          by linarith [neg_abs_le T, le_abs_self T, h.2]⟩
    rw [norm_mul, norm_Gauss' hσ]
    have hre : (z - u).re = x - u := by simp [hz]
    have him : (z - u).im = y := by simp [hz]
    rw [hre, him]
    have hexp : Real.exp ((y ^ 2 - (x - u) ^ 2) / σ ^ 2) ≤
        Real.exp (9 / (4 * σ ^ 2)) * Real.exp (-m ^ 2 / σ ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm2 : m ^ 2 ≤ (x - u) ^ 2 := max_sub_sq_le huT
      have hσ2 : 0 < σ ^ 2 := by positivity
      have hre : 9 / (4 * σ ^ 2) + -m ^ 2 / σ ^ 2 = (9 / 4 - m ^ 2) / σ ^ 2 := by
        field_simp
        ring
      rw [hre, div_le_div_iff_of_pos_right hσ2]
      linarith
    have hq := norm_quarter_inv_le u
    rw [hB]
    calc (σ * Real.sqrt Real.pi)⁻¹ * Real.exp ((y ^ 2 - (x - u) ^ 2) / σ ^ 2) *
          ‖((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹‖
        ≤ (σ * Real.sqrt Real.pi)⁻¹ *
            (Real.exp (9 / (4 * σ ^ 2)) * Real.exp (-m ^ 2 / σ ^ 2)) * 16 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hq (norm_nonneg _)
          positivity
      _ = _ := by ring
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hint
  have hTT : |T - -T| = 2 * |T| := by
    rw [show T - -T = 2 * T by ring, abs_mul, abs_two]
  rw [hTT] at hI
  have hpoly := norm_quarter_add_sq_sq_le (z := z) (by rw [hzim]; exact hy)
  rw [hzre] at hpoly
  have h4 : (1 + |x|) ^ (4 : ℝ) = (1 + |x|) ^ (4 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (1 + |x|) 4
  unfold hmaj
  rw [h4]
  change ‖(1 / 4 + z ^ 2) ^ 2 * ∫ u in (-T)..T, Gauss σ (z - u) * ((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹‖ ≤ _
  rw [norm_mul]
  calc ‖(1 / 4 + z ^ 2) ^ 2‖ * ‖∫ u in (-T)..T, Gauss σ (z - u) * ((1 / 4 + (u : ℂ) ^ 2) ^ 2)⁻¹‖
      ≤ (25 / 4 * (1 + |x|) ^ 4) * (B * (2 * |T|)) :=
        mul_le_mul hpoly hI (norm_nonneg _) (by positivity)
    _ = wC σ T * (1 + |x|) ^ 4 * Real.exp (-m ^ 2 / σ ^ 2) := by
        rw [hB]; unfold wC; field_simp; ring

/-- The strip bound in the form of the hypothesis `hH` of `norm_Ft_le`/`summable_zeroSum`. -/
theorem w_strip_bound {σ : ℝ} (hσ : 0 < σ) (T : ℝ) : ∀ x y : ℝ, |y| ≤ 3 / 2 →
    ‖w σ T (x + y * I)‖ ≤
      wC σ T * (1 + |x|) ^ (4 : ℝ) * Real.exp (-(max (|x| - |T|) 0) ^ 2 / σ ^ 2) :=
  fun _ _ hy => norm_w_strip_le hσ T hy

/-- w̃ is `Ft` of w (both are w((s − 1/2)/i)). -/
theorem wtilde_eq_Ft (σ T : ℝ) (s : ℂ) : wtilde σ T s = Ft (w σ T) s := rfl

/-- ‖w̃(ρ)‖ ≤ hmaj 4 (wC σ T) |T| σ (Im ρ) for −1 ≤ Re ρ ≤ 2. -/
theorem norm_wtilde_le {σ : ℝ} (hσ : 0 < σ) (T : ℝ) {ρ : ℂ} (h1 : -1 ≤ ρ.re) (h2 : ρ.re ≤ 2) :
    ‖wtilde σ T ρ‖ ≤ hmaj 4 (wC σ T) |T| σ ρ.im := by
  rw [wtilde_eq_Ft]
  have := norm_Ft_le (w_strip_bound hσ T) h1 h2 ρ.im
  rwa [Complex.re_add_im] at this

/-! ## Summability over the zeros -/

variable {q : ℕ} [NeZero q]

/-- **Weighted sums over strip zeros converge** when the terms are bounded by
    m_ρ · hmaj(Im ρ): the general form of M3b's `summable_zeroSum`, for any
    subset S of the strip zeros and any complete target. -/
theorem summable_zeros_of_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    {h c X σ₁ : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    {S : Set ℂ} (hS : S ⊆ zerosStrip χ) {f : ℂ → E}
    (hf : ∀ ρ ∈ S, ‖f ρ‖ ≤ (mult χ ρ : ℝ) * hmaj h c X σ₁ ρ.im) :
    Summable (fun ρ : S => f ρ.1) := by
  have hzw : Summable (fun ρ : zerosStrip χ => zw χ h c X σ₁ ρ.1) :=
    summable_of_sum_le (fun ρ => zw_nonneg hc _) (sum_zw_le hq hprim hh hc hX hσ)
  have hzwS : Summable ((fun ρ : zerosStrip χ => zw χ h c X σ₁ ρ.1) ∘ Set.inclusion hS) :=
    hzw.comp_injective (Set.inclusion_injective hS)
  have hzwS' : Summable (fun ρ : S => (mult χ ρ.1 : ℝ) * hmaj h c X σ₁ ρ.1.im) := by
    refine hzwS.congr fun ρ => ?_
    simp only [Function.comp, zw]
  exact Summable.of_norm_bounded hzwS' fun ρ => hf ρ.1 ρ.2

/-- hmaj with h = 0, X = 0 and width 2σ is the Gaussian K exp(−y²/(4σ²)). -/
theorem hmaj_zero_eq (K σ y : ℝ) :
    hmaj 0 K 0 (2 * σ) y = K * Real.exp (-y ^ 2 / (4 * σ ^ 2)) := by
  unfold hmaj
  rw [Real.rpow_zero, sub_zero, max_eq_left (abs_nonneg y), sq_abs,
    show (2 * σ) ^ 2 = 4 * σ ^ 2 by ring]
  ring

/-- Weighted sums over strip zeros converge when the terms are bounded by
    m_ρ · K exp(−(Im ρ)²/(4σ²)). -/
theorem summable_zeros_of_gauss {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    {K σ : ℝ} (hK : 0 ≤ K) (hσ : 0 < σ)
    {S : Set ℂ} (hS : S ⊆ zerosStrip χ) {f : ℂ → E}
    (hf : ∀ ρ ∈ S, ‖f ρ‖ ≤ (mult χ ρ : ℝ) * (K * Real.exp (-ρ.im ^ 2 / (4 * σ ^ 2)))) :
    Summable (fun ρ : S => f ρ.1) :=
  summable_zeros_of_le hq hprim (h := 0) (c := K) (X := 0) (σ₁ := 2 * σ) le_rfl hK le_rfl
    (by positivity) hS fun ρ hρ => by rw [hmaj_zero_eq]; exact hf ρ hρ

/-- **Absorption of a polynomial-exponential factor into the Gaussian**:
    hmaj(y) (1+|y|)^k e^{a|y|} ≤ c e^{(h+k+a+2X/σ₁²)²σ₁²} e^{−y²/(4σ₁²)}. -/
theorem hmaj_mul_poly_exp_le {h c X σ₁ : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hX : 0 ≤ X)
    (hσ : 0 < σ₁) {k a : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (y : ℝ) :
    hmaj h c X σ₁ y * ((1 + |y|) ^ k * Real.exp (a * |y|)) ≤
      c * Real.exp ((h + k + a + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) *
        Real.exp (-y ^ 2 / (4 * σ₁ ^ 2)) := by
  have h1 : hmaj h c X σ₁ y * (1 + |y|) ^ k = hmaj (h + k) c X σ₁ y := by
    unfold hmaj
    rw [Real.rpow_add (by positivity)]
    ring
  rw [← mul_assoc, h1]
  exact hmaj_mul_exp_le (by positivity) hc hX hσ ha y

end ZetaGap.Paper1
