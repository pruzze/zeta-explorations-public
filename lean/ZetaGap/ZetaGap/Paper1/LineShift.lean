/-
  ZetaGap/Paper1/LineShift.lean -- shifting a vertical line of integration for a
  holomorphic function with an integrable majorant that decays along the strip,
  and the two consequences used in Appendix B (lines 2531-2544): the Gaussian
  majorant coming from condition (H), and the shift of the Fourier line
  Im τ = y of ŵ ("moving the line of the Fourier integral to Im τ = ∓3/2").

  Route: Cauchy on the rectangles [a, b] × [−n, n] (the vendored
  `HolomorphicOn.vanishesOnRectangle`), the horizontal sides → 0 by the majorant,
  the vertical sides → the full line integrals (`intervalIntegral_tendsto_integral`).
-/
import ZetaGap.Paper1.ContourDefs
import ZetaGap.Upstream.FromPNTPlus.ResidueCalcOnRectangles

open Complex Set MeasureTheory Filter Topology

namespace ZetaGap.Paper1

/-! ## The Gaussian majorant -/

/-- The majorant of condition (H): c (1+|y|)^h exp(−(|y|−X)₊²/σ₁²). -/
noncomputable def hmaj (h c X σ₁ : ℝ) (y : ℝ) : ℝ :=
  c * (1 + |y|) ^ h * Real.exp (-(max (|y| - X) 0) ^ 2 / σ₁ ^ 2)

theorem hmaj_nonneg {h c X σ₁ : ℝ} (hc : 0 ≤ c) (y : ℝ) : 0 ≤ hmaj h c X σ₁ y := by
  unfold hmaj
  have : 0 ≤ (1 + |y|) ^ h := Real.rpow_nonneg (by positivity) _
  positivity

/-- (1+|y|)^h ≤ exp(h|y|) for h ≥ 0. -/
theorem one_add_abs_rpow_le {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    (1 + |y|) ^ h ≤ Real.exp (h * |y|) := by
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  have : Real.log (1 + |y|) ≤ |y| := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |y|)
    linarith
  nlinarith

/-- −(|y|−X)₊²/σ² ≤ −y²/σ² + 2X|y|/σ² for X ≥ 0. -/
theorem neg_max_sq_le {X σ : ℝ} (hX : 0 ≤ X) (hσ : 0 < σ) (y : ℝ) :
    -(max (|y| - X) 0) ^ 2 / σ ^ 2 ≤ (-y ^ 2 + 2 * X * |y|) / σ ^ 2 := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases le_or_gt X |y| with hXy | hXy
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_abs y, abs_nonneg y]
  · rw [max_eq_right (by linarith)]
    nlinarith [sq_abs y, abs_nonneg y]

/-- **The Gaussian bound for the (H)-majorant with an extra exponential factor**:
    hmaj(y) exp(a|y|) ≤ c exp(b²σ₁²) exp(−y²/(4σ₁²)), b = h + a + 2X/σ₁². -/
theorem hmaj_mul_exp_le {h c X σ₁ : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    hmaj h c X σ₁ y * Real.exp (a * |y|) ≤
      c * Real.exp ((h + a + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) * Real.exp (-y ^ 2 / (4 * σ₁ ^ 2)) := by
  unfold hmaj
  set b : ℝ := h + a + 2 * X / σ₁ ^ 2 with hb
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have h1 := one_add_abs_rpow_le hh y
  have h2 := Real.exp_le_exp.mpr (neg_max_sq_le hX hσ y)
  have hσ2 : 0 < σ₁ ^ 2 := by positivity
  calc c * (1 + |y|) ^ h * Real.exp (-(max (|y| - X) 0) ^ 2 / σ₁ ^ 2) * Real.exp (a * |y|)
      ≤ c * Real.exp (h * |y|) * Real.exp ((-y ^ 2 + 2 * X * |y|) / σ₁ ^ 2) *
          Real.exp (a * |y|) := by gcongr
    _ = c * Real.exp (b * |y| - y ^ 2 / σ₁ ^ 2) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        rw [hb]; field_simp; ring
    _ ≤ c * Real.exp (b ^ 2 * σ₁ ^ 2 - y ^ 2 / (4 * σ₁ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hc
        -- b|y| − y²/σ² ≤ b²σ² − y²/(4σ²): from (3|y| − 2bσ²)² ≥ 0
        have hsq := sq_nonneg (3 * |y| - 2 * b * σ₁ ^ 2)
        have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
        set Y : ℝ := y ^ 2 / σ₁ ^ 2 with hY
        have hYσ : Y * σ₁ ^ 2 = y ^ 2 := by rw [hY]; field_simp
        have e : y ^ 2 / (4 * σ₁ ^ 2) = Y / 4 := by rw [hY]; ring
        rw [e]
        have h3 : σ₁ ^ 2 * (b * |y| - Y) ≤ σ₁ ^ 2 * (b ^ 2 * σ₁ ^ 2 - Y / 4) := by
          nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg (σ₁ ^ 2))]
        exact le_of_mul_le_mul_left h3 hσ2
    _ = c * Real.exp (b ^ 2 * σ₁ ^ 2) * Real.exp (-y ^ 2 / (4 * σ₁ ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem hmaj_le {h c X σ₁ : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hX : 0 ≤ X) (hσ : 0 < σ₁) (y : ℝ) :
    hmaj h c X σ₁ y ≤
      c * Real.exp ((h + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) * Real.exp (-y ^ 2 / (4 * σ₁ ^ 2)) := by
  have := hmaj_mul_exp_le hh hc hX hσ (a := 0) le_rfl y
  simpa using this

/-- The Gaussian exp(−y²/(4σ²)) is integrable. -/
theorem integrable_gauss4 {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ => Real.exp (-y ^ 2 / (4 * σ ^ 2))) := by
  have := integrable_exp_neg_mul_sq (b := 1 / (4 * σ ^ 2)) (by positivity)
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only
  congr 1
  field_simp

/-- The Gaussian exp(−y²/(4σ²)) tends to 0 at +∞. -/
theorem tendsto_gauss4_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun y : ℝ => Real.exp (-y ^ 2 / (4 * σ ^ 2))) atTop (𝓝 0) := by
  have hσ2 : 0 < 4 * σ ^ 2 := by positivity
  have h1 : Tendsto (fun y : ℝ => -y ^ 2 / (4 * σ ^ 2)) atTop atBot := by
    have : Tendsto (fun y : ℝ => y ^ 2 / (4 * σ ^ 2)) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const hσ2
    have h := tendsto_neg_atTop_atBot.comp this
    refine h.congr fun y => ?_
    simp [neg_div]
  exact Real.tendsto_exp_atBot.comp h1

theorem tendsto_gauss4_atBot {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun y : ℝ => Real.exp (-y ^ 2 / (4 * σ ^ 2))) atBot (𝓝 0) := by
  have h := (tendsto_gauss4_atTop hσ).comp tendsto_neg_atBot_atTop
  refine h.congr fun y => ?_
  simp

/-! ## The vertical line shift -/

set_option maxHeartbeats 400000 in
/-- **Shifting a vertical line of integration.** G holomorphic on a set containing the
    closed strip a ≤ Re s ≤ b, with ‖G(x+iy)‖ ≤ B(y) on the strip, B integrable and
    B → 0 at ±∞: then ∫ G(a+iy) dy = ∫ G(b+iy) dy. -/
theorem lineIntegral_shift {G : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) {U : Set ℂ}
    (hG : DifferentiableOn ℂ G U) (hU : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ∈ U)
    {B : ℝ → ℝ} (hB : ∀ x y : ℝ, a ≤ x → x ≤ b → ‖G (x + y * I)‖ ≤ B y)
    (hBint : Integrable B) (hBtop : Tendsto B atTop (𝓝 0)) (hBbot : Tendsto B atBot (𝓝 0)) :
    ∫ y : ℝ, G (a + y * I) = ∫ y : ℝ, G (b + y * I) := by
  -- continuity and integrability on the two lines
  have hcont : ∀ x : ℝ, a ≤ x → x ≤ b → Continuous (fun y : ℝ => G (x + y * I)) := by
    intro x hx1 hx2
    have hmap : Continuous (fun y : ℝ => (x : ℂ) + y * I) := by fun_prop
    refine hG.continuousOn.comp_continuous hmap fun y => hU _ ?_ ?_ <;> simp [hx1, hx2]
  have hint : ∀ x : ℝ, a ≤ x → x ≤ b → Integrable (fun y : ℝ => G (x + y * I)) := by
    intro x hx1 hx2
    refine hBint.mono' (hcont x hx1 hx2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    exact hB x y hx1 hx2
  -- Cauchy on the rectangle [a,b] × [−n, n]
  have hrect : ∀ n : ℕ, HIntegral G a b (-(n : ℝ)) - HIntegral G a b (n : ℝ) +
      VIntegral G b (-(n : ℝ)) (n : ℝ) - VIntegral G a (-(n : ℝ)) (n : ℝ) = 0 := by
    intro n
    have hsub : Rectangle (⟨a, -(n : ℝ)⟩ : ℂ) (⟨b, (n : ℝ)⟩ : ℂ) ⊆ U := by
      intro s hs
      rw [Rectangle, Complex.mem_reProdIm] at hs
      obtain ⟨h1, -⟩ := hs
      simp only [uIcc_of_le hab, mem_Icc] at h1
      exact hU s h1.1 h1.2
    exact HolomorphicOn.vanishesOnRectangle (f := G) (z := (⟨a, -(n : ℝ)⟩ : ℂ))
      (w := (⟨b, (n : ℝ)⟩ : ℂ)) hG hsub
  -- the two vertical pieces tend to the line integrals
  have hV : ∀ x : ℝ, a ≤ x → x ≤ b →
      Tendsto (fun n : ℕ => ∫ y in (-(n : ℝ))..(n : ℝ), G (x + y * I)) atTop
        (𝓝 (∫ y : ℝ, G (x + y * I))) := by
    intro x hx1 hx2
    exact intervalIntegral_tendsto_integral (hint x hx1 hx2)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  -- the horizontal pieces tend to 0
  have hH : ∀ (c : ℕ → ℝ), Tendsto (fun n => B (c n)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => ∫ x in a..b, G (x + (c n : ℝ) * I)) atTop (𝓝 0) := by
    intro c hc
    have hbound : ∀ n : ℕ, ‖∫ x in a..b, G (x + (c n : ℝ) * I)‖ ≤ B (c n) * |b - a| := by
      intro n
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le hab] at hx
      exact hB x (c n) hx.1.le hx.2
    have hlim : Tendsto (fun n : ℕ => B (c n) * |b - a|) atTop (𝓝 0) := by
      have := hc.mul_const |b - a|
      simpa using this
    exact squeeze_zero_norm hbound hlim
  have hHtop := hH (fun n : ℕ => (n : ℝ)) (hBtop.comp tendsto_natCast_atTop_atTop)
  have hHbot := hH (fun n : ℕ => -(n : ℝ))
    (hBbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  -- the identity on each rectangle, rearranged
  have hid : ∀ n : ℕ, I * ((∫ y in (-(n : ℝ))..(n : ℝ), G (b + y * I)) -
      ∫ y in (-(n : ℝ))..(n : ℝ), G (a + y * I)) =
      (∫ x in a..b, G (x + ((n : ℝ) : ℝ) * I)) - ∫ x in a..b, G (x + ((-(n : ℝ) : ℝ) : ℂ) * I) := by
    intro n
    have h := hrect n
    unfold HIntegral VIntegral at h
    simp only [smul_eq_mul] at h
    -- h : ∫_{a}^{b} G(x + (−n) I) − ∫_a^b G(x + n I) + I·∫ G(b+yI) − I·∫ G(a+yI) = 0
    linear_combination h
  -- pass to the limit
  have hlimL : Tendsto (fun n : ℕ => I * ((∫ y in (-(n : ℝ))..(n : ℝ), G (b + y * I)) -
      ∫ y in (-(n : ℝ))..(n : ℝ), G (a + y * I))) atTop
      (𝓝 (I * ((∫ y : ℝ, G (b + y * I)) - ∫ y : ℝ, G (a + y * I)))) :=
    ((hV b hab le_rfl).sub (hV a le_rfl hab)).const_mul I
  have hlimR : Tendsto (fun n : ℕ => (∫ x in a..b, G (x + ((n : ℝ) : ℝ) * I)) -
      ∫ x in a..b, G (x + ((-(n : ℝ) : ℝ) : ℂ) * I)) atTop (𝓝 (0 - 0)) := hHtop.sub hHbot
  have heq := tendsto_nhds_unique (hlimL.congr hid) hlimR
  rw [sub_zero] at heq
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have := (mul_eq_zero.mp heq).resolve_left hI
  exact (sub_eq_zero.mp this).symm

/-! ## The Fourier line shift -/

/-- The strip bound of (H) for F(τ) e^{−iτu} on horizontal lines, rewritten for the
    rotated function s ↦ F(is) e^{su} on vertical lines. -/
theorem norm_rot_le {F : ℂ → ℂ} {h c X σ₁ : ℝ} (hc : 0 ≤ c)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (u : ℝ) {x t : ℝ} (hx : |x| ≤ 3 / 2) :
    ‖F (I * (x + t * I)) * exp ((x + t * I) * u)‖ ≤ hmaj h c X σ₁ t * Real.exp (3 / 2 * |u|) := by
  have h1 : I * (x + t * I) = ((-t : ℝ) : ℂ) + (x : ℝ) * I := by
    apply Complex.ext <;> simp
  rw [norm_mul, h1, Complex.norm_exp]
  have h2 := hH (-t) x hx
  rw [abs_neg] at h2
  have h3 : ((x + t * I) * u).re = x * u := by simp
  rw [h3]
  unfold hmaj
  apply mul_le_mul h2 _ (Real.exp_pos _).le (hmaj_nonneg hc t)
  apply Real.exp_le_exp.mpr
  calc x * u ≤ |x * u| := le_abs_self _
    _ = |x| * |u| := abs_mul _ _
    _ ≤ 3 / 2 * |u| := by gcongr

/-- **The Fourier line shift** (Appendix B, lines 2542-2544): for F entire satisfying the
    strip bound of (H), u real and |y| ≤ 3/2,
      ∫ F(t + iy) e^{−i(t+iy)u} dt = ∫ F(t) e^{−itu} dt. -/
theorem fourier_shift {F : ℂ → ℂ} (hF : Differentiable ℂ F) {h c X σ₁ : ℝ}
    (hh : 0 ≤ h) (hc : 0 < c) (hX : 0 ≤ X) (hσ : 0 < σ₁)
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (u : ℝ) {y : ℝ} (hy : |y| ≤ 3 / 2) :
    ∫ t : ℝ, F (t + y * I) * exp (-(I * (t + y * I) * u)) =
      ∫ t : ℝ, F t * exp (-(I * t * u)) := by
  -- the rotated function
  set G : ℂ → ℂ := fun s => F (I * s) * exp (s * u) with hG
  have hGd : Differentiable ℂ G := by
    rw [hG]
    exact (hF.comp (differentiable_id.const_mul I)).mul ((differentiable_id.mul_const _).cexp)
  set B : ℝ → ℝ := fun t => hmaj h c X σ₁ t * Real.exp (3 / 2 * |u|) with hB
  have hBint : Integrable B := by
    have hK := integrable_gauss4 hσ
    refine (hK.const_mul (c * Real.exp ((h + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) *
      Real.exp (3 / 2 * |u|))).mono' ?_ (Eventually.of_forall fun t => ?_)
    · have : Continuous B := by
        rw [hB]; unfold hmaj
        fun_prop (disch := positivity)
      exact this.aestronglyMeasurable
    · rw [hB, Real.norm_of_nonneg (mul_nonneg (hmaj_nonneg hc.le t) (Real.exp_pos _).le)]
      have := hmaj_le hh hc.le hX hσ t
      have hE := Real.exp_pos (3 / 2 * |u|)
      calc hmaj h c X σ₁ t * Real.exp (3 / 2 * |u|)
          ≤ (c * Real.exp ((h + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) * Real.exp (-t ^ 2 / (4 * σ₁ ^ 2))) *
            Real.exp (3 / 2 * |u|) := by gcongr
        _ = _ := by ring
  have hBlim : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / (4 * σ₁ ^ 2))) l (𝓝 0) →
      Tendsto B l (𝓝 0) := by
    intro l hl
    have hK := (hl.const_mul (c * Real.exp ((h + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) *
      Real.exp (3 / 2 * |u|)))
    rw [mul_zero] at hK
    refine squeeze_zero (fun t => mul_nonneg (hmaj_nonneg hc.le t) (Real.exp_pos _).le)
      (fun t => ?_) hK
    have := hmaj_le hh hc.le hX hσ t
    calc hmaj h c X σ₁ t * Real.exp (3 / 2 * |u|)
        ≤ (c * Real.exp ((h + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) * Real.exp (-t ^ 2 / (4 * σ₁ ^ 2))) *
          Real.exp (3 / 2 * |u|) := by gcongr
      _ = _ := by ring
  -- the shift between Re s = min(y,0) and Re s = max(y,0), i.e. between y and 0
  have hshift : ∀ a b : ℝ, a ≤ b → -3 / 2 ≤ a → b ≤ 3 / 2 →
      ∫ t : ℝ, G (a + t * I) = ∫ t : ℝ, G (b + t * I) := by
    intro a b hab ha hb
    refine lineIntegral_shift hab (U := Set.univ) hGd.differentiableOn (fun _ _ _ => trivial)
      (B := B) (fun x t hx1 hx2 => ?_) hBint (hBlim _ (tendsto_gauss4_atTop hσ))
      (hBlim _ (tendsto_gauss4_atBot hσ))
    exact norm_rot_le hc.le hH u (abs_le.mpr ⟨by linarith, by linarith⟩)
  -- rewrite both sides as line integrals of G
  have hline : ∀ y : ℝ, ∫ t : ℝ, F (t + y * I) * exp (-(I * (t + y * I) * u)) =
      ∫ t : ℝ, G (y + t * I) := by
    intro y
    have : ∀ t : ℝ, G (y + t * I) = F ((-t : ℝ) + y * I) * exp (-(I * ((-t : ℝ) + y * I) * u)) := by
      intro t
      rw [hG]
      simp only
      congr 2
      · apply Complex.ext <;> simp
      · apply Complex.ext <;> simp
    simp_rw [this]
    exact (integral_neg_eq_self (fun t : ℝ => F (t + y * I) * exp (-(I * (t + y * I) * u)))
      volume).symm
  have hzero : ∫ t : ℝ, F t * exp (-(I * t * u)) = ∫ t : ℝ, G (0 + t * I) := by
    have := hline 0
    simpa using this
  rw [hline y, hzero]
  rcases le_or_gt y 0 with hy0 | hy0
  · exact hshift y 0 hy0 (by linarith [abs_le.mp hy]) (by norm_num)
  · exact (hshift 0 y hy0.le (by norm_num) (abs_le.mp hy).2).symm

end ZetaGap.Paper1
