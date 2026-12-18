/-
  ZetaGap/Paper1/S5PoleShift.lean -- shifting a vertical line of integration
  across one simple pole (milestone M5a). The tool behind the proof of
  Proposition prop:afe (line 1484: "Moving the line to Re u = −2 crosses only
  u = 0") and of every later residue computation of Section 5.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.

  Statement. Φ holomorphic on a set containing the closed strip a ≤ Re s ≤ b,
  a < Re p < b, with ‖Φ(x+iy)‖ ≤ B(y) on the strip, B integrable and → 0 at
  ±∞. Then for F(s) = Φ(s)/(s − p),
      ∫ F(b+iy) dy − ∫ F(a+iy) dy = 2π Φ(p),
  i.e. (2πi)^{−1}∫_{(b)} F − (2πi)^{−1}∫_{(a)} F = Res_{s=p} F = Φ(p)
  (`lineInt_shift_simple_pole`). The proof is M3b's `lineIntegral_shift`
  (LineShift.lean) with PNT+'s `ResidueTheoremOnRectangleWithSimplePole'` in
  place of Cauchy's theorem on the rectangles [a,b] × [−n, n], n > |Im p| + 1.
-/
import ZetaGap.Paper1.LineShift
import ZetaGap.Paper1.ContourStatement

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-- ‖s − p‖ ≥ |Re s − Re p|. -/
theorem abs_re_sub_le_norm_sub (s p : ℂ) : |s.re - p.re| ≤ ‖s - p‖ := by
  have := abs_re_le_norm (s - p)
  rwa [sub_re] at this

theorem abs_im_sub_le_norm_sub (s p : ℂ) : |s.im - p.im| ≤ ‖s - p‖ := by
  have := abs_im_le_norm (s - p)
  rwa [sub_im] at this

/-- The rectangle [a,b] × [−n, n] is contained in the closed strip. -/
theorem rectangle_subset_strip {a b : ℝ} (hab : a ≤ b) (n : ℝ) :
    Rectangle (⟨a, -n⟩ : ℂ) (⟨b, n⟩ : ℂ) ⊆ {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by
  intro s hs
  rw [Rectangle, Complex.mem_reProdIm] at hs
  obtain ⟨h1, -⟩ := hs
  simp only [uIcc_of_le hab, mem_Icc] at h1
  exact h1

/-- p lies in the interior of [a,b] × [−n, n] when a < Re p < b and |Im p| < n. -/
theorem rectangle_mem_nhds_of_lt {a b : ℝ} {p : ℂ} (hap : a < p.re) (hpb : p.re < b) {n : ℝ}
    (hn : |p.im| < n) : Rectangle (⟨a, -n⟩ : ℂ) (⟨b, n⟩ : ℂ) ∈ 𝓝 p := by
  rw [rectangle_mem_nhds_iff]
  have hn' : -n < n := by linarith [abs_nonneg p.im]
  simp only [uIoo_of_le (le_of_lt (lt_trans hap hpb)), uIoo_of_le hn'.le, Complex.mem_reProdIm,
    mem_Ioo]
  exact ⟨⟨hap, hpb⟩, by linarith [abs_lt.mp hn], (abs_lt.mp hn).2⟩

set_option maxHeartbeats 1000000 in
-- the residue theorem on the rectangles and the four limits elaborate slowly
/-- **Shifting a vertical line across a simple pole.** Φ holomorphic on a set containing the
    closed strip a ≤ Re s ≤ b, a < Re p < b, ‖Φ(x+iy)‖ ≤ B(y) on the strip, B integrable and
    → 0 at ±∞: then ∫ Φ(b+iy)/(b+iy−p) dy − ∫ Φ(a+iy)/(a+iy−p) dy = 2π Φ(p). -/
theorem lineIntegral_shift_simple_pole {Φ : ℂ → ℂ} {a b : ℝ} {p : ℂ} (hap : a < p.re)
    (hpb : p.re < b) {U : Set ℂ} (hΦ : DifferentiableOn ℂ Φ U)
    (hU : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ∈ U)
    {B : ℝ → ℝ} (hB : ∀ x y : ℝ, a ≤ x → x ≤ b → ‖Φ (x + y * I)‖ ≤ B y)
    (hBint : Integrable B) (hBtop : Tendsto B atTop (𝓝 0)) (hBbot : Tendsto B atBot (𝓝 0)) :
    (∫ y : ℝ, Φ (b + y * I) / (b + y * I - p)) - ∫ y : ℝ, Φ (a + y * I) / (a + y * I - p)
      = 2 * Real.pi * Φ p := by
  set F : ℂ → ℂ := fun s => Φ s / (s - p) with hF
  have hab : a ≤ b := by linarith
  set δ : ℝ := min (p.re - a) (b - p.re) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hBnn : ∀ y, 0 ≤ B y := fun y => (norm_nonneg _).trans (hB a y le_rfl hab)
  -- the open strip is a neighbourhood of p inside U
  have hΦat : DifferentiableAt ℂ Φ p := by
    refine hΦ.differentiableAt (Filter.mem_of_superset
      (((isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_re continuous_const)).mem_nhds ⟨hap, hpb⟩)
      fun z (hz : z ∈ {s : ℂ | a < s.re} ∩ {s : ℂ | s.re < b}) => hU z hz.1.le hz.2.le)
  -- continuity of Φ along vertical lines of the strip
  have hcontΦ : ∀ x : ℝ, a ≤ x → x ≤ b → Continuous (fun y : ℝ => Φ (x + y * I)) := by
    intro x hx1 hx2
    have hmap : Continuous (fun y : ℝ => (x : ℂ) + y * I) := by fun_prop
    refine hΦ.continuousOn.comp_continuous hmap fun y => hU _ ?_ ?_ <;> simp [hx1, hx2]
  -- on the two boundary lines, ‖s − p‖ ≥ δ
  have hdist : ∀ x : ℝ, (x = a ∨ x = b) → ∀ y : ℝ, δ ≤ ‖(x : ℂ) + y * I - p‖ := by
    intro x hx y
    refine le_trans ?_ (abs_re_sub_le_norm_sub _ _)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    rcases hx with rfl | rfl
    · rw [abs_sub_comm, abs_of_pos (by linarith)]; exact min_le_left _ _
    · rw [abs_of_pos (by linarith)]; exact min_le_right _ _
  have hne : ∀ x : ℝ, (x = a ∨ x = b) → ∀ y : ℝ, (x : ℂ) + y * I - p ≠ 0 := by
    intro x hx y h
    have := hdist x hx y
    rw [h, norm_zero] at this
    linarith
  have hcont : ∀ x : ℝ, (x = a ∨ x = b) → Continuous (fun y : ℝ => F ((x : ℂ) + y * I)) := by
    intro x hx
    have hx' : a ≤ x ∧ x ≤ b := by rcases hx with rfl | rfl <;> constructor <;> linarith
    exact (hcontΦ x hx'.1 hx'.2).div (by fun_prop) (hne x hx)
  have hbound : ∀ x : ℝ, (x = a ∨ x = b) → ∀ y : ℝ, ‖F ((x : ℂ) + y * I)‖ ≤ B y / δ := by
    intro x hx y
    have hx' : a ≤ x ∧ x ≤ b := by rcases hx with rfl | rfl <;> constructor <;> linarith
    simp only [hF, norm_div]
    rw [div_le_div_iff₀ (norm_pos_iff.mpr (hne x hx y)) hδpos]
    exact mul_le_mul (hB x y hx'.1 hx'.2) (hdist x hx y) hδpos.le (hBnn y)
  have hint : ∀ x : ℝ, (x = a ∨ x = b) → Integrable (fun y : ℝ => F ((x : ℂ) + y * I)) := by
    intro x hx
    exact (hBint.div_const δ).mono' (hcont x hx).aestronglyMeasurable
      (Eventually.of_forall fun y => hbound x hx y)
  -- F is holomorphic on the strip minus p
  have hFholo : DifferentiableOn ℂ F ({s : ℂ | a ≤ s.re ∧ s.re ≤ b} \ {p}) := by
    intro s hs
    have hsU : s ∈ U := hU s hs.1.1 hs.1.2
    have hsp : s - p ≠ 0 := sub_ne_zero.mpr hs.2
    have h1 : DifferentiableWithinAt ℂ Φ ({s : ℂ | a ≤ s.re ∧ s.re ≤ b} \ {p}) s :=
      (hΦ s hsU).mono fun z hz => hU z hz.1.1 hz.1.2
    exact h1.div (differentiableWithinAt_id.sub_const p) hsp
  -- the residue condition at p
  have hnear : (F - fun s => Φ p / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    have hslope : Tendsto (slope Φ p) (𝓝[≠] p) (𝓝 (deriv Φ p)) :=
      hasDerivAt_iff_tendsto_slope.mp hΦat.hasDerivAt
    refine (hslope.isBigO_one ℂ).congr' ?_ (EventuallyEq.rfl)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsp : s - p ≠ 0 := sub_ne_zero.mpr hs
    simp only [slope, hF, Pi.sub_apply, vsub_eq_sub, smul_eq_mul]
    field_simp
  -- the rectangle identity for n > |Im p| + 1
  set n₀ : ℕ := ⌈|p.im|⌉₊ + 2 with hn₀
  have hn₀ : ∀ n : ℕ, n₀ ≤ n → |p.im| + 1 < n := by
    intro n hn
    have := Nat.le_ceil |p.im|
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    rw [hn₀] at this
    push_cast at this
    linarith
  have hrect : ∀ n : ℕ, n₀ ≤ n →
      HIntegral F a b (-(n : ℝ)) - HIntegral F a b (n : ℝ) +
        VIntegral F b (-(n : ℝ)) (n : ℝ) - VIntegral F a (-(n : ℝ)) (n : ℝ)
        = 2 * Real.pi * I * Φ p := by
    intro n hn
    have hn' := hn₀ n hn
    have hnhds := rectangle_mem_nhds_of_lt hap hpb (n := (n : ℝ)) (by linarith)
    have hres := ResidueTheoremOnRectangleWithSimplePole' (f := F) (z := (⟨a, -(n : ℝ)⟩ : ℂ))
      (w := (⟨b, (n : ℝ)⟩ : ℂ)) (p := p) (A := Φ p) hab (by
        show -(n : ℝ) ≤ n; linarith [abs_nonneg p.im]) hnhds
      (hFholo.mono (Set.sdiff_subset_sdiff_left (rectangle_subset_strip hab (n : ℝ)))) hnear
    unfold RectangleIntegral' RectangleIntegral at hres
    simp only [smul_eq_mul] at hres
    have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have := hres
    field_simp at this
    linear_combination this
  -- the two vertical pieces tend to the line integrals
  have hV : ∀ x : ℝ, (x = a ∨ x = b) →
      Tendsto (fun n : ℕ => ∫ y in (-(n : ℝ))..(n : ℝ), F ((x : ℂ) + y * I)) atTop
        (𝓝 (∫ y : ℝ, F ((x : ℂ) + y * I))) := by
    intro x hx
    exact intervalIntegral_tendsto_integral (hint x hx)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  -- the horizontal pieces tend to 0 (for |c| ≥ |Im p| + 1, ‖s − p‖ ≥ 1 on the segment)
  have hH : ∀ (c : ℕ → ℝ), (∀ n : ℕ, n₀ ≤ n → |p.im| + 1 ≤ |c n|) →
      Tendsto (fun n => B (c n)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => ∫ x in a..b, F ((x : ℂ) + (c n : ℝ) * I)) atTop (𝓝 0) := by
    intro c hc hlim
    have hbound : ∀ n : ℕ, n₀ ≤ n →
        ‖∫ x in a..b, F ((x : ℂ) + (c n : ℝ) * I)‖ ≤ B (c n) * |b - a| := by
      intro n hn
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le hab] at hx
      have h1 : 1 ≤ ‖(x : ℂ) + (c n : ℝ) * I - p‖ := by
        refine le_trans ?_ (abs_im_sub_le_norm_sub _ _)
        simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          zero_add, add_zero]
        have := hc n hn
        calc (1 : ℝ) ≤ |c n| - |p.im| := by linarith
          _ ≤ |c n - p.im| := abs_sub_abs_le_abs_sub _ _
      simp only [hF, norm_div]
      rw [div_le_iff₀ (by linarith)]
      calc ‖Φ ((x : ℂ) + (c n : ℝ) * I)‖ ≤ B (c n) := hB x (c n) hx.1.le hx.2
        _ = B (c n) * 1 := (mul_one _).symm
        _ ≤ B (c n) * ‖(x : ℂ) + (c n : ℝ) * I - p‖ :=
            mul_le_mul_of_nonneg_left h1 (hBnn _)
    have hlim' : Tendsto (fun n : ℕ => B (c n) * |b - a|) atTop (𝓝 0) := by
      have := hlim.mul_const |b - a|
      simpa using this
    refine squeeze_zero_norm' ?_ hlim'
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact hbound n hn
  have hHtop := hH (fun n : ℕ => (n : ℝ)) (fun n hn => by
      have := hn₀ n hn
      rw [abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]; linarith)
    (hBtop.comp tendsto_natCast_atTop_atTop)
  have hHbot := hH (fun n : ℕ => -(n : ℝ)) (fun n hn => by
      have := hn₀ n hn
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]; linarith)
    (hBbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  -- the identity on each rectangle, rearranged
  have hid : ∀ n : ℕ, n₀ ≤ n → I * ((∫ y in (-(n : ℝ))..(n : ℝ), F (b + y * I)) -
      ∫ y in (-(n : ℝ))..(n : ℝ), F (a + y * I)) =
      (∫ x in a..b, F (x + ((n : ℝ) : ℝ) * I)) - (∫ x in a..b, F (x + ((-(n : ℝ) : ℝ) : ℂ) * I))
        + 2 * Real.pi * I * Φ p := by
    intro n hn
    have h := hrect n hn
    unfold HIntegral VIntegral at h
    simp only [smul_eq_mul] at h
    linear_combination h
  -- pass to the limit
  have hlimL : Tendsto (fun n : ℕ => I * ((∫ y in (-(n : ℝ))..(n : ℝ), F (b + y * I)) -
      ∫ y in (-(n : ℝ))..(n : ℝ), F (a + y * I))) atTop
      (𝓝 (I * ((∫ y : ℝ, F (b + y * I)) - ∫ y : ℝ, F (a + y * I)))) :=
    ((hV b (Or.inr rfl)).sub (hV a (Or.inl rfl))).const_mul I
  have hlimR : Tendsto (fun n : ℕ => (∫ x in a..b, F (x + ((n : ℝ) : ℝ) * I)) -
      (∫ x in a..b, F (x + ((-(n : ℝ) : ℝ) : ℂ) * I)) + 2 * Real.pi * I * Φ p) atTop
      (𝓝 (0 - 0 + 2 * Real.pi * I * Φ p)) :=
    (hHtop.sub hHbot).add_const _
  have heq := tendsto_nhds_unique (hlimL.congr' (by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact hid n hn)) hlimR
  rw [sub_zero, zero_add] at heq
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have : I * (((∫ y : ℝ, F (b + y * I)) - ∫ y : ℝ, F (a + y * I)) - 2 * Real.pi * Φ p) = 0 := by
    linear_combination heq
  have := (mul_eq_zero.mp this).resolve_left hI
  exact sub_eq_zero.mp this

/-- The same in the notation (2πi)^{−1}∫_{(c)}: lineInt F b − lineInt F a = Φ(p) for
    F(s) = Φ(s)/(s−p). -/
theorem lineInt_shift_simple_pole {Φ : ℂ → ℂ} {a b : ℝ} {p : ℂ} (hap : a < p.re)
    (hpb : p.re < b) {U : Set ℂ} (hΦ : DifferentiableOn ℂ Φ U)
    (hU : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ∈ U)
    {B : ℝ → ℝ} (hB : ∀ x y : ℝ, a ≤ x → x ≤ b → ‖Φ (x + y * I)‖ ≤ B y)
    (hBint : Integrable B) (hBtop : Tendsto B atTop (𝓝 0)) (hBbot : Tendsto B atBot (𝓝 0)) :
    lineInt (fun s => Φ s / (s - p)) b - lineInt (fun s => Φ s / (s - p)) a = Φ p := by
  unfold lineInt
  have h := lineIntegral_shift_simple_pole hap hpb hΦ hU hB hBint hBtop hBbot
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  rw [← mul_sub, h]
  push_cast
  field_simp

end ZetaGap.Paper1
