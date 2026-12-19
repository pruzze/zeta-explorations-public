/-
  M7R1Shift.lean -- (helper B) ℓ_κ on the line Re s = 3/2 (bound, continuity), and the shift of
  (1/2πi)∫ ℓ_κ(s)² w̃(s) ds from Re s = 3/2 to Re s = 1/2 (proof of lem:R1, lines 2059-2067).
-/
import ZetaGap.Paper1.M7R1Defs
import ZetaGap.Paper1.ContourProof
import ZetaGap.Paper1.EFLines

open DirichletCharacter Complex MeasureTheory

namespace ZetaGap.Paper1

/-- One step of the recurrence: ψ(w) = ψ(w+1) − 1/w for Re w > −1, Re w ≠ 0. -/
private theorem m7B_digamma_shift {w : ℂ} (h1 : -1 < w.re) (h0 : w.re ≠ 0) :
    digamma w = digamma (w + 1) - w⁻¹ := by
  have hs : ∀ m : ℕ, w ≠ -m := by
    intro m h
    have hre : w.re = -(m : ℝ) := by rw [h]; simp
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp at hre; exact h0 hre
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
  rw [digamma_apply_add_one w hs]; ring

/-- The first digamma argument of ℓ_κ on Re s = 3/2 has real part (κ − 1/2)/2. -/
private theorem m7B_re_w1 (κ : ℕ) (t : ℝ) :
    ((1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2).re = ((κ : ℝ) - 1 / 2) / 2 := by
  simp; ring

/-- For κ ≤ 1, |(κ − 1/2)/2| = 1/4. -/
private theorem m7B_abs_re_w1 {κ : ℕ} (hκ : κ ≤ 1) : |((κ : ℝ) - 1 / 2) / 2| = 1 / 4 := by
  rcases (show κ = 0 ∨ κ = 1 by omega) with h | h <;> subst h <;> norm_num [abs_of_neg, abs_of_pos]

theorem norm_ell_three_half_le_M7 : ∃ C : ℝ, 0 ≤ C ∧ ∀ κ q : ℕ, κ ≤ 1 → 1 ≤ q → ∀ t : ℝ,
    ‖ell κ q (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ (Lq q + C) * (1 + |t|) := by
  obtain ⟨M, hM0, hM⟩ := exists_digamma_strip_bound
  refine ⟨4 + M, by positivity, fun κ q hκ hq t => ?_⟩
  have hκr : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set w₁ : ℂ := (1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2 with hw₁
  set w₂ : ℂ := ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2 with hw₂
  have hw₁re : w₁.re = ((κ : ℝ) - 1 / 2) / 2 := m7B_re_w1 κ t
  have hw₁abs : |w₁.re| = 1 / 4 := by rw [hw₁re]; exact m7B_abs_re_w1 hκ
  have hw₁im : w₁.im = -t / 2 := by simp [hw₁]
  have hw₂re : w₂.re = (3 / 2 + κ) / 2 := by simp [hw₂]
  have hw₂im : w₂.im = t / 2 := by simp [hw₂]
  have hw₁0 : w₁.re ≠ 0 := by intro h; rw [h, abs_zero] at hw₁abs; norm_num at hw₁abs
  have hw₁1 : -1 < w₁.re := by linarith [neg_abs_le w₁.re]
  have he : ell κ q (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      (Real.log (q / Real.pi) : ℂ) + (1 / 2) * (digamma (w₁ + 1) - w₁⁻¹) +
        (1 / 2) * digamma w₂ := by
    rw [← m7B_digamma_shift hw₁1 hw₁0]; rfl
  have hb1 := hM (w₁ + 1) (by simp; linarith) (by simp; linarith)
  have hb2 := hM w₂ (by rw [hw₂re]; linarith) (by rw [hw₂re]; linarith)
  have hi1 : |(w₁ + 1).im| = |t| / 2 := by
    rw [Complex.add_im, Complex.one_im, add_zero, hw₁im, abs_div, abs_neg, abs_two]
  have hi2 : |w₂.im| = |t| / 2 := by rw [hw₂im, abs_div, abs_two]
  rw [hi1] at hb1
  rw [hi2] at hb2
  have hinv : ‖w₁⁻¹‖ ≤ 4 := by
    have hn : 1 / 4 ≤ ‖w₁‖ := hw₁abs ▸ Complex.abs_re_le_norm w₁
    rw [norm_inv]
    calc ‖w₁‖⁻¹ ≤ (1 / 4)⁻¹ := inv_anti₀ (by norm_num) hn
      _ = 4 := by norm_num
  have hlogq := abs_log_q_div_pi_le hq
  have hL0 : 0 ≤ Lq q := Real.log_nonneg (by exact_mod_cast hq)
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [he]
  calc ‖(Real.log (q / Real.pi) : ℂ) + (1 / 2) * (digamma (w₁ + 1) - w₁⁻¹) +
        (1 / 2) * digamma w₂‖
      ≤ ‖(Real.log (q / Real.pi) : ℂ) + (1 / 2) * (digamma (w₁ + 1) - w₁⁻¹)‖ +
          ‖(1 / 2 : ℂ) * digamma w₂‖ := norm_add_le _ _
    _ ≤ (‖(Real.log (q / Real.pi) : ℂ)‖ + ‖(1 / 2 : ℂ) * (digamma (w₁ + 1) - w₁⁻¹)‖) +
          ‖(1 / 2 : ℂ) * digamma w₂‖ := by gcongr; exact norm_add_le _ _
    _ = |Real.log (q / Real.pi)| + (1 / 2) * ‖digamma (w₁ + 1) - w₁⁻¹‖ +
          (1 / 2) * ‖digamma w₂‖ := by
        rw [norm_mul, norm_mul, hhalf, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |Real.log (q / Real.pi)| + (1 / 2) * (‖digamma (w₁ + 1)‖ + ‖w₁⁻¹‖) +
          (1 / 2) * ‖digamma w₂‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (Lq q + 2) + (1 / 2) * (M * (1 + |t| / 2) + 4) + (1 / 2) * (M * (1 + |t| / 2)) := by
        unfold Lq; gcongr
    _ ≤ (Lq q + (4 + M)) * (1 + |t|) := by nlinarith [abs_nonneg t]

theorem continuous_ell_three_half_M7 (κ q : ℕ) (hκ : κ ≤ 1) :
    Continuous fun t : ℝ => ell κ q (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
  have hκr : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have habs : ∀ t : ℝ, |((1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2).re| = 1 / 4 :=
    fun t => by rw [m7B_re_w1]; exact m7B_abs_re_w1 hκ
  have hne : ∀ t : ℝ, ((1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2).re ≠ 0 := by
    intro t h; have := habs t; rw [h, abs_zero] at this; norm_num at this
  have hgt : ∀ t : ℝ, -1 < ((1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2).re := by
    intro t; have := habs t; linarith [neg_abs_le ((1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2).re]
  have heq : (fun t : ℝ => ell κ q (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) = fun t : ℝ =>
      (Real.log (q / Real.pi) : ℂ) +
        (1 / 2) * (digamma ((1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2 + 1) -
          ((1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2)⁻¹) +
        (1 / 2) * digamma ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I + κ) / 2) := by
    funext t
    unfold ell
    rw [← m7B_digamma_shift (hgt t) (hne t)]
  rw [heq]
  have hc1 : Continuous fun t : ℝ =>
      digamma ((1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2 + 1) :=
    continuousOn_digamma_right.comp_continuous (by fun_prop) (fun t => by
      show 0 < ((1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2 + 1).re
      rw [Complex.add_re, Complex.one_re, m7B_re_w1]; linarith)
  have hc2 : Continuous fun t : ℝ => ((1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2)⁻¹ :=
    (by fun_prop : Continuous fun t : ℝ => (1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + κ) / 2).inv₀
      (fun t h => hne t (by rw [h, Complex.zero_re]))
  have hc3 : Continuous fun t : ℝ => digamma ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I + κ) / 2) :=
    continuousOn_digamma_right.comp_continuous (by fun_prop) (fun t => by
      show 0 < ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I + κ) / 2).re
      simp; linarith)
  exact (continuous_const.add (continuous_const.mul (hc1.sub hc2))).add (continuous_const.mul hc3)

/-- ℓ_κ on the strip 1/2 ≤ Re s ≤ 3/2 at height |Im s| ≥ 1: ‖ℓ_κ(x+iy)‖ ≤ (log q + 21) e^{|y|}. -/
private theorem m7B_norm_ell_strip {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) {x y : ℝ} (hx1 : 1 / 2 ≤ x)
    (hx2 : x ≤ 3 / 2) (hy : 1 ≤ |y|) :
    ‖ell κ q ((x : ℂ) + y * I)‖ ≤ (Real.log q + 21) * Real.exp |y| := by
  have h := norm_ell_le hκ hq (s := (x : ℂ) + y * I) (by rw [re_add_mul_I]; linarith)
    (by rw [re_add_mul_I]; linarith) (by rw [im_add_mul_I]; exact hy)
  rw [im_add_mul_I] at h
  have hlog : Real.log (|y| + 4) ≤ |y| + 3 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |y| + 4); linarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hexp : 1 + |y| ≤ Real.exp |y| := by linarith [Real.add_one_le_exp |y|]
  calc _ ≤ Real.log q + Real.log (|y| + 4) + 18 := h
    _ ≤ (Real.log q + 21) * (1 + |y|) := by nlinarith [abs_nonneg y]
    _ ≤ _ := by gcongr

variable {q : ℕ} [NeZero q]

/-- **The line shift for ℓ_κ² w̃** from Re s = 3/2 to Re s = 1/2, through the regular form
    Preg(s)² hw((s − 1/2)/i) (= ℓ_κ(s)² w̃(s) off s = 0, 1), with integrability on Re s = 3/2. -/
private theorem m7B_shift (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {σ : ℝ}
    (hσ : 0 < σ) (T : ℝ) :
    Integrable (fun y : ℝ => ell (kappa χ) q (3 / 2 + y * I) ^ 2 * wtilde σ T (3 / 2 + y * I)) ∧
    ∫ y : ℝ, ell (kappa χ) q (3 / 2 + y * I) ^ 2 * wtilde σ T (3 / 2 + y * I) =
      ∫ y : ℝ, ell (kappa χ) q (1 / 2 + y * I) ^ 2 * wtilde σ T (1 / 2 + y * I) := by
  have hq1 := hq.one_lt
  have hprim := isPrimitive_of_prime hq hχ
  set G : ℂ → ℂ := fun s => Preg q χ s ^ 2 * hw σ T ((s - 1 / 2) / I) with hG
  have hGd : DifferentiableOn ℂ G Omega :=
    ((differentiableOn_Preg hq1 hprim).pow 2).mul (differentiable_hw_shift hσ T).differentiableOn
  have hGeq : ∀ s : ℂ, s ∈ Omega → s ≠ 0 → s ≠ 1 →
      G s = ell (kappa χ) q s ^ 2 * wtilde σ T s := by
    intro s hs hs0 hs1
    simp only [hG]
    rw [wtilde_eq, ← ell_mul_eq_Preg hq1 hprim hs hs0 hs1]; ring
  have hstrip : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → s ∈ Omega :=
    fun s h1 h2 => ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn G {s : ℂ | 1 / 2 ≤ s.re ∧ s.re ≤ 3 / 2} :=
    hGd.continuousOn.mono fun s hs => hstrip s hs.1 hs.2
  set A : ℝ := Real.log q + 21 with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1.le)
    rw [hA]; linarith
  set K : ℝ := A ^ 2 * (wC σ T * Real.exp ((4 + 2 + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; have := wC_nonneg hσ T; positivity
  obtain ⟨hg0, hgint, hgtop, hgbot⟩ := gaussTail_props (K := K) (σ₁ := σ) hK0 hσ
  have hne : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → (x ≠ 1 ∨ y ≠ 0) →
      ((x : ℂ) + y * I) ≠ 0 ∧ ((x : ℂ) + y * I) ≠ 1 := by
    intro x y h0 h1
    constructor
    · intro h
      have hr := congrArg Complex.re h; have hi := congrArg Complex.im h
      rw [re_add_mul_I, Complex.zero_re] at hr; rw [im_add_mul_I, Complex.zero_im] at hi
      tauto
    · intro h
      have hr := congrArg Complex.re h; have hi := congrArg Complex.im h
      rw [re_add_mul_I, Complex.one_re] at hr; rw [im_add_mul_I, Complex.one_im] at hi
      tauto
  have hg : ∀ x y : ℝ, 1 / 2 ≤ x → x ≤ 3 / 2 → 1 ≤ |y| →
      ‖G (x + y * I)‖ ≤ K * Real.exp (-y ^ 2 / (4 * σ ^ 2)) := by
    intro x y hx1 hx2 hy
    have hy0 : y ≠ 0 := by intro h; rw [h, abs_zero] at hy; norm_num at hy
    obtain ⟨hn0, hn1⟩ := hne x y (Or.inr hy0) (Or.inr hy0)
    rw [hGeq _ (hstrip _ (by rw [re_add_mul_I]; exact hx1) (by rw [re_add_mul_I]; exact hx2))
      hn0 hn1]
    have hℓ := m7B_norm_ell_strip (kappa_le_one χ) hq1.le hx1 hx2 hy
    have hw := norm_wtilde_le hσ T (ρ := (x : ℂ) + y * I) (by rw [re_add_mul_I]; linarith)
      (by rw [re_add_mul_I]; linarith)
    rw [im_add_mul_I] at hw
    have hm := hmaj_mul_exp_le (h := 4) (c := wC σ T) (X := |T|) (σ₁ := σ) (a := 2) (by norm_num)
      (wC_nonneg hσ T) (abs_nonneg T) hσ (by norm_num) y
    have hE : Real.exp |y| ^ 2 = Real.exp (2 * |y|) := by
      rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    rw [norm_mul, norm_pow]
    calc ‖ell (kappa χ) q ((x : ℂ) + y * I)‖ ^ 2 * ‖wtilde σ T ((x : ℂ) + y * I)‖
        ≤ (A * Real.exp |y|) ^ 2 * hmaj 4 (wC σ T) |T| σ y := by gcongr
      _ = A ^ 2 * (hmaj 4 (wC σ T) |T| σ y * Real.exp (2 * |y|)) := by rw [mul_pow, hE]; ring
      _ ≤ A ^ 2 * (wC σ T * Real.exp ((4 + 2 + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2) *
            Real.exp (-y ^ 2 / (4 * σ ^ 2))) := by gcongr
      _ = K * Real.exp (-y ^ 2 / (4 * σ ^ 2)) := by rw [hK]; ring
  obtain ⟨Kc, hKc0, hKc⟩ := exists_tailMaj_bound hcont hg0 hg
  have hshift := lineIntegral_shift (G := G) (a := 1 / 2) (b := 3 / 2) (by norm_num)
    (U := Omega) hGd hstrip
    (B := tailMaj Kc (fun y => K * Real.exp (-y ^ 2 / (4 * σ ^ 2)))) hKc
    (integrable_tailMaj Kc hgint) (tendsto_tailMaj_atTop Kc hgtop) (tendsto_tailMaj_atBot Kc hgbot)
  have h32 : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; ring
  have h12 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  have hline : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 3 / 2 → x ≠ 1 → ∀ y : ℝ,
      G (x + y * I) = ell (kappa χ) q (x + y * I) ^ 2 * wtilde σ T (x + y * I) := by
    intro x hx1 hx2 hx y
    obtain ⟨hn0, hn1⟩ := hne x y (Or.inl (by intro h; rw [h] at hx1; norm_num at hx1)) (Or.inl hx)
    exact hGeq _ (hstrip _ (by rw [re_add_mul_I]; exact hx1) (by rw [re_add_mul_I]; exact hx2))
      hn0 hn1
  have e32 : ∀ y : ℝ, G (3 / 2 + y * I) =
      ell (kappa χ) q (3 / 2 + y * I) ^ 2 * wtilde σ T (3 / 2 + y * I) := by
    intro y; have := hline (3 / 2) (by norm_num) le_rfl (by norm_num) y
    rwa [h32] at this
  have e12 : ∀ y : ℝ, G (1 / 2 + y * I) =
      ell (kappa χ) q (1 / 2 + y * I) ^ 2 * wtilde σ T (1 / 2 + y * I) := by
    intro y; have := hline (1 / 2) le_rfl (by norm_num) (by norm_num) y
    rwa [h12] at this
  have hA' : Integrable (fun y : ℝ => G ((3 / 2 : ℝ) + y * I)) := by
    refine integrable_line_of_le ?_ (integrable_tailMaj Kc hgint)
      (fun y => hKc (3 / 2) y (by norm_num) le_rfl)
    refine hcont.comp_continuous (by fun_prop) fun y => ?_
    change 1 / 2 ≤ (((3 / 2 : ℝ) : ℂ) + y * I).re ∧ (((3 / 2 : ℝ) : ℂ) + y * I).re ≤ 3 / 2
    rw [re_add_mul_I]; norm_num
  rw [h32] at hA' hshift
  rw [h12] at hshift
  simp_rw [e32] at hA' hshift
  simp_rw [e12] at hshift
  exact ⟨hA', hshift.symm⟩

theorem integrable_ell_sq_wtilde_M7 (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    MeasureTheory.Integrable fun t : ℝ =>
      ell (kappa χ) q (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 *
        wtilde σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
  have h32 : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; ring
  rw [h32]
  exact (m7B_shift hq hχ hσ T).1

theorem lineInt_ell_sq_wtilde_M7 (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    lineInt (fun s => ell (kappa χ) q s ^ 2 * wtilde σ T s) (3 / 2) =
      (((2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf (kappa χ) q t ^ 2 * wR σ T t : ℝ) : ℂ) := by
  have h32 : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; ring
  unfold lineInt
  rw [h32, (m7B_shift hq hχ hσ T).2]
  have hpt : ∀ t : ℝ, ell (kappa χ) q (1 / 2 + t * I) ^ 2 * wtilde σ T (1 / 2 + t * I) =
      ((ellHalf (kappa χ) q t ^ 2 * wR σ T t : ℝ) : ℂ) := by
    intro t
    rw [ell_half _ _ (kappa_le_one χ), wtilde_eq_wR σ T (re_half t), im_half]
    push_cast; ring
  simp_rw [hpt]
  rw [integral_complex_ofReal]
  push_cast; ring

end ZetaGap.Paper1
