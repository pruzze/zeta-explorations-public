/-
  ZetaGap/Paper1/DigammaBound.lean -- |ψ(w)| ≪ log(2 + |w|) away from the real
  axis, and the resulting bound for ℓ_κ(s) on the strip (the paper's "ψ((x ± iU_j
  + κ)/2) ≪ log(j+2)", Appendix B line 2513, and "ℓ is bounded by polynomials in
  q and |t|+2", lines 437-439).

  Source: the vendored exact formula `Zeta23.StirlingVert.digamma_eq`
  (ψ(w) = log(1+w) − 1/w − 1/(2(1+w)) − ½Σρ + Σε for Re w > 0, |Im w| ≥ 1/2) with
  its tail bounds, and Mathlib's ψ(w+1) = ψ(w) + 1/w to reach Re w > −1.
-/
import ZetaGap.Paper1.ContourDefs
import ZetaGap.Upstream.GammaFacts.StirlingVert

open Complex

namespace ZetaGap.Paper1

/-- ‖log z‖ ≤ |log ‖z‖| + π. -/
theorem norm_log_le_abs_log_add_pi (z : ℂ) : ‖log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  calc ‖log z‖ ≤ |(log z).re| + |(log z).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖z‖| + |arg z| := by rw [log_re, log_im]
    _ ≤ |Real.log ‖z‖| + Real.pi := by linarith [abs_arg_le_pi z]

/-- |ψ(w)| ≤ log(1 + ‖w‖) + 14 for Re w > 0, |Im w| ≥ 1/2. -/
theorem norm_digamma_le {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖digamma w‖ ≤ Real.log (1 + ‖w‖) + 14 := by
  rw [Zeta23.StirlingVert.digamma_eq hw ht]
  have htpos : 0 < |w.im| := by linarith
  have him2 : 1 / 4 ≤ w.im ^ 2 := by
    have : (1 / 2 : ℝ) ^ 2 ≤ |w.im| ^ 2 := by gcongr
    rw [sq_abs] at this; norm_num at this; linarith
  have hnw : 1 / 2 ≤ ‖w‖ := ht.trans (Complex.abs_im_le_norm w)
  have hw0 : w ≠ 0 := fun h => by rw [h] at hnw; norm_num at hnw
  -- log(1+w)
  have h1w : 1 ≤ ‖1 + w‖ := by
    have := Complex.re_le_norm (1 + w)
    simp only [add_re, one_re] at this
    linarith
  have h1w' : ‖1 + w‖ ≤ 1 + ‖w‖ := by
    calc ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
      _ = 1 + ‖w‖ := by rw [norm_one]
  have hlog : ‖log (1 + w)‖ ≤ Real.log (1 + ‖w‖) + Real.pi := by
    refine (norm_log_le_abs_log_add_pi _).trans ?_
    rw [abs_of_nonneg (Real.log_nonneg h1w)]
    gcongr
  -- 1/w
  have hinv : ‖1 / w‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hw0)]; linarith
  -- (1/2)(1+w)⁻¹
  have hinv2 : ‖(1 / 2 : ℂ) * (1 + w)⁻¹‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_inv]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    have h1 : ‖1 + w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1w
    linarith
  -- the two tails
  have hrho : ‖(1 / 2 : ℂ) * ∑' n, Zeta23.StirlingVert.rho w n‖ ≤ 4 := by
    rw [norm_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    have h := Zeta23.StirlingVert.norm_tsum_rho_le hw ht
    have h2 : 2 / w.im ^ 2 ≤ 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have heps : ‖∑' n : ℕ, Zeta23.StirlingVert.eps w ((n : ℝ) + 1)‖ ≤ 8 / 3 := by
    have h := Zeta23.StirlingVert.norm_tsum_eps_le hw ht
    have h2 : (2 / 3) / w.im ^ 2 ≤ 8 / 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  calc ‖log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹ -
        (1 / 2 : ℂ) * (∑' n, Zeta23.StirlingVert.rho w n) +
        ∑' n : ℕ, Zeta23.StirlingVert.eps w ((n : ℝ) + 1)‖
      ≤ ‖log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹ -
        (1 / 2 : ℂ) * (∑' n, Zeta23.StirlingVert.rho w n)‖ +
        ‖∑' n : ℕ, Zeta23.StirlingVert.eps w ((n : ℝ) + 1)‖ := norm_add_le _ _
    _ ≤ (‖log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹‖ +
        ‖(1 / 2 : ℂ) * (∑' n, Zeta23.StirlingVert.rho w n)‖) +
        ‖∑' n : ℕ, Zeta23.StirlingVert.eps w ((n : ℝ) + 1)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ((‖log (1 + w) - 1 / w‖ + ‖(1 / 2 : ℂ) * (1 + w)⁻¹‖) +
        ‖(1 / 2 : ℂ) * (∑' n, Zeta23.StirlingVert.rho w n)‖) +
        ‖∑' n : ℕ, Zeta23.StirlingVert.eps w ((n : ℝ) + 1)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (((‖log (1 + w)‖ + ‖1 / w‖) + ‖(1 / 2 : ℂ) * (1 + w)⁻¹‖) +
        ‖(1 / 2 : ℂ) * (∑' n, Zeta23.StirlingVert.rho w n)‖) +
        ‖∑' n : ℕ, Zeta23.StirlingVert.eps w ((n : ℝ) + 1)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ Real.log (1 + ‖w‖) + 14 := by linarith

/-- |ψ(w)| ≤ log(2 + ‖w‖) + 16 for Re w > −1, |Im w| ≥ 1/2 (one step of the
    recurrence ψ(w) = ψ(w+1) − 1/w). -/
theorem norm_digamma_le' {w : ℂ} (hw : -1 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖digamma w‖ ≤ Real.log (2 + ‖w‖) + 16 := by
  have hnw : 1 / 2 ≤ ‖w‖ := ht.trans (Complex.abs_im_le_norm w)
  have hw0 : w ≠ 0 := fun h => by rw [h] at hnw; norm_num at hnw
  have hs : ∀ m : ℕ, w ≠ -m := by
    intro m h
    have him : w.im = 0 := by have := congrArg Complex.im h; simpa using this
    rw [him] at ht
    norm_num at ht
  have hrec := digamma_apply_add_one w hs
  have h1 : 0 < (w + 1).re := by simp; linarith
  have h2 : 1 / 2 ≤ |(w + 1).im| := by simpa using ht
  have hb := norm_digamma_le h1 h2
  have hinv : ‖w⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hw0) (by norm_num)]; linarith
  have hw1 : ‖w + 1‖ ≤ ‖w‖ + 1 := by
    calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖w‖ + 1 := by rw [norm_one]
  have hlog : Real.log (1 + ‖w + 1‖) ≤ Real.log (2 + ‖w‖) :=
    Real.log_le_log (by positivity) (by linarith)
  have : digamma w = digamma (w + 1) - w⁻¹ := by rw [hrec]; ring
  rw [this]
  calc ‖digamma (w + 1) - w⁻¹‖ ≤ ‖digamma (w + 1)‖ + ‖w⁻¹‖ := norm_sub_le _ _
    _ ≤ Real.log (2 + ‖w‖) + 16 := by linarith

/-- |log(q/π)| ≤ log q + 2 for q ≥ 1. -/
theorem abs_log_q_div_pi_le {q : ℕ} (hq : 1 ≤ q) :
    |Real.log (q / Real.pi)| ≤ Real.log q + 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have hlpi : Real.log Real.pi ≤ 2 := by
    have h4 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos Real.pi_le_four
    have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_lt_d9]
  rw [Real.log_div hq0.ne' Real.pi_pos.ne']
  rw [abs_le]; constructor <;> linarith

/-- **The bound for ℓ_κ on the strip** (lines 437-439, "ℓ is bounded by polynomials in q
    and |t|+2"; Appendix B line 2513): for κ ≤ 1, q ≥ 1, −1 ≤ Re s ≤ 2 and |Im s| ≥ 1,
      |ℓ_κ(s)| ≤ log q + log(|Im s| + 4) + 18. -/
theorem norm_ell_le {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) {s : ℂ} (hre1 : -1 ≤ s.re)
    (hre2 : s.re ≤ 2) (him : 1 ≤ |s.im|) :
    ‖ell κ q s‖ ≤ Real.log q + Real.log (|s.im| + 4) + 18 := by
  unfold ell
  have hκr : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  -- the two digamma arguments
  set w₁ : ℂ := (1 - s + κ) / 2 with hw₁
  set w₂ : ℂ := (s + κ) / 2 with hw₂
  have hw₁re : w₁.re = (1 - s.re + κ) / 2 := by simp [hw₁]
  have hw₂re : w₂.re = (s.re + κ) / 2 := by simp [hw₂]
  have hw₁im : w₁.im = -s.im / 2 := by simp [hw₁]
  have hw₂im : w₂.im = s.im / 2 := by simp [hw₂]
  have hb₁ := norm_digamma_le' (w := w₁) (by rw [hw₁re]; linarith)
    (by rw [hw₁im, abs_div, abs_neg]; norm_num; linarith)
  have hb₂ := norm_digamma_le' (w := w₂) (by rw [hw₂re]; linarith)
    (by rw [hw₂im, abs_div]; norm_num; linarith)
  -- ‖w_i‖ ≤ (3 + |Im s|)/2
  have hn : ∀ w : ℂ, |w.re| ≤ 3 / 2 → |w.im| ≤ |s.im| / 2 → ‖w‖ ≤ (3 + |s.im|) / 2 := by
    intro w h1 h2
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ (3 + |s.im|) / 2 := by linarith
  have hn₁ : ‖w₁‖ ≤ (3 + |s.im|) / 2 := hn w₁
    (by rw [hw₁re, abs_le]; constructor <;> linarith)
    (by rw [hw₁im, abs_div, abs_neg]; norm_num)
  have hn₂ : ‖w₂‖ ≤ (3 + |s.im|) / 2 := hn w₂
    (by rw [hw₂re, abs_le]; constructor <;> linarith)
    (by rw [hw₂im, abs_div]; norm_num)
  have hl : ∀ w : ℂ, ‖w‖ ≤ (3 + |s.im|) / 2 → Real.log (2 + ‖w‖) ≤ Real.log (|s.im| + 4) := by
    intro w h
    apply Real.log_le_log (by positivity)
    linarith [abs_nonneg s.im]
  have hl₁ := hl w₁ hn₁
  have hl₂ := hl w₂ hn₂
  have hlogq := abs_log_q_div_pi_le hq
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  calc ‖(Real.log (q / Real.pi) : ℂ) + (1 / 2) * digamma w₁ + (1 / 2) * digamma w₂‖
      ≤ ‖(Real.log (q / Real.pi) : ℂ) + (1 / 2) * digamma w₁‖ + ‖(1 / 2 : ℂ) * digamma w₂‖ :=
        norm_add_le _ _
    _ ≤ (‖(Real.log (q / Real.pi) : ℂ)‖ + ‖(1 / 2 : ℂ) * digamma w₁‖) +
        ‖(1 / 2 : ℂ) * digamma w₂‖ := by gcongr; exact norm_add_le _ _
    _ = |Real.log (q / Real.pi)| + (1 / 2) * ‖digamma w₁‖ + (1 / 2) * ‖digamma w₂‖ := by
        rw [norm_mul, norm_mul, hhalf, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ Real.log q + Real.log (|s.im| + 4) + 18 := by linarith

end ZetaGap.Paper1
