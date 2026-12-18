/-
  ZetaGap/Paper1/S5XiBound.lean -- a crude growth bound for Ξ(s,χ) on the strip
  −2 ≤ Re s ≤ 3 and the Gaussian bound for the integrand of the proof of
  Proposition prop:afe (milestone M5a). These are the convergence inputs of
  the contour shift of line 1484 ("Moving the line to Re u = −2 crosses only
  u = 0"); the paper leaves them implicit.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.

  The bound ‖Ξ(s,χ)‖ ≤ C(q,χ) (|Im s| + 4) e^{2|Im s|} for |Im s| ≥ 1 comes
  from M3c's bound for L on Re s ≥ −3/4 (`exists_norm_LFunction_strip_le'`,
  StripBounds.lean), the trivial bounds for Γ_ℝ (GammaBounds.lean, moved by
  Γ_ℝ(w+2) = Γ_ℝ(w) w/(2π)) and the functional equation for Re s < −3/4. The
  exponential e^{2|Im s|} is far from the truth and is absorbed by the
  Gaussian G(u) = e^{u²}: ‖Φ(x+iy)‖ ≤ K e^{−y²/2} on −2 ≤ x ≤ 2
  (`exists_norm_afePhi_le`), where Φ(u) = Ξ(s₁+u,χ)Ξ(s₂+u,χ̄)G(u). All
  constants here are existential (they depend on q, χ, t); nothing of Section
  5's quantitative content depends on them.
-/
import ZetaGap.Paper1.S5Defs

open Complex MeasureTheory Filter Topology Set DirichletCharacter

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## Γ_ℝ on the strip −3/4 ≤ Re w ≤ 4, |Im w| ≥ 1 -/

/-- ‖Γ_ℝ(w)‖ is bounded on −3/4 ≤ Re w ≤ 4, |Im w| ≥ 1. -/
theorem exists_norm_Gammaℝ_strip_le : ∃ Cγ : ℝ, 0 ≤ Cγ ∧ ∀ w : ℂ, -3 / 4 ≤ w.re → w.re ≤ 4 →
    1 ≤ |w.im| → ‖Gammaℝ w‖ ≤ Cγ := by
  obtain ⟨G, hG0, hG⟩ := exists_Gamma_bound_Icc (a₀ := 5 / 8) (a₁ := 2) (by norm_num)
  have hπ := Real.pi_pos
  refine ⟨2 * Real.pi * G, by positivity, fun w h1 h2 him => ?_⟩
  have hG' : G ≤ 2 * Real.pi * G := by nlinarith [Real.pi_gt_three]
  rcases le_or_gt (5 / 4) w.re with h | h
  · -- direct bound
    refine (norm_Gammaℝ_le (by linarith)).trans (le_trans (hG _ (by linarith) (by linarith)) hG')
  · -- move by Γ_ℝ(w+2) = Γ_ℝ(w) w/(2π)
    have hw0 : w ≠ 0 := by
      intro h0; rw [h0] at him; simp at him; linarith
    have hrec := Gammaℝ_add_two hw0
    have hwnorm : 1 ≤ ‖w‖ := him.trans (abs_im_le_norm w)
    have hΓ2 : ‖Gammaℝ (w + 2)‖ ≤ G := by
      refine (norm_Gammaℝ_le (by simp; linarith)).trans (hG _ ?_ ?_)
      · simp; linarith
      · simp; linarith
    have hπc : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr hπ.ne'
    have heq : Gammaℝ w = Gammaℝ (w + 2) * (2 * Real.pi) / w := by
      rw [hrec]; field_simp
    rw [heq, norm_div, norm_mul]
    rw [div_le_iff₀ (by linarith)]
    have h2π : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h2π]
    calc ‖Gammaℝ (w + 2)‖ * (2 * Real.pi) ≤ G * (2 * Real.pi) := by gcongr
      _ = 2 * Real.pi * G * 1 := by ring
      _ ≤ 2 * Real.pi * G * ‖w‖ := by gcongr

/-! ## Ξ on −2 ≤ Re s ≤ 3, |Im s| ≥ 1 -/

/-- Γ_ℝ(s+κ) ≠ 0 when Im s ≠ 0. -/
theorem Gammaℝ_add_nat_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) (κ : ℕ) :
    Gammaℝ (s + κ) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  have := congrArg Complex.im hn
  simp at this
  exact hs this

/-- ‖π^{κ/2}‖ ≤ 2 for κ ≤ 1. -/
theorem norm_pi_cpow_kappa_le {κ : ℕ} (hκ : κ ≤ 1) :
    ‖(Real.pi : ℂ) ^ ((κ : ℂ) / 2)‖ ≤ 2 := by
  rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hre : ((κ : ℂ) / 2).re = (κ : ℝ) / 2 := by simp
  rw [hre]
  have hκr : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  calc Real.pi ^ ((κ : ℝ) / 2) ≤ Real.pi ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
    _ ≤ 4 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow Real.pi_pos.le Real.pi_le_four (by norm_num)
    _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul
          (by norm_num)]
        norm_num

/-- The right half: ‖Ξ(s,χ)‖ ≤ C (|Im s| + 4) e^{2|Im s|} for −3/4 ≤ Re s ≤ 3, |Im s| ≥ 1. -/
theorem exists_norm_XiL_right_le (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -3 / 4 ≤ s.re → s.re ≤ 3 →
      1 ≤ |s.im| → ‖XiL χ s‖ ≤ C * (|s.im| + 4) * Real.exp (2 * |s.im|) := by
  obtain ⟨Cγ, hCγ0, hCγ⟩ := exists_norm_Gammaℝ_strip_le
  obtain ⟨CL, hCL0, hCL⟩ := exists_norm_LFunction_strip_le' hq hprim
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  refine ⟨2 * (q : ℝ) ^ (3 / 2 : ℝ) * Cγ * CL, by positivity, fun s h1 h2 him => ?_⟩
  have hsim : s.im ≠ 0 := by intro h; rw [h] at him; simp at him; linarith
  have hγ := Gammaℝ_add_nat_ne_zero_of_im_ne_zero hsim (kappa χ)
  unfold XiL
  rw [completedLSym_eq hq χ hγ]
  have hκ := kappa_le_one χ
  have hκr : (kappa χ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hκ0 : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
  have e1 := norm_pi_cpow_kappa_le hκ
  have e2 : ‖(q : ℂ) ^ (s / 2)‖ ≤ (q : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show ((q : ℕ) : ℂ) = ((q : ℝ) : ℂ) by simp, norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by simp; linarith)
  have e3 : ‖Gammaℝ (s + kappa χ)‖ ≤ Cγ := by
    refine hCγ _ (by simp; linarith) (by simp; linarith) (by simpa using him)
  have e4 := hCL s h1
  rw [norm_mul, norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  have h0 : 0 ≤ (|s.im| + 4) * Real.exp (2 * |s.im|) := by positivity
  calc ‖(Real.pi : ℂ) ^ ((kappa χ : ℂ) / 2)‖ * ‖(q : ℂ) ^ (s / 2)‖ * ‖Gammaℝ (s + kappa χ)‖ *
        ‖LFunction χ s‖
      ≤ 2 * (q : ℝ) ^ (3 / 2 : ℝ) * Cγ * (CL * (|s.im| + 4) * Real.exp (2 * |s.im|)) := by
        gcongr
    _ = _ := by ring

/-- **A growth bound for Ξ on the strip −2 ≤ Re s ≤ 3**: for q > 1 and χ primitive,
    ‖Ξ(s,χ)‖ ≤ C (|Im s| + 4) e^{2|Im s|} for |Im s| ≥ 1, with C = C(q,χ). (For Re s < −3/4 by
    the functional equation.) -/
theorem exists_norm_XiL_strip_le (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -2 ≤ s.re → s.re ≤ 3 →
      1 ≤ |s.im| → ‖XiL χ s‖ ≤ C * (|s.im| + 4) * Real.exp (2 * |s.im|) := by
  have hprim' : (χ⁻¹).IsPrimitive := by
    rw [isPrimitive_def, conductor_inv]; exact hprim
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_XiL_right_le hq hprim
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_XiL_right_le hq hprim'
  refine ⟨C₁ + ‖rootNumber χ‖ * C₂, by positivity, fun s h1 h2 him => ?_⟩
  have h0 : 0 ≤ (|s.im| + 4) * Real.exp (2 * |s.im|) := by positivity
  rcases le_or_gt (-3 / 4) s.re with h | h
  · refine (hC₁ s h h2 him).trans ?_
    have : C₁ ≤ C₁ + ‖rootNumber χ‖ * C₂ := le_add_of_nonneg_right (by positivity)
    calc C₁ * (|s.im| + 4) * Real.exp (2 * |s.im|)
        = C₁ * ((|s.im| + 4) * Real.exp (2 * |s.im|)) := by ring
      _ ≤ (C₁ + ‖rootNumber χ‖ * C₂) * ((|s.im| + 4) * Real.exp (2 * |s.im|)) := by gcongr
      _ = _ := by ring
  · -- Ξ(s,χ) = Ξ(1 − (1−s), χ) = ε(χ) Ξ(1−s, χ̄), Re(1−s) ∈ [7/4, 3]
    have hs : s = 1 - (1 - s) := by ring
    rw [hs, XiL_one_sub hprim, norm_mul]
    have h1s : (1 - s).im = -s.im := by simp
    have e := hC₂ (1 - s) (by simp; linarith) (by simp; linarith) (by rw [h1s, abs_neg]; exact him)
    rw [h1s, abs_neg] at e
    rw [show (1 - (1 - s)).im = s.im by simp]
    calc ‖rootNumber χ‖ * ‖XiL χ⁻¹ (1 - s)‖
        ≤ ‖rootNumber χ‖ * (C₂ * (|s.im| + 4) * Real.exp (2 * |s.im|)) := by gcongr
      _ = (‖rootNumber χ‖ * C₂) * ((|s.im| + 4) * Real.exp (2 * |s.im|)) := by ring
      _ ≤ (C₁ + ‖rootNumber χ‖ * C₂) * ((|s.im| + 4) * Real.exp (2 * |s.im|)) := by
          gcongr; linarith
      _ = _ := by ring

/-! ## The integrand of the proof of prop:afe -/

/-- Φ(u) := Ξ(z₁+u,χ) Ξ(z₂+u,χ̄) G(u) with z₁ = s₁, z₂ = s₂ (the integrand of I(s₁,s₂) of
    line 1483 without the factor 1/u). -/
noncomputable def afePhi (χ : DirichletCharacter ℂ q) (α β : ℂ) (t : ℝ) (u : ℂ) : ℂ :=
  XiL χ (s1 α t + u) * XiL χ⁻¹ (s2 β t + u) * Gfun u

theorem differentiable_afePhi {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (α β : ℂ) (t : ℝ) :
    Differentiable ℂ (afePhi χ α β t) := by
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  unfold afePhi
  refine Differentiable.mul (Differentiable.mul ?_ ?_) ?_
  · exact (differentiable_XiL hχ).comp (differentiable_const _ |>.add differentiable_id)
  · exact (differentiable_XiL hχ').comp (differentiable_const _ |>.add differentiable_id)
  · unfold Gfun; fun_prop

/-- Polynomial × exponential × Gaussian, absorbed into e^{−y²/2}:
    (|y|+|t|+5)² e^{4|y|+4|t|+5} e^{−y²} ≤ e^{6|t|+33} e^{−y²/2}. -/
theorem poly_exp_gauss_le (t y : ℝ) :
    (|y| + |t| + 5) ^ 2 * Real.exp (4 * |y| + 4 * |t| + 5) * Real.exp (-y ^ 2) ≤
      Real.exp (6 * |t| + 33) * Real.exp (-(1 / 2) * y ^ 2) := by
  have hy := abs_nonneg y
  have ht := abs_nonneg t
  have h1 : |y| + |t| + 5 ≤ Real.exp (|y| + |t| + 5) := by
    linarith [Real.add_one_le_exp (|y| + |t| + 5)]
  have h2 : (|y| + |t| + 5) ^ 2 ≤ Real.exp (2 * (|y| + |t| + 5)) := by
    rw [show (2 : ℝ) * (|y| + |t| + 5) = (|y| + |t| + 5) + (|y| + |t| + 5) by ring, Real.exp_add,
      sq]
    exact mul_le_mul h1 h1 (by positivity) (Real.exp_pos _).le
  calc (|y| + |t| + 5) ^ 2 * Real.exp (4 * |y| + 4 * |t| + 5) * Real.exp (-y ^ 2)
      ≤ Real.exp (2 * (|y| + |t| + 5)) * Real.exp (4 * |y| + 4 * |t| + 5) * Real.exp (-y ^ 2) := by
        gcongr
    _ = Real.exp (2 * (|y| + |t| + 5) + (4 * |y| + 4 * |t| + 5) + -y ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (6 * |t| + 33 + -(1 / 2) * y ^ 2) := by
        apply Real.exp_le_exp.mpr
        have : |y| ^ 2 = y ^ 2 := sq_abs y
        nlinarith [sq_nonneg (|y| - 6)]
    _ = _ := Real.exp_add _ _

/-- **The Gaussian bound for Φ on the strip −2 ≤ Re u ≤ 2**: ‖Φ(x+iy)‖ ≤ K e^{−y²/2}, K = K(q,χ,t)
    (the convergence input of the contour shift of line 1484). -/
theorem exists_norm_afePhi_le (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, -2 ≤ x → x ≤ 2 →
      ‖afePhi χ α β t ((x : ℂ) + (y : ℂ) * I)‖ ≤ K * Real.exp (-(1 / 2) * y ^ 2) := by
  have hq1 := hq.one_lt
  have hprim := isPrimitive_of_prime hq hχ
  have hprim' : (χ⁻¹).IsPrimitive := by
    rw [isPrimitive_def, conductor_inv]; exact hprim
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_XiL_strip_le hq1 hprim
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_XiL_strip_le hq1 hprim'
  obtain ⟨hαr1, hαr2⟩ := abs_le.mp (abs_re_le_of_norm_le hα)
  obtain ⟨hβr1, hβr2⟩ := abs_le.mp (abs_re_le_of_norm_le hβ)
  obtain ⟨hαi1, hαi2⟩ := abs_le.mp (abs_im_le_of_norm_le hα)
  obtain ⟨hβi1, hβi2⟩ := abs_le.mp (abs_im_le_of_norm_le hβ)
  obtain ⟨ht1, ht2⟩ := abs_le.mp (le_refl |t|)
  -- the compact part: |y| ≤ Y₀ := |t| + 9/8
  set Y₀ : ℝ := |t| + 9 / 8 with hY₀
  have hY₀0 : 0 ≤ Y₀ := by positivity
  have hcont : ContinuousOn (fun z : ℂ => afePhi χ α β t z)
      ((Set.Icc (-2 : ℝ) 2) ×ℂ (Set.Icc (-Y₀) Y₀)) :=
    (differentiable_afePhi hχ α β t).continuous.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by
    rw [Complex.mem_reProdIm]
    simp only [zero_re, zero_im, mem_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, hY₀0⟩⟩))
  refine ⟨M * Real.exp (Y₀ ^ 2 / 2) + C₁ * C₂ * Real.exp (4 + 6 * |t| + 33), by positivity,
    fun x y hx1 hx2 => ?_⟩
  have hu : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have hu' : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  have hexp0 : 0 < Real.exp (-(1 / 2) * y ^ 2) := Real.exp_pos _
  rcases le_or_gt |y| Y₀ with hy | hy
  · -- compact part
    have hmem : ((x : ℂ) + (y : ℂ) * I) ∈ (Set.Icc (-2 : ℝ) 2) ×ℂ (Set.Icc (-Y₀) Y₀) := by
      rw [Complex.mem_reProdIm, hu, hu']
      exact ⟨⟨hx1, hx2⟩, abs_le.mp hy⟩
    have h1 := hM _ hmem
    have h2 : 1 ≤ Real.exp (Y₀ ^ 2 / 2) * Real.exp (-(1 / 2) * y ^ 2) := by
      rw [← Real.exp_add]
      have : y ^ 2 ≤ Y₀ ^ 2 := sq_le_sq' (by linarith [abs_le.mp hy]) (abs_le.mp hy).2
      exact Real.one_le_exp (by linarith)
    calc ‖afePhi χ α β t ((x : ℂ) + (y : ℂ) * I)‖ ≤ M := h1
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (Real.exp (Y₀ ^ 2 / 2) * Real.exp (-(1 / 2) * y ^ 2)) := by gcongr
      _ = M * Real.exp (Y₀ ^ 2 / 2) * Real.exp (-(1 / 2) * y ^ 2) := by ring
      _ ≤ (M * Real.exp (Y₀ ^ 2 / 2) + C₁ * C₂ * Real.exp (4 + 6 * |t| + 33)) *
            Real.exp (-(1 / 2) * y ^ 2) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hexp0.le
  · -- |y| > |t| + 9/8: the imaginary parts of s₁+u, s₂+u are ≥ 1 in modulus
    set u : ℂ := (x : ℂ) + (y : ℂ) * I with hudef
    have hre1 : (s1 α t + u).re = 1 / 2 + α.re + x := by simp [s1, hudef]
    have him1 : (s1 α t + u).im = α.im + t + y := by simp [s1, hudef]
    have hre2 : (s2 β t + u).re = 1 / 2 + β.re + x := by simp [s2, hudef]
    have him2 : (s2 β t + u).im = β.im - t + y := by simp [s2, hudef]
    have hI1 : 1 ≤ |α.im + t + y| := by
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy
        exact le_abs.mpr (Or.inl (by linarith))
      · rw [abs_of_neg hy0] at hy
        exact le_abs.mpr (Or.inr (by linarith))
    have hI2 : 1 ≤ |β.im - t + y| := by
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy
        exact le_abs.mpr (Or.inl (by linarith))
      · rw [abs_of_neg hy0] at hy
        exact le_abs.mpr (Or.inr (by linarith))
    have hJ1 : |α.im + t + y| ≤ |y| + |t| + 1 / 8 := by
      have := abs_add_three α.im t y; linarith [abs_le.mpr ⟨hαi1, hαi2⟩]
    have hJ2 : |β.im - t + y| ≤ |y| + |t| + 1 / 8 := by
      have := abs_add_three β.im (-t) y
      rw [abs_neg] at this
      have e : β.im - t + y = β.im + -t + y := by ring
      rw [e]; linarith [abs_le.mpr ⟨hβi1, hβi2⟩]
    have e1 := hC₁ (s1 α t + u) (by rw [hre1]; linarith) (by rw [hre1]; linarith)
      (by rw [him1]; exact hI1)
    have e2 := hC₂ (s2 β t + u) (by rw [hre2]; linarith) (by rw [hre2]; linarith)
      (by rw [him2]; exact hI2)
    rw [him1] at e1
    rw [him2] at e2
    have f1 : C₁ * (|α.im + t + y| + 4) * Real.exp (2 * |α.im + t + y|) ≤
        C₁ * (|y| + |t| + 5) * Real.exp (2 * |y| + 2 * |t| + 1 / 4) := by
      apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hC₁0
    have f2 : C₂ * (|β.im - t + y| + 4) * Real.exp (2 * |β.im - t + y|) ≤
        C₂ * (|y| + |t| + 5) * Real.exp (2 * |y| + 2 * |t| + 1 / 4) := by
      apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hC₂0
    have hG : ‖Gfun u‖ ≤ Real.exp 4 * Real.exp (-y ^ 2) := by
      rw [norm_Gfun, hudef, hu, hu', ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hpe := poly_exp_gauss_le t y
    unfold afePhi
    rw [norm_mul, norm_mul]
    calc ‖XiL χ (s1 α t + u)‖ * ‖XiL χ⁻¹ (s2 β t + u)‖ * ‖Gfun u‖
        ≤ (C₁ * (|y| + |t| + 5) * Real.exp (2 * |y| + 2 * |t| + 1 / 4)) *
          (C₂ * (|y| + |t| + 5) * Real.exp (2 * |y| + 2 * |t| + 1 / 4)) *
          (Real.exp 4 * Real.exp (-y ^ 2)) := by
          gcongr
          · exact e1.trans f1
          · exact e2.trans f2
      _ = C₁ * C₂ * Real.exp 4 * ((|y| + |t| + 5) ^ 2 *
          Real.exp (4 * |y| + 4 * |t| + 1 / 2) * Real.exp (-y ^ 2)) := by
          rw [show Real.exp (4 * |y| + 4 * |t| + 1 / 2) =
            Real.exp (2 * |y| + 2 * |t| + 1 / 4) * Real.exp (2 * |y| + 2 * |t| + 1 / 4) by
              rw [← Real.exp_add]; congr 1; ring]
          ring
      _ ≤ C₁ * C₂ * Real.exp 4 * ((|y| + |t| + 5) ^ 2 *
          Real.exp (4 * |y| + 4 * |t| + 5) * Real.exp (-y ^ 2)) := by
          gcongr
          linarith
      _ ≤ C₁ * C₂ * Real.exp 4 * (Real.exp (6 * |t| + 33) * Real.exp (-(1 / 2) * y ^ 2)) := by
          gcongr
      _ = C₁ * C₂ * Real.exp (4 + 6 * |t| + 33) * Real.exp (-(1 / 2) * y ^ 2) := by
          rw [show Real.exp (4 + 6 * |t| + 33) = Real.exp 4 * Real.exp (6 * |t| + 33) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
      _ ≤ (M * Real.exp (Y₀ ^ 2 / 2) + C₁ * C₂ * Real.exp (4 + 6 * |t| + 33)) *
            Real.exp (-(1 / 2) * y ^ 2) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hexp0.le

end ZetaGap.Paper1
