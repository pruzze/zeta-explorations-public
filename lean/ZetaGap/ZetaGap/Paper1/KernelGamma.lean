/-
  ZetaGap/Paper1/KernelGamma.lean -- Lemma 3.1 of paper 1 (milestone M4b): the
  size of Γ on vertical lines, with the explicit constants of the paper.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.

  Lemma 3.1 (lines 506-509): for a > 0 and real u, |Γ(a+iu)| ≤ Γ(a); for
  0 < a ≤ 3/2, |Γ(a+iu)| ≤ √2 Γ(a)(1+2|u|) e^{−π|u|/2}.

  Proof (Appendix A, lines 2465-2472): |Γ(a+iu)|/Γ(a) = ∏_{n≥0}(1+u²/(n+a)²)^{−1/2}
  increases with a, and at a = 3/2 equals ((1+4u²)/cosh πu)^{1/2}. Here the
  product is handled through Mathlib's `Complex.GammaSeq` (Euler's limit
  formula n^s n!/(s(s+1)⋯(s+n)) → Γ(s)): the quotient of the n-th terms is a
  finite product of factors (1+u²/(j+a)²)^{−1/2}, monotone in a, and the
  inequality between finite products passes to the limit. The value at
  a = 3/2 comes from the reflection formula Γ(s)Γ(1−s) = π/sin πs at
  s = 1/2+iu with Γ(1/2−iu) = conj Γ(1/2+iu), and Γ(3/2+iu) = (1/2+iu)Γ(1/2+iu).

  Also here: the extension to every a > 0 ("the functional equation of Γ gives
  a polynomial in 1+|τ| of degree depending on c'", line 577-580),
      |Γ(a+iu)| ≤ √2 Γ(a) (1+2|u|)^{n+1} e^{−π|u|/2}   for 0 < a ≤ 3/2 + n,
  the exact value |Γ(1/2+iu)|² = π/cosh πu, the bound
  |Γ(1/2+iτ)| e^{±πτ/2} ≤ (2π)^{1/2} (line 537), and the bound for the kernel
  factor Γ(s)e^{∓πis/2} on a vertical line (line 577-580 and line 793).
-/
import ZetaGap.Paper1.GammaBounds

open Complex Filter Topology

namespace ZetaGap.Paper1

/-! ## The terms of Euler's limit formula -/

/-- ‖GammaSeq s n‖ = n^{Re s} n! / ∏_{j≤n} ‖s+j‖ for n ≥ 1. -/
theorem norm_GammaSeq (s : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖GammaSeq s n‖ = (n : ℝ) ^ s.re * n.factorial /
      ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖ := by
  unfold GammaSeq
  rw [norm_div, norm_mul, Complex.norm_prod, Complex.norm_natCast]
  congr 2
  have h : ((n : ℝ) : ℂ) = (n : ℂ) := Complex.ofReal_natCast n
  rw [← h, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

/-- The factor inequality: for 0 < a ≤ b and j ≥ 0,
    (a+j)·‖b+j+iu‖ ≤ ‖a+j+iu‖·(b+j)  (i.e. (1+u²/(a+j)²)^{−1/2} ≤ (1+u²/(b+j)²)^{−1/2}). -/
theorem factor_mono {a b u : ℝ} (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    ‖((a : ℂ) + (j : ℂ))‖ * ‖((b : ℂ) + (u : ℂ) * I + (j : ℂ))‖ ≤
      ‖((a : ℂ) + (u : ℂ) * I + (j : ℂ))‖ * ‖((b : ℂ) + (j : ℂ))‖ := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : ‖((a : ℂ) + (j : ℂ))‖ = a + j := by
    rw [show (a : ℂ) + (j : ℂ) = ((a + j : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h2 : ‖((b : ℂ) + (j : ℂ))‖ = b + j := by
    rw [show (b : ℂ) + (j : ℂ) = ((b + j : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h3 : ‖((a : ℂ) + (u : ℂ) * I + (j : ℂ))‖ = Real.sqrt ((a + j) ^ 2 + u ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.natCast_re, Complex.add_im,
      Complex.mul_im, zero_add, Complex.natCast_im, add_zero]
  have h4 : ‖((b : ℂ) + (u : ℂ) * I + (j : ℂ))‖ = Real.sqrt ((b + j) ^ 2 + u ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.natCast_re, Complex.add_im,
      Complex.mul_im, zero_add, Complex.natCast_im, add_zero]
  rw [h1, h2, h3, h4]
  have hA : 0 < a + j := by linarith
  have hB : 0 < b + j := by linarith
  -- square both sides
  have e1 : (a + j) * Real.sqrt ((b + j) ^ 2 + u ^ 2) =
      Real.sqrt ((a + j) ^ 2 * ((b + j) ^ 2 + u ^ 2)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hA.le]
  have e2 : Real.sqrt ((a + j) ^ 2 + u ^ 2) * (b + j) =
      Real.sqrt (((a + j) ^ 2 + u ^ 2) * (b + j) ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB.le]
  rw [e1, e2]
  apply Real.sqrt_le_sqrt
  have : (a + j) ^ 2 ≤ (b + j) ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
  nlinarith [sq_nonneg u]

/-- The inequality between the n-th terms of Euler's formula, 0 < a ≤ b, n ≥ 1:
    ‖GammaSeq (a+iu) n‖ · ‖GammaSeq b n‖ ≤ ‖GammaSeq a n‖ · ‖GammaSeq (b+iu) n‖. -/
theorem norm_GammaSeq_mono {a b u : ℝ} (ha : 0 < a) (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    ‖GammaSeq ((a : ℂ) + (u : ℂ) * I) n‖ * ‖GammaSeq (b : ℂ) n‖ ≤
      ‖GammaSeq (a : ℂ) n‖ * ‖GammaSeq ((b : ℂ) + (u : ℂ) * I) n‖ := by
  rw [norm_GammaSeq _ hn, norm_GammaSeq _ hn, norm_GammaSeq _ hn, norm_GammaSeq _ hn]
  have hre1 : ((a : ℂ) + (u : ℂ) * I).re = a := by simp
  have hre2 : ((b : ℂ) + (u : ℂ) * I).re = b := by simp
  rw [hre1, hre2, Complex.ofReal_re, Complex.ofReal_re]
  set Pa := ∏ j ∈ Finset.range (n + 1), ‖(a : ℂ) + (j : ℂ)‖ with hPa
  set Pb := ∏ j ∈ Finset.range (n + 1), ‖(b : ℂ) + (j : ℂ)‖ with hPb
  set Pau := ∏ j ∈ Finset.range (n + 1), ‖(a : ℂ) + (u : ℂ) * I + (j : ℂ)‖ with hPau
  set Pbu := ∏ j ∈ Finset.range (n + 1), ‖(b : ℂ) + (u : ℂ) * I + (j : ℂ)‖ with hPbu
  have hpos : ∀ (c : ℝ), 0 < c → ∀ (v : ℝ), ∀ j ∈ Finset.range (n + 1),
      0 < ‖(c : ℂ) + (v : ℂ) * I + (j : ℂ)‖ := by
    intro c hc v j _
    rw [norm_pos_iff]
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hPa0 : 0 < Pa := by
    apply Finset.prod_pos; intro j hj
    have := hpos a ha 0 j hj; simpa using this
  have hPb0 : 0 < Pb := by
    apply Finset.prod_pos; intro j hj
    have := hpos b (by linarith) 0 j hj; simpa using this
  have hPau0 : 0 < Pau := Finset.prod_pos (hpos a ha u)
  have hPbu0 : 0 < Pbu := Finset.prod_pos (hpos b (by linarith) u)
  have hkey : Pa * Pbu ≤ Pau * Pb := by
    rw [hPa, hPbu, hPau, hPb, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro j _; positivity
    · intro j _; exact factor_mono ha hab j
  have hX : 0 ≤ (n : ℝ) ^ a * n.factorial := by positivity
  have hY : 0 ≤ (n : ℝ) ^ b * n.factorial := by positivity
  rw [div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

/-- **Monotonicity of |Γ(a+iu)|/Γ(a) in a** (Appendix A, line 2466-2468): for
    0 < a ≤ b and real u, ‖Γ(a+iu)‖ · Γ(b) ≤ Γ(a) · ‖Γ(b+iu)‖. -/
theorem norm_Gamma_mul_Gamma_le {a b u : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖Complex.Gamma ((a : ℂ) + (u : ℂ) * I)‖ * Real.Gamma b ≤
      Real.Gamma a * ‖Complex.Gamma ((b : ℂ) + (u : ℂ) * I)‖ := by
  have hb : 0 < b := by linarith
  have hGa : ‖Complex.Gamma (a : ℂ)‖ = Real.Gamma a := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos ha)]
  have hGb : ‖Complex.Gamma (b : ℂ)‖ = Real.Gamma b := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos hb)]
  rw [← hGa, ← hGb]
  have h1 := ((GammaSeq_tendsto_Gamma ((a : ℂ) + (u : ℂ) * I)).norm).mul
    ((GammaSeq_tendsto_Gamma (b : ℂ)).norm)
  have h2 := ((GammaSeq_tendsto_Gamma (a : ℂ)).norm).mul
    ((GammaSeq_tendsto_Gamma ((b : ℂ) + (u : ℂ) * I)).norm)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact norm_GammaSeq_mono ha hab hn

/-! ## The value at a = 1/2 and a = 3/2 -/

/-- Γ(1/2+iu)Γ(1/2−iu) = π/cosh(πu) (the reflection formula at s = 1/2+iu). -/
theorem Gamma_half_mul_Gamma_half_sub (u : ℝ) :
    Complex.Gamma (1 / 2 + (u : ℂ) * I) * Complex.Gamma (1 / 2 - (u : ℂ) * I) =
      (Real.pi : ℂ) / Complex.cosh (Real.pi * u) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + (u : ℂ) * I)
  rw [show (1 : ℂ) - (1 / 2 + (u : ℂ) * I) = 1 / 2 - (u : ℂ) * I by ring] at h
  rw [h]
  congr 1
  rw [show (Real.pi : ℂ) * (1 / 2 + (u : ℂ) * I) = ((Real.pi : ℂ) * u) * I + Real.pi / 2 by ring,
    Complex.sin_add_pi_div_two, Complex.cos_mul_I]

/-- Γ(1/2−iu) = conj Γ(1/2+iu). -/
theorem Gamma_half_sub_eq_conj (u : ℝ) :
    Complex.Gamma (1 / 2 - (u : ℂ) * I) = (starRingEnd ℂ) (Complex.Gamma (1 / 2 + (u : ℂ) * I)) := by
  rw [← Complex.Gamma_conj]
  congr 1
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one, map_ofNat]
  ring

/-- **|Γ(1/2+iu)|² = π/cosh(πu)** (Appendix A, line 2469-2470). -/
theorem norm_Gamma_half_sq (u : ℝ) :
    ‖Complex.Gamma (1 / 2 + (u : ℂ) * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * u) := by
  have h := Gamma_half_mul_Gamma_half_sub u
  rw [Gamma_half_sub_eq_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have hc : Complex.cosh ((Real.pi : ℂ) * u) = ((Real.cosh (Real.pi * u) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cosh]; push_cast; ring_nf
  rw [hc, ← Complex.ofReal_div] at h
  exact_mod_cast h

/-- cosh x ≥ e^{|x|}/2. -/
theorem exp_abs_le_two_mul_cosh (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-x)]
  · rw [abs_of_neg h]; linarith [Real.exp_pos x]

/-- |Γ(1/2+iu)|² ≤ 2π e^{−π|u|}. -/
theorem norm_Gamma_half_sq_le (u : ℝ) :
    ‖Complex.Gamma (1 / 2 + (u : ℂ) * I)‖ ^ 2 ≤ 2 * Real.pi * Real.exp (-(Real.pi * |u|)) := by
  rw [norm_Gamma_half_sq]
  have hc : 0 < Real.cosh (Real.pi * u) := Real.cosh_pos _
  have he := exp_abs_le_two_mul_cosh (Real.pi * u)
  rw [abs_mul, abs_of_pos Real.pi_pos] at he
  rw [div_le_iff₀ hc, Real.exp_neg]
  have hE : 0 < Real.exp (Real.pi * |u|) := Real.exp_pos _
  calc Real.pi = 2 * Real.pi * (Real.exp (Real.pi * |u|))⁻¹ * (Real.exp (Real.pi * |u|) / 2) := by
        field_simp
    _ ≤ 2 * Real.pi * (Real.exp (Real.pi * |u|))⁻¹ * Real.cosh (Real.pi * u) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith

/-- **Line 541**: |Γ(1/2+iτ)| e^{±πτ/2} ≤ (2π)^{1/2}, as a statement about squares:
    |Γ(1/2+iτ)|² e^{±πτ} ≤ 2π. -/
theorem norm_Gamma_half_sq_mul_exp_le (τ : ℝ) (ε : ℝ) (hε : |ε| = 1) :
    ‖Complex.Gamma (1 / 2 + (τ : ℂ) * I)‖ ^ 2 * Real.exp (ε * Real.pi * τ) ≤ 2 * Real.pi := by
  have h := norm_Gamma_half_sq_le τ
  have hετ : ε * Real.pi * τ ≤ Real.pi * |τ| := by
    have : ε * τ ≤ |τ| := by
      calc ε * τ ≤ |ε * τ| := le_abs_self _
        _ = |τ| := by rw [abs_mul, hε, one_mul]
    nlinarith [Real.pi_pos]
  calc ‖Complex.Gamma (1 / 2 + (τ : ℂ) * I)‖ ^ 2 * Real.exp (ε * Real.pi * τ)
      ≤ 2 * Real.pi * Real.exp (-(Real.pi * |τ|)) * Real.exp (Real.pi * |τ|) := by
        apply mul_le_mul h (Real.exp_le_exp.mpr hετ) (Real.exp_pos _).le (by positivity)
    _ = 2 * Real.pi := by rw [mul_assoc, ← Real.exp_add]; simp

/-- Γ(3/2) = √π/2. -/
theorem Real_Gamma_three_halves : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  have h := Real.Gamma_add_one (s := 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  rw [h]; ring

/-- Γ(3/2+iu) = (1/2+iu)Γ(1/2+iu). -/
theorem Gamma_three_halves_add (u : ℝ) :
    Complex.Gamma (3 / 2 + (u : ℂ) * I) = (1 / 2 + (u : ℂ) * I) * Complex.Gamma (1 / 2 + (u : ℂ) * I) := by
  have h := Complex.Gamma_add_one (1 / 2 + (u : ℂ) * I) (by
    intro h0
    have := congrArg Complex.re h0
    simp at this)
  rw [show (1 / 2 + (u : ℂ) * I) + 1 = 3 / 2 + (u : ℂ) * I by ring] at h
  exact h

/-- ‖1/2+iu‖² = 1/4 + u². -/
theorem norm_half_add_sq (u : ℝ) : ‖(1 / 2 + (u : ℂ) * I)‖ ^ 2 = 1 / 4 + u ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.add_im, Complex.mul_im]
  norm_num
  ring

/-! ## Lemma 3.1 -/

/-- **Lemma 3.1, first part** (line 507): |Γ(a+iu)| ≤ Γ(a) for a > 0 (M3c's
    `norm_Gamma_le_Gamma_re` in the paper's variables). -/
theorem norm_Gamma_le {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + (u : ℂ) * I)‖ ≤ Real.Gamma a := by
  have := norm_Gamma_le_Gamma_re (s := (a : ℂ) + (u : ℂ) * I) (by simpa using ha)
  simpa using this

/-- **Lemma 3.1, second part** (lines 507-508): for 0 < a ≤ 3/2 and real u,
    |Γ(a+iu)| ≤ √2 Γ(a)(1+2|u|) e^{−π|u|/2}. -/
theorem norm_Gamma_le_decay {a : ℝ} (ha : 0 < a) (ha' : a ≤ 3 / 2) (u : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + (u : ℂ) * I)‖ ≤
      Real.sqrt 2 * Real.Gamma a * (1 + 2 * |u|) * Real.exp (-(Real.pi * |u|) / 2) := by
  have hmono := norm_Gamma_mul_Gamma_le ha ha' (u := u)
  rw [Real_Gamma_three_halves] at hmono
  have hGa := Real.Gamma_pos_of_pos ha
  have hsqπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  -- the right side of the monotonicity inequality, squared
  have h32 : ‖Complex.Gamma ((3 / 2 : ℝ) + (u : ℂ) * I)‖ ^ 2 = (1 / 4 + u ^ 2) *
      (Real.pi / Real.cosh (Real.pi * u)) := by
    rw [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by push_cast; ring, Gamma_three_halves_add, norm_mul,
      mul_pow, norm_half_add_sq, norm_Gamma_half_sq]
  set X := ‖Complex.Gamma ((a : ℂ) + (u : ℂ) * I)‖ with hX
  set Y := ‖Complex.Gamma ((3 / 2 : ℝ) + (u : ℂ) * I)‖ with hY
  have hX0 : 0 ≤ X := norm_nonneg _
  have hY0 : 0 ≤ Y := norm_nonneg _
  -- X ≤ 2 Γ(a) Y / √π
  have hXle : X ≤ 2 * Real.Gamma a * Y / Real.sqrt Real.pi := by
    rw [le_div_iff₀ hsqπ]
    nlinarith
  have hR0 : 0 ≤ Real.sqrt 2 * Real.Gamma a * (1 + 2 * |u|) * Real.exp (-(Real.pi * |u|) / 2) := by
    positivity
  refine (hXle.trans ?_)
  -- compare squares
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.Gamma a * Y / Real.sqrt Real.pi),
    ← Real.sqrt_sq hR0]
  apply Real.sqrt_le_sqrt
  have hcosh := norm_Gamma_half_sq_le u
  rw [norm_Gamma_half_sq] at hcosh
  have hc : 0 < Real.cosh (Real.pi * u) := Real.cosh_pos _
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqπ2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hexp2 : Real.exp (-(Real.pi * |u|) / 2) ^ 2 = Real.exp (-(Real.pi * |u|)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hpoly : 1 / 4 + u ^ 2 ≤ (1 + 2 * |u|) ^ 2 / 4 := by
    have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    nlinarith [abs_nonneg u]
  calc (2 * Real.Gamma a * Y / Real.sqrt Real.pi) ^ 2
      = 4 * Real.Gamma a ^ 2 * Y ^ 2 / Real.pi := by
        rw [div_pow, hsqπ2]; ring
    _ = 4 * Real.Gamma a ^ 2 * ((1 / 4 + u ^ 2) * (Real.pi / Real.cosh (Real.pi * u))) /
          Real.pi := by rw [hY, h32]
    _ = Real.Gamma a ^ 2 * (4 * (1 / 4 + u ^ 2)) * (Real.pi / Real.cosh (Real.pi * u)) /
          Real.pi := by ring
    _ ≤ Real.Gamma a ^ 2 * (1 + 2 * |u|) ^ 2 * (2 * Real.pi * Real.exp (-(Real.pi * |u|))) /
          Real.pi := by
        apply div_le_div_of_nonneg_right _ Real.pi_pos.le
        apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hcosh
          (by positivity) (by positivity)
    _ = (Real.sqrt 2 * Real.Gamma a * (1 + 2 * |u|) * Real.exp (-(Real.pi * |u|) / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hsq2, hexp2]
        field_simp

/-! ## The extension to every a > 0 -/

/-- **The polynomial bound for every a > 0** (line 577-580, "for c' > 3/2 the
    functional equation of Γ gives a polynomial in 1+|τ| of degree depending on
    c'"): for 0 < a ≤ 3/2 + n,
    |Γ(a+iu)| ≤ √2 Γ(a) (1+2|u|)^{n+1} e^{−π|u|/2}. -/
theorem norm_Gamma_le_poly (n : ℕ) : ∀ {a : ℝ}, 0 < a → a ≤ 3 / 2 + n → ∀ u : ℝ,
    ‖Complex.Gamma ((a : ℂ) + (u : ℂ) * I)‖ ≤
      Real.sqrt 2 * Real.Gamma a * (1 + 2 * |u|) ^ (n + 1) * Real.exp (-(Real.pi * |u|) / 2) := by
  induction n with
  | zero =>
    intro a ha ha' u
    simp only [Nat.cast_zero, add_zero] at ha'
    simpa using norm_Gamma_le_decay ha ha' u
  | succ n ih =>
    intro a ha ha' u
    rcases le_or_gt a (3 / 2 + n) with h | h
    · -- already covered by the previous step; (1+2|u|)^{n+1} ≤ (1+2|u|)^{n+2}
      refine (ih ha h u).trans ?_
      have h1 : (1 + 2 * |u|) ^ (n + 1) ≤ (1 + 2 * |u|) ^ (n + 1 + 1) :=
        pow_le_pow_right₀ (by linarith [abs_nonneg u]) (by omega)
      have := Real.Gamma_pos_of_pos ha
      gcongr
    · -- a − 1 ∈ (1/2 + n, 3/2 + n]: Γ(a+iu) = (a−1+iu)Γ(a−1+iu), Γ(a) = (a−1)Γ(a−1)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have ha1 : 0 < a - 1 := by linarith
      have ha1' : a - 1 ≤ 3 / 2 + n := by push_cast at ha'; linarith
      have hrec := ih ha1 ha1' u
      have hΓ : Complex.Gamma ((a : ℂ) + (u : ℂ) * I) =
          (((a - 1 : ℝ) : ℂ) + (u : ℂ) * I) * Complex.Gamma (((a - 1 : ℝ) : ℂ) + (u : ℂ) * I) := by
        have := Complex.Gamma_add_one (((a - 1 : ℝ) : ℂ) + (u : ℂ) * I) (by
          intro h0
          have := congrArg Complex.re h0
          simp at this
          linarith)
        rw [← this]; congr 1; push_cast; ring
      have hΓr : Real.Gamma a = (a - 1) * Real.Gamma (a - 1) := by
        have := Real.Gamma_add_one (s := a - 1) ha1.ne'
        rw [sub_add_cancel] at this; exact this
      have hfac : ‖(((a - 1 : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤ (a - 1) * (1 + 2 * |u|) := by
        calc ‖(((a - 1 : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤ ‖((a - 1 : ℝ) : ℂ)‖ + ‖(u : ℂ) * I‖ :=
              norm_add_le _ _
          _ = (a - 1) + |u| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha1]
          _ ≤ (a - 1) * (1 + 2 * |u|) := by nlinarith [abs_nonneg u]
      rw [hΓ, norm_mul, hΓr]
      have hG1 := Real.Gamma_pos_of_pos ha1
      calc ‖(((a - 1 : ℝ) : ℂ) + (u : ℂ) * I)‖ * ‖Complex.Gamma (((a - 1 : ℝ) : ℂ) + (u : ℂ) * I)‖
          ≤ ((a - 1) * (1 + 2 * |u|)) * (Real.sqrt 2 * Real.Gamma (a - 1) * (1 + 2 * |u|) ^ (n + 1) *
              Real.exp (-(Real.pi * |u|) / 2)) :=
            mul_le_mul hfac hrec (norm_nonneg _) (by positivity)
        _ = Real.sqrt 2 * ((a - 1) * Real.Gamma (a - 1)) * (1 + 2 * |u|) ^ (n + 1 + 1) *
              Real.exp (-(Real.pi * |u|) / 2) := by ring

/-- For every a > 0 there is a polynomial bound: with n := ⌈a⌉₊,
    |Γ(a+iu)| ≤ √2 Γ(a) (1+2|u|)^{n+1} e^{−π|u|/2}. -/
theorem norm_Gamma_le_poly' {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + (u : ℂ) * I)‖ ≤
      Real.sqrt 2 * Real.Gamma a * (1 + 2 * |u|) ^ (⌈a⌉₊ + 1) * Real.exp (-(Real.pi * |u|) / 2) :=
  norm_Gamma_le_poly ⌈a⌉₊ ha (by linarith [Nat.le_ceil a]) u

/-! ## The kernel factor Γ(s) e^{∓πis/2} on a vertical line -/

/-- ‖e^{ε·πis/2}‖ = e^{−επ Im s/2} for ε = ±1. -/
theorem norm_exp_phase (ε : ℝ) (s : ℂ) :
    ‖Complex.exp ((ε : ℂ) * Real.pi * I * s / 2)‖ = Real.exp (-(ε * Real.pi * s.im) / 2) := by
  rw [Complex.norm_exp]
  congr 1
  rw [Complex.div_ofNat_re]
  simp [Complex.mul_re, Complex.mul_im]

/-- **The kernel factor bound** (line 577-580, and the case Re s = 3/2 of line 793):
    for 0 < a ≤ 3/2 + n, ε = ±1 and real τ,
    ‖Γ(a+iτ) e^{ε·πi(a+iτ)/2}‖ ≤ √2 Γ(a) (1+2|τ|)^{n+1}. -/
theorem norm_Gamma_mul_phase_le (n : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 3 / 2 + n)
    {ε : ℝ} (hε : |ε| = 1) (τ : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + (τ : ℂ) * I) *
        Complex.exp ((ε : ℂ) * Real.pi * I * ((a : ℂ) + (τ : ℂ) * I) / 2)‖ ≤
      Real.sqrt 2 * Real.Gamma a * (1 + 2 * |τ|) ^ (n + 1) := by
  rw [norm_mul, norm_exp_phase]
  have him : ((a : ℂ) + (τ : ℂ) * I).im = τ := by simp
  rw [him]
  have h := norm_Gamma_le_poly n ha ha' τ
  have hετ : -(ε * Real.pi * τ) / 2 ≤ Real.pi * |τ| / 2 := by
    have : -(ε * τ) ≤ |τ| := by
      calc -(ε * τ) ≤ |-(ε * τ)| := le_abs_self _
        _ = |τ| := by rw [abs_neg, abs_mul, hε, one_mul]
    nlinarith [Real.pi_pos]
  calc ‖Complex.Gamma ((a : ℂ) + (τ : ℂ) * I)‖ * Real.exp (-(ε * Real.pi * τ) / 2)
      ≤ (Real.sqrt 2 * Real.Gamma a * (1 + 2 * |τ|) ^ (n + 1) * Real.exp (-(Real.pi * |τ|) / 2)) *
          Real.exp (Real.pi * |τ| / 2) :=
        mul_le_mul h (Real.exp_le_exp.mpr hετ) (Real.exp_pos _).le (by positivity)
    _ = Real.sqrt 2 * Real.Gamma a * (1 + 2 * |τ|) ^ (n + 1) := by
        rw [mul_assoc, ← Real.exp_add]
        rw [show -(Real.pi * |τ|) / 2 + Real.pi * |τ| / 2 = 0 by ring, Real.exp_zero, mul_one]

/-- The kernel factor at a = 1/2 (line 537): ‖Γ(1/2+iτ) e^{ε·πi(1/2+iτ)/2}‖² ≤ 2π. -/
theorem norm_Gamma_half_mul_phase_sq_le {ε : ℝ} (hε : |ε| = 1) (τ : ℝ) :
    ‖Complex.Gamma (1 / 2 + (τ : ℂ) * I) *
        Complex.exp ((ε : ℂ) * Real.pi * I * (1 / 2 + (τ : ℂ) * I) / 2)‖ ^ 2 ≤ 2 * Real.pi := by
  rw [norm_mul, norm_exp_phase, mul_pow]
  have him : (1 / 2 + (τ : ℂ) * I).im = τ := by simp
  rw [him]
  have hexp : Real.exp (-(ε * Real.pi * τ) / 2) ^ 2 = Real.exp ((-ε) * Real.pi * τ) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hexp]
  exact norm_Gamma_half_sq_mul_exp_le τ (-ε) (by rw [abs_neg, hε])

end ZetaGap.Paper1
