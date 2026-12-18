/-
  ZetaGap/Paper1/S5VBound.lean -- the last clause of Lemma lem:stirling
  (lines 1507-1508; milestone M5a): for every fixed B ≥ 1 and x > 0,
      |𝒱_κ(x;α,β,t)| ≪_B (1 + x/(1+|t|))^{−B},
  uniformly for |α|,|β| ≤ 1/8, κ ∈ {0,1} and real t.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.

  The paper's proof (lines 1516-1519): for x ≥ 1+|t| take c' = B in 𝒱_κ
  (`VK_eq_VKc`, S5Defs.lean) and use Lemma lem:stirling(a) on Re u = B
  (`exists_norm_gK_le`, S5GBound.lean): |g_κ(B+iv)| ≪ (1+|t|)^B (1+|v|)^{B+1},
  so |𝒱_κ| ≪_B ((1+|t|)/x)^B ≤ 2^B (1 + x/(1+|t|))^{−B}. For x < 1+|t| move the
  line to Re u = −1/4, crossing only u = 0 with residue g_κ(0)G(0) = 1
  (`lineInt_shift_simple_pole`, S5PoleShift.lean), and use (a) on Re u = −1/4:
  |g_κ(−1/4+iv)|(πx)^{1/4} ≪ (1+|t|)^{−1/4}(1+|v|)(π(1+|t|))^{1/4} ≪ 1+|v|, so
  |𝒱_κ| ≪ 1 ≤ 2^B (1 + x/(1+|t|))^{−B}. The Gaussian G(u) = e^{u²} makes every
  line integral converge absolutely, with the majorant K e^{−v²/2}.
-/
import ZetaGap.Paper1.S5GBound
import ZetaGap.Paper1.S5PoleShift

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Gaussian majorants -/

theorem integrable_gauss_half (K : ℝ) : Integrable fun y : ℝ => K * Real.exp (-(1 / 2) * y ^ 2) :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K

theorem tendsto_gauss_half_atTop (K : ℝ) :
    Tendsto (fun y : ℝ => K * Real.exp (-(1 / 2) * y ^ 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun y : ℝ => -(1 / 2) * y ^ 2) atTop atBot :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg
      (by norm_num : (-(1 / 2) : ℝ) < 0)
  have := (Real.tendsto_exp_atBot.comp hlim).const_mul K
  simpa using this

theorem tendsto_gauss_half_atBot (K : ℝ) :
    Tendsto (fun y : ℝ => K * Real.exp (-(1 / 2) * y ^ 2)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => y ^ 2) atBot atTop := by
    have : (fun y : ℝ => y ^ 2) = fun y => (-y) ^ 2 := by funext y; ring
    rw [this]
    exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_neg_atBot_atTop
  have hlim := h1.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0)
  have := (Real.tendsto_exp_atBot.comp hlim).const_mul K
  simpa using this

/-- A line integral with a Gaussian majorant: if ‖f(c+iv)‖ ≤ K e^{−v²/2} for all v, then
    ‖(2πi)^{−1}∫_{(c)} f‖ ≤ (2π)^{−1} K √(2π). -/
theorem norm_lineInt_le_of_gauss {f : ℂ → ℂ} {c K : ℝ}
    (hf : ∀ v : ℝ, ‖f ((c : ℂ) + (v : ℂ) * I)‖ ≤ K * Real.exp (-(1 / 2) * v ^ 2)) :
    ‖lineInt f c‖ ≤ (2 * Real.pi)⁻¹ * (K * Real.sqrt (2 * Real.pi)) := by
  unfold lineInt
  have h := norm_integral_le_of_norm_le (integrable_gauss_half K) (Eventually.of_forall hf)
  rw [integral_const_mul, integral_gaussian,
    show Real.pi / (1 / 2) = 2 * Real.pi by ring] at h
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- (1+|v|)^{c} e^{−v²} ≤ e^{N²/2} e^{−v²/2} for real c ≤ N. -/
theorem one_add_abs_rpow_mul_gauss_le {c : ℝ} {N : ℕ} (hcN : c ≤ N) (v : ℝ) :
    (1 + |v|) ^ c * Real.exp (-v ^ 2) ≤ Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2) := by
  have h1 : (1 + |v|) ^ c ≤ (1 + |v|) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v]) hcN
  have h2 := one_add_abs_pow_le_exp N v
  calc (1 + |v|) ^ c * Real.exp (-v ^ 2)
      ≤ Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (v ^ 2 / 2) * Real.exp (-v ^ 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ## g_κ(0) = 1 and the norm of the integrand -/

/-- g_κ(0) = 1 (the residue of g_κ(u)(πx)^{−u}G(u)/u at u = 0 is 1, line 1518). -/
theorem gK_zero (κ : ℕ) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    gK κ α β t 0 = 1 := by
  unfold gK
  simp only [add_zero]
  exact div_self (gK_den_ne_zero κ hα hβ t)

/-- ‖VKer(c+iv)‖ = ‖g_κ(c+iv)‖ (πx)^{−c} e^{c²−v²} / ‖c+iv‖. -/
theorem norm_VKer_line (κ : ℕ) {x : ℝ} (hx : 0 < x) (α β : ℂ) (t c v : ℝ) :
    ‖VKer κ x α β t ((c : ℂ) + (v : ℂ) * I)‖ =
      ‖gK κ α β t ((c : ℂ) + (v : ℂ) * I)‖ * (Real.pi * x) ^ (-c) * Real.exp (c ^ 2 - v ^ 2) /
        ‖(c : ℂ) + (v : ℂ) * I‖ := by
  unfold VKer
  rw [norm_div, norm_mul, norm_mul, norm_Gfun, norm_pi_mul_cpow_neg hx]
  simp

/-! ## The two ranges -/

/-- **The line Re u = B**: ‖𝒱_κ(x;α,β,t)‖ ≤ C_B (1+|t|)^B (πx)^{−B} for every x > 0, uniformly
    in κ ∈ {0,1}, |α|,|β| ≤ 1/8 and t (used for x ≥ 1+|t|). -/
theorem exists_norm_VK_le_large (B : ℝ) (hB : 1 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℕ, κ ≤ 1 →
    ∀ α β : ℂ, ‖α‖ ≤ 1 / 8 → ‖β‖ ≤ 1 / 8 → ∀ t x : ℝ, 0 < x →
      ‖VK κ x α β t‖ ≤ C * ((1 + |t|) ^ B * (Real.pi * x) ^ (-B)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_gK_le B B (by linarith) le_rfl
  set N : ℕ := ⌈B⌉₊ + 1 with hN
  have hBN : B + 1 ≤ N := by rw [hN]; push_cast; linarith [Nat.le_ceil B]
  refine ⟨(2 * Real.pi)⁻¹ * (C₁ * Real.exp (B ^ 2) * Real.exp ((N : ℝ) ^ 2 / 2) *
    Real.sqrt (2 * Real.pi)), by positivity, fun κ hκ α β hα hβ t x hx => ?_⟩
  have hB0 : (0 : ℝ) < B := by linarith
  rw [VK_eq_VKc κ hx hα hβ t hB0]
  unfold VKc
  set P : ℝ := (1 + |t|) ^ B * (Real.pi * x) ^ (-B) with hP
  have hP0 : 0 ≤ P := by positivity
  have hpt : ∀ v : ℝ, ‖VKer κ x α β t ((B : ℂ) + (v : ℂ) * I)‖ ≤
      (C₁ * Real.exp (B ^ 2) * Real.exp ((N : ℝ) ^ 2 / 2) * P) * Real.exp (-(1 / 2) * v ^ 2) := by
    intro v
    have hre : ((B : ℂ) + (v : ℂ) * I).re = B := by simp
    have him : ((B : ℂ) + (v : ℂ) * I).im = v := by simp
    rw [norm_VKer_line κ hx]
    have hg := hC₁ κ hκ α β hα hβ t ((B : ℂ) + (v : ℂ) * I) (by rw [hre]) (by rw [hre])
    rw [hre, him] at hg
    have hu1 : 1 ≤ ‖(B : ℂ) + (v : ℂ) * I‖ := by
      have := abs_re_le_norm ((B : ℂ) + (v : ℂ) * I)
      rw [hre, abs_of_pos hB0] at this; linarith
    have htv : (1 + |t| + |v|) ^ B ≤ (1 + |t|) ^ B * (1 + |v|) ^ B := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [abs_nonneg t, abs_nonneg v]) hB0.le
    have hv1 : (1 + |v|) ^ B * (1 + |v|) = (1 + |v|) ^ (B + 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    have hgauss := one_add_abs_rpow_mul_gauss_le hBN v
    have hE : Real.exp (B ^ 2 - v ^ 2) = Real.exp (B ^ 2) * Real.exp (-v ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [div_le_iff₀ (by linarith), hE]
    calc ‖gK κ α β t ((B : ℂ) + (v : ℂ) * I)‖ * (Real.pi * x) ^ (-B) *
          (Real.exp (B ^ 2) * Real.exp (-v ^ 2))
        ≤ (C₁ * ((1 + |t|) ^ B * (1 + |v|) ^ B) * (1 + |v|)) * (Real.pi * x) ^ (-B) *
          (Real.exp (B ^ 2) * Real.exp (-v ^ 2)) := by
          gcongr
          exact hg.trans (by gcongr)
      _ = C₁ * Real.exp (B ^ 2) * P * ((1 + |v|) ^ (B + 1) * Real.exp (-v ^ 2)) := by
          rw [← hv1, hP]; ring
      _ ≤ C₁ * Real.exp (B ^ 2) * P *
          (Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2)) := by gcongr
      _ = C₁ * Real.exp (B ^ 2) * Real.exp ((N : ℝ) ^ 2 / 2) * P *
          Real.exp (-(1 / 2) * v ^ 2) * 1 := by ring
      _ ≤ _ := by gcongr
  have h := norm_lineInt_le_of_gauss hpt
  calc ‖lineInt (VKer κ x α β t) B‖
      ≤ (2 * Real.pi)⁻¹ * (C₁ * Real.exp (B ^ 2) * Real.exp ((N : ℝ) ^ 2 / 2) * P *
          Real.sqrt (2 * Real.pi)) := h
    _ = _ := by ring

/-- **The range x ≤ 1+|t|**: 𝒱_κ = 1 + (2πi)^{−1}∫_{(−1/4)} and ‖𝒱_κ(x;α,β,t)‖ ≤ C, uniformly. -/
theorem exists_norm_VK_le_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℕ, κ ≤ 1 →
    ∀ α β : ℂ, ‖α‖ ≤ 1 / 8 → ‖β‖ ≤ 1 / 8 → ∀ t x : ℝ, 0 < x → x ≤ 1 + |t| →
      ‖VK κ x α β t‖ ≤ C := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_gK_le (-1 / 4) (-1 / 4) (by norm_num) le_rfl
  have hπ := Real.pi_pos
  set K₂ : ℝ := 4 * C₂ * Real.pi ^ (1 / 4 : ℝ) * Real.exp (1 / 16) * Real.exp (1 / 2)
    with hK₂
  refine ⟨1 + (2 * Real.pi)⁻¹ * (K₂ * Real.sqrt (2 * Real.pi)), by positivity,
    fun κ hκ α β hα hβ t x hx hxt => ?_⟩
  set Φ : ℂ → ℂ := fun u => gK κ α β t u * ((Real.pi * x : ℝ) : ℂ) ^ (-u) * Gfun u with hΦ
  have hπx : 0 < Real.pi * x := by positivity
  -- Φ is holomorphic on Re u > −3/8
  have hΦd : DifferentiableOn ℂ Φ {u : ℂ | -3 / 8 < u.re} := by
    intro u hu
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) ?_
    · exact differentiableAt_gK κ hα hβ t hu
    · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hπx.ne'))
    · unfold Gfun; fun_prop
  -- the Gaussian majorant on the strip −1/4 ≤ Re u ≤ 1
  obtain ⟨C, N, hC0, hC⟩ := exists_norm_gK_le_poly κ hα hβ t (a := -1 / 4) (b := 1)
    (by norm_num) (by norm_num)
  set Q : ℝ := (Real.pi * x) ^ (-(-1 / 4 : ℝ)) + (Real.pi * x) ^ (-(1 : ℝ)) with hQ
  have hΦb : ∀ c v : ℝ, -1 / 4 ≤ c → c ≤ 1 →
      ‖Φ ((c : ℂ) + (v : ℂ) * I)‖ ≤ (C * Q * Real.exp 1 * Real.exp ((N : ℝ) ^ 2 / 2)) *
        Real.exp (-(1 / 2) * v ^ 2) := by
    intro c v hc1 hc2
    have hre : ((c : ℂ) + (v : ℂ) * I).re = c := by simp
    have him : ((c : ℂ) + (v : ℂ) * I).im = v := by simp
    simp only [hΦ]
    rw [norm_mul, norm_mul, norm_Gfun, norm_pi_mul_cpow_neg hx, hre, him]
    have h1 := hC c v hc1 hc2
    have h2 : (Real.pi * x) ^ (-c) ≤ Q := rpow_neg_le_add hπx hc1 hc2
    have h3 : Real.exp (c ^ 2 - v ^ 2) ≤ Real.exp 1 * Real.exp (-v ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    have h4 := one_add_abs_pow_le_exp N v
    have h5 : (1 + |v|) ^ N * Real.exp (-v ^ 2) ≤
        Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2) := by
      calc (1 + |v|) ^ N * Real.exp (-v ^ 2)
          ≤ Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (v ^ 2 / 2) * Real.exp (-v ^ 2) :=
            mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        _ = Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    calc ‖gK κ α β t ((c : ℂ) + (v : ℂ) * I)‖ * (Real.pi * x) ^ (-c) * Real.exp (c ^ 2 - v ^ 2)
        ≤ (C * (1 + |v|) ^ N) * Q * (Real.exp 1 * Real.exp (-v ^ 2)) := by gcongr
      _ = C * Q * Real.exp 1 * ((1 + |v|) ^ N * Real.exp (-v ^ 2)) := by ring
      _ ≤ C * Q * Real.exp 1 * (Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2)) := by
          gcongr
      _ = _ := by ring
  -- the shift across u = 0
  have hshift := lineInt_shift_simple_pole (Φ := Φ) (a := -1 / 4) (b := 1) (p := 0)
    (by norm_num) (by norm_num) hΦd (fun s h1 _ => by show -3 / 8 < s.re; linarith)
    (fun c v h1 h2 => hΦb c v h1 h2) (integrable_gauss_half _) (tendsto_gauss_half_atTop _)
    (tendsto_gauss_half_atBot _)
  have hΦ0 : Φ 0 = 1 := by
    simp only [hΦ, gK_zero κ hα hβ t, neg_zero, cpow_zero, one_mul]
    simp [Gfun]
  have hfun : VKer κ x α β t = fun u => Φ u / (u - 0) := by
    funext u; simp only [VKer, hΦ, sub_zero]
  have hVK : VK κ x α β t = 1 + lineInt (fun u => Φ u / (u - 0)) (-1 / 4) := by
    unfold VK VKc
    rw [hfun, ← hΦ0, ← hshift]
    ring
  -- the line Re u = −1/4
  have hpt : ∀ v : ℝ, ‖(fun u => Φ u / (u - 0)) (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
      K₂ * Real.exp (-(1 / 2) * v ^ 2) := by
    intro v
    have hre : (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I).re = -1 / 4 := by simp
    have him : (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I).im = v := by simp
    have hnorm : 1 / 4 ≤ ‖((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I‖ := by
      have := abs_re_le_norm (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I)
      rw [hre] at this; norm_num at this ⊢; linarith
    have hfeq : (fun u => Φ u / (u - 0)) (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I) =
        VKer κ x α β t (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I) := by rw [hfun]
    rw [hfeq, norm_VKer_line κ hx, div_le_iff₀ (by linarith)]
    have hg := hC₂ κ hκ α β hα hβ t (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I) (by rw [hre])
      (by rw [hre])
    rw [hre, him] at hg
    have ht1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    -- (1+|t|+|v|)^{−1/4} ≤ (1+|t|)^{−1/4}
    have hA : (1 + |t| + |v|) ^ (-1 / 4 : ℝ) ≤ (1 + |t|) ^ (-1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [abs_nonneg v]) (by norm_num)
    -- (πx)^{1/4} ≤ π^{1/4} (1+|t|)^{1/4}
    have hB : (Real.pi * x) ^ (-(-1 / 4 : ℝ)) ≤ Real.pi ^ (1 / 4 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ) := by
      rw [show (-(-1 / 4 : ℝ)) = 1 / 4 by norm_num, ← Real.mul_rpow hπ.le (by linarith)]
      exact Real.rpow_le_rpow hπx.le (by nlinarith) (by norm_num)
    have hAB : (1 + |t|) ^ (-1 / 4 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hE : Real.exp ((-1 / 4 : ℝ) ^ 2 - v ^ 2) = Real.exp (1 / 16) * Real.exp (-v ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    have hG1 := one_add_abs_rpow_mul_gauss_le (c := 1) (N := 1) (by norm_num) v
    rw [Real.rpow_one] at hG1
    simp only [Nat.cast_one, one_pow] at hG1
    rw [hE]
    calc ‖gK κ α β t (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I)‖ * (Real.pi * x) ^ (-(-1 / 4 : ℝ)) *
          (Real.exp (1 / 16) * Real.exp (-v ^ 2))
        ≤ (C₂ * (1 + |t|) ^ (-1 / 4 : ℝ) * (1 + |v|)) *
          (Real.pi ^ (1 / 4 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ)) *
          (Real.exp (1 / 16) * Real.exp (-v ^ 2)) := by
          gcongr
          exact hg.trans (by gcongr)
      _ = C₂ * Real.pi ^ (1 / 4 : ℝ) * Real.exp (1 / 16) *
          ((1 + |t|) ^ (-1 / 4 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ)) *
          ((1 + |v|) * Real.exp (-v ^ 2)) := by ring
      _ ≤ C₂ * Real.pi ^ (1 / 4 : ℝ) * Real.exp (1 / 16) * 1 *
          (Real.exp (1 / 2) * Real.exp (-(1 / 2) * v ^ 2)) := by
          rw [hAB]; gcongr
      _ = K₂ * Real.exp (-(1 / 2) * v ^ 2) * (1 / 4) := by rw [hK₂]; ring
      _ ≤ K₂ * Real.exp (-(1 / 2) * v ^ 2) * ‖((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I‖ := by
          gcongr
  have hL := norm_lineInt_le_of_gauss (f := fun u => Φ u / (u - 0)) (c := -1 / 4) (K := K₂)
    (fun v => hpt v)
  rw [hVK]
  calc ‖1 + lineInt (fun u => Φ u / (u - 0)) (-1 / 4)‖
      ≤ ‖(1 : ℂ)‖ + ‖lineInt (fun u => Φ u / (u - 0)) (-1 / 4)‖ := norm_add_le _ _
    _ ≤ 1 + (2 * Real.pi)⁻¹ * (K₂ * Real.sqrt (2 * Real.pi)) := by
        rw [norm_one]; linarith

/-- **Lemma lem:stirling, last clause** (lines 1507-1508): for every B ≥ 1 there is C_B ≥ 0 with
    |𝒱_κ(x;α,β,t)| ≤ C_B (1 + x/(1+|t|))^{−B}
    for all x > 0, κ ∈ {0,1}, |α|,|β| ≤ 1/8 and real t. -/
theorem exists_norm_VK_le (B : ℝ) (hB : 1 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℕ, κ ≤ 1 →
    ∀ α β : ℂ, ‖α‖ ≤ 1 / 8 → ‖β‖ ≤ 1 / 8 → ∀ t x : ℝ, 0 < x →
      ‖VK κ x α β t‖ ≤ C * (1 + x / (1 + |t|)) ^ (-B) := by
  obtain ⟨C₁, hC₁0, h₁⟩ := exists_norm_VK_le_large B hB
  obtain ⟨C₂, hC₂0, h₂⟩ := exists_norm_VK_le_small
  refine ⟨(C₁ + C₂) * 2 ^ B, by positivity, fun κ hκ α β hα hβ t x hx => ?_⟩
  have hB0 : (0 : ℝ) < B := by linarith
  have hT : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hT0 : (0 : ℝ) < 1 + |t| := by linarith
  have hr : 0 < x / (1 + |t|) := by positivity
  have hR : 0 < (1 + x / (1 + |t|)) ^ (-B) := by positivity
  rcases le_or_gt (1 + |t|) x with h | h
  · have key : (1 + |t|) ^ B * (Real.pi * x) ^ (-B) ≤ 2 ^ B * (1 + x / (1 + |t|)) ^ (-B) := by
      have h1 : (Real.pi * x) ^ (-B) ≤ x ^ (-B) :=
        Real.rpow_le_rpow_of_nonpos hx (by nlinarith [Real.pi_gt_three]) (by linarith)
      have h2 : (1 + |t|) ^ B * x ^ (-B) = ((1 + |t|) / x) ^ B := by
        rw [Real.div_rpow hT0.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
      have h3 : (2 : ℝ) ^ B * (1 + x / (1 + |t|)) ^ (-B) = (2 / (1 + x / (1 + |t|))) ^ B := by
        rw [Real.div_rpow (by norm_num) (by positivity), Real.rpow_neg (by positivity),
          div_eq_mul_inv (2 ^ B)]
      have h4 : (1 + |t|) / x ≤ 2 / (1 + x / (1 + |t|)) := by
        rw [div_le_div_iff₀ hx (by positivity)]
        have : (1 + |t|) * (1 + x / (1 + |t|)) = (1 + |t|) + x := by field_simp
        rw [this]; linarith
      calc (1 + |t|) ^ B * (Real.pi * x) ^ (-B) ≤ (1 + |t|) ^ B * x ^ (-B) := by gcongr
        _ = ((1 + |t|) / x) ^ B := h2
        _ ≤ (2 / (1 + x / (1 + |t|))) ^ B := Real.rpow_le_rpow (by positivity) h4 hB0.le
        _ = _ := h3.symm
    calc ‖VK κ x α β t‖ ≤ C₁ * ((1 + |t|) ^ B * (Real.pi * x) ^ (-B)) := h₁ κ hκ α β hα hβ t x hx
      _ ≤ C₁ * (2 ^ B * (1 + x / (1 + |t|)) ^ (-B)) := by gcongr
      _ ≤ (C₁ + C₂) * 2 ^ B * (1 + x / (1 + |t|)) ^ (-B) := by
          rw [← mul_assoc, mul_assoc (C₁ + C₂)]
          rw [mul_assoc]
          gcongr; linarith
  · have hr1 : x / (1 + |t|) ≤ 1 := (div_le_one hT0).mpr h.le
    have h2B : (2 : ℝ) ^ (-B) ≤ (1 + x / (1 + |t|)) ^ (-B) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h1 : 1 ≤ 2 ^ B * (1 + x / (1 + |t|)) ^ (-B) := by
      calc (1 : ℝ) = 2 ^ B * 2 ^ (-B) := by
            rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
        _ ≤ 2 ^ B * (1 + x / (1 + |t|)) ^ (-B) := by gcongr
    calc ‖VK κ x α β t‖ ≤ C₂ := h₂ κ hκ α β hα hβ t x hx h.le
      _ = C₂ * 1 := (mul_one _).symm
      _ ≤ C₂ * (2 ^ B * (1 + x / (1 + |t|)) ^ (-B)) := by gcongr
      _ ≤ (C₁ + C₂) * 2 ^ B * (1 + x / (1 + |t|)) ^ (-B) := by
          rw [mul_assoc (C₁ + C₂)]
          gcongr; linarith

end ZetaGap.Paper1
