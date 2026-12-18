/-
  ZetaGap/Paper1/KernelDefs.lean -- the kernels of Section 3 of paper 1
  (milestone M4b): V_±, W_±, Ŵ_±, W, Ŵ (lines 491-499) and Lemma 3.2 (lines
  515-527): absolute convergence on every line Re s = c' > 0, independence of
  c', the bound |V_±(r)| ≤ 𝒜_±(c')(2πr)^{−c'}, the explicit bounds (eq:Vbounds),
  continuity of V_± on (0,∞), the Mellin convergence ∫_0^∞|W_±(r)|r^{x−1}dr < ∞
  for x > 0, and the analyticity of Ŵ_± on Re z > 0 (Theorem 3.5(i)). Also the
  conjugation relations V_− = conj V_+, W_− = conj W_+, Ŵ_−(z) = conj Ŵ_+(z̄)
  of lines 501-504.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.

  Conventions. The sign ± is a real parameter ε with |ε| = 1 (ε = 1 is "+",
  ε = −1 is "−"): the phase e^{∓πis/2} of V_± is exp(−επis/2), and e(±r) is
  exp(2πiεr). (2πi)^{-1}∫_{(c')} f(s) ds is `lineInt f c'` (ContourStatement).
  The power (2πr)^{−s} is written exp(−s·log(2πr)) with the real logarithm, so
  that it is entire in s and continuous in r > 0 without the junk value of
  `cpow` at r = 0 (`Vker_eq_cpow` identifies it with the `cpow` for r > 0).
  V_± is defined by the integral on Re s = 1/2 (`V`), and Lemma 3.2's
  "its value does not depend on c'" is `V_eq_lineInt`: V_±(r) =
  lineInt (Vker …) c' for every c' > 0. The Mellin transform Ŵ_± is Mathlib's
  `mellin`, ∫_0^∞ r^{z−1} W_±(r) dr.

  Hypotheses. The section's standing hypothesis "σ admissible for T" is used
  only where the paper uses it (the explicit constants of (eq:Vbounds), through
  Lemma 2.3(d),(f)); the structural statements need 0 < σ ≤ 1 and T > 0.
-/
import ZetaGap.Paper1.KernelGamma
import ZetaGap.Paper1.WeightVertical
import ZetaGap.Paper1.ContourStatement
import ZetaGap.Paper1.ContourMajorant
import ZetaGap.Paper1.ContourLines
import ZetaGap.Paper1.WeightTail
import ZetaGap.Paper1.Section6Compare

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Definitions (lines 491-499) -/

/-- The integrand of V_ε(r): Γ(s) e^{−επis/2} (2πr)^{−s} w̃(s), with
    (2πr)^{−s} = exp(−s log(2πr)). -/
noncomputable def Vker (σ T ε r : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma s * Complex.exp (((-ε : ℝ) : ℂ) * Real.pi * I * s / 2) *
    Complex.exp (-s * (Real.log (2 * Real.pi * r) : ℂ)) * wtilde σ T s

/-- V_ε(r) := (2πi)^{-1} ∫_{(1/2)} Γ(s) e^{−επis/2} (2πr)^{−s} w̃(s) ds (line 494-495,
    with c' = 1/2; `V_eq_lineInt` gives the other lines). -/
noncomputable def V (σ T ε r : ℝ) : ℂ := lineInt (Vker σ T ε r) (1 / 2)

/-- W_ε(r) := e(εr) V_ε(r) (line 495). -/
noncomputable def W (σ T ε r : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * ε * r) * V σ T ε r

/-- Ŵ_ε(z) := ∫_0^∞ W_ε(r) r^{z−1} dr (line 498), Mathlib's Mellin transform. -/
noncomputable def What (σ T ε : ℝ) (z : ℂ) : ℂ := mellin (W σ T ε) z

/-- W := W_+ + W_− (line 499). -/
noncomputable def Wsum (σ T r : ℝ) : ℂ := W σ T 1 r + W σ T (-1) r

/-- Ŵ := Ŵ_+ + Ŵ_− (line 499). -/
noncomputable def Whatsum (σ T : ℝ) (z : ℂ) : ℂ := What σ T 1 z + What σ T (-1) z

/-- 𝒜_ε(c') := (2π)^{-1} ∫ |Γ(c'+iτ)| e^{επτ/2} |w̃(c'+iτ)| dτ (line 519-520). -/
noncomputable def Acal (σ T ε c' : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖Complex.Gamma ((c' : ℂ) + (τ : ℂ) * I) *
    Complex.exp (((-ε : ℝ) : ℂ) * Real.pi * I * ((c' : ℂ) + (τ : ℂ) * I) / 2)‖ *
    ‖wtilde σ T ((c' : ℂ) + (τ : ℂ) * I)‖

/-- The constant of the line bound: √2 Γ(c') 2^{n+1} (1+2|c'−1/2|)^4 e^{(c'−1/2)²/σ²}. -/
noncomputable def Vbd (σ : ℝ) (n : ℕ) (c' : ℝ) : ℝ :=
  Real.sqrt 2 * Real.Gamma c' * 2 ^ (n + 1) * (1 + 2 * |c' - 1 / 2|) ^ 4 *
    Real.exp ((c' - 1 / 2) ^ 2 / σ ^ 2)

theorem Vbd_nonneg {σ : ℝ} (n : ℕ) {c' : ℝ} (hc : 0 < c') : 0 ≤ Vbd σ n c' := by
  unfold Vbd
  have := Real.Gamma_pos_of_pos hc
  positivity

theorem What_eq (σ T ε : ℝ) (z : ℂ) :
    What σ T ε z = ∫ r : ℝ in Ioi 0, (r : ℂ) ^ (z - 1) * W σ T ε r := by
  unfold What mellin; simp only [smul_eq_mul]

/-- (2πr)^{−s} as a `cpow`, for r > 0. -/
theorem Vker_eq_cpow (σ T ε : ℝ) {r : ℝ} (hr : 0 < r) (s : ℂ) :
    Vker σ T ε r s = Complex.Gamma s * Complex.exp (((-ε : ℝ) : ℂ) * Real.pi * I * s / 2) *
      ((2 * Real.pi * r : ℝ) : ℂ) ^ (-s) * wtilde σ T s := by
  unfold Vker
  congr 2
  have hpos : (0 : ℝ) < 2 * Real.pi * r := by positivity
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.ofReal_log hpos.le]
  congr 1; ring

/-! ## The bound on a vertical line -/

/-- ‖exp(−s log p)‖ = p^{−Re s} for p > 0. -/
theorem norm_exp_neg_mul_log {p : ℝ} (hp : 0 < p) (s : ℂ) :
    ‖Complex.exp (-s * (Real.log p : ℂ))‖ = p ^ (-s.re) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos hp]
  congr 1
  simp [Complex.mul_re]
  ring

/-- (1+2|τ|)^k ≤ 2^k (1+|τ|)^k. -/
theorem one_add_two_abs_pow_le (τ : ℝ) (k : ℕ) :
    (1 + 2 * |τ|) ^ k ≤ 2 ^ k * (1 + |τ|) ^ k := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg τ]) k

/-- **The line bound** (lines 530-533, 577-580): for 0 < σ, T > 0, 0 < c' ≤ 3/2 + n,
    |ε| = 1, r > 0 and real τ,
    ‖Vker(c'+iτ)‖ ≤ (2πr)^{−c'} · Vbd σ n c' · (1+|τ|)^{n+1} w(τ). -/
theorem norm_Vker_line_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (n : ℕ) {c' : ℝ} (hc : 0 < c')
    (hcn : c' ≤ 3 / 2 + n) {ε : ℝ} (hε : |ε| = 1) {r : ℝ} (hr : 0 < r) (τ : ℝ) :
    ‖Vker σ T ε r ((c' : ℂ) + (τ : ℂ) * I)‖ ≤
      (2 * Real.pi * r) ^ (-c') * Vbd σ n c' * ((1 + |τ|) ^ (n + 1) * wR σ T τ) := by
  unfold Vker
  rw [norm_mul, norm_mul, norm_exp_neg_mul_log (by positivity)]
  have hre : ((c' : ℂ) + (τ : ℂ) * I).re = c' := by simp
  rw [hre]
  have h1 := norm_Gamma_mul_phase_le n hc hcn (ε := -ε) (by rw [abs_neg, hε]) τ
  have h2 := norm_wtilde_le_wR hσ hT.le c' τ
  have h3 := one_add_two_abs_pow_le τ (n + 1)
  have hG := Real.Gamma_pos_of_pos hc
  have hw := wR_nonneg hσ hT τ
  have hp : 0 ≤ (2 * Real.pi * r) ^ (-c') := by positivity
  have h1' : ‖Complex.Gamma ((c' : ℂ) + (τ : ℂ) * I) *
      Complex.exp (((-ε : ℝ) : ℂ) * Real.pi * I * ((c' : ℂ) + (τ : ℂ) * I) / 2)‖ ≤
      Real.sqrt 2 * Real.Gamma c' * (2 ^ (n + 1) * (1 + |τ|) ^ (n + 1)) :=
    h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  calc ‖Complex.Gamma ((c' : ℂ) + (τ : ℂ) * I) *
        Complex.exp (((-ε : ℝ) : ℂ) * Real.pi * I * ((c' : ℂ) + (τ : ℂ) * I) / 2)‖ *
        (2 * Real.pi * r) ^ (-c') * ‖wtilde σ T ((c' : ℂ) + (τ : ℂ) * I)‖
      ≤ (Real.sqrt 2 * Real.Gamma c' * (2 ^ (n + 1) * (1 + |τ|) ^ (n + 1))) *
        (2 * Real.pi * r) ^ (-c') *
        ((1 + 2 * |c' - 1 / 2|) ^ 4 * Real.exp ((c' - 1 / 2) ^ 2 / σ ^ 2) * wR σ T τ) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1' hp) h2 (norm_nonneg _) (by positivity)
    _ = (2 * Real.pi * r) ^ (-c') * Vbd σ n c' * ((1 + |τ|) ^ (n + 1) * wR σ T τ) := by
        unfold Vbd; ring

/-- The integrand of V_ε(r) is continuous on every vertical line Re s = c' > 0. -/
theorem continuous_Vker_line {σ : ℝ} (hσ : 0 < σ) (T ε r : ℝ) {c' : ℝ} (hc : 0 < c') :
    Continuous fun τ : ℝ => Vker σ T ε r ((c' : ℂ) + (τ : ℂ) * I) := by
  have hG : Continuous fun τ : ℝ => Complex.Gamma ((c' : ℂ) + (τ : ℂ) * I) := by
    rw [continuous_iff_continuousAt]
    intro τ
    refine (Complex.differentiableAt_Gamma _ ?_).continuousAt.comp (by fun_prop)
    intro m h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  unfold Vker
  exact ((hG.mul (by fun_prop)).mul (by fun_prop)).mul
    ((differentiable_wtilde hσ T).continuous.comp (by fun_prop))

/-- **Lemma 3.2, absolute convergence** (line 516-517): for every c' > 0 the integral
    defining V_ε(r) on Re s = c' converges absolutely. -/
theorem integrable_Vker_line {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {c' : ℝ}
    (hc : 0 < c') {ε : ℝ} (hε : |ε| = 1) {r : ℝ} (hr : 0 < r) :
    Integrable fun τ : ℝ => Vker σ T ε r ((c' : ℂ) + (τ : ℂ) * I) := by
  have hcn : c' ≤ 3 / 2 + ⌈c'⌉₊ := by linarith [Nat.le_ceil c']
  exact integrable_line_of_le (continuous_Vker_line hσ0 T ε r hc)
    ((integrable_moment hσ0 hσ1 hT (⌈c'⌉₊ + 1)).const_mul
      ((2 * Real.pi * r) ^ (-c') * Vbd σ ⌈c'⌉₊ c'))
    (fun τ => norm_Vker_line_le hσ0 hT ⌈c'⌉₊ hc hcn hε hr τ)

/-! ## The majorant tends to zero -/

/-- (1+|τ|)^j w(τ) → 0 as τ → +∞ (from Lemma 2.3(b)). -/
theorem tendsto_moment_atTop {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (j : ℕ) :
    Tendsto (fun τ : ℝ => (1 + |τ|) ^ j * wR σ T τ) atTop (𝓝 0) := by
  set K : ℝ := 8 * tailC (4 + j) * (1 + T) ^ (4 + j) * Real.exp (-1 / (2 * σ ^ 2)) with hK
  have hg : Tendsto (fun τ : ℝ => K * Real.exp (-((τ - T) ^ 2) / (4 * σ ^ 2))) atTop (𝓝 0) := by
    have h := (tendsto_gauss4_atTop hσ0).comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
    have h' : (fun τ : ℝ => Real.exp (-((τ - T) ^ 2) / (4 * σ ^ 2))) =
        (fun y : ℝ => Real.exp (-y ^ 2 / (4 * σ ^ 2))) ∘ (fun τ => id τ + -T) := by
      funext τ; simp [sub_eq_add_neg]
    have h2 : Tendsto (fun τ : ℝ => Real.exp (-((τ - T) ^ 2) / (4 * σ ^ 2))) atTop (𝓝 0) := by
      rw [h']; exact h
    simpa using h2.const_mul K
  refine squeeze_zero' ?_ ?_ hg
  · exact Eventually.of_forall fun τ => by
      have := wR_nonneg hσ0 hT τ; positivity
  · filter_upwards [eventually_ge_atTop (T + 1)] with τ hτ
    have hτ0 : 0 ≤ τ := by linarith
    have h := moment_pointwise_le hσ0 hσ1 hT (τ := τ) (by rw [abs_of_nonneg hτ0]; exact hτ) j
    rw [hK]
    rw [abs_of_nonneg hτ0] at h ⊢
    exact h

/-- (1+|τ|)^j w(τ) → 0 as τ → −∞ (w is even). -/
theorem tendsto_moment_atBot {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (j : ℕ) :
    Tendsto (fun τ : ℝ => (1 + |τ|) ^ j * wR σ T τ) atBot (𝓝 0) := by
  have h := (tendsto_moment_atTop hσ0 hσ1 hT j).comp tendsto_neg_atBot_atTop
  have h' : ((fun τ : ℝ => (1 + |τ|) ^ j * wR σ T τ) ∘ fun τ : ℝ => -τ) =
      fun τ : ℝ => (1 + |τ|) ^ j * wR σ T τ := by
    funext τ; simp [wR_even]
  rwa [h'] at h

/-! ## Independence of the line (Lemma 3.2, line 517; proof lines 533-536) -/

/-- The integrand of V_ε(r) is holomorphic on Re s > 0. -/
theorem differentiableOn_Vker {σ : ℝ} (hσ : 0 < σ) (T ε r : ℝ) :
    DifferentiableOn ℂ (Vker σ T ε r) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  apply DifferentiableAt.differentiableWithinAt
  have hG : DifferentiableAt ℂ Complex.Gamma s := by
    apply Complex.differentiableAt_Gamma
    intro m h
    rw [h] at hs'
    simp at hs'
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  unfold Vker
  exact ((hG.mul (by fun_prop)).mul (by fun_prop)).mul (differentiable_wtilde hσ T s)

/-- p^{−x} ≤ p^{−a} + p^{−b} for p > 0 and a ≤ x ≤ b. -/
theorem rpow_neg_le_add {p a b x : ℝ} (hp : 0 < p) (hax : a ≤ x) (hxb : x ≤ b) :
    p ^ (-x) ≤ p ^ (-a) + p ^ (-b) := by
  have h1 : 0 < p ^ (-a) := Real.rpow_pos_of_pos hp _
  have h2 : 0 < p ^ (-b) := Real.rpow_pos_of_pos hp _
  rcases le_or_gt 1 p with hp1 | hp1
  · have : p ^ (-x) ≤ p ^ (-a) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    linarith
  · have : p ^ (-x) ≤ p ^ (-b) := Real.rpow_le_rpow_of_exponent_ge hp hp1.le (by linarith)
    linarith

/-- The line integrals of the V-integrand on Re s = a and Re s = b agree, 0 < a ≤ b. -/
theorem Vker_line_integral_eq {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) {r : ℝ} (hr : 0 < r) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y : ℝ, Vker σ T ε r ((a : ℂ) + (y : ℂ) * I) = ∫ y : ℝ, Vker σ T ε r ((b : ℂ) + (y : ℂ) * I) := by
  set n : ℕ := ⌈b⌉₊ with hn
  set p : ℝ := 2 * Real.pi * r with hp
  have hp0 : 0 < p := by positivity
  -- Γ is bounded on [a, b]
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) (f := Real.Gamma)
    (fun x hx => (Real.differentiableAt_Gamma fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := hx.1; intro h; linarith).continuousAt.continuousWithinAt)
  set G' : ℝ := max G 0 with hG'
  have hG'0 : 0 ≤ G' := le_max_right _ _
  set C : ℝ := (p ^ (-a) + p ^ (-b)) *
    (Real.sqrt 2 * G' * 2 ^ (n + 1) * (3 + 2 * b) ^ 4 * Real.exp ((b + 1) ^ 2 / σ ^ 2)) with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  -- the uniform bound on the strip
  have hB : ∀ x y : ℝ, a ≤ x → x ≤ b →
      ‖Vker σ T ε r ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * ((1 + |y|) ^ (n + 1) * wR σ T y) := by
    intro x y hax hxb
    have hx0 : 0 < x := by linarith
    have hxn : x ≤ 3 / 2 + n := by linarith [Nat.le_ceil b]
    refine (norm_Vker_line_le hσ0 hT n hx0 hxn hε hr y).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity [wR_nonneg hσ0 hT y])
    have hΓ : Real.Gamma x ≤ G' := by
      have := hG x ⟨hax, hxb⟩
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    have hΓ0 : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
    have habs : |x - 1 / 2| ≤ b + 1 := by
      rw [abs_le]; constructor <;> linarith
    have h4 : (1 + 2 * |x - 1 / 2|) ^ 4 ≤ (3 + 2 * b) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hexp : Real.exp ((x - 1 / 2) ^ 2 / σ ^ 2) ≤ Real.exp ((b + 1) ^ 2 / σ ^ 2) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := sq_le_sq' (by linarith [habs, abs_nonneg (x - 1/2)]) (le_of_abs_le habs)
      nlinarith [abs_le.mp habs]
    have hpx := rpow_neg_le_add hp0 hax hxb
    have hVbd : Vbd σ n x ≤
        Real.sqrt 2 * G' * 2 ^ (n + 1) * (3 + 2 * b) ^ 4 * Real.exp ((b + 1) ^ 2 / σ ^ 2) := by
      unfold Vbd
      gcongr
    rw [hC]
    exact mul_le_mul hpx hVbd (Vbd_nonneg n hx0) (by positivity)
  have hBint : Integrable fun y : ℝ => C * ((1 + |y|) ^ (n + 1) * wR σ T y) :=
    (integrable_moment hσ0 hσ1 hT (n + 1)).const_mul C
  have hBtop : Tendsto (fun y : ℝ => C * ((1 + |y|) ^ (n + 1) * wR σ T y)) atTop (𝓝 0) := by
    simpa using (tendsto_moment_atTop hσ0 hσ1 hT (n + 1)).const_mul C
  have hBbot : Tendsto (fun y : ℝ => C * ((1 + |y|) ^ (n + 1) * wR σ T y)) atBot (𝓝 0) := by
    simpa using (tendsto_moment_atBot hσ0 hσ1 hT (n + 1)).const_mul C
  exact lineIntegral_shift hab (differentiableOn_Vker hσ0 T ε r)
    (fun s h1 _ => by show 0 < s.re; linarith) hB hBint hBtop hBbot

/-- **Lemma 3.2, independence of c'** (line 517): for every c' > 0,
    V_ε(r) = (2πi)^{-1} ∫_{(c')} Γ(s) e^{−επis/2} (2πr)^{−s} w̃(s) ds. -/
theorem V_eq_lineInt {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {r : ℝ} (hr : 0 < r) {c' : ℝ} (hc : 0 < c') :
    V σ T ε r = lineInt (Vker σ T ε r) c' := by
  unfold V lineInt
  congr 1
  rcases le_or_gt c' (1 / 2) with h | h
  · exact (Vker_line_integral_eq hσ0 hσ1 hT hε hr hc h).symm
  · exact Vker_line_integral_eq hσ0 hσ1 hT hε hr (by norm_num) h.le

/-! ## The bound |V_±(r)| ≤ 𝒜_±(c')(2πr)^{−c'} (Lemma 3.2, lines 518-520) -/

/-- The integrand of 𝒜_ε(c') is integrable (𝒜_ε(c') < ∞). -/
theorem integrable_Acal_integrand {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {c' : ℝ}
    (hc : 0 < c') {ε : ℝ} (hε : |ε| = 1) :
    Integrable fun τ : ℝ => ‖Complex.Gamma ((c' : ℂ) + (τ : ℂ) * I) *
      Complex.exp (((-ε : ℝ) : ℂ) * Real.pi * I * ((c' : ℂ) + (τ : ℂ) * I) / 2)‖ *
      ‖wtilde σ T ((c' : ℂ) + (τ : ℂ) * I)‖ := by
  -- the integrand is ‖Vker‖ at r = 1/(2π), where (2πr)^{−s} = 1
  have hr : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  have h := (integrable_Vker_line hσ0 hσ1 hT hc hε hr).norm
  refine h.congr (Eventually.of_forall fun τ => ?_)
  simp only
  unfold Vker
  rw [norm_mul, norm_mul, norm_exp_neg_mul_log (by positivity)]
  rw [show 2 * Real.pi * (2 * Real.pi)⁻¹ = 1 by field_simp, Real.one_rpow, mul_one]

/-- 𝒜_ε(c') ≥ 0. -/
theorem Acal_nonneg (σ T ε c' : ℝ) : 0 ≤ Acal σ T ε c' := by
  unfold Acal
  apply mul_nonneg (by positivity)
  exact integral_nonneg fun τ => by positivity

/-- **Lemma 3.2, the bound** (line 518-520): |V_ε(r)| ≤ 𝒜_ε(c')(2πr)^{−c'} for c' > 0, r > 0. -/
theorem norm_V_le_Acal {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {r : ℝ} (hr : 0 < r) {c' : ℝ} (hc : 0 < c') :
    ‖V σ T ε r‖ ≤ Acal σ T ε c' * (2 * Real.pi * r) ^ (-c') := by
  rw [V_eq_lineInt hσ0 hσ1 hT hε hr hc]
  unfold lineInt Acal
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← integral_mul_const]
  congr 1
  funext τ
  unfold Vker
  rw [norm_mul, norm_mul, norm_exp_neg_mul_log (by positivity)]
  have hre : ((c' : ℂ) + (τ : ℂ) * I).re = c' := by simp
  rw [hre]
  ring

/-! ## The explicit bounds (eq:Vbounds), lines 521-524 -/

/-- The kernel factor on Re s = 1/2 has modulus ≤ (2π)^{1/2}. -/
theorem norm_Gamma_half_mul_phase_le {ε : ℝ} (hε : |ε| = 1) (τ : ℝ) :
    ‖Complex.Gamma (1 / 2 + (τ : ℂ) * I) *
        Complex.exp ((ε : ℂ) * Real.pi * I * (1 / 2 + (τ : ℂ) * I) / 2)‖ ≤
      Real.sqrt (2 * Real.pi) := by
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact norm_Gamma_half_mul_phase_sq_le hε τ

/-- w(t) = wR(t) as a complex number, for real t. -/
theorem w_eq_wR_ofReal (σ T t : ℝ) : w σ T (t : ℂ) = ((wR σ T t : ℝ) : ℂ) := by
  rw [w_ofReal, wR_eq]

/-- 𝒜_ε(1/2) ≤ (2π)^{-1/2} ∫ w (line 537-539). -/
theorem Acal_half_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1) :
    Acal σ T ε (1 / 2) ≤ (∫ τ : ℝ, wR σ T τ) / Real.sqrt (2 * Real.pi) := by
  unfold Acal
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hint := integrable_Acal_integrand hσ0 hσ1 hT (c' := 1 / 2) (by norm_num) hε
  have hw := integrable_wR hσ0 hσ1 hT
  have hmono : ∫ τ : ℝ, ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) *
      Complex.exp (((-ε : ℝ) : ℂ) * Real.pi * I * (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) / 2)‖ *
      ‖wtilde σ T (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤
      ∫ τ : ℝ, Real.sqrt (2 * Real.pi) * wR σ T τ := by
    apply integral_mono hint (hw.const_mul _)
    intro τ
    simp only
    have h1 := norm_Gamma_half_mul_phase_le (ε := -ε) (by rw [abs_neg, hε]) τ
    have h2 : ‖wtilde σ T (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ = wR σ T τ := by
      rw [show (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) = 1 / 2 + (τ : ℂ) * I by push_cast; ring,
        wtilde_half, w_eq_wR_ofReal]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wR_nonneg hσ0 hT τ)]
    rw [h2]
    apply mul_le_mul_of_nonneg_right _ (wR_nonneg hσ0 hT τ)
    rw [show (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) = 1 / 2 + (τ : ℂ) * I by push_cast; ring]
    exact h1
  rw [integral_const_mul] at hmono
  have hπ : (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi) = 1 / Real.sqrt (2 * Real.pi) := by
    have h2 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    field_simp
    nlinarith [h2]
  calc (2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) *
        Complex.exp (((-ε : ℝ) : ℂ) * Real.pi * I * (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) / 2)‖ *
        ‖wtilde σ T (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖
      ≤ (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi) * ∫ τ : ℝ, wR σ T τ) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (∫ τ : ℝ, wR σ T τ) / Real.sqrt (2 * Real.pi) := by
        rw [← mul_assoc, hπ]; ring

/-- **(eq:Vbounds), first bound** (line 522, with the implied constant 3/√(2π)): for σ
    admissible for T, |ε| = 1 and r > 0, |V_ε(r)| ≤ (3/√(2π)) T (2πr)^{−1/2}. -/
theorem norm_V_le_half {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) {ε : ℝ}
    (hε : |ε| = 1) {r : ℝ} (hr : 0 < r) :
    ‖V σ T ε r‖ ≤ 3 / Real.sqrt (2 * Real.pi) * T * (2 * Real.pi * r) ^ (-(1 / 2 : ℝ)) := by
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  refine (norm_V_le_Acal hσ0 hσ1 hT hε hr (c' := 1 / 2) (by norm_num)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (Acal_half_le hσ0 hσ1 hT hε).trans ?_
  rw [div_le_iff₀ hsq]
  have := integral_wR_le_of_admissible hσ0 hT hadm
  calc ∫ τ : ℝ, wR σ T τ ≤ 3 * T := this
    _ = 3 / Real.sqrt (2 * Real.pi) * T * Real.sqrt (2 * Real.pi) := by field_simp

/-- The kernel factor on Re s = 3/2: ‖Γ(3/2+iτ) e^{…}‖ ≤ (1+|τ|)√(2π) (line 540-541). -/
theorem norm_Gamma_three_halves_mul_phase_le {ε : ℝ} (hε : |ε| = 1) (τ : ℝ) :
    ‖Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) *
        Complex.exp ((ε : ℂ) * Real.pi * I * (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) / 2)‖ ≤
      (1 + |τ|) * Real.sqrt (2 * Real.pi) := by
  rw [show (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) = 3 / 2 + (τ : ℂ) * I by push_cast; ring,
    Gamma_three_halves_add, norm_mul, norm_mul, norm_exp_phase]
  have h := norm_Gamma_half_mul_phase_le hε τ
  rw [norm_mul, norm_exp_phase] at h
  have him1 : (3 / 2 + (τ : ℂ) * I).im = τ := by simp
  have him2 : (1 / 2 + (τ : ℂ) * I).im = τ := by simp
  rw [him1]; rw [him2] at h
  have hn : ‖(1 / 2 + (τ : ℂ) * I)‖ ≤ 1 + |τ| := by
    calc ‖(1 / 2 + (τ : ℂ) * I)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(τ : ℂ) * I‖ := norm_add_le _ _
      _ = 1 / 2 + |τ| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
      _ ≤ 1 + |τ| := by linarith
  calc ‖(1 / 2 + (τ : ℂ) * I)‖ * ‖Complex.Gamma (1 / 2 + (τ : ℂ) * I)‖ *
        Real.exp (-(ε * Real.pi * τ) / 2)
      = ‖(1 / 2 + (τ : ℂ) * I)‖ * (‖Complex.Gamma (1 / 2 + (τ : ℂ) * I)‖ *
        Real.exp (-(ε * Real.pi * τ) / 2)) := by ring
    _ ≤ (1 + |τ|) * Real.sqrt (2 * Real.pi) :=
        mul_le_mul hn h (by positivity) (by positivity)

/-- 𝒜_ε(3/2) ≤ 81 e^{1/σ²} (2π)^{-1/2} ∫ (1+|τ|) w(τ) dτ (line 540-543). -/
theorem Acal_three_halves_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) :
    Acal σ T ε (3 / 2) ≤
      81 * Real.exp (1 / σ ^ 2) / Real.sqrt (2 * Real.pi) * ∫ τ : ℝ, (1 + |τ|) ^ 1 * wR σ T τ := by
  unfold Acal
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hint := integrable_Acal_integrand hσ0 hσ1 hT (c' := 3 / 2) (by norm_num) hε
  have hw := integrable_moment hσ0 hσ1 hT 1
  set D : ℝ := 81 * Real.exp (1 / σ ^ 2) * Real.sqrt (2 * Real.pi) with hD
  have hmono : ∫ τ : ℝ, ‖Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) *
      Complex.exp (((-ε : ℝ) : ℂ) * Real.pi * I * (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) / 2)‖ *
      ‖wtilde σ T (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤
      ∫ τ : ℝ, D * ((1 + |τ|) ^ 1 * wR σ T τ) := by
    apply integral_mono hint (hw.const_mul _)
    intro τ
    simp only
    have h1 := norm_Gamma_three_halves_mul_phase_le (ε := -ε) (by rw [abs_neg, hε]) τ
    have h2 := norm_wtilde_le_wR hσ0 hT.le (3 / 2) τ
    rw [show |(3 / 2 : ℝ) - 1 / 2| = 1 by norm_num, show ((3 / 2 : ℝ) - 1 / 2) ^ 2 = 1 by norm_num]
      at h2
    have hw0 := wR_nonneg hσ0 hT τ
    calc ‖Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) *
          Complex.exp (((-ε : ℝ) : ℂ) * Real.pi * I * (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) / 2)‖ *
          ‖wtilde σ T (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖
        ≤ ((1 + |τ|) * Real.sqrt (2 * Real.pi)) *
          ((1 + 2 * 1) ^ 4 * Real.exp (1 / σ ^ 2) * wR σ T τ) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = D * ((1 + |τ|) ^ 1 * wR σ T τ) := by rw [hD]; ring
  rw [integral_const_mul] at hmono
  have hπ : (2 * Real.pi)⁻¹ * D = 81 * Real.exp (1 / σ ^ 2) / Real.sqrt (2 * Real.pi) := by
    have h2 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    rw [hD]
    field_simp
    nlinarith [h2]
  calc (2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) *
        Complex.exp (((-ε : ℝ) : ℂ) * Real.pi * I * (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) / 2)‖ *
        ‖wtilde σ T (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖
      ≤ (2 * Real.pi)⁻¹ * (D * ∫ τ : ℝ, (1 + |τ|) ^ 1 * wR σ T τ) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 81 * Real.exp (1 / σ ^ 2) / Real.sqrt (2 * Real.pi) * ∫ τ : ℝ, (1 + |τ|) ^ 1 * wR σ T τ := by
        rw [← mul_assoc, hπ]

/-- The implied constant of the second bound of (eq:Vbounds): 81·(6 + 32√π·tailC 5)/√(2π),
    from Lemma 2.3(f) in the form `moment_le_of_admissible` with j = 1. -/
noncomputable def VC2 : ℝ := 81 * (3 * 2 + 32 * Real.sqrt Real.pi * tailC 5) / Real.sqrt (2 * Real.pi)

/-- **(eq:Vbounds), second bound** (line 523): for σ admissible for T, |ε| = 1 and r > 0,
    |V_ε(r)| ≤ VC2 · e^{1/σ²} (1+T) T (2πr)^{−3/2}. -/
theorem norm_V_le_three_halves {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    {ε : ℝ} (hε : |ε| = 1) {r : ℝ} (hr : 0 < r) :
    ‖V σ T ε r‖ ≤
      VC2 * Real.exp (1 / σ ^ 2) * (1 + T) * T * (2 * Real.pi * r) ^ (-(3 / 2 : ℝ)) := by
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  refine (norm_V_le_Acal hσ0 hσ1 hT hε hr (c' := 3 / 2) (by norm_num)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (Acal_three_halves_le hσ0 hσ1 hT hε).trans ?_
  have hm := moment_le_of_admissible hσ0 hT hadm 1
  have hC : 0 ≤ 81 * Real.exp (1 / σ ^ 2) / Real.sqrt (2 * Real.pi) := by positivity
  calc 81 * Real.exp (1 / σ ^ 2) / Real.sqrt (2 * Real.pi) * ∫ τ : ℝ, (1 + |τ|) ^ 1 * wR σ T τ
      ≤ 81 * Real.exp (1 / σ ^ 2) / Real.sqrt (2 * Real.pi) *
          ((3 * 2 ^ 1 + 32 * Real.sqrt Real.pi * tailC (4 + 1)) * (1 + T) ^ 1 * T) :=
        mul_le_mul_of_nonneg_left hm hC
    _ = VC2 * Real.exp (1 / σ ^ 2) * (1 + T) * T := by
        unfold VC2; norm_num; ring

/-! ## Continuity of V_± on (0, ∞) (Lemma 3.2, line 517-518) -/

/-- (2πr)^{−1/2} ≤ (πr₀)^{−1/2} for r ≥ r₀/2 > 0. -/
theorem rpow_neg_half_le {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ / 2 ≤ r) :
    (2 * Real.pi * r) ^ (-(1 / 2 : ℝ)) ≤ (Real.pi * r₀) ^ (-(1 / 2 : ℝ)) := by
  have h1 : 0 < Real.pi * r₀ := by positivity
  have h2 : Real.pi * r₀ ≤ 2 * Real.pi * r := by nlinarith [Real.pi_pos]
  rw [Real.rpow_neg (by linarith), Real.rpow_neg h1.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_le_rpow h1.le h2 (by norm_num))

/-- r ↦ Vker(r)(s) is continuous at every r₀ > 0, for fixed s. -/
theorem continuousAt_Vker_r (σ T ε : ℝ) (s : ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContinuousAt (fun r : ℝ => Vker σ T ε r s) r₀ := by
  unfold Vker
  have hlog : ContinuousAt (fun r : ℝ => (Real.log (2 * Real.pi * r) : ℂ)) r₀ := by
    apply Complex.continuous_ofReal.continuousAt.comp
    exact (Real.continuousAt_log (by positivity)).comp (by fun_prop)
  have hexp : ContinuousAt (fun r : ℝ => Complex.exp (-s * (Real.log (2 * Real.pi * r) : ℂ))) r₀ :=
    Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog)
  exact (continuousAt_const.mul hexp).mul continuousAt_const

/-- **Lemma 3.2, continuity** (line 517-518): V_ε is continuous on (0, ∞). -/
theorem continuousOn_V {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) : ContinuousOn (V σ T ε) (Ioi 0) := by
  intro r₀ hr₀
  have hr₀ : 0 < r₀ := hr₀
  apply ContinuousAt.continuousWithinAt
  unfold V lineInt
  apply ContinuousAt.mul continuousAt_const
  apply continuousAt_of_dominated (bound := fun τ =>
    (Real.pi * r₀) ^ (-(1 / 2 : ℝ)) * Vbd σ 0 (1 / 2) * ((1 + |τ|) ^ (0 + 1) * wR σ T τ))
  · exact Eventually.of_forall fun r =>
      (continuous_Vker_line hσ0 T ε r (c' := 1 / 2) (by norm_num)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith : r₀ / 2 < r₀) (by linarith : r₀ < 2 * r₀)]
      with r hr
    refine Eventually.of_forall fun τ => ?_
    have hr0 : 0 < r := by linarith [hr.1]
    have h := norm_Vker_line_le hσ0 hT 0 (c' := 1 / 2) (by norm_num) (by norm_num) hε hr0 τ
    refine h.trans ?_
    have hw := wR_nonneg hσ0 hT τ
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hw)
    apply mul_le_mul_of_nonneg_right _ (Vbd_nonneg 0 (by norm_num))
    exact rpow_neg_half_le hr₀ hr.1
  · exact (integrable_moment hσ0 hσ1 hT (0 + 1)).const_mul _
  · exact Eventually.of_forall fun τ => continuousAt_Vker_r σ T ε _ hr₀

/-- W_ε is continuous on (0, ∞). -/
theorem continuousOn_W {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) : ContinuousOn (W σ T ε) (Ioi 0) := by
  unfold W
  exact (Continuous.continuousOn (by fun_prop)).mul (continuousOn_V hσ0 hσ1 hT hε)

/-! ## The Mellin transform: convergence and analyticity (Lemma 3.2, lines 525-526;
     Theorem 3.5(i)) -/

/-- |W_ε(r)| = |V_ε(r)|. -/
theorem norm_W (σ T ε r : ℝ) : ‖W σ T ε r‖ = ‖V σ T ε r‖ := by
  unfold W
  rw [norm_mul, Complex.norm_exp]
  have : (2 * Real.pi * I * ε * r : ℂ).re = 0 := by simp
  rw [this, Real.exp_zero, one_mul]

/-- |W_ε(r)| ≤ 𝒜_ε(c')(2π)^{−c'} r^{−c'} for c' > 0, r > 0. -/
theorem norm_W_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {r : ℝ} (hr : 0 < r) {c' : ℝ} (hc : 0 < c') :
    ‖W σ T ε r‖ ≤ Acal σ T ε c' * (2 * Real.pi) ^ (-c') * r ^ (-c') := by
  rw [norm_W, mul_assoc, ← Real.mul_rpow (by positivity) hr.le]
  exact norm_V_le_Acal hσ0 hσ1 hT hε hr hc

/-- W_ε = O(r^{−c'}) as r → ∞, for every c' > 0. -/
theorem W_isBigO_atTop {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {c' : ℝ} (hc : 0 < c') :
    (W σ T ε) =O[atTop] (fun r : ℝ => r ^ (-c')) := by
  apply Asymptotics.IsBigO.of_bound (Acal σ T ε c' * (2 * Real.pi) ^ (-c'))
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  exact norm_W_le hσ0 hσ1 hT hε hr hc

/-- W_ε = O(r^{−c'}) as r → 0⁺, for every c' > 0. -/
theorem W_isBigO_zero {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    {c' : ℝ} (hc : 0 < c') :
    (W σ T ε) =O[𝓝[>] 0] (fun r : ℝ => r ^ (-c')) := by
  apply Asymptotics.IsBigO.of_bound (Acal σ T ε c' * (2 * Real.pi) ^ (-c'))
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  exact norm_W_le hσ0 hσ1 hT hε hr hc

/-- W_ε is locally integrable on (0, ∞). -/
theorem locallyIntegrableOn_W {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) : LocallyIntegrableOn (W σ T ε) (Ioi 0) :=
  (continuousOn_W hσ0 hσ1 hT hε).locallyIntegrableOn measurableSet_Ioi

/-- **Lemma 3.2, Mellin convergence** (line 525-526): ∫_0^∞ |W_ε(r)| r^{x−1} dr < ∞ for
    every x = Re z > 0 (Mathlib's `MellinConvergent`). -/
theorem mellinConvergent_W {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) {z : ℂ} (hz : 0 < z.re) : MellinConvergent (W σ T ε) z :=
  mellinConvergent_of_isBigO_rpow (locallyIntegrableOn_W hσ0 hσ1 hT hε)
    (W_isBigO_atTop hσ0 hσ1 hT hε (c' := z.re + 1) (by linarith)) (by linarith)
    (W_isBigO_zero hσ0 hσ1 hT hε (c' := z.re / 2) (by linarith)) (by linarith)

/-- **Theorem 3.5(i)** (line 629; Lemma 3.2, line 526): Ŵ_ε is analytic on Re z > 0. -/
theorem differentiableAt_What {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (What σ T ε) z :=
  mellin_differentiableAt_of_isBigO_rpow (locallyIntegrableOn_W hσ0 hσ1 hT hε)
    (W_isBigO_atTop hσ0 hσ1 hT hε (c' := z.re + 1) (by linarith)) (by linarith)
    (W_isBigO_zero hσ0 hσ1 hT hε (c' := z.re / 2) (by linarith)) (by linarith)

/-- Ŵ_± are analytic on Re z > 0 (both signs). -/
theorem differentiableOn_What {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) : DifferentiableOn ℂ (What σ T ε) {z : ℂ | 0 < z.re} :=
  fun _ hz => (differentiableAt_What hσ0 hσ1 hT hε hz).differentiableWithinAt

/-- **Theorem 3.5(i) for Ŵ = Ŵ_+ + Ŵ_−**: analytic on Re z > 0. -/
theorem differentiableOn_Whatsum {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    DifferentiableOn ℂ (Whatsum σ T) {z : ℂ | 0 < z.re} := by
  unfold Whatsum
  exact (differentiableOn_What hσ0 hσ1 hT (ε := 1) (by simp)).add
    (differentiableOn_What hσ0 hσ1 hT (ε := -1) (by simp))

/-! ## Conjugation (lines 501-504): V_− = conj V_+, W_− = conj W_+, Ŵ_−(z) = conj Ŵ_+(z̄) -/

/-- Vker_{−ε}(r)(s̄) = conj Vker_ε(r)(s). -/
theorem Vker_neg_conj (σ T ε r : ℝ) (s : ℂ) :
    Vker σ T (-ε) r ((starRingEnd ℂ) s) = (starRingEnd ℂ) (Vker σ T ε r s) := by
  unfold Vker
  rw [map_mul, map_mul, map_mul, ← Complex.Gamma_conj, ← Complex.exp_conj, ← Complex.exp_conj,
    wtilde_conj]
  have e1 : ((-(-ε) : ℝ) : ℂ) * Real.pi * I * (starRingEnd ℂ) s / 2 =
      (starRingEnd ℂ) (((-ε : ℝ) : ℂ) * Real.pi * I * s / 2) := by
    rw [map_div₀, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat]
    push_cast
    ring
  have e2 : -(starRingEnd ℂ) s * (Real.log (2 * Real.pi * r) : ℂ) =
      (starRingEnd ℂ) (-s * (Real.log (2 * Real.pi * r) : ℂ)) := by
    rw [map_mul, map_neg, Complex.conj_ofReal]
  rw [e1, e2]

/-- **Line 502-503**: V_{−ε}(r) = conj V_ε(r). -/
theorem V_neg_eq_conj (σ T ε r : ℝ) : V σ T (-ε) r = (starRingEnd ℂ) (V σ T ε r) := by
  unfold V lineInt
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  rw [← integral_conj]
  have h : ∀ τ : ℝ, (starRingEnd ℂ) (Vker σ T ε r (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)) =
      Vker σ T (-ε) r (((1 / 2 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I) := by
    intro τ
    rw [← Vker_neg_conj]
    congr 1
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [h]
  exact (integral_neg_eq_self (fun τ : ℝ => Vker σ T (-ε) r (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I))
    volume).symm

/-- W_{−ε}(r) = conj W_ε(r) (line 504). -/
theorem W_neg_eq_conj (σ T ε r : ℝ) : W σ T (-ε) r = (starRingEnd ℂ) (W σ T ε r) := by
  unfold W
  rw [map_mul, ← V_neg_eq_conj, ← Complex.exp_conj]
  have e : (2 * Real.pi * I * ((-ε : ℝ) : ℂ) * r : ℂ) =
      (starRingEnd ℂ) (2 * Real.pi * I * (ε : ℂ) * r) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  rw [← e]

/-- conj (r^{w}) = r^{conj w} for r > 0. -/
theorem conj_ofReal_cpow {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (starRingEnd ℂ) ((r : ℂ) ^ w) = (r : ℂ) ^ ((starRingEnd ℂ) w) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hr0, ← Complex.exp_conj,
    map_mul, ← Complex.ofReal_log hr.le, Complex.conj_ofReal]

/-- **Line 503-504**: Ŵ_{−ε}(z) = conj Ŵ_ε(z̄). -/
theorem What_neg_eq_conj (σ T ε : ℝ) (z : ℂ) :
    What σ T (-ε) z = (starRingEnd ℂ) (What σ T ε ((starRingEnd ℂ) z)) := by
  rw [What_eq, What_eq, ← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr : 0 < r := hr
  simp only
  rw [map_mul, ← W_neg_eq_conj, conj_ofReal_cpow hr, map_sub, map_one,
    Complex.conj_conj]

/-- Ŵ(z̄) = conj Ŵ(z) for the sum Ŵ = Ŵ_+ + Ŵ_−; in particular Ŵ is real on the real axis. -/
theorem Whatsum_conj (σ T : ℝ) (z : ℂ) :
    Whatsum σ T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Whatsum σ T z) := by
  unfold Whatsum
  rw [map_add]
  have h1 := What_neg_eq_conj σ T 1 ((starRingEnd ℂ) z)
  have h2 := What_neg_eq_conj σ T (-1) ((starRingEnd ℂ) z)
  rw [Complex.conj_conj] at h1 h2
  rw [neg_neg] at h2
  rw [h1, h2, add_comm]

end ZetaGap.Paper1
