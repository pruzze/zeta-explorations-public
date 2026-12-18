/-
  ZetaGap/Paper1/S5Cont.lean -- Theorem thm:cont of paper 1 (milestone M5e), lines 1816-1866
  of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:

      Assume the Riemann hypothesis. Fix ε > 0 small, and put δ := min(1/2−θ, 1/4) − 3ε.
      Under the standing assumptions, as q → ∞, uniformly in T,
        Σ_{χ≠χ₀} M₁(χ) = −(q−1)𝔪(w)L³(1 + J/θ)(1 + O(log(T+2)/L)) + O(q^{1−δ}),
        Σ_{χ≠χ₀} M₂(χ) = 3(q−1)𝔪(w)L³(1/2 + θI₂ + J/(3θ))(1 + O(log(T+2)/L)) + O(q^{1−δ}).

  The proof follows the paper: Σ_χ M_ν(χ) is one integral against w (each integrand is
  integrable: polynomial growth in t against the Gaussian tails of w, `sum_M1_eq_sct`,
  `sum_M2_eq_sct`); on |t| ≤ T + 1 ≤ q the pointwise asymptotic `cont_pointwise_scp`
  (S5ContPoint.lean) is integrated against w; the complement |t| > T + 1 is bounded by
  lem:trivial and Lemma 2.3(f) (S5ContB.lean). The threshold Q₀ collects: L ≥ 24, σ admissible
  for T (Definition 2.2 with c₂ = 600, from σ → 0 and (1+T)⁴e^{-1/(2σ²)} ≤ 16L^{4A}e^{-1/(2σ²)}
  → 0), the tail factor L⁶(L+7)³(1+T)^14 σ e^{-1/(2σ²)} ≤ 1, T + 1 ≤ q and
  L^{A+(A+1)(1/2+ε)+3} ≤ q^{2ε}. "uniformly in T" is the window T₀ ≤ T ≤ L^A of the
  standing assumptions (`InWindow`), and ε > 0 is arbitrary (for ε ≥ 1/12 the bound is weaker
  than for small ε, but it is still proved).
-/
import ZetaGap.Paper1.S5ContB
import ZetaGap.Paper1.S5ContPoint
import ZetaGap.Paper1.FamilyAverage

open Complex MeasureTheory Filter Topology Set DirichletCharacter Finset

namespace ZetaGap.Paper1

/-! ## The sums over χ of M₁ and M₂ as one integral -/

theorem continuous_M_line_sct (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Continuous (fun t : ℝ => M θ P q χ (1 / 2 + t * I)) := by
  have hline : Continuous (fun t : ℝ => (1 / 2 : ℂ) + t * I) := by fun_prop
  unfold M
  refine continuous_finsetSum _ fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul ((hline.neg).const_cpow (Or.inl hn0))

theorem continuous_L_line_sct {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Continuous (fun t : ℝ => LFunction χ (1 / 2 + t * I)) :=
  (differentiable_LFunction hχ).continuous.comp (by fun_prop)

theorem continuous_dL_line_sct {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Continuous (fun t : ℝ => deriv (LFunction χ) (1 / 2 + t * I)) :=
  (((differentiable_LFunction hχ).contDiff (n := 1)).continuous_deriv le_rfl).comp (by fun_prop)

theorem mem_nonprincipal_sct {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ∈ nonprincipal q) : χ ≠ 1 := by
  unfold nonprincipal at hχ; simpa using hχ

/-- Σ_χ M₁(χ) = −(2π)⁻¹ ∫ (Σ_χ ℓ³|LM|²) w, given the integrability of each integrand. -/
theorem sum_M1_eq_sct (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (σ T : ℝ)
    (hint : ∀ χ ∈ nonprincipal q, Integrable fun t => ellHalf (kappa χ) q t ^ 3 *
      ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 * wR σ T t) :
    ∑ χ ∈ nonprincipal q, M1 θ P q χ σ T =
      -(2 * Real.pi)⁻¹ * ∫ t, (∑ χ ∈ nonprincipal q, ellHalf (kappa χ) q t ^ 3 *
        ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2) * wR σ T t := by
  simp only [M1]
  rw [← Finset.mul_sum, ← integral_finsetSum _ hint]
  congr 2; funext t; rw [Finset.sum_mul]

/-- Σ_χ M₂(χ) = 3(2π)⁻¹ ∫ (Σ_χ ℓ|L'M|²) w, given the integrability of each integrand. -/
theorem sum_M2_eq_sct (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (σ T : ℝ)
    (hint : ∀ χ ∈ nonprincipal q, Integrable fun t => ellHalf (kappa χ) q t *
      ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 * wR σ T t) :
    ∑ χ ∈ nonprincipal q, M2 θ P q χ σ T =
      3 * (2 * Real.pi)⁻¹ * ∫ t, (∑ χ ∈ nonprincipal q, ellHalf (kappa χ) q t *
        ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2) * wR σ T t := by
  simp only [M2]
  rw [← Finset.mul_sum, ← integral_finsetSum _ hint]
  congr 2; funext t; rw [Finset.sum_mul]

/-- (2π)⁻¹∫ G w − k 𝔪(w) = (2π)⁻¹ ∫ (G − k) w. -/
theorem integral_sub_const_sct {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {G : ℝ → ℝ}
    (hG : Integrable fun t => G t * wR σ T t) (k : ℝ) :
    (2 * Real.pi)⁻¹ * (∫ t, G t * wR σ T t) - k * mw σ T =
      (2 * Real.pi)⁻¹ * ∫ t, (G t - k) * wR σ T t := by
  have hwi := integrable_wR hσ0 hσ1 hT
  have e : (fun t => (G t - k) * wR σ T t) = fun t => G t * wR σ T t - k * wR σ T t := by
    funext t; ring
  rw [e, integral_sub hG (hwi.const_mul k), integral_const_mul]
  unfold mw; ring

/-! ## The two estimates at fixed q and T -/

/-- The first estimate of thm:cont at fixed q, T, from the pointwise asymptotic. -/
theorem M1_bound_sct {θ ε A T₀ Kp0 Kc T : ℝ} {P : Polynomial ℝ} (hε : 0 < ε) (hA : 1 ≤ A)
    (hT₀ : 0 < T₀) (hKc : 0 ≤ Kc) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hL : 24 ≤ Lq q)
    (hadm : Admissible (sigma q) T) (hT0T : T₀ ≤ T) (hTA : T ≤ Lq q ^ A) (hTq : T + 1 ≤ q)
    (htail : Lq q ^ 6 * (Lq q + 7) ^ 3 * (1 + T) ^ (4 + 10) * sigma q *
      Real.exp (-1 / (2 * sigma q ^ 2)) ≤ 1)
    (hD : Lq q ^ (A + (A + 1) * (1 / 2 + ε) + 3) ≤ (q : ℝ) ^ (2 * ε))
    (hpt : ∀ t : ℝ, |t| ≤ q →
      |∑ χ ∈ nonprincipal q, ellHalf (kappa χ) q t ^ 3 *
          ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 -
        ((q : ℝ) - 1) * Lq q ^ 3 * (1 + JMstar P / θ)| ≤
        Kp0 * (((q : ℝ) - 1) * Lq q ^ 2 * Real.log (|t| + 2) +
          (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
            Lq q ^ 3))
    (hS : ∀ t : ℝ, ∑ χ ∈ nonprincipal q,
      ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
        Kc * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7)) :
    |(∑ χ ∈ nonprincipal q, M1 θ P q χ (sigma q) T) +
        ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (1 + JMstar P / θ)| ≤
      (2 * max Kp0 0 + 128 * Real.sqrt Real.pi * tailC (4 + 10) * (Kc + |1 + JMstar P / θ|) / T₀) *
          (((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (Real.log (T + 2) / Lq q)) +
        2 * max Kp0 0 * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε)) := by
  have hL0 : 0 < Lq q := by linarith
  have hσ0 : 0 < sigma q := sigma_pos hq2
  have hσ1 : sigma q ≤ 1 := by linarith [hadm.1]
  have hT : 0 < T := lt_of_lt_of_le hT₀ hT0T
  have hq1 : 1 ≤ q := by omega
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  set G : ℝ → ℝ := fun t => ∑ χ ∈ nonprincipal q, ellHalf (kappa χ) q t ^ 3 *
    ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 with hGdef
  have hcont : ∀ χ ∈ nonprincipal q, Continuous fun t : ℝ => ellHalf (kappa χ) q t ^ 3 *
      ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 := fun χ hχ =>
    ((continuous_ellHalf _ q).pow 3).mul
      ((((continuous_L_line_sct (mem_nonprincipal_sct hχ)).mul
        (continuous_M_line_sct θ P χ)).norm).pow 2)
  have hGc : Continuous G := continuous_finsetSum _ hcont
  have he : ∀ t : ℝ, ∀ χ ∈ nonprincipal q, |ellHalf (kappa χ) q t ^ 3| ≤
      ((Lq q + 7) * (1 + |t|)) ^ 3 := fun t χ _ => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_ellHalf_le_sct (kappa_le_one χ) hq1 hL0.le t) 3
  have hfin : ∀ t : ℝ, ((Lq q + 7) * (1 + |t|)) ^ 3 * (Kc * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7)) =
      Kc * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * (1 + |t|) ^ 10 := fun t => by ring
  have hout : ∀ t, |G t| ≤ Kc * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * (1 + |t|) ^ 10 := by
    intro t
    refine (abs_sum_mul_le_sct _ _ _ (he t) fun χ => by positivity).trans ?_
    rw [← hfin t]
    exact mul_le_mul_of_nonneg_left (hS t) (by positivity)
  have hint : ∀ χ ∈ nonprincipal q, Integrable fun t => ellHalf (kappa χ) q t ^ 3 *
      ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 * wR (sigma q) T t := by
    intro χ hχ
    refine integrable_mul_wR_sct hσ0 hσ1 hT (hcont χ hχ)
      (B := Kc * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3)) fun t => ?_
    refine (abs_mul_le_sum_sct (fun χ => ellHalf (kappa χ) q t ^ 3)
      (fun χ => ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2) (he t)
      (fun χ => by positivity) hχ).trans ?_
    rw [← hfin t]
    exact mul_le_mul_of_nonneg_left (hS t) (by positivity)
  have hGi := integrable_mul_wR_sct hσ0 hσ1 hT hGc hout
  have hin : ∀ t, |t| ≤ T + 1 → |G t - ((q : ℝ) - 1) * Lq q ^ 3 * (1 + JMstar P / θ)| ≤
      max Kp0 0 * (((q : ℝ) - 1) * Lq q ^ 2 * Real.log (|t| + 2) +
        (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
          Lq q ^ 3) := by
    intro t ht
    have hX0 : 0 ≤ ((q : ℝ) - 1) * Lq q ^ 2 * Real.log (|t| + 2) +
        (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
          Lq q ^ 3 := by
      have : 0 ≤ (q : ℝ) - 1 := by linarith
      have : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
      have : 0 ≤ ylen θ q := by unfold ylen; positivity
      positivity
    exact (hpt t (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
  have hc := component_sct (θ := θ) hε hA hT₀ (le_max_right Kp0 0) hKc hq2 hL hadm hT0T hTA
    htail hD hGc hin hout
  have hsum := sum_M1_eq_sct θ P q (sigma q) T hint
  have hid := integral_sub_const_sct hσ0 hσ1 hT hGi (((q : ℝ) - 1) * Lq q ^ 3 * (1 + JMstar P / θ))
  have e : (∑ χ ∈ nonprincipal q, M1 θ P q χ (sigma q) T) +
      ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (1 + JMstar P / θ) =
      -((2 * Real.pi)⁻¹ * ∫ t, (G t - ((q : ℝ) - 1) * Lq q ^ 3 * (1 + JMstar P / θ)) *
        wR (sigma q) T t) := by
    rw [hsum, ← hid]; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  exact hc

/-- The second estimate of thm:cont at fixed q, T, from the pointwise asymptotic. -/
theorem M2_bound_sct {θ ε A T₀ Kp0 Kc T : ℝ} {P : Polynomial ℝ} (hε : 0 < ε) (hA : 1 ≤ A)
    (hT₀ : 0 < T₀) (hKc : 0 ≤ Kc) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hL : 24 ≤ Lq q)
    (hadm : Admissible (sigma q) T) (hT0T : T₀ ≤ T) (hTA : T ≤ Lq q ^ A) (hTq : T + 1 ≤ q)
    (htail : Lq q ^ 6 * (Lq q + 7) ^ 3 * (1 + T) ^ (4 + 10) * sigma q *
      Real.exp (-1 / (2 * sigma q ^ 2)) ≤ 1)
    (hD : Lq q ^ (A + (A + 1) * (1 / 2 + ε) + 3) ≤ (q : ℝ) ^ (2 * ε))
    (hpt : ∀ t : ℝ, |t| ≤ q →
      |∑ χ ∈ nonprincipal q, ellHalf (kappa χ) q t *
          ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 -
        ((q : ℝ) - 1) * Lq q ^ 3 * (θ * I2Mstar P + 1 / 2 + JMstar P / (3 * θ))| ≤
        Kp0 * (((q : ℝ) - 1) * Lq q ^ 2 * Real.log (|t| + 2) +
          (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
            Lq q ^ 3))
    (hS : ∀ t : ℝ, ∑ χ ∈ nonprincipal q,
      ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
        Kc * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7)) :
    |(∑ χ ∈ nonprincipal q, M2 θ P q χ (sigma q) T) -
        3 * ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 *
          (1 / 2 + θ * I2Mstar P + JMstar P / (3 * θ))| ≤
      3 * ((2 * max Kp0 0 + 128 * Real.sqrt Real.pi * tailC (4 + 10) *
          (Kc + |θ * I2Mstar P + 1 / 2 + JMstar P / (3 * θ)|) / T₀) *
          (((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (Real.log (T + 2) / Lq q)) +
        2 * max Kp0 0 * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε))) := by
  have hL0 : 0 < Lq q := by linarith
  have hσ0 : 0 < sigma q := sigma_pos hq2
  have hσ1 : sigma q ≤ 1 := by linarith [hadm.1]
  have hT : 0 < T := lt_of_lt_of_le hT₀ hT0T
  have hq1 : 1 ≤ q := by omega
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  set G : ℝ → ℝ := fun t => ∑ χ ∈ nonprincipal q, ellHalf (kappa χ) q t *
    ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 with hGdef
  have hcont : ∀ χ ∈ nonprincipal q, Continuous fun t : ℝ => ellHalf (kappa χ) q t *
      ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 := fun χ hχ =>
    (continuous_ellHalf _ q).mul
      ((((continuous_dL_line_sct (mem_nonprincipal_sct hχ)).mul
        (continuous_M_line_sct θ P χ)).norm).pow 2)
  have hGc : Continuous G := continuous_finsetSum _ hcont
  have he : ∀ t : ℝ, ∀ χ ∈ nonprincipal q, |ellHalf (kappa χ) q t| ≤
      (Lq q + 7) * (1 + |t|) := fun t χ _ =>
    abs_ellHalf_le_sct (kappa_le_one χ) hq1 hL0.le t
  have hfin : ∀ t : ℝ, (Lq q + 7) * (1 + |t|) * (Kc * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7)) ≤
      Kc * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * (1 + |t|) ^ 10 := fun t => by
    have h1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    have h7 : 1 ≤ Lq q + 7 := by linarith
    have a1 : Lq q + 7 ≤ (Lq q + 7) ^ 3 := by
      calc Lq q + 7 = (Lq q + 7) ^ 1 := (pow_one _).symm
        _ ≤ (Lq q + 7) ^ 3 := pow_le_pow_right₀ h7 (by norm_num)
    have a2 : (1 + |t|) ^ 8 ≤ (1 + |t|) ^ 10 := pow_le_pow_right₀ h1 (by norm_num)
    have e1 : (Lq q + 7) * (1 + |t|) * (Kc * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7)) =
        (Kc * ((q : ℝ) * Lq q ^ 8)) * ((Lq q + 7) * (1 + |t|) ^ 8) := by ring
    have e2 : Kc * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * (1 + |t|) ^ 10 =
        (Kc * ((q : ℝ) * Lq q ^ 8)) * ((Lq q + 7) ^ 3 * (1 + |t|) ^ 10) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (by positivity) (by positivity))
      (by positivity)
  have hout : ∀ t, |G t| ≤ Kc * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * (1 + |t|) ^ 10 := by
    intro t
    refine (abs_sum_mul_le_sct _ _ _ (he t) fun χ => by positivity).trans ?_
    exact (mul_le_mul_of_nonneg_left (hS t) (by positivity)).trans (hfin t)
  have hint : ∀ χ ∈ nonprincipal q, Integrable fun t => ellHalf (kappa χ) q t *
      ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 * wR (sigma q) T t := by
    intro χ hχ
    refine integrable_mul_wR_sct hσ0 hσ1 hT (hcont χ hχ)
      (B := Kc * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3)) fun t => ?_
    refine (abs_mul_le_sum_sct (fun χ => ellHalf (kappa χ) q t)
      (fun χ => ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2) (he t)
      (fun χ => by positivity) hχ).trans ?_
    exact (mul_le_mul_of_nonneg_left (hS t) (by positivity)).trans (hfin t)
  have hGi := integrable_mul_wR_sct hσ0 hσ1 hT hGc hout
  set c := θ * I2Mstar P + 1 / 2 + JMstar P / (3 * θ) with hcdef
  have hin : ∀ t, |t| ≤ T + 1 → |G t - ((q : ℝ) - 1) * Lq q ^ 3 * c| ≤
      max Kp0 0 * (((q : ℝ) - 1) * Lq q ^ 2 * Real.log (|t| + 2) +
        (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
          Lq q ^ 3) := by
    intro t ht
    have hX0 : 0 ≤ ((q : ℝ) - 1) * Lq q ^ 2 * Real.log (|t| + 2) +
        (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
          Lq q ^ 3 := by
      have : 0 ≤ (q : ℝ) - 1 := by linarith
      have : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
      have : 0 ≤ ylen θ q := by unfold ylen; positivity
      positivity
    exact (hpt t (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
  have hc := component_sct (θ := θ) hε hA hT₀ (le_max_right Kp0 0) hKc hq2 hL hadm hT0T hTA
    htail hD hGc hin hout
  have hsum := sum_M2_eq_sct θ P q (sigma q) T hint
  have hid := integral_sub_const_sct hσ0 hσ1 hT hGi (((q : ℝ) - 1) * Lq q ^ 3 * c)
  have e : (∑ χ ∈ nonprincipal q, M2 θ P q χ (sigma q) T) -
      3 * ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 *
        (1 / 2 + θ * I2Mstar P + JMstar P / (3 * θ)) =
      3 * ((2 * Real.pi)⁻¹ * ∫ t, (G t - ((q : ℝ) - 1) * Lq q ^ 3 * c) *
        wR (sigma q) T t) := by
    rw [hsum, ← hid, hcdef]; ring
  rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

/-! ## Theorem thm:cont -/

/-- **Theorem thm:cont** (lines 1816-1866), from the pointwise asymptotic on |t| ≤ q (the
    conclusion of `cont_pointwise_scp`) as a hypothesis. -/
theorem thm_cont_of_pointwise_sct (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2)
    {P : Polynomial ℝ} (hP : AdmissibleP P) {A T₀ : ℝ} (hA : 1 ≤ A) (hT₀ : 0 < T₀) {ε : ℝ}
    (hε : 0 < ε)
    (hpt : ∃ K : ℝ, ∀ (q : ℕ) [NeZero q], q.Prime → 24 ≤ Lq q → ∀ t : ℝ, |t| ≤ q →
      |∑ χ ∈ nonprincipal q, ellHalf (kappa χ) q t ^ 3 *
          ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 -
        ((q : ℝ) - 1) * Lq q ^ 3 * (1 + JMstar P / θ)| ≤
        K * (((q : ℝ) - 1) * Lq q ^ 2 * Real.log (|t| + 2) +
          (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
            Lq q ^ 3) ∧
      |∑ χ ∈ nonprincipal q, ellHalf (kappa χ) q t *
          ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 -
        ((q : ℝ) - 1) * Lq q ^ 3 * (θ * I2Mstar P + 1 / 2 + JMstar P / (3 * θ))| ≤
        K * (((q : ℝ) - 1) * Lq q ^ 2 * Real.log (|t| + 2) +
          (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
            Lq q ^ 3)) :
    ∃ K : ℝ, ∃ Q₀ : ℕ, ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ∀ T : ℝ, InWindow A T₀ q T →
      |(∑ χ ∈ nonprincipal q, M1 θ P q χ (sigma q) T) +
          ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (1 + JMstar P / θ)| ≤
        K * (((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (Real.log (T + 2) / Lq q)) +
          K * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε)) ∧
      |(∑ χ ∈ nonprincipal q, M2 θ P q χ (sigma q) T) -
          3 * ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 *
            (1 / 2 + θ * I2Mstar P + JMstar P / (3 * θ))| ≤
        K * (((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (Real.log (T + 2) / Lq q)) +
          K * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε)) := by
  obtain ⟨Kp0, hKp⟩ := hpt
  obtain ⟨Kc, hKc0, hKc⟩ := sums_le_all_sct hZ hθ hθ2 hP.1
  have ev : ∀ᶠ q : ℕ in atTop, 2 ≤ q ∧ 24 ≤ Lq q ∧ sigma q ≤ min (1 / 2400) (2 * T₀ / 5) ∧
      16 * Lq q ^ (A * 4) * Real.exp (-1 / (2 * sigma q ^ 2)) ≤ 1 ∧
      512 * 2 ^ 14 * Lq q ^ (9 + A * 14) * Real.exp (-1 / (2 * sigma q ^ 2)) ≤ 1 ∧
      Lq q ^ A ≤ 1 / 2 * (q : ℝ) ^ (1 : ℝ) ∧
      Lq q ^ (A + (A + 1) * (1 / 2 + ε) + 3) ≤ 1 * (q : ℝ) ^ (2 * ε) :=
    (eventually_ge_atTop 2).and ((tendsto_Lq.eventually_ge_atTop 24).and
      ((tendsto_sigma.eventually_le_const (lt_min (by norm_num) (by positivity))).and
      ((eventually_exp_sigma_sct (by norm_num) _).and
      ((eventually_exp_sigma_sct (by norm_num) _).and
      ((eventually_Lq_rpow_le_sct A (by norm_num) (by norm_num)).and
       (eventually_Lq_rpow_le_sct _ (by norm_num) (by positivity)))))))
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp ev
  refine ⟨max (max (2 * max Kp0 0 + 128 * Real.sqrt Real.pi * tailC (4 + 10) *
      (Kc + |1 + JMstar P / θ|) / T₀) (3 * (2 * max Kp0 0 + 128 * Real.sqrt Real.pi *
      tailC (4 + 10) * (Kc + |θ * I2Mstar P + 1 / 2 + JMstar P / (3 * θ)|) / T₀)))
      (6 * max Kp0 0), Q₀, fun q _ hq hQ T hTw => ?_⟩
  obtain ⟨hq2, hL, hσ, h4, h14, hLA, hD⟩ := hQ₀ q hQ
  rw [one_mul] at hD
  rw [Real.rpow_one] at hLA
  have hL0 : 0 < Lq q := by linarith
  have hL1 : 1 ≤ Lq q := by linarith
  have hσ0 : 0 < sigma q := sigma_pos hq2
  have hT : 0 < T := lt_of_lt_of_le hT₀ hTw.1
  have hTA : T ≤ Lq q ^ A := hTw.2
  have hLA1 : 1 ≤ Lq q ^ A := Real.one_le_rpow hL1 (by linarith)
  have h1T : 1 + T ≤ 2 * Lq q ^ A := by linarith
  have hσa : sigma q ≤ 1 / 2400 := le_trans hσ (min_le_left _ _)
  have hσb : sigma q ≤ 2 * T / 5 := by
    have := le_trans hσ (min_le_right _ _)
    have := hTw.1
    linarith
  have hexp0 : 0 ≤ Real.exp (-1 / (2 * sigma q ^ 2)) := (Real.exp_pos _).le
  have hadm : Admissible (sigma q) T := by
    refine ⟨by linarith, by unfold cTwo; norm_num; linarith, hσb, ?_⟩
    have e4 : (Lq q ^ A) ^ 4 = Lq q ^ (A * 4) := by
      rw [← Real.rpow_mul_natCast hL0.le]; norm_num
    calc (1 + T) ^ 4 * Real.exp (-1 / (2 * sigma q ^ 2))
        ≤ (2 * Lq q ^ A) ^ 4 * Real.exp (-1 / (2 * sigma q ^ 2)) := by gcongr
      _ = 16 * Lq q ^ (A * 4) * Real.exp (-1 / (2 * sigma q ^ 2)) := by rw [mul_pow, e4]; norm_num
      _ ≤ 1 := h4
  have htail : Lq q ^ 6 * (Lq q + 7) ^ 3 * (1 + T) ^ (4 + 10) * sigma q *
      Real.exp (-1 / (2 * sigma q ^ 2)) ≤ 1 := by
    have e14 : (Lq q ^ A) ^ 14 = Lq q ^ (A * 14) := by
      rw [← Real.rpow_mul_natCast hL0.le]; norm_num
    have e9 : Lq q ^ (9 + A * 14) = Lq q ^ 9 * Lq q ^ (A * 14) := by
      rw [Real.rpow_add hL0, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hL7 : (Lq q + 7) ^ 3 ≤ 512 * Lq q ^ 3 := by
      calc (Lq q + 7) ^ 3 ≤ (8 * Lq q) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        _ = 512 * Lq q ^ 3 := by ring
    have hσ1 : sigma q ≤ 1 := by linarith
    calc Lq q ^ 6 * (Lq q + 7) ^ 3 * (1 + T) ^ (4 + 10) * sigma q *
          Real.exp (-1 / (2 * sigma q ^ 2))
        ≤ Lq q ^ 6 * (512 * Lq q ^ 3) * (2 * Lq q ^ A) ^ (4 + 10) * 1 *
          Real.exp (-1 / (2 * sigma q ^ 2)) := by gcongr
      _ = 512 * 2 ^ 14 * (Lq q ^ 9 * (Lq q ^ A) ^ 14) * Real.exp (-1 / (2 * sigma q ^ 2)) := by
          ring
      _ = 512 * 2 ^ 14 * Lq q ^ (9 + A * 14) * Real.exp (-1 / (2 * sigma q ^ 2)) := by
          rw [e14, ← e9]
      _ ≤ 1 := h14
  have hTq : T + 1 ≤ q := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  have r1 := M1_bound_sct hε hA hT₀ hKc0 hq2 hL hadm hTw.1 hTA hTq htail hD
    (fun t ht => (hKp q hq hL t ht).1) (fun t => (hKc q hq hL1 t).1)
  have r2 := M2_bound_sct hε hA hT₀ hKc0 hq2 hL hadm hTw.1 hTA hTq htail hD
    (fun t ht => (hKp q hq hL t ht).2) (fun t => (hKc q hq hL1 t).2)
  have hKp0 : 0 ≤ max Kp0 0 := le_max_right _ _
  have hmw0 : 0 ≤ mw (sigma q) T :=
    le_trans (by positivity) (le_mw_of_admissible hσ0 hT hadm)
  have hX0 : 0 ≤ ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (Real.log (T + 2) / Lq q) := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    have : 0 ≤ (q : ℝ) - 1 := by linarith
    have : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    positivity
  have hY0 : 0 ≤ (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε)) := by positivity
  constructor
  · refine r1.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hX0)
      (mul_le_mul_of_nonneg_right ?_ hY0))
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  · refine r2.trans ?_
    set X := ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (Real.log (T + 2) / Lq q)
    set Y := (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε))
    set K2 := 2 * max Kp0 0 + 128 * Real.sqrt Real.pi * tailC (4 + 10) *
      (Kc + |θ * I2Mstar P + 1 / 2 + JMstar P / (3 * θ)|) / T₀
    calc 3 * (K2 * X + 2 * max Kp0 0 * Y) = (3 * K2) * X + (6 * max Kp0 0) * Y := by ring
      _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hX0)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hY0)

/-- **Theorem thm:cont** (lines 1816-1866): under `ZetaRHBounds`, for 0 < θ < 1/2, an
    admissible P, A ≥ 1, T₀ > 0 and ε > 0 there are K and Q₀ such that for every prime
    q ≥ Q₀ and every T with T₀ ≤ T ≤ L^A, with δ = min(1/2−θ, 1/4) − 3ε,
    |Σ_χ M₁(χ) + (q−1)𝔪(w)L³(1 + J/θ)| ≤ K (q−1)𝔪(w)L³ log(T+2)/L + K q^{1−δ} and
    |Σ_χ M₂(χ) − 3(q−1)𝔪(w)L³(1/2 + θI₂ + J/(3θ))| ≤ K (q−1)𝔪(w)L³ log(T+2)/L + K q^{1−δ}.
    Every ε > 0 is admitted; the second error term is o(q) only when δ > 0, i.e. for
    ε < min(1/2−θ, 1/4)/3 (the paper's "ε > 0 small"). -/
theorem thm_cont (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2) {P : Polynomial ℝ}
    (hP : AdmissibleP P) {A T₀ : ℝ} (hA : 1 ≤ A) (hT₀ : 0 < T₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∃ Q₀ : ℕ, ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ∀ T : ℝ, InWindow A T₀ q T →
      |(∑ χ ∈ nonprincipal q, M1 θ P q χ (sigma q) T) +
          ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (1 + JMstar P / θ)| ≤
        K * (((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (Real.log (T + 2) / Lq q)) +
          K * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε)) ∧
      |(∑ χ ∈ nonprincipal q, M2 θ P q χ (sigma q) T) -
          3 * ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 *
            (1 / 2 + θ * I2Mstar P + JMstar P / (3 * θ))| ≤
        K * (((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (Real.log (T + 2) / Lq q)) +
          K * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε)) :=
  thm_cont_of_pointwise_sct hZ hθ hθ2 hP hA hT₀ hε (cont_pointwise_scp hZ hθ hθ2 hP hε)

end ZetaGap.Paper1
