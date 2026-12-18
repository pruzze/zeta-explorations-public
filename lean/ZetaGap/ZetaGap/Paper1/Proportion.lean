/-
  ZetaGap/Paper1/Proportion.lean

  The proportion constants of Section 7 of paper 1, fully proved:

  * Lemma 7.5 at P = P_θ (lines 2154-2165, 2183-2184): C_s(θ,P_θ) =
    𝒜²/(𝒜² + 𝒟) = 1 − (1+θ)^{-3}, with 𝒜 = 1/2 + θ/2 + θ²/6,
    𝒟 = 1/12 + 1/(12θ) + θ/36; at θ = 1/2, 𝒜 = 19/24, λ = 57/64 and
    C_s = 19/27. (The maximality of P_θ among admissible P, the other half
    of Lemma 7.5, is not needed for Theorem 1.1 — only the value at P_θ is
    used, line 2253 — and is not formalized.)
  * The two facts about λ and C_s used in Corollary 7.4 and Theorem 7.6:
    λ(θ,P) ≥ 1/12 (line 2150) and C_s(θ,P) < 1.
  * The choice of θ in the proof of Theorem 1.1 (lines 2252-2258):
    "C_s(θ,P_θ) is a continuous function of θ with value 19/27 at θ = 1/2.
    Given η > 0, choose θ < 1/2 with C_s(θ,P_θ) > 19/27 − η."
-/
import ZetaGap.Paper1.Defs

open Filter Topology

namespace ZetaGap.Paper1

/-! ## Integrals of polynomials on [0,1] -/

/-- ∫₀¹ Σ_{i<n} c_i x^i dx = Σ_{i<n} c_i/(i+1). -/
theorem integral_sum_monomials (n : ℕ) (c : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..1, ∑ i ∈ Finset.range n, c i * x ^ i
      = ∑ i ∈ Finset.range n, c i / (i + 1) := by
  rw [intervalIntegral.integral_finsetSum (f := fun i x => c i * x ^ i)
    (fun i _ => by apply Continuous.intervalIntegrable; fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero, mul_one_div]

/-- Explicit form for degree ≤ 4. -/
theorem integral_poly4 (c0 c1 c2 c3 c4 : ℝ) :
    ∫ x in (0 : ℝ)..1, (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)
      = c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 := by
  set c : ℕ → ℝ := fun i =>
    if i = 0 then c0 else if i = 1 then c1 else if i = 2 then c2 else
      if i = 3 then c3 else if i = 4 then c4 else 0 with hc
  have h : ∀ x : ℝ, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4
      = ∑ i ∈ Finset.range 5, c i * x ^ i := by
    intro x
    simp [hc, Finset.sum_range_succ]
  rw [intervalIntegral.integral_congr (fun x _ => h x), integral_sum_monomials]
  norm_num [hc, Finset.sum_range_succ]

/-! ## The polynomial P_θ -/

theorem Ptheta_eval (θ x : ℝ) : (Ptheta θ).eval x = -θ * x ^ 2 + (1 + θ) * x := by
  simp [Ptheta]

theorem Ptheta_derivative_eval (θ x : ℝ) :
    (Ptheta θ).derivative.eval x = -2 * θ * x + (1 + θ) := by
  simp [Ptheta]
  ring

/-- P_θ(0) = 0 and P_θ(1) = 1: P_θ is admissible (line 2155-2156). -/
theorem Ptheta_admissible (θ : ℝ) : AdmissibleP (Ptheta θ) := by
  constructor <;> simp [Ptheta_eval]

theorem intP_Ptheta (θ : ℝ) : intP (Ptheta θ) = 1 / 2 + θ / 6 := by
  unfold intP
  have h : ∀ x : ℝ, (Ptheta θ).eval x = 0 + (1 + θ) * x + (-θ) * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
    intro x; rw [Ptheta_eval]; ring
  rw [intervalIntegral.integral_congr (fun x _ => h x), integral_poly4]
  ring

theorem intPsq_Ptheta (θ : ℝ) :
    intPsq (Ptheta θ) = (1 + θ) ^ 2 / 3 - θ * (1 + θ) / 2 + θ ^ 2 / 5 := by
  unfold intPsq
  have h : ∀ x : ℝ, ((Ptheta θ).eval x) ^ 2
      = 0 + 0 * x + (1 + θ) ^ 2 * x ^ 2 + (-2 * θ * (1 + θ)) * x ^ 3 + θ ^ 2 * x ^ 4 := by
    intro x; rw [Ptheta_eval]; ring
  rw [intervalIntegral.integral_congr (fun x _ => h x), integral_poly4]
  ring

theorem intDerivSq_Ptheta (θ : ℝ) : intDerivSq (Ptheta θ) = 1 + θ ^ 2 / 3 := by
  unfold intDerivSq
  have h : ∀ x : ℝ, ((Ptheta θ).derivative.eval x) ^ 2
      = (1 + θ) ^ 2 + (-4 * θ * (1 + θ)) * x + 4 * θ ^ 2 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
    intro x; rw [Ptheta_derivative_eval]; ring
  rw [intervalIntegral.integral_congr (fun x _ => h x), integral_poly4]
  ring

/-! ## Lemma 7.5 at P_θ -/

/-- 𝒜 := 1/2 + θ/2 + θ²/6 (line 2161): the numerator constant 1/2 + θ∫P_θ. -/
theorem half_add_theta_intP_Ptheta (θ : ℝ) :
    1 / 2 + θ * intP (Ptheta θ) = 1 / 2 + θ / 2 + θ ^ 2 / 6 := by
  rw [intP_Ptheta]; ring

/-- λ(θ,P_θ) = 𝒜² + 𝒟 with 𝒟 = 1/12 + 1/(12θ) + θ/36 (lines 2159-2162, 2168). -/
theorem lam_Ptheta {θ : ℝ} (hθ : 0 < θ) :
    lam θ (Ptheta θ) = (1 / 2 + θ / 2 + θ ^ 2 / 6) ^ 2 + (1 / 12 + 1 / (12 * θ) + θ / 36) := by
  unfold lam
  rw [intP_Ptheta, intDerivSq_Ptheta]
  field_simp
  ring

/-- **Lemma 7.5 at P_θ** (line 2160, 2183): C_s(θ,P_θ) = 1 − (1+θ)^{-3}. -/
theorem Cs_Ptheta {θ : ℝ} (hθ : 0 < θ) : Cs θ (Ptheta θ) = 1 - 1 / (1 + θ) ^ 3 := by
  unfold Cs
  rw [lam_Ptheta hθ, half_add_theta_intP_Ptheta]
  have h1 : (0 : ℝ) < 1 + θ := by linarith
  field_simp
  ring

/-- λ(1/2, P_{1/2}) = 57/64 (line 2184). -/
theorem lam_Ptheta_half : lam (1 / 2) (Ptheta (1 / 2)) = 57 / 64 := by
  rw [lam_Ptheta (by norm_num)]; norm_num

/-- 𝒜 = 19/24 at θ = 1/2 (line 2184). -/
theorem half_add_theta_intP_Ptheta_half :
    1 / 2 + (1 / 2 : ℝ) * intP (Ptheta (1 / 2)) = 19 / 24 := by
  rw [half_add_theta_intP_Ptheta]; norm_num

/-- **C_s(1/2, P_{1/2}) = 19/27** (line 2164): the constant of Theorem 1.1. -/
theorem Cs_Ptheta_half : Cs (1 / 2) (Ptheta (1 / 2)) = 19 / 27 := by
  rw [Cs_Ptheta (by norm_num)]; norm_num

/-! ## λ ≥ 1/12 and C_s < 1 -/

theorem intDerivSq_nonneg (P : Polynomial ℝ) : 0 ≤ intDerivSq P :=
  intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)

/-- λ(θ,P) ≥ 1/12 for every P (line 2150: "Since λ(θ,P) ≥ 1/12"). -/
theorem lam_ge {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) : 1 / 12 ≤ lam θ P := by
  unfold lam
  have hJ := intDerivSq_nonneg P
  have h12 : 0 ≤ 1 / (12 * θ) * intDerivSq P := by positivity
  nlinarith [sq_nonneg (θ * intP P + 1 / 2)]

/-- λ(θ,P) = (1/2 + θ∫P)² + 1/12 + (1/12θ)∫P'² (line 2168-2169). -/
theorem lam_eq_sq_add {θ : ℝ} (P : Polynomial ℝ) :
    lam θ P = (1 / 2 + θ * intP P) ^ 2 + 1 / 12 + 1 / (12 * θ) * intDerivSq P := by
  unfold lam; ring

theorem lam_pos {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) : 0 < lam θ P :=
  lt_of_lt_of_le (by norm_num) (lam_ge hθ P)

theorem Cs_nonneg {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) : 0 ≤ Cs θ P :=
  div_nonneg (sq_nonneg _) (lam_pos hθ P).le

/-- C_s(θ,P) < 1: the numerator (1/2 + θ∫P)² is smaller than λ by at least 1/12. -/
theorem Cs_lt_one {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) : Cs θ P < 1 := by
  unfold Cs
  rw [div_lt_one (lam_pos hθ P), lam_eq_sq_add]
  have hJ := intDerivSq_nonneg P
  have h12 : 0 ≤ 1 / (12 * θ) * intDerivSq P := by positivity
  linarith

/-! ## The choice of θ in the proof of Theorem 1.1 (lines 2252-2258) -/

/-- θ ↦ 1 − (1+θ)^{-3} is continuous at θ = 1/2. -/
theorem continuousAt_one_sub_inv_cube :
    ContinuousAt (fun θ : ℝ => 1 - 1 / (1 + θ) ^ 3) (1 / 2) := by
  apply ContinuousAt.sub continuousAt_const
  apply ContinuousAt.div continuousAt_const
  · exact (continuousAt_const.add continuousAt_id).pow 3
  · norm_num

/-- "Given η > 0, choose θ < 1/2 with C_s(θ,P_θ) > 19/27 − η" (line 2254-2256). -/
theorem exists_theta_Cs_ge {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 19 / 27 - η ≤ Cs θ (Ptheta θ) := by
  have hev : ∀ᶠ θ in 𝓝 (1 / 2 : ℝ), 19 / 27 - η < 1 - 1 / (1 + θ) ^ 3 :=
    continuousAt_one_sub_inv_cube.eventually_const_lt
      (lt_of_lt_of_eq (by linarith : (19 : ℝ) / 27 - η < 19 / 27) (by norm_num))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨1 / 2 - min (r / 2) (1 / 4), ?_, ?_, ?_⟩
  · have := min_le_right (r / 2) (1 / 4); linarith
  · have : 0 < min (r / 2) (1 / 4) := lt_min (by linarith) (by norm_num); linarith
  · have hθ : (0 : ℝ) < 1 / 2 - min (r / 2) (1 / 4) := by
      have := min_le_right (r / 2) (1 / 4); linarith
    rw [Cs_Ptheta hθ]
    refine (hball ?_).le
    rw [Real.dist_eq]
    have h1 : 0 < min (r / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
    have h2 := min_le_left (r / 2) (1 / 4)
    rw [abs_of_nonpos (by linarith)]
    linarith

end ZetaGap.Paper1
