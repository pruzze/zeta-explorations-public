/-
  ZetaGap/Paper1/S5GBound.lean -- Lemma lem:stirling(a) (lines 1495-1497;
  milestone M5a): uniformly for |α|,|β| ≤ 1/8, κ ∈ {0,1} and real t, and for
  Re u in a compact subset [c₁, c₂] of (−3/8, ∞),
      |g_κ(u)| ≪_{c₁,c₂} (1 + |t| + |Im u|)^{Re u} (1 + |Im u|).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.

  Proof. g_κ(u) = Γ(z₁)Γ(z₂)/(Γ(d₁)Γ(d₂)) with z_j = d_j + u/2, Re d_j ∈
  [3/16, 13/16], Re z_j ∈ [(3/8+c₁)/2, (13/8+c₂)/2] ⊂ (0,∞). The two-sided
  Stirling bound of S5Stirling.lean gives upper bounds for the numerator and
  lower bounds for the denominator. The exponential factors contribute at most
  e^{π/8}: |Im z₁| + |Im z₂| ≥ |t| − 1/8 and |Im d₁| + |Im d₂| ≤ |t| + 1/8.
  The polynomial factors are regrouped as Π_j ((1+|Im z_j|)/(1+|Im d_j|))^{Re d_j − 1/2}
  · (1+|Im z_j|)^{Re u/2}; the ratios and their inverses are ≤ 1+|Im u| (the two
  imaginary parts differ by Im u/2) and the exponents have |·| ≤ 5/16, which
  gives (1+|Im u|)^{5/8}; and (1+|Im z_j|)^{Re u/2} ≤ Λ^{Re u/2} up to a factor
  (6(1+|Im u|))^{3/16} when Re u < 0 (Λ ≤ 6(1+|Im z_j|)(1+|Im u|)) or
  (17/16)^{Re u/2} when Re u ≥ 0 (1+|Im z_j| ≤ (17/16)Λ), Λ := 1+|t|+|Im u|.
  Altogether (1+|Im u|)^{5/8+3/8} = 1+|Im u|. The constant is existential
  because the Stirling constants on the compact ranges are (S5Stirling.lean);
  its dependence on (c₁, c₂) is through those ranges and (17/16)^{c₂⁺}.
-/
import ZetaGap.Paper1.S5Stirling

open Complex Set

namespace ZetaGap.Paper1

/-! ## The two factor bounds -/

/-- The ratio factor: for Y = T + v/2 (|Y| ≤ |T| + |v|/2 and |T| ≤ |Y| + |v|/2), B ∈ [3/16, 13/16]
    and −3/8 ≤ x ≤ c₂, with Λ ≥ 1, 1+|Y| ≤ (17/16)Λ and Λ ≤ 6(1+|v|)(1+|Y|):
    (1+|Y|)^{B−1/2+x/2} / (1+|T|)^{B−1/2} ≤ (1+|v|)^{5/16} Λ^{x/2} (17/16)^{c₂⁺/2} (6(1+|v|))^{3/16}. -/
theorem ratio_factor_le {Y T v x c₂ Λ B : ℝ} (hYT : |Y| ≤ |T| + |v| / 2) (hTY : |T| ≤ |Y| + |v| / 2)
    (hB1 : 3 / 16 ≤ B) (hB2 : B ≤ 13 / 16) (hx1 : -3 / 8 ≤ x) (hx2 : x ≤ c₂) (hΛ : 1 ≤ Λ)
    (hYΛ : 1 + |Y| ≤ 17 / 16 * Λ) (hΛY : Λ ≤ 6 * (1 + |v|) * (1 + |Y|)) :
    (1 + |Y|) ^ (B - 1 / 2 + x / 2) / (1 + |T|) ^ (B - 1 / 2) ≤
      (1 + |v|) ^ (5 / 16 : ℝ) * Λ ^ (x / 2) *
        ((17 / 16 : ℝ) ^ (max c₂ 0 / 2) * (6 * (1 + |v|)) ^ (3 / 16 : ℝ)) := by
  have hv := abs_nonneg v
  have hY0 : 0 < 1 + |Y| := by linarith [abs_nonneg Y]
  have hT0 : 0 < 1 + |T| := by linarith [abs_nonneg T]
  have hΛ0 : 0 < Λ := by linarith
  have hM : 1 ≤ 1 + |v| := by linarith
  -- the ratio and its inverse are ≤ 1 + |v|
  have hR : (1 + |Y|) / (1 + |T|) ≤ 1 + |v| := by
    rw [div_le_iff₀ hT0]; nlinarith [abs_nonneg T]
  have hR' : ((1 + |Y|) / (1 + |T|))⁻¹ ≤ 1 + |v| := by
    rw [inv_div, div_le_iff₀ hY0]; nlinarith [abs_nonneg Y]
  have hBe : |B - 1 / 2| ≤ 5 / 16 := by rw [abs_le]; constructor <;> linarith
  have h1 : ((1 + |Y|) / (1 + |T|)) ^ (B - 1 / 2) ≤ (1 + |v|) ^ (5 / 16 : ℝ) :=
    rpow_le_of_le_of_inv_le (by positivity) hM hR hR' hBe
  -- (1+|Y|)^{x/2} ≤ Λ^{x/2} · K
  have h6 : (1 : ℝ) ≤ 6 * (1 + |v|) := by linarith
  have hK1 : (1 : ℝ) ≤ (17 / 16 : ℝ) ^ (max c₂ 0 / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hK2 : (1 : ℝ) ≤ (6 * (1 + |v|)) ^ (3 / 16 : ℝ) := Real.one_le_rpow h6 (by norm_num)
  have h2 : (1 + |Y|) ^ (x / 2) ≤ Λ ^ (x / 2) *
      ((17 / 16 : ℝ) ^ (max c₂ 0 / 2) * (6 * (1 + |v|)) ^ (3 / 16 : ℝ)) := by
    rcases le_or_gt 0 x with hx | hx
    · -- x ≥ 0: (1+|Y|)^{x/2} ≤ (17/16 Λ)^{x/2} = (17/16)^{x/2} Λ^{x/2}
      calc (1 + |Y|) ^ (x / 2) ≤ (17 / 16 * Λ) ^ (x / 2) :=
            Real.rpow_le_rpow hY0.le hYΛ (by linarith)
        _ = (17 / 16 : ℝ) ^ (x / 2) * Λ ^ (x / 2) := Real.mul_rpow (by norm_num) hΛ0.le
        _ ≤ (17 / 16 : ℝ) ^ (max c₂ 0 / 2) * Λ ^ (x / 2) := by
            gcongr
            · norm_num
            · exact le_trans hx2 (le_max_left _ _)
        _ = Λ ^ (x / 2) * ((17 / 16 : ℝ) ^ (max c₂ 0 / 2) * 1) := by ring
        _ ≤ Λ ^ (x / 2) * ((17 / 16 : ℝ) ^ (max c₂ 0 / 2) * (6 * (1 + |v|)) ^ (3 / 16 : ℝ)) := by
            gcongr
    · -- x < 0: (1+|Y|)^{x/2} = Λ^{x/2} (Λ/(1+|Y|))^{−x/2} ≤ Λ^{x/2} (6(1+|v|))^{3/16}
      have hsplit : (1 + |Y|) ^ (x / 2) = Λ ^ (x / 2) * (Λ / (1 + |Y|)) ^ (-(x / 2)) := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow hΛ0.le hY0.le]
        field_simp
      rw [hsplit]
      have hq : Λ / (1 + |Y|) ≤ 6 * (1 + |v|) := by
        rw [div_le_iff₀ hY0]; linarith
      have hb : (Λ / (1 + |Y|)) ^ (-(x / 2)) ≤ (6 * (1 + |v|)) ^ (3 / 16 : ℝ) := by
        calc (Λ / (1 + |Y|)) ^ (-(x / 2)) ≤ (6 * (1 + |v|)) ^ (-(x / 2)) :=
              Real.rpow_le_rpow (by positivity) hq (by linarith)
          _ ≤ (6 * (1 + |v|)) ^ (3 / 16 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h6 (by linarith)
      calc Λ ^ (x / 2) * (Λ / (1 + |Y|)) ^ (-(x / 2))
          ≤ Λ ^ (x / 2) * (6 * (1 + |v|)) ^ (3 / 16 : ℝ) := by gcongr
        _ = Λ ^ (x / 2) * (1 * (6 * (1 + |v|)) ^ (3 / 16 : ℝ)) := by ring
        _ ≤ Λ ^ (x / 2) * ((17 / 16 : ℝ) ^ (max c₂ 0 / 2) * (6 * (1 + |v|)) ^ (3 / 16 : ℝ)) := by
            gcongr
  -- assemble
  have hsplit : (1 + |Y|) ^ (B - 1 / 2 + x / 2) / (1 + |T|) ^ (B - 1 / 2) =
      ((1 + |Y|) / (1 + |T|)) ^ (B - 1 / 2) * (1 + |Y|) ^ (x / 2) := by
    rw [Real.rpow_add hY0, Real.div_rpow hY0.le hT0.le]; ring
  rw [hsplit]
  calc ((1 + |Y|) / (1 + |T|)) ^ (B - 1 / 2) * (1 + |Y|) ^ (x / 2)
      ≤ (1 + |v|) ^ (5 / 16 : ℝ) * (Λ ^ (x / 2) *
          ((17 / 16 : ℝ) ^ (max c₂ 0 / 2) * (6 * (1 + |v|)) ^ (3 / 16 : ℝ))) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- (1+|v|)^{5/16} (1+|v|)^{5/16} (6(1+|v|))^{3/16} (6(1+|v|))^{3/16} = 6^{3/8} (1+|v|). -/
theorem v_factors_eq (v : ℝ) :
    (1 + |v|) ^ (5 / 16 : ℝ) * (1 + |v|) ^ (5 / 16 : ℝ) *
      ((6 * (1 + |v|)) ^ (3 / 16 : ℝ) * (6 * (1 + |v|)) ^ (3 / 16 : ℝ)) =
      (6 : ℝ) ^ (3 / 8 : ℝ) * (1 + |v|) := by
  have hv : 0 < 1 + |v| := by linarith [abs_nonneg v]
  rw [← Real.rpow_add hv, ← Real.rpow_add (by positivity), Real.mul_rpow (by norm_num) hv.le]
  rw [show (5 / 16 + 5 / 16 : ℝ) = 5 / 8 by norm_num, show (3 / 16 + 3 / 16 : ℝ) = 3 / 8 by norm_num,
    mul_left_comm, ← Real.rpow_add hv, show (5 / 8 + 3 / 8 : ℝ) = 1 by norm_num, Real.rpow_one]

/-! ## Lemma lem:stirling(a) -/

/-- **Lemma lem:stirling(a)** (lines 1495-1497): for every compact interval [c₁, c₂] ⊂ (−3/8, ∞)
    there is C = C(c₁,c₂) such that, uniformly for κ ∈ {0,1}, |α|,|β| ≤ 1/8, real t and
    c₁ ≤ Re u ≤ c₂,
      |g_κ(u;α,β,t)| ≤ C (1 + |t| + |Im u|)^{Re u} (1 + |Im u|). -/
theorem exists_norm_gK_le (c₁ c₂ : ℝ) (hc₁ : -3 / 8 < c₁) (hc : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : ℕ), κ ≤ 1 → ∀ (α β : ℂ), ‖α‖ ≤ 1 / 8 → ‖β‖ ≤ 1 / 8 →
      ∀ (t : ℝ) (u : ℂ), c₁ ≤ u.re → u.re ≤ c₂ →
        ‖gK κ α β t u‖ ≤ C * (1 + |t| + |u.im|) ^ u.re * (1 + |u.im|) := by
  -- Stirling constants for the numerator range [A₀, A₁] and the denominator range [3/16, 13/16]
  obtain ⟨cN, CN, hcN, hCN, hN⟩ := exists_Gamma_two_sided (a₀ := (3 / 8 + c₁) / 2)
    (a₁ := (13 / 8 + c₂) / 2) (by linarith) (by linarith)
  obtain ⟨cD, CD, hcD, hCD, hD⟩ := exists_Gamma_two_sided (a₀ := 3 / 16) (a₁ := 13 / 16)
    (by norm_num) (by norm_num)
  have hπ := Real.pi_pos
  set K : ℝ := (17 / 16 : ℝ) ^ (max c₂ 0 / 2) with hK
  have hK1 : 1 ≤ K := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨CN ^ 2 / cD ^ 2 * Real.exp (Real.pi / 8) * (K ^ 2 * (6 : ℝ) ^ (3 / 8 : ℝ)),
    by positivity, fun κ hκ α β hα hβ t u hu1 hu2 => ?_⟩
  -- notation
  set x : ℝ := u.re with hx
  set v : ℝ := u.im with hv
  set Λ : ℝ := 1 + |t| + |v| with hΛ
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith [abs_nonneg t, abs_nonneg v]
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨hαr1, hαr2⟩ := abs_le.mp (abs_re_le_of_norm_le hα)
  obtain ⟨hβr1, hβr2⟩ := abs_le.mp (abs_re_le_of_norm_le hβ)
  obtain ⟨hαi1, hαi2⟩ := abs_le.mp (abs_im_le_of_norm_le hα)
  obtain ⟨hβi1, hβi2⟩ := abs_le.mp (abs_im_le_of_norm_le hβ)
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hκ1 : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  -- the four Gamma arguments
  set A₁ : ℝ := (1 / 2 + α.re + x + κ) / 2 with hA₁
  set A₂ : ℝ := (1 / 2 + β.re + x + κ) / 2 with hA₂
  set B₁ : ℝ := (1 / 2 + α.re + κ) / 2 with hB₁
  set B₂ : ℝ := (1 / 2 + β.re + κ) / 2 with hB₂
  set Y₁ : ℝ := (α.im + t + v) / 2 with hY₁
  set Y₂ : ℝ := (β.im - t + v) / 2 with hY₂
  set T₁ : ℝ := (α.im + t) / 2 with hT₁
  set T₂ : ℝ := (β.im - t) / 2 with hT₂
  have hz₁ : (s1 α t + u + κ) / 2 = (A₁ : ℂ) + (Y₁ : ℂ) * I := by
    rw [← re_add_im ((s1 α t + u + κ) / 2), re_gK_arg1, im_gK_arg1]
  have hz₂ : (s2 β t + u + κ) / 2 = (A₂ : ℂ) + (Y₂ : ℂ) * I := by
    rw [← re_add_im ((s2 β t + u + κ) / 2), re_gK_arg2, im_gK_arg2]
  have hd₁ : (s1 α t + κ) / 2 = (B₁ : ℂ) + (T₁ : ℂ) * I := by
    rw [← re_add_im ((s1 α t + κ) / 2), re_gK_den1]
    congr 2
    rw [hT₁]; simp [s1]
  have hd₂ : (s2 β t + κ) / 2 = (B₂ : ℂ) + (T₂ : ℂ) * I := by
    rw [← re_add_im ((s2 β t + κ) / 2), re_gK_den2]
    congr 2
    rw [hT₂]; simp [s2]
  clear_value A₁ A₂ B₁ B₂ Y₁ Y₂ T₁ T₂ Λ x v
  -- the Stirling bounds
  have hA₁r : (3 / 8 + c₁) / 2 ≤ A₁ ∧ A₁ ≤ (13 / 8 + c₂) / 2 := by
    rw [hA₁]; constructor <;> linarith
  have hA₂r : (3 / 8 + c₁) / 2 ≤ A₂ ∧ A₂ ≤ (13 / 8 + c₂) / 2 := by
    rw [hA₂]; constructor <;> linarith
  have hB₁r : 3 / 16 ≤ B₁ ∧ B₁ ≤ 13 / 16 := by rw [hB₁]; constructor <;> linarith
  have hB₂r : 3 / 16 ≤ B₂ ∧ B₂ ≤ 13 / 16 := by rw [hB₂]; constructor <;> linarith
  have F1 := (hN A₁ Y₁ hA₁r.1 hA₁r.2).2
  have F2 := (hN A₂ Y₂ hA₂r.1 hA₂r.2).2
  have F3 := (hD B₁ T₁ hB₁r.1 hB₁r.2).1
  have F4 := (hD B₂ T₂ hB₂r.1 hB₂r.2).1
  -- shorthand for the pieces
  set P₁ : ℝ := (1 + |Y₁|) ^ (A₁ - 1 / 2) with hP₁
  set P₂ : ℝ := (1 + |Y₂|) ^ (A₂ - 1 / 2) with hP₂
  set Q₁ : ℝ := (1 + |T₁|) ^ (B₁ - 1 / 2) with hQ₁
  set Q₂ : ℝ := (1 + |T₂|) ^ (B₂ - 1 / 2) with hQ₂
  set E₁ : ℝ := Real.exp (-(Real.pi * |Y₁|) / 2) with hE₁
  set E₂ : ℝ := Real.exp (-(Real.pi * |Y₂|) / 2) with hE₂
  set G₁ : ℝ := Real.exp (-(Real.pi * |T₁|) / 2) with hG₁
  set G₂ : ℝ := Real.exp (-(Real.pi * |T₂|) / 2) with hG₂
  have hP₁0 : 0 < P₁ := by positivity
  have hP₂0 : 0 < P₂ := by positivity
  have hQ₁0 : 0 < Q₁ := by positivity
  have hQ₂0 : 0 < Q₂ := by positivity
  have hE₁0 : 0 < E₁ := Real.exp_pos _
  have hE₂0 : 0 < E₂ := Real.exp_pos _
  have hG₁0 : 0 < G₁ := Real.exp_pos _
  have hG₂0 : 0 < G₂ := Real.exp_pos _
  -- the exponential factor: E₁E₂/(G₁G₂) ≤ e^{π/8}
  have hYsum : |t| - 1 / 8 ≤ |Y₁| + |Y₂| := by
    have h := abs_sub Y₁ Y₂
    have : Y₁ - Y₂ = t + (α.im - β.im) / 2 := by rw [hY₁, hY₂]; ring
    rw [this] at h
    have h2 : |t| - |(α.im - β.im) / 2| ≤ |t + (α.im - β.im) / 2| := by
      have := abs_sub_abs_le_abs_sub t (-((α.im - β.im) / 2))
      rwa [abs_neg, sub_neg_eq_add] at this
    have h3 : |(α.im - β.im) / 2| ≤ 1 / 8 := by
      rw [abs_div, abs_two, div_le_iff₀ (by norm_num)]
      rw [abs_le]; constructor <;> linarith
    linarith
  have hTsum : |T₁| + |T₂| ≤ |t| + 1 / 8 := by
    have h1 : |T₁| ≤ (|α.im| + |t|) / 2 := by
      rw [hT₁, abs_div, abs_two]; gcongr; exact abs_add_le _ _
    have h2 : |T₂| ≤ (|β.im| + |t|) / 2 := by
      rw [hT₂, abs_div, abs_two]; gcongr
      calc |β.im - t| ≤ |β.im| + |-t| := abs_add_le _ _
        _ = |β.im| + |t| := by rw [abs_neg]
    have := abs_le.mpr ⟨hαi1, hαi2⟩
    have := abs_le.mpr ⟨hβi1, hβi2⟩
    linarith
  have hExp : E₁ * E₂ / (G₁ * G₂) ≤ Real.exp (Real.pi / 8) := by
    rw [hE₁, hE₂, hG₁, hG₂, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left
      (show (|T₁| + |T₂|) - (|Y₁| + |Y₂|) ≤ 1 / 4 by linarith) hπ.le
    linarith
  -- the polynomial factors
  have hYT₁ : |Y₁| ≤ |T₁| + |v| / 2 := by
    have : Y₁ = T₁ + v / 2 := by rw [hY₁, hT₁]; ring
    rw [this]
    calc |T₁ + v / 2| ≤ |T₁| + |v / 2| := abs_add_le _ _
      _ = |T₁| + |v| / 2 := by rw [abs_div v 2, abs_two]
  have hTY₁ : |T₁| ≤ |Y₁| + |v| / 2 := by
    have : T₁ = Y₁ + -(v / 2) := by rw [hY₁, hT₁]; ring
    rw [this]
    calc |Y₁ + -(v / 2)| ≤ |Y₁| + |-(v / 2)| := abs_add_le _ _
      _ = |Y₁| + |v| / 2 := by rw [abs_neg, abs_div v 2, abs_two]
  have hYT₂ : |Y₂| ≤ |T₂| + |v| / 2 := by
    have : Y₂ = T₂ + v / 2 := by rw [hY₂, hT₂]; ring
    rw [this]
    calc |T₂ + v / 2| ≤ |T₂| + |v / 2| := abs_add_le _ _
      _ = |T₂| + |v| / 2 := by rw [abs_div v 2, abs_two]
  have hTY₂ : |T₂| ≤ |Y₂| + |v| / 2 := by
    have : T₂ = Y₂ + -(v / 2) := by rw [hY₂, hT₂]; ring
    rw [this]
    calc |Y₂ + -(v / 2)| ≤ |Y₂| + |-(v / 2)| := abs_add_le _ _
      _ = |Y₂| + |v| / 2 := by rw [abs_neg, abs_div v 2, abs_two]
  have hY₁Λ : 1 + |Y₁| ≤ 17 / 16 * Λ := by
    have : |Y₁| ≤ (|α.im| + |t| + |v|) / 2 := by
      rw [hY₁, abs_div, abs_two]; gcongr; exact abs_add_three _ _ _
    have := abs_le.mpr ⟨hαi1, hαi2⟩
    rw [hΛ]; linarith [abs_nonneg t, abs_nonneg v]
  have hY₂Λ : 1 + |Y₂| ≤ 17 / 16 * Λ := by
    have : |Y₂| ≤ (|β.im| + |t| + |v|) / 2 := by
      rw [hY₂, abs_div, abs_two]; gcongr
      calc |β.im - t + v| = |β.im + -t + v| := by ring_nf
        _ ≤ |β.im| + |-t| + |v| := abs_add_three _ _ _
        _ = |β.im| + |t| + |v| := by rw [abs_neg]
    have := abs_le.mpr ⟨hβi1, hβi2⟩
    rw [hΛ]; linarith [abs_nonneg t, abs_nonneg v]
  have hΛY₁ : Λ ≤ 6 * (1 + |v|) * (1 + |Y₁|) := by
    -- Λ ≤ 1 + |t+v| + 2|v| ≤ 3(1+|Y₁|)(1+2|v|)
    have h1 : |t| ≤ |t + v| + |v| := by
      calc |t| = |(t + v) + -v| := by ring_nf
        _ ≤ |t + v| + |-v| := abs_add_le _ _
        _ = |t + v| + |v| := by rw [abs_neg]
    have h2 : |t + v| ≤ 2 * |Y₁| + 1 / 8 := by
      have : t + v = 2 * Y₁ + -α.im := by rw [hY₁]; ring
      rw [this]
      calc |2 * Y₁ + -α.im| ≤ |2 * Y₁| + |-α.im| := abs_add_le _ _
        _ = 2 * |Y₁| + |α.im| := by rw [abs_neg, abs_mul, abs_two]
        _ ≤ 2 * |Y₁| + 1 / 8 := by linarith [abs_le.mpr ⟨hαi1, hαi2⟩]
    rw [hΛ, show 6 * (1 + |v|) * (1 + |Y₁|) = 6 + 6 * |v| + 6 * |Y₁| + 6 * (|Y₁| * |v|) by ring]
    linarith [abs_nonneg Y₁, abs_nonneg v, mul_nonneg (abs_nonneg Y₁) (abs_nonneg v)]
  have hΛY₂ : Λ ≤ 6 * (1 + |v|) * (1 + |Y₂|) := by
    have h1 : |t| ≤ |v - t| + |v| := by
      calc |t| = |-(v - t) + v| := by ring_nf
        _ ≤ |-(v - t)| + |v| := abs_add_le _ _
        _ = |v - t| + |v| := by rw [abs_neg]
    have h2 : |v - t| ≤ 2 * |Y₂| + 1 / 8 := by
      have : v - t = 2 * Y₂ + -β.im := by rw [hY₂]; ring
      rw [this]
      calc |2 * Y₂ + -β.im| ≤ |2 * Y₂| + |-β.im| := abs_add_le _ _
        _ = 2 * |Y₂| + |β.im| := by rw [abs_neg, abs_mul, abs_two]
        _ ≤ 2 * |Y₂| + 1 / 8 := by linarith [abs_le.mpr ⟨hβi1, hβi2⟩]
    rw [hΛ, show 6 * (1 + |v|) * (1 + |Y₂|) = 6 + 6 * |v| + 6 * |Y₂| + 6 * (|Y₂| * |v|) by ring]
    linarith [abs_nonneg Y₂, abs_nonneg v, mul_nonneg (abs_nonneg Y₂) (abs_nonneg v)]
  have hA₁e : A₁ - 1 / 2 = B₁ - 1 / 2 + x / 2 := by rw [hA₁, hB₁]; ring
  have hA₂e : A₂ - 1 / 2 = B₂ - 1 / 2 + x / 2 := by rw [hA₂, hB₂]; ring
  have hx1 : -3 / 8 ≤ x := by linarith
  have R1 : P₁ / Q₁ ≤ (1 + |v|) ^ (5 / 16 : ℝ) * Λ ^ (x / 2) * (K * (6 * (1 + |v|)) ^ (3 / 16 : ℝ)) := by
    rw [hP₁, hQ₁, hA₁e, hK]
    exact ratio_factor_le hYT₁ hTY₁ hB₁r.1 hB₁r.2 hx1 hu2 hΛ1 hY₁Λ hΛY₁
  have R2 : P₂ / Q₂ ≤ (1 + |v|) ^ (5 / 16 : ℝ) * Λ ^ (x / 2) * (K * (6 * (1 + |v|)) ^ (3 / 16 : ℝ)) := by
    rw [hP₂, hQ₂, hA₂e, hK]
    exact ratio_factor_le hYT₂ hTY₂ hB₂r.1 hB₂r.2 hx1 hu2 hΛ1 hY₂Λ hΛY₂
  -- assemble
  have hnum : ‖Complex.Gamma ((s1 α t + u + κ) / 2)‖ * ‖Complex.Gamma ((s2 β t + u + κ) / 2)‖ ≤
      (CN * P₁ * E₁) * (CN * P₂ * E₂) := by
    rw [hz₁, hz₂]
    exact mul_le_mul F1 F2 (norm_nonneg _) (by positivity)
  have hden : (cD * Q₁ * G₁) * (cD * Q₂ * G₂) ≤
      ‖Complex.Gamma ((s1 α t + κ) / 2)‖ * ‖Complex.Gamma ((s2 β t + κ) / 2)‖ := by
    rw [hd₁, hd₂]
    exact mul_le_mul F3 F4 (by positivity) (norm_nonneg _)
  have hdenpos : 0 < (cD * Q₁ * G₁) * (cD * Q₂ * G₂) := by positivity
  unfold gK
  rw [norm_div, norm_mul, norm_mul]
  have hΛx : Λ ^ (x / 2) * Λ ^ (x / 2) = Λ ^ x := by
    rw [← Real.rpow_add hΛ0]; congr 1; ring
  calc ‖Complex.Gamma ((s1 α t + u + κ) / 2)‖ * ‖Complex.Gamma ((s2 β t + u + κ) / 2)‖ /
        (‖Complex.Gamma ((s1 α t + κ) / 2)‖ * ‖Complex.Gamma ((s2 β t + κ) / 2)‖)
      ≤ (CN * P₁ * E₁) * (CN * P₂ * E₂) / ((cD * Q₁ * G₁) * (cD * Q₂ * G₂)) :=
        div_le_div₀ (by positivity) hnum hdenpos hden
    _ = CN ^ 2 / cD ^ 2 * (E₁ * E₂ / (G₁ * G₂)) * ((P₁ / Q₁) * (P₂ / Q₂)) := by
        field_simp
    _ ≤ CN ^ 2 / cD ^ 2 * Real.exp (Real.pi / 8) *
        (((1 + |v|) ^ (5 / 16 : ℝ) * Λ ^ (x / 2) * (K * (6 * (1 + |v|)) ^ (3 / 16 : ℝ))) *
         ((1 + |v|) ^ (5 / 16 : ℝ) * Λ ^ (x / 2) * (K * (6 * (1 + |v|)) ^ (3 / 16 : ℝ)))) := by
        gcongr
    _ = CN ^ 2 / cD ^ 2 * Real.exp (Real.pi / 8) * (K ^ 2 * ((1 + |v|) ^ (5 / 16 : ℝ) *
          (1 + |v|) ^ (5 / 16 : ℝ) * ((6 * (1 + |v|)) ^ (3 / 16 : ℝ) *
          (6 * (1 + |v|)) ^ (3 / 16 : ℝ))) * (Λ ^ (x / 2) * Λ ^ (x / 2))) := by ring
    _ = CN ^ 2 / cD ^ 2 * Real.exp (Real.pi / 8) * (K ^ 2 * (6 : ℝ) ^ (3 / 8 : ℝ)) *
          Λ ^ x * (1 + |v|) := by
        rw [v_factors_eq, hΛx]; ring

end ZetaGap.Paper1
