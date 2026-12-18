/-
  ZetaGap/Paper1/M7Moments.lean -- Theorem 7.2 (thm:moments) of paper 1 (milestone M7),
  lines 2070-2113 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`, and with it the field
  `moments` of `MomentsInput`, hence Theorem 1.1, from the hypothesis structures
  `ZetaRHBounds` (lem:zetaRH), `LindelofBounds` (lem:lindelof) and the conclusion of
  Lemma lem:scaling (`ScalingConclusion`, taken as a hypothesis in this file; it is proved
  from `ZetaRHBounds` by `scalingConclusion_holds` (S4ScalingFinal.lean, M6f) and discharged
  in M7Final.lean).

  The proof follows the paper's (lines 2088-2113):
    Σ_χ S₁(χ) = Σ_χ R₁(χ) − Σ_χ I₁(χ̄) = Σ_χ R₁(χ) − Main₁ − E₁ − E'₁,
    Σ_χ S₂(χ) = Σ_χ (M₁ + M₂)(χ) − 2 Re Σ_χ I₂(χ) = Σ_χ (M₁ + M₂)(χ) − 2 Re(Main₂ + E₂ + E'₂)
  (Proposition 2.4, `contour_identity_strong`; (eq:split), `split_one`, `split_two`), then
  Lemma lem:R1 (`lemR1_M7`), Theorem thm:principal (`thmPrincipal`), Theorem thm:cont
  (`thm_cont`), Proposition prop:nonprincipal (`propNonprincipal`), Proposition prop:Eprime
  (`Eprime_a1_le`, `Eprime_a2_le`), 𝒦 ≤ q^{7/ω²} (`Kcal_le_q_rpow'`), e^{1/σ²} = q^{1/ω²}
  (`exp_div_sigma_sq_M7`) and Proposition prop:Q (`Q1_zero_admissible`, `lam_eq_of_Q2`).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.M7R1
import ZetaGap.Paper1.M7Asymp
import ZetaGap.Paper1.MomentsInput
import ZetaGap.Paper1.S4Principal
import ZetaGap.Paper1.S4Nonprincipal
import ZetaGap.Paper1.S4Eprime

open DirichletCharacter Complex Filter

namespace ZetaGap.Paper1

/-! ## The inverse of q modulo k -/

/-- For q prime and y < q there is q̄ with q q̄ ≡ 1 (mod k) for every 1 ≤ k ≤ y (the
    hypothesis of Proposition prop:exact; every such k is prime to q). -/
theorem exists_qbar_M7 {θ : ℝ} {q : ℕ} (hq : q.Prime) (hy : ylen θ q < q) :
    ∃ qb : ℕ → ℤ, ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k] := by
  refine ⟨fun k => (((q : ZMod k)⁻¹).val : ℤ), fun k hk => ?_⟩
  obtain ⟨hk1, hky⟩ := Finset.mem_Icc.1 hk
  have hy0 : 0 ≤ ylen θ q := by unfold ylen; positivity
  have hkq : k < q := by
    have h1 : (k : ℝ) ≤ ylen θ q := (Nat.le_floor_iff hy0).mp hky
    exact_mod_cast h1.trans_lt hy
  have hcop : Nat.Coprime q k := by
    exact (Nat.Prime.coprime_iff_not_dvd hq).mpr
      (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
  have : NeZero k := ⟨by omega⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id, ZMod.coe_mul_inv_eq_one q hcop]

/-! ## The two sums over the characters (lines 2088-2091) -/

section Sums

variable {q : ℕ} [NeZero q]

/-- Σ_χ S₁(χ) = Σ_χ R₁(χ) − (Main₁ + E₁ + E'₁) (Proposition 2.4 and (eq:split)). -/
theorem sum_S1_eq_M7 (θ : ℝ) (P : Polynomial ℝ) (hq : q.Prime) (hy : ylen θ q < q)
    (hσ0 : 0 < sigma q) (hσ1 : sigma q ≤ 1) {T : ℝ} (hT : 0 < T) (qb : ℕ → ℤ)
    (hqb : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k]) :
    ∑ χ ∈ nonprincipal q, S1 θ P q χ T =
      (∑ χ ∈ nonprincipal q, R1 θ P q χ (sigma q) T) -
        (MainNu θ P q (sigma q) T (cplxAF a1) + Enu θ P q (sigma q) T (cplxAF a1) qb +
          Eprime θ P q (sigma q) T (cplxAF a1)) := by
  have h : ∀ χ ∈ nonprincipal q, S1 θ P q χ T =
      R1 θ P q χ (sigma q) T - I1 θ P q χ⁻¹ (sigma q) T := fun χ hχ =>
    (contour_identity_strong q hq θ P (sigma q) T hσ0 χ (mem_nonprincipal_sct hχ)).2.2.2.2.2.2.2.1
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib,
    split_one hσ0 hσ1 hT θ P hq hy qb hqb]
  rfl

/-- Σ_χ S₂(χ) = Σ_χ (M₁ + M₂)(χ) − 2 Re(Main₂ + E₂ + E'₂) (Proposition 2.4 and (eq:split)). -/
theorem sum_S2_eq_M7 (θ : ℝ) (P : Polynomial ℝ) (hq : q.Prime) (hy : ylen θ q < q)
    (hσ0 : 0 < sigma q) (hσ1 : sigma q ≤ 1) {T : ℝ} (hT : 0 < T) (qb : ℕ → ℤ)
    (hqb : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k]) :
    ∑ χ ∈ nonprincipal q, S2 θ P q χ T =
      ((((∑ χ ∈ nonprincipal q, M1 θ P q χ (sigma q) T) +
          (∑ χ ∈ nonprincipal q, M2 θ P q χ (sigma q) T)) -
        2 * (MainNu θ P q (sigma q) T (cplxAF (a2 θ P q)) +
          Enu θ P q (sigma q) T (cplxAF (a2 θ P q)) qb +
          Eprime θ P q (sigma q) T (cplxAF (a2 θ P q))).re : ℝ) : ℂ) := by
  have h : ∀ χ ∈ nonprincipal q, S2 θ P q χ T =
      ((M1 θ P q χ (sigma q) T + M2 θ P q χ (sigma q) T : ℝ) : ℂ) -
        2 * ((I2 θ P q χ (sigma q) T).re : ℂ) := fun χ hχ =>
    (contour_identity_strong q hq θ P (sigma q) T hσ0 χ (mem_nonprincipal_sct hχ)).2.2.2.2.2.2.2.2
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
    ← Complex.ofReal_sum, ← Complex.re_sum, split_two hσ0 hσ1 hT θ P hq hy qb hqb,
    Finset.sum_add_distrib]
  push_cast
  rfl

end Sums

/-! ## Absorbing the error terms into ε (q−2) 𝔪(w) L^k -/

/-- A term ≤ c (m₀/3) q is ≤ c (q−2) 𝔪 L^k when 𝔪 ≥ m₀ > 0, q ≥ 3, L ≥ 1. -/
theorem absorb_M7 {q m m₀ L t c : ℝ} (hq : 3 ≤ q) (hm₀ : 0 < m₀) (hm : m₀ ≤ m) (hL : 1 ≤ L)
    (hc : 0 ≤ c) (k : ℕ) (ht : t ≤ c * (m₀ / 3) * q) : t ≤ c * ((q - 2) * m * L ^ k) := by
  have hLk : 1 ≤ L ^ k := one_le_pow₀ hL
  have h1 : (m₀ / 3) * q ≤ (q - 2) * m₀ := by nlinarith
  have h2 : (q - 2) * m₀ ≤ (q - 2) * m * L ^ k := by
    have : (q - 2) * m₀ ≤ (q - 2) * m := mul_le_mul_of_nonneg_left hm (by linarith)
    have : (q - 2) * m ≤ (q - 2) * m * L ^ k := le_mul_of_one_le_right (by nlinarith) hLk
    linarith
  calc t ≤ c * (m₀ / 3) * q := ht
    _ = c * ((m₀ / 3) * q) := by ring
    _ ≤ c * ((q - 2) * m * L ^ k) := mul_le_mul_of_nonneg_left (h1.trans h2) hc

/-- The log-type term: C q 𝔪 L^j ℓ ≤ c (q−2)𝔪L^{j+1} when ℓ ≤ η L, 3Cη ≤ c. -/
theorem absorb_log_M7 {q m L ℓ C η c : ℝ} (hq : 3 ≤ q) (hm : 0 ≤ m) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hη : 0 ≤ η) (hℓ : ℓ ≤ η * L) (hCη : 3 * C * η ≤ c) (j : ℕ) :
    C * q * m * L ^ j * ℓ ≤ c * ((q - 2) * m * L ^ (j + 1)) := by
  have hq0 : 0 ≤ q := by linarith
  have hY : 0 ≤ m * L ^ (j + 1) := by positivity
  have hc : 0 ≤ c := le_trans (by positivity) hCη
  calc C * q * m * L ^ j * ℓ ≤ C * q * m * L ^ j * (η * L) :=
        mul_le_mul_of_nonneg_left hℓ (by positivity)
    _ = (3 * C * η) * (q / 3) * (m * L ^ (j + 1)) := by ring
    _ ≤ c * (q - 2) * (m * L ^ (j + 1)) := by
        apply mul_le_mul_of_nonneg_right _ hY
        exact mul_le_mul hCη (by linarith) (by positivity) hc
    _ = c * ((q - 2) * m * L ^ (j + 1)) := by ring

/-- The term 𝔪 L^k |c'| with |c'| ≤ c (q−2). -/
theorem absorb_const_M7 {q m L c c' : ℝ} (hm : 0 ≤ m) (hL : 0 ≤ L) (k : ℕ)
    (h : |c'| ≤ c * (q - 2)) : |m * L ^ k * c'| ≤ c * ((q - 2) * m * L ^ k) := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ m * L ^ k)]
  calc m * L ^ k * |c'| ≤ m * L ^ k * (c * (q - 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = c * ((q - 2) * m * L ^ k) := by ring

/-- The bound of lem:R1 (`lemR1_M7`) is at most 3c(q−2)𝔪L² under the conditions that hold for
    large q in the window: D₀ ≤ η L with 6η ≤ c, the tail 𝒯 small, and the power condition. -/
theorem r1_term_le_M7 {q L m m₀ T D tl e p CR η c : ℝ}
    (hq : 3 ≤ q) (hL : 1 ≤ L) (hm₀ : 0 < m₀) (hm : m₀ ≤ m) (hCR : 0 ≤ CR) (hc : 0 ≤ c)
    (hD0 : 0 ≤ D) (hD : D ≤ η * L) (hη1 : η ≤ 1) (hη : 6 * η ≤ c)
    (htlm : tl ≤ m₀) (htlq : CR * (L + CR) ^ 2 * tl ≤ c * (m₀ / 3))
    (hp : 0 ≤ p) (he : 0 ≤ e)
    (hpow : (1 + p) * e * ((T + 2) ^ 2 + 1) * (CR * (L + CR) ^ 2) ≤ c / 3 * q * L ^ 2) :
    (q - 1) * m * ((2 * L + D) * D) +
        CR * (L + CR) ^ 2 * (q * tl + (1 + p) * e * ((T + 2) ^ 2 * m + tl)) ≤
      3 * (c * ((q - 2) * m * L ^ 2)) := by
  have hm0 : 0 ≤ m := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hη0 : 0 ≤ η := by nlinarith
  -- the relative error
  have p1 : (q - 1) * m * ((2 * L + D) * D) ≤ c * ((q - 2) * m * L ^ 2) := by
    have hDL : D ≤ L := by nlinarith
    have h3 : (2 * L + D) * D ≤ 3 * η * L ^ 2 := by nlinarith
    have hq1 : q - 1 ≤ 2 * (q - 2) := by linarith
    calc (q - 1) * m * ((2 * L + D) * D) ≤ (2 * (q - 2)) * m * (3 * η * L ^ 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hq1 hm0) h3 (by positivity)
          nlinarith
      _ = (6 * η) * ((q - 2) * m * L ^ 2) := by ring
      _ ≤ c * ((q - 2) * m * L ^ 2) := by
          apply mul_le_mul_of_nonneg_right hη; have : 0 ≤ q - 2 := by linarith
          positivity
  -- the tail of the n = 1 part
  have p2 : CR * (L + CR) ^ 2 * (q * tl) ≤ c * ((q - 2) * m * L ^ 2) := by
    apply absorb_M7 hq hm₀ hm hL hc 2
    calc CR * (L + CR) ^ 2 * (q * tl) = (CR * (L + CR) ^ 2 * tl) * q := by ring
      _ ≤ c * (m₀ / 3) * q := mul_le_mul_of_nonneg_right htlq (by linarith)
  -- the terms n ≥ 2 and the term −1_{κ=0}
  have p3 : CR * (L + CR) ^ 2 * ((1 + p) * e * ((T + 2) ^ 2 * m + tl)) ≤
      c * ((q - 2) * m * L ^ 2) := by
    have htm : (T + 2) ^ 2 * m + tl ≤ ((T + 2) ^ 2 + 1) * m := by nlinarith
    have hK : 0 ≤ CR * (L + CR) ^ 2 * ((1 + p) * e) := by positivity
    calc CR * (L + CR) ^ 2 * ((1 + p) * e * ((T + 2) ^ 2 * m + tl))
        = CR * (L + CR) ^ 2 * ((1 + p) * e) * ((T + 2) ^ 2 * m + tl) := by ring
      _ ≤ CR * (L + CR) ^ 2 * ((1 + p) * e) * (((T + 2) ^ 2 + 1) * m) :=
          mul_le_mul_of_nonneg_left htm hK
      _ = ((1 + p) * e * ((T + 2) ^ 2 + 1) * (CR * (L + CR) ^ 2)) * m := by ring
      _ ≤ (c / 3 * q * L ^ 2) * m := mul_le_mul_of_nonneg_right hpow hm0
      _ = c * (q / 3 * m * L ^ 2) := by ring
      _ ≤ c * ((q - 2) * m * L ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hc
          have : q / 3 ≤ q - 2 := by linarith
          have : 0 ≤ m * L ^ 2 := by positivity
          nlinarith
  have e : CR * (L + CR) ^ 2 * (q * tl + (1 + p) * e * ((T + 2) ^ 2 * m + tl)) =
      CR * (L + CR) ^ 2 * (q * tl) +
        CR * (L + CR) ^ 2 * ((1 + p) * e * ((T + 2) ^ 2 * m + tl)) := by
    ring
  rw [e]
  linarith

/-- q^a q^b q^c ≤ q^d for q ≥ 1 and a + b + c ≤ d. -/
theorem rpow3_le_M7 {q a b c d : ℝ} (hq : 1 ≤ q) (h : a + b + c ≤ d) :
    q ^ a * q ^ b * q ^ c ≤ q ^ d := by
  have hq0 : 0 < q := by linarith
  rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
  exact Real.rpow_le_rpow_of_exponent_le hq h

/-- The final combination for S₁ (eight slots of size cX). -/
theorem s1_final_M7 {zS zR zM zE zE' : ℂ} {r1m mm d tgt X c ε : ℝ}
    (hid : zS - (tgt : ℂ) = (zR - (r1m : ℂ)) - (zM - (mm : ℂ)) - zE - zE' + (d : ℂ))
    (h1 : ‖zR - (r1m : ℂ)‖ ≤ 3 * (c * X)) (h2 : ‖zM - (mm : ℂ)‖ ≤ 2 * (c * X))
    (h3 : ‖zE‖ ≤ c * X) (h4 : ‖zE'‖ ≤ c * X) (h5 : |d| ≤ c * X) (hX : 0 ≤ X)
    (h8 : 8 * c ≤ ε) : ‖zS - (tgt : ℂ)‖ ≤ ε * X := by
  rw [hid]
  have hd : ‖(d : ℂ)‖ = |d| := Complex.norm_real d
  have := norm_add_le ((zR - (r1m : ℂ)) - (zM - (mm : ℂ)) - zE - zE') (d : ℂ)
  have := norm_sub_le ((zR - (r1m : ℂ)) - (zM - (mm : ℂ)) - zE) zE'
  have := norm_sub_le ((zR - (r1m : ℂ)) - (zM - (mm : ℂ))) zE
  have := norm_sub_le (zR - (r1m : ℂ)) (zM - (mm : ℂ))
  have : 8 * c * X ≤ ε * X := mul_le_mul_of_nonneg_right h8 hX
  linarith

/-- The final combination for S₂ (thirteen slots of size cX). -/
theorem s2_final_M7 {a1 a2 x d tgt X c ε : ℝ} {zM zE zE' : ℂ} {mm : ℝ}
    (hid : x - tgt = a1 + a2 - 2 * (zM - (mm : ℂ)).re - 2 * zE.re - 2 * zE'.re + d)
    (h1 : |a1| ≤ 2 * (c * X)) (h2 : |a2| ≤ 2 * (c * X)) (h3 : ‖zM - (mm : ℂ)‖ ≤ 2 * (c * X))
    (h4 : ‖zE‖ ≤ c * X) (h5 : ‖zE'‖ ≤ c * X) (h6 : |d| ≤ c * X) (hX : 0 ≤ X)
    (h13 : 13 * c ≤ ε) : ‖((x : ℝ) : ℂ) - ((tgt : ℝ) : ℂ)‖ ≤ ε * X := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hid]
  have r1 := Complex.abs_re_le_norm (zM - (mm : ℂ))
  have r2 := Complex.abs_re_le_norm zE
  have r3 := Complex.abs_re_le_norm zE'
  have : 13 * c * X ≤ ε * X := mul_le_mul_of_nonneg_right h13 hX
  have hab : ∀ u : ℝ, -|u| ≤ u ∧ u ≤ |u| := fun u => ⟨neg_abs_le u, le_abs_self u⟩
  rw [abs_le]
  constructor <;>
  · have := hab a1; have := hab a2; have := hab d
    have := hab (zM - (mm : ℂ)).re; have := hab zE.re; have := hab zE'.re
    linarith

/-! ## The power-type error terms for large q -/

/-- L^A-powers: (1+T)² ≤ 4 L^{2A} and (T+2)² + 1 ≤ 10 L^{2A} for 0 ≤ T ≤ L^A, L ≥ 1. -/
theorem window_sq_le_M7 {L A T : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A) (hT : 0 ≤ T) (hTA : T ≤ L ^ A) :
    (1 + T) ^ 2 ≤ 4 * L ^ (A * 2) ∧ (T + 2) ^ 2 + 1 ≤ 10 * L ^ (A * 2) := by
  have hL0 : 0 < L := by linarith
  have hLA1 : 1 ≤ L ^ A := Real.one_le_rpow hL hA
  have e : L ^ (A * 2) = (L ^ A) ^ 2 := by
    rw [Real.rpow_mul hL0.le]; norm_cast
  rw [e]
  constructor <;> nlinarith

/-- The term C₂ 𝒦 q^{1/2+1/16} of thm:principal, with 𝒦 ≤ q^{(1/2−θ)/4}. -/
theorem principal_pow_small_M7 {q K C L θ R : ℝ} (hq : 1 ≤ q) (hθ : 0 < θ) (hC : 0 ≤ C)
    (hK : K ≤ q ^ ((1 / 2 - θ) / 4))
    (hcond : C * q ^ (1 - 5 / 16 : ℝ) * L ^ (0 : ℝ) ≤ R) :
    C * K * q ^ (1 / 2 + 1 / 16 : ℝ) ≤ R := by
  rw [Real.rpow_zero, mul_one] at hcond
  have h := rpow3_le_M7 (a := (1 / 2 - θ) / 4) (b := 1 / 2 + 1 / 16) (c := 0) (d := 1 - 5 / 16)
    hq (by linarith)
  rw [Real.rpow_zero, mul_one] at h
  calc C * K * q ^ (1 / 2 + 1 / 16 : ℝ) ≤ C * q ^ ((1 / 2 - θ) / 4) * q ^ (1 / 2 + 1 / 16 : ℝ) := by
        gcongr
    _ = C * (q ^ ((1 / 2 - θ) / 4) * q ^ (1 / 2 + 1 / 16 : ℝ)) := by ring
    _ ≤ C * q ^ (1 - 5 / 16 : ℝ) := mul_le_mul_of_nonneg_left h hC
    _ ≤ R := hcond

/-- The term C 𝒦 y^{1+13ε} q^{1/2+7ε} of prop:nonprincipal, for ε ≤ (1/2−θ)/40. -/
theorem nonprincipal_pow_small_M7 {q K y C L θ εn R : ℝ} (hq : 1 ≤ q) (hθ : 0 < θ)
    (hθ2 : θ < 1 / 2) (hεn : εn ≤ (1 / 2 - θ) / 40) (hC : 0 ≤ C)
    (hK : K ≤ q ^ ((1 / 2 - θ) / 4)) (hy : y = q ^ θ)
    (hcond : C * q ^ (1 - (1 / 2 - θ) / 4) * L ^ (0 : ℝ) ≤ R) :
    C * K * y ^ (1 + 13 * εn) * q ^ (1 / 2 + 7 * εn) ≤ R := by
  have hq0 : 0 ≤ q := by linarith
  rw [Real.rpow_zero, mul_one] at hcond
  rw [hy, ← Real.rpow_mul hq0]
  have h := rpow3_le_M7 (a := (1 / 2 - θ) / 4) (b := θ * (1 + 13 * εn)) (c := 1 / 2 + 7 * εn)
    (d := 1 - (1 / 2 - θ) / 4) hq (by nlinarith)
  calc C * K * q ^ (θ * (1 + 13 * εn)) * q ^ (1 / 2 + 7 * εn)
      ≤ C * q ^ ((1 / 2 - θ) / 4) * q ^ (θ * (1 + 13 * εn)) * q ^ (1 / 2 + 7 * εn) := by gcongr
    _ = C * (q ^ ((1 / 2 - θ) / 4) * q ^ (θ * (1 + 13 * εn)) * q ^ (1 / 2 + 7 * εn)) := by ring
    _ ≤ C * q ^ (1 - (1 / 2 - θ) / 4) := mul_le_mul_of_nonneg_left h hC
    _ ≤ R := hcond

/-- The term EC B e^{1/σ²} y (1+T)^{3/2} L⁵ of prop:Eprime, with e^{1/σ²} ≤ q^{1/9}. -/
theorem eprime_pow_small_M7 {q e y B Bx L A T θ R : ℝ} (hq : 1 ≤ q) (hL : 1 ≤ L) (hA : 0 ≤ A)
    (hT : 0 ≤ T) (hTA : T ≤ L ^ A) (hθ : 0 < θ) (hθ2 : θ < 1 / 2) (he0 : 0 ≤ e)
    (he : e ≤ q ^ (1 / 9 : ℝ)) (hy : y = q ^ θ) (hB : 0 ≤ B)
    (hBx : Bx ≤ (B + 1) ^ 2)
    (hcond : 4 * EC * (B + 1) ^ 2 * q ^ (1 - 7 / 18 : ℝ) * L ^ (A * 2 + 5) ≤ R) :
    EC * Bx * e * y * (1 + T) ^ (3 / 2 : ℝ) * L ^ 5 ≤ R := by
  have hEC : 0 < EC := by unfold EC; have := EC0_pos; positivity
  have hL0 : 0 < L := by linarith
  have hT32 : (1 + T) ^ (3 / 2 : ℝ) ≤ 4 * L ^ (A * 2) := by
    calc (1 + T) ^ (3 / 2 : ℝ) ≤ (1 + T) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (1 + T) ^ 2 := by norm_cast
      _ ≤ _ := (window_sq_le_M7 hL hA hT hTA).1
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hqe : e * y ≤ q ^ (1 - 7 / 18 : ℝ) := by
    have h := rpow3_le_M7 (a := 1 / 9) (b := θ) (c := 0) (d := 1 - 7 / 18) hq (by linarith)
    rw [Real.rpow_zero, mul_one] at h
    rw [hy]; exact (mul_le_mul_of_nonneg_right he (by positivity)).trans h
  have hL5 : L ^ (A * 2) * L ^ 5 = L ^ (A * 2 + 5) := by
    rw [Real.rpow_add hL0]; norm_cast
  calc EC * Bx * e * y * (1 + T) ^ (3 / 2 : ℝ) * L ^ 5
      = EC * Bx * (e * y) * (1 + T) ^ (3 / 2 : ℝ) * L ^ 5 := by ring
    _ ≤ EC * (B + 1) ^ 2 * q ^ (1 - 7 / 18 : ℝ) * (4 * L ^ (A * 2)) * L ^ 5 := by gcongr
    _ = 4 * EC * (B + 1) ^ 2 * q ^ (1 - 7 / 18 : ℝ) * (L ^ (A * 2) * L ^ 5) := by ring
    _ = 4 * EC * (B + 1) ^ 2 * q ^ (1 - 7 / 18 : ℝ) * L ^ (A * 2 + 5) := by rw [hL5]
    _ ≤ R := hcond

/-- The two tail conditions of `r1_term_le_M7` from one condition on L^{2+14A} e^{−1/(2σ²)}. -/
theorem tail_small_M7 {L A σ T CR a m₀ : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hT : 0 ≤ T) (hTA : T ≤ L ^ A) (hCR : 0 ≤ CR) (ha : 0 < a) (hm₀ : 0 < m₀)
    (hcond : 32 * Real.sqrt Real.pi * tailC (4 + 10) * 2 ^ 14 * (CR * (1 + CR) ^ 2 / a + 1 / m₀) *
      L ^ (2 + A * 14) * Real.exp (-1 / (2 * σ ^ 2)) ≤ 1) :
    tailM7 σ T ≤ m₀ ∧ CR * (L + CR) ^ 2 * tailM7 σ T ≤ a := by
  have hL0 : 0 < L := by linarith
  set TC := 32 * Real.sqrt Real.pi * tailC (4 + 10) * 2 ^ 14 with hTC
  have hTC0 : 0 < TC := by rw [hTC]; have := tailC_pos (4 + 10); positivity
  set Ex := Real.exp (-1 / (2 * σ ^ 2)) with hEx
  have hEx0 : 0 < Ex := Real.exp_pos _
  have htl : tailM7 σ T ≤ TC * L ^ (A * 14) * Ex := by
    unfold tailM7
    have hLA1 : 1 ≤ L ^ A := Real.one_le_rpow hL hA
    have h1T : 1 + T ≤ 2 * L ^ A := by linarith
    have e14 : (L ^ A) ^ 14 = L ^ (A * 14) := by
      rw [← Real.rpow_mul_natCast hL0.le]; norm_num
    have hC := tailC_pos (4 + 10)
    calc 32 * Real.sqrt Real.pi * tailC (4 + 10) * (1 + T) ^ (4 + 10) * σ * Ex
        ≤ 32 * Real.sqrt Real.pi * tailC (4 + 10) * (2 * L ^ A) ^ (4 + 10) * 1 * Ex := by gcongr
      _ = TC * L ^ (A * 14) * Ex := by
          rw [show (4 + 10 : ℕ) = 14 by rfl, mul_pow, e14, hTC]; ring
  have hsplit : L ^ (2 + A * 14) = L ^ 2 * L ^ (A * 14) := by
    rw [Real.rpow_add hL0]; norm_cast
  have hLA14 : 1 ≤ L ^ (A * 14) := Real.one_le_rpow hL (by positivity)
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hZ0 : 0 ≤ L ^ (A * 14) * Ex := by positivity
  rw [hsplit] at hcond
  have hW : (CR * (1 + CR) ^ 2 / a + 1 / m₀) * (TC * (L ^ 2 * (L ^ (A * 14) * Ex))) ≤ 1 := by
    calc _ = TC * (CR * (1 + CR) ^ 2 / a + 1 / m₀) * (L ^ 2 * L ^ (A * 14)) * Ex := by ring
      _ ≤ 1 := hcond
  set W := TC * (L ^ 2 * (L ^ (A * 14) * Ex)) with hWdef
  have hW0 : 0 ≤ W := by positivity
  have hLW : TC * L ^ (A * 14) * Ex ≤ W := by
    rw [hWdef]
    have : L ^ (A * 14) * Ex ≤ L ^ 2 * (L ^ (A * 14) * Ex) := le_mul_of_one_le_left hZ0 hL2
    nlinarith
  have hp1 : 0 ≤ CR * (1 + CR) ^ 2 / a := by positivity
  constructor
  · have : 1 / m₀ * W ≤ 1 := by nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_le_one hm₀] at this
    linarith
  · have hLC : (L + CR) ^ 2 ≤ (1 + CR) ^ 2 * L ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2
    have h1 : CR * (1 + CR) ^ 2 / a * W ≤ 1 := by
      have h0 : 0 ≤ 1 / m₀ * W := by positivity
      calc CR * (1 + CR) ^ 2 / a * W ≤ CR * (1 + CR) ^ 2 / a * W + 1 / m₀ * W :=
            le_add_of_nonneg_right h0
        _ = (CR * (1 + CR) ^ 2 / a + 1 / m₀) * W := by ring
        _ ≤ 1 := hW
    have h2 : CR * (1 + CR) ^ 2 * W ≤ a := by
      rw [div_mul_eq_mul_div, div_le_one ha] at h1; exact h1
    calc CR * (L + CR) ^ 2 * tailM7 σ T ≤ CR * ((1 + CR) ^ 2 * L ^ 2) * (TC * L ^ (A * 14) * Ex) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLC hCR) htl (tailM7_nonneg hσ0.le hT)
            (by positivity)
      _ = CR * (1 + CR) ^ 2 * W := by rw [hWdef]; ring
      _ ≤ a := h2

/-- The power condition of `r1_term_le_M7` (lines 2044-2052 with e^{1/σ²} ≤ q^{1/9}). -/
theorem r1_pow_small_M7 {q L A T e CR c : ℝ} (hq : 1 ≤ q) (hL : 1 ≤ L) (hA : 0 ≤ A)
    (hT : 0 ≤ T) (hTA : T ≤ L ^ A) (hCR : 0 ≤ CR) (he0 : 0 ≤ e) (he : e ≤ q ^ (1 / 9 : ℝ))
    (hcond : 20 * CR * (1 + CR) ^ 2 * q ^ (1 - 5 / 36 : ℝ) * L ^ (A * 2) ≤ c / 3 * q) :
    (1 + q ^ (3 / 4 : ℝ)) * e * ((T + 2) ^ 2 + 1) * (CR * (L + CR) ^ 2) ≤ c / 3 * q * L ^ 2 := by
  have hq0 : 0 < q := by linarith
  have h34 : 1 + q ^ (3 / 4 : ℝ) ≤ 2 * q ^ (3 / 4 : ℝ) := by
    have : 1 ≤ q ^ (3 / 4 : ℝ) := Real.one_le_rpow hq (by norm_num)
    linarith
  have hqq : q ^ (3 / 4 : ℝ) * q ^ (1 / 9 : ℝ) = q ^ (1 - 5 / 36 : ℝ) := by
    rw [← Real.rpow_add hq0]; norm_num
  have hT2 := (window_sq_le_M7 hL hA hT hTA).2
  have hLC : (L + CR) ^ 2 ≤ (1 + CR) ^ 2 * L ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2
  calc (1 + q ^ (3 / 4 : ℝ)) * e * ((T + 2) ^ 2 + 1) * (CR * (L + CR) ^ 2)
      ≤ (2 * q ^ (3 / 4 : ℝ)) * q ^ (1 / 9 : ℝ) * (10 * L ^ (A * 2)) *
          (CR * ((1 + CR) ^ 2 * L ^ 2)) := by gcongr
    _ = (20 * CR * (1 + CR) ^ 2 * (q ^ (3 / 4 : ℝ) * q ^ (1 / 9 : ℝ)) * L ^ (A * 2)) * L ^ 2 := by
        ring
    _ ≤ c / 3 * q * L ^ 2 := by
        rw [hqq]; exact mul_le_mul_of_nonneg_right hcond (by positivity)

theorem le_sq_add_one_M7 {B : ℝ} (hB : 0 ≤ B) : B ≤ (B + 1) ^ 2 := by nlinarith

theorem mul_self_le_sq_add_one_M7 {B : ℝ} (hB : 0 ≤ B) : B * B ≤ (B + 1) ^ 2 := by nlinarith

/-- The log-type term of thm:cont: K (q−1)𝔪L³ (ℓ/L) ≤ c(q−2)𝔪L³ for ℓ ≤ ηL, 3 max(K,0) η ≤ c. -/
theorem cont_log_small_M7 {K q m L ℓ η c : ℝ} (hq : 3 ≤ q) (hm : 0 ≤ m) (hL : 1 ≤ L)
    (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ η * L) (hη : 0 ≤ η) (hKη : 3 * max K 0 * η ≤ c) :
    K * ((q - 1) * m * L ^ 3 * (ℓ / L)) ≤ c * ((q - 2) * m * L ^ 3) := by
  have hL0 : 0 < L := by linarith
  have hY0 : 0 ≤ (q - 1) * m * L ^ 3 * (ℓ / L) := by
    have : 0 ≤ q - 1 := by linarith
    positivity
  have e : (q - 1) * m * L ^ 3 * (ℓ / L) = (q - 1) * m * L ^ 2 * ℓ := by
    field_simp
  have h1 : K * ((q - 1) * m * L ^ 3 * (ℓ / L)) ≤ max K 0 * ((q - 1) * m * L ^ 3 * (ℓ / L)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hY0
  have h2 : max K 0 * ((q - 1) * m * L ^ 3 * (ℓ / L)) ≤ max K 0 * q * m * L ^ 2 * ℓ := by
    rw [e]
    have hK := le_max_right K 0
    have : (q - 1) * m * L ^ 2 * ℓ ≤ q * m * L ^ 2 * ℓ := by
      have : 0 ≤ m * L ^ 2 * ℓ := by positivity
      nlinarith
    calc max K 0 * ((q - 1) * m * L ^ 2 * ℓ) ≤ max K 0 * (q * m * L ^ 2 * ℓ) :=
          mul_le_mul_of_nonneg_left this hK
      _ = max K 0 * q * m * L ^ 2 * ℓ := by ring
  have h3 := absorb_log_M7 hq hm hL0.le (le_max_right K 0) hη hℓ hKη 2
  rw [show (2 + 1 : ℕ) = 3 from rfl] at h3
  linarith

/-- The algebra of the S₂ coefficient (lines 2096-2099): with λ = 1/2 + 3θI₂ − 2Q₂^{(0)},
    −(1 + J/θ) + 3(1/2 + θI₂ + J/(3θ)) − 2Q₂^{(0)} = λ. -/
theorem s2_identity_M7 {sM1 sM2 q m L J I Q lm θ : ℝ} {zM zE zE' : ℂ} (hθ : θ ≠ 0)
    (hlam : 1 / 2 + 3 * θ * I - 2 * Q = lm) :
    (sM1 + sM2 - 2 * (zM + zE + zE').re) - (q - 2) * m * L ^ 3 * lm =
      (sM1 + (q - 1) * m * L ^ 3 * (1 + J / θ)) +
        (sM2 - 3 * (q - 1) * m * L ^ 3 * (1 / 2 + θ * I + J / (3 * θ))) -
        2 * (zM - (((q - 1) * m * L ^ 3 * Q : ℝ) : ℂ)).re - 2 * zE.re - 2 * zE'.re +
        m * L ^ 3 * lm := by
  rw [← hlam]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  field_simp
  ring

/-! ## Theorem 7.2 -/

-- The proof of Theorem 7.2 is one long declaration (the inputs of six theorems and seventeen
-- conditions on q); it needs twice the default heartbeat budget.
set_option maxHeartbeats 400000 in -- one long declaration, see the comment above
/-- **Theorem 7.2** (thm:moments, lines 2070-2086): the statement of the field `moments` of
    `MomentsInput`, from `ZetaRHBounds`, `LindelofBounds` and the conclusion of Lemma lem:scaling
    for every θ ∈ (0, 1/2) and every admissible P. The GRH-type hypotheses of the field
    (L(s,ψ) ≠ 0 on Re s > 1/2 for primitive ψ of conductor 1 < K ≤ q^θ) are used for
    Proposition prop:nonprincipal; `RiemannHypothesisStrip` is not used (its consequences enter
    through `ZetaRHBounds`). -/
theorem moments_M7 (hZ : ZetaRHBounds) (hL : LindelofBounds)
    (hS : ∀ (θ : ℝ) (P : Polynomial ℝ), 0 < θ → θ < 1 / 2 → AdmissibleP P →
      ScalingConclusion θ P) :
    ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∀ P : Polynomial ℝ, AdmissibleP P →
    ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∀ ε > (0 : ℝ), ∃ Q₀ : ℕ,
      ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q →
        (∀ (K : ℕ) [NeZero K], 1 < K → (K : ℝ) ≤ (q : ℝ) ^ θ →
          NonvanishingRightOfHalfPrimitive K) →
        RiemannHypothesisStrip →
        ∀ T : ℝ, InWindow A T₀ q T →
          ‖(∑ χ ∈ nonprincipal q, S1 θ P q χ T) -
              (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 2 * (1 / 2 + θ * intP P) : ℝ)‖
            ≤ ε * (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 2) ∧
          ‖(∑ χ ∈ nonprincipal q, S2 θ P q χ T) -
              (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 3 * lam θ P : ℝ)‖
            ≤ ε * (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 3) := by
  intro θ hθ hθ2 P hP A T₀ hA hT₀ ε hε
  have hA0 : 0 ≤ A := by linarith
  have hη' : 0 < 1 / 2 - θ := by linarith
  -- the inputs
  obtain ⟨CR, hCR0, hR1⟩ := lemR1_M7 hθ hP
  obtain ⟨C₁, hC₁0, C₂, hC₂0, hPr⟩ := thmPrincipal hZ hθ (by linarith) hP (hS θ P hθ hθ2 hP)
  obtain ⟨q₀P, hq₀P⟩ := hPr A
  have hmin0 : 0 < min (1 / 2 - θ) (1 / 4) := lt_min hη' (by norm_num)
  obtain ⟨Kc, Q₀c, hcont⟩ := thm_cont hZ hθ hθ2 hP hA hT₀
    (ε := min (1 / 2 - θ) (1 / 4) / 6) (by positivity)
  have hεn0 : 0 < min (1 / 16) ((1 / 2 - θ) / 40) := lt_min (by norm_num) (by positivity)
  obtain ⟨Cn, hCn0, hNP⟩ := propNonprincipal hL hεn0 (min_le_left _ _) hP.1
  obtain ⟨QK, hQK⟩ := Kcal_le_q_rpow' hA0
  -- the constants
  have hπ := Real.pi_pos
  have hm₀ : 0 < T₀ / (2 * Real.pi) := by positivity
  have hc : 0 < ε / 20 := by positivity
  have hcm : 0 < ε / 20 * (T₀ / (2 * Real.pi) / 3) := by positivity
  have hB := Pbound_nonneg P
  have hEC : 0 < EC := by unfold EC; have := EC0_pos; positivity
  have hTC : 0 < 32 * Real.sqrt Real.pi * tailC (4 + 10) * 2 ^ 14 := by
    have := tailC_pos (4 + 10); positivity
  have hηl : 0 < min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) :=
    lt_min one_pos (by have := le_max_right Kc 0; positivity)
  -- the conditions on q
  have ev : ∀ᶠ q : ℕ in atTop,
      3 ≤ q ∧ Q₀c ≤ q ∧ q₀P ≤ q ∧ QK ≤ q ∧
      (∀ T : ℝ, InWindow A T₀ q T → Admissible (sigma q) T) ∧ 1 ≤ Lq q ∧
      (∀ T : ℝ, 0 ≤ T → T ≤ Lq q ^ A →
        Real.log (T + Real.exp 4) + 6 ≤ min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) * Lq q) ∧
      7 / omega q ^ 2 ≤ (1 / 2 - θ) / 4 ∧
      (32 * Real.sqrt Real.pi * tailC (4 + 10) * 2 ^ 14 *
          (CR * (1 + CR) ^ 2 / (ε / 20 * (T₀ / (2 * Real.pi) / 3)) + 1 / (T₀ / (2 * Real.pi)))) *
          Lq q ^ (2 + A * 14) * Real.exp (-1 / (2 * sigma q ^ 2)) ≤ 1 ∧
      20 * CR * (1 + CR) ^ 2 * (q : ℝ) ^ (1 - 5 / 36 : ℝ) * Lq q ^ (A * 2) ≤
        ε / 20 / 3 * q ∧
      C₂ (1 / 16) * (q : ℝ) ^ (1 - 5 / 16 : ℝ) * Lq q ^ (0 : ℝ) ≤
        ε / 20 * (T₀ / (2 * Real.pi) / 3) * q ∧
      Cn * (q : ℝ) ^ (1 - (1 / 2 - θ) / 4) * Lq q ^ (0 : ℝ) ≤
        ε / 20 * (T₀ / (2 * Real.pi) / 3) * q ∧
      4 * EC * (Pbound P + 1) ^ 2 * (q : ℝ) ^ (1 - 7 / 18 : ℝ) * Lq q ^ (A * 2 + 5) ≤
        ε / 20 * (T₀ / (2 * Real.pi) / 3) * q ∧
      max Kc 0 * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * (min (1 / 2 - θ) (1 / 4) / 6))) *
          Lq q ^ (0 : ℝ) ≤ ε / 20 * (T₀ / (2 * Real.pi) / 3) * q ∧
      2 + (|1 / 2 + θ * intP P| + |lam θ P|) / (ε / 20) ≤ (q : ℝ) ∧
      2 ≤ ylen θ q ∧ Lq q ^ A ≤ 1 * (q : ℝ) ^ (1 : ℝ) := by
    obtain ⟨q₂, hq₂⟩ := principal_eventually hθ A 0
    have hdm : 0 < min (1 / 2 - θ) (1 / 4) - 3 * (min (1 / 2 - θ) (1 / 4) / 6) := by linarith
    filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop Q₀c, eventually_ge_atTop q₀P,
      eventually_ge_atTop QK, eventually_admissible_M7 hA0 hT₀,
      tendsto_Lq.eventually_ge_atTop 1, eventually_log_le_M7 hA0 hηl,
      eventually_seven_div_omega_sq_le_M7 (by positivity : 0 < (1 / 2 - θ) / 4),
      eventually_exp_sigma_sct (C := 32 * Real.sqrt Real.pi * tailC (4 + 10) * 2 ^ 14 *
          (CR * (1 + CR) ^ 2 / (ε / 20 * (T₀ / (2 * Real.pi) / 3)) + 1 / (T₀ / (2 * Real.pi))))
        (by positivity) (2 + A * 14),
      eventually_pow_le_M7 (by norm_num : (0 : ℝ) < 5 / 36) (A * 2)
        (by positivity : (0 : ℝ) ≤ 20 * CR * (1 + CR) ^ 2) (by positivity : 0 < ε / 20 / 3),
      eventually_pow_le_M7 (by norm_num : (0 : ℝ) < 5 / 16) 0 (hC₂0 (1 / 16)) hcm,
      eventually_pow_le_M7 (by positivity : (0 : ℝ) < (1 / 2 - θ) / 4) 0 hCn0 hcm,
      eventually_pow_le_M7 (by norm_num : (0 : ℝ) < 7 / 18) (A * 2 + 5)
        (by positivity : (0 : ℝ) ≤ 4 * EC * (Pbound P + 1) ^ 2) hcm,
      eventually_pow_le_M7 hdm 0 (le_max_right Kc 0) hcm,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop
        (2 + (|1 / 2 + θ * intP P| + |lam θ P|) / (ε / 20)),
      eventually_ge_atTop q₂, eventually_Lq_rpow_le_sct A one_pos one_pos]
      with q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      (hq₂ q h16).2.1, h17⟩
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp ev
  refine ⟨Q₀, fun q _ hq hQ hgrh _ T hTw => ?_⟩
  obtain ⟨hq3, hQc, hqP, hqK, hadmq, hL1, hlog, hω, htail, hpR, hpM, hpE, hpE', hpc, hdiff,
    hy2, hLAq⟩ := hQ₀ q hQ
  -- the standing facts at q and T
  have hq2 : 2 ≤ q := by omega
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq1R : (1 : ℝ) ≤ q := by linarith
  have hadm := hadmq T hTw
  have hσ0 := sigma_pos hq2
  have hσ1 : sigma q ≤ 1 := by linarith [hadm.1]
  have hT : 0 < T := lt_of_lt_of_le hT₀ hTw.1
  have hTA : T ≤ Lq q ^ A := hTw.2
  have hm : T₀ / (2 * Real.pi) ≤ mw (sigma q) T :=
    le_trans (div_le_div_of_nonneg_right hTw.1 (by positivity)) (le_mw_of_admissible hσ0 hT hadm)
  have hm0 : 0 ≤ mw (sigma q) T := le_trans hm₀.le hm
  have hL0 : 0 ≤ Lq q := by linarith
  have hy : ylen θ q < q := by
    unfold ylen
    calc (q : ℝ) ^ θ < (q : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      _ = q := Real.rpow_one _
  have hTq : T ≤ q := by rw [one_mul, Real.rpow_one] at hLAq; linarith
  have hlogy : Real.log (ylen θ q) = θ * Lq q := by
    unfold ylen Lq; rw [Real.log_rpow (by linarith)]
  obtain ⟨qb, hqb⟩ := exists_qbar_M7 hq hy
  have hGRH : ∀ (K : ℕ) [NeZero K] (ψ : DirichletCharacter ℂ K), ψ.conductor = K → 1 < K →
      (K : ℝ) ≤ ylen θ q → ∀ s : ℂ, 1 / 2 < s.re → LFunction ψ s ≠ 0 :=
    fun K _ ψ hψ hK hKy s hs => hgrh K hK hKy ψ (by rw [isPrimitive_def]; exact hψ) s hs
  -- the inputs at q and T
  have hR := hR1 q hq hq3 (sigma q) T hσ0 hσ1 hT
  obtain ⟨hM1, hM2⟩ := hq₀P (1 / 16) (by norm_num) le_rfl q hq hqP (sigma q) T hσ0 hT hadm hTA
  obtain ⟨hE1, hE2⟩ := hNP (sigma q) T hσ0 hT hadm θ q hq hy2 hy hGRH qb hqb
  have hE'1 := Eprime_a1_le hσ0 hT hadm θ P hq hq3 hTq hy
  have hE'2 := Eprime_a2_le hσ0 hT hadm θ P hq hq3 hTq hy
  obtain ⟨hc1, hc2⟩ := hcont q hq hQc T hTw
  have hKq : Kcal (sigma q) T ≤ (q : ℝ) ^ ((1 / 2 - θ) / 4) :=
    (hQK q hqK T hT.le hTA).trans (Real.rpow_le_rpow_of_exponent_le hq1R hω)
  have hK0 : 0 ≤ Kcal (sigma q) T := (Kcal_pos hσ0 hT.le).le
  have hexp := exp_inv_sigma_sq_le_M7 hq2
  have hexp0 : 0 ≤ Real.exp (1 / sigma q ^ 2) := (Real.exp_pos _).le
  have hlogT := hlog T hT.le hTA
  have hηl1 : min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) ≤ 1 := min_le_left _ _
  have hηl2 : min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) ≤ ε / 20 / (6 * (C₁ + max Kc 0 + 1)) :=
    min_le_right _ _
  have hKc' : 0 ≤ max Kc 0 := le_max_right _ _
  have hden : 0 < 6 * (C₁ + max Kc 0 + 1) := by positivity
  have hηC : ∀ C : ℝ, 0 ≤ C → C ≤ C₁ + max Kc 0 →
      3 * C * min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) ≤ ε / 20 := by
    intro C hC hCle
    have h1 : 3 * C * min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) ≤
        3 * C * (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) :=
      mul_le_mul_of_nonneg_left hηl2 (by positivity)
    have h2 : 3 * C * (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) =
        ε / 20 * (C / (2 * (C₁ + max Kc 0 + 1))) := by
      field_simp; ring
    have h3 : C / (2 * (C₁ + max Kc 0 + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ ε / 20 * 1 := mul_le_mul_of_nonneg_left h3 hc.le
      _ = ε / 20 := mul_one _
  have hηl0 : 0 ≤ min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) := hηl.le
  have hlog4 : Real.log (T + Real.exp 4) ≤ min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) * Lq q := by
    linarith
  have he4 : (3 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hlog2 : Real.log (T + 2) ≤ Real.log (T + Real.exp 4) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog3 : Real.log (T + 3) ≤ Real.log (T + Real.exp 4) :=
    Real.log_le_log (by linarith) (by linarith)
  -- the power-type terms
  have tMb : C₂ (1 / 16) * Kcal (sigma q) T * (q : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) ≤
      ε / 20 * (T₀ / (2 * Real.pi) / 3) * q :=
    principal_pow_small_M7 hq1R hθ (hC₂0 _) hKq hpM
  have tE : Cn * Kcal (sigma q) T *
      ylen θ q ^ (1 + 13 * min (1 / 16) ((1 / 2 - θ) / 40)) *
        (q : ℝ) ^ (1 / 2 + 7 * min (1 / 16) ((1 / 2 - θ) / 40)) ≤
      ε / 20 * (T₀ / (2 * Real.pi) / 3) * q :=
    nonprincipal_pow_small_M7 hq1R hθ hθ2 (min_le_right _ _) hCn0 hKq rfl hpE
  have tE'1 : EC * Pbound P * Real.exp (1 / sigma q ^ 2) * ylen θ q * (1 + T) ^ (3 / 2 : ℝ) *
      Lq q ^ 5 ≤ ε / 20 * (T₀ / (2 * Real.pi) / 3) * q :=
    eprime_pow_small_M7 hq1R hL1 hA0 hT.le hTA hθ hθ2 hexp0 hexp rfl hB (le_sq_add_one_M7 hB) hpE'
  have tE'2 : EC * Pbound P * Pbound P * Real.exp (1 / sigma q ^ 2) * ylen θ q *
      (1 + T) ^ (3 / 2 : ℝ) * Lq q ^ 5 ≤ ε / 20 * (T₀ / (2 * Real.pi) / 3) * q :=
    calc EC * Pbound P * Pbound P * Real.exp (1 / sigma q ^ 2) * ylen θ q *
          (1 + T) ^ (3 / 2 : ℝ) * Lq q ^ 5
        = EC * (Pbound P * Pbound P) * Real.exp (1 / sigma q ^ 2) * ylen θ q *
          (1 + T) ^ (3 / 2 : ℝ) * Lq q ^ 5 := by ring
      _ ≤ _ := eprime_pow_small_M7 hq1R hL1 hA0 hT.le hTA hθ hθ2 hexp0 hexp rfl hB
          (mul_self_le_sq_add_one_M7 hB) hpE'
  have tc : max Kc 0 *
      (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * (min (1 / 2 - θ) (1 / 4) / 6))) ≤
      ε / 20 * (T₀ / (2 * Real.pi) / 3) * q := by
    rw [Real.rpow_zero, mul_one] at hpc; exact hpc
  have htl := tail_small_M7 hL1 hA0 hσ0 hσ1 hT.le hTA hCR0 hcm hm₀ htail
  have hrp := r1_pow_small_M7 (c := ε / 20) hq1R hL1 hA0 hT.le hTA hCR0 hexp0 hexp hpR
  -- the differences of the main terms
  have hd1 : |1 / 2 + θ * intP P| ≤ ε / 20 * ((q : ℝ) - 2) := by
    have := (div_le_iff₀ hc).mp (by linarith : (|1 / 2 + θ * intP P| + |lam θ P|) / (ε / 20) ≤
      (q : ℝ) - 2)
    have := abs_nonneg (lam θ P); linarith
  have hd2 : |lam θ P| ≤ ε / 20 * ((q : ℝ) - 2) := by
    have := (div_le_iff₀ hc).mp (by linarith : (|1 / 2 + θ * intP P| + |lam θ P|) / (ε / 20) ≤
      (q : ℝ) - 2)
    have := abs_nonneg (1 / 2 + θ * intP P); linarith
  have hη6 : 6 * min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) ≤ ε / 20 := by
    have h6 : (6 : ℝ) ≤ 6 * (C₁ + max Kc 0 + 1) := by linarith only [hC₁0, hKc']
    have h : ε / 20 / (6 * (C₁ + max Kc 0 + 1)) ≤ ε / 20 / 6 :=
      div_le_div_of_nonneg_left hc.le (by norm_num) h6
    calc 6 * min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) ≤ 6 * (ε / 20 / 6) :=
          mul_le_mul_of_nonneg_left (hηl2.trans h) (by norm_num)
      _ = ε / 20 := by ring
  have hq2R : 0 ≤ (q : ℝ) - 2 := by linarith only [hqR]
  have hX2 : 0 ≤ ((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 2 := by positivity
  have hX3 : 0 ≤ ((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 3 := by positivity
  have hD0 : 0 ≤ Real.log (T + 3) + 6 := by
    have := Real.log_nonneg (by linarith only [hT] : (1 : ℝ) ≤ T + 3)
    linarith only [this]
  have hD : Real.log (T + 3) + 6 ≤ min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) * Lq q :=
    le_trans (by linarith only [hlog3]) hlogT
  have hlog4' : Real.log (T + Real.exp 4) ≤
      min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) * Lq q :=
    le_trans (by linarith only []) hlogT
  have hlog2' : Real.log (T + 2) ≤ min 1 (ε / 20 / (6 * (C₁ + max Kc 0 + 1))) * Lq q :=
    hlog2.trans hlog4'
  have hlog20 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith only [hT])
  constructor
  · -- S₁ (lines 2093-2095)
    have hid : (∑ χ ∈ nonprincipal q, S1 θ P q χ T) -
        ((((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 2 * (1 / 2 + θ * intP P) : ℝ) : ℂ) =
        ((∑ χ ∈ nonprincipal q, R1 θ P q χ (sigma q) T) -
            ((((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 2 : ℝ) : ℂ)) -
          (MainNu θ P q (sigma q) T (cplxAF a1) - ((((q : ℝ) - 1) * mw (sigma q) T *
            (Lq q ^ 2 / 2 - Lq q * Real.log (ylen θ q) * intP P) : ℝ) : ℂ)) -
          Enu θ P q (sigma q) T (cplxAF a1) qb - Eprime θ P q (sigma q) T (cplxAF a1) +
          ((mw (sigma q) T * Lq q ^ 2 * (1 / 2 + θ * intP P) : ℝ) : ℂ) := by
      rw [sum_S1_eq_M7 θ P hq hy hσ0 hσ1 hT qb hqb, hlogy]
      push_cast; ring
    have h1 := hR.trans (r1_term_le_M7 hqR hL1 hm₀ hm hCR0 hc.le hD0 hD hηl1 hη6 htl.1 htl.2
      (by positivity) hexp0 hrp)
    have h2a := absorb_log_M7 hqR hm0 hL0 hC₁0 hηl0 hlog4' (hηC C₁ hC₁0 (by linarith only [hKc'])) 1
    rw [pow_one, show (1 + 1 : ℕ) = 2 from rfl] at h2a
    have h2b := absorb_M7 hqR hm₀ hm hL1 hc.le 2 tMb
    have h2 : ‖MainNu θ P q (sigma q) T (cplxAF a1) - ((((q : ℝ) - 1) * mw (sigma q) T *
        (Lq q ^ 2 / 2 - Lq q * Real.log (ylen θ q) * intP P) : ℝ) : ℂ)‖ ≤
        2 * (ε / 20 * (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 2)) := by
      exact hM1.trans ((add_le_add h2a h2b).trans (two_mul _).symm.le)
    have h3 := absorb_M7 hqR hm₀ hm hL1 hc.le 2 (hE1.trans tE)
    have h4 := absorb_M7 hqR hm₀ hm hL1 hc.le 2 (hE'1.trans tE'1)
    have h5 := absorb_const_M7 hm0 hL0 2 hd1
    exact s1_final_M7 (c := ε / 20) hid h1 h2 h3 h4 h5 hX2 (by linarith only [hε])
  · -- S₂ (lines 2095-2099)
    have hlam := lam_eq_of_Q2 P hP hθ
    rw [sum_S2_eq_M7 θ P hq hy hσ0 hσ1 hT qb hqb]
    have hθ0 : θ ≠ 0 := hθ.ne'
    have hid : ((∑ χ ∈ nonprincipal q, M1 θ P q χ (sigma q) T) +
          (∑ χ ∈ nonprincipal q, M2 θ P q χ (sigma q) T) -
        2 * (MainNu θ P q (sigma q) T (cplxAF (a2 θ P q)) +
          Enu θ P q (sigma q) T (cplxAF (a2 θ P q)) qb +
          Eprime θ P q (sigma q) T (cplxAF (a2 θ P q))).re) -
        ((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 3 * lam θ P =
        ((∑ χ ∈ nonprincipal q, M1 θ P q χ (sigma q) T) +
            ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (1 + JMstar P / θ)) +
          ((∑ χ ∈ nonprincipal q, M2 θ P q χ (sigma q) T) -
            3 * ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 *
              (1 / 2 + θ * I2Mstar P + JMstar P / (3 * θ))) -
          2 * (MainNu θ P q (sigma q) T (cplxAF (a2 θ P q)) -
            ((((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * Q2 θ P 0 : ℝ) : ℂ)).re -
          2 * (Enu θ P q (sigma q) T (cplxAF (a2 θ P q)) qb).re -
          2 * (Eprime θ P q (sigma q) T (cplxAF (a2 θ P q))).re +
          mw (sigma q) T * Lq q ^ 3 * lam θ P := by
      exact s2_identity_M7 hθ0 hlam
    have hc1' : |(∑ χ ∈ nonprincipal q, M1 θ P q χ (sigma q) T) +
        ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (1 + JMstar P / θ)| ≤
        2 * (ε / 20 * (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 3)) := by
      have ha := cont_log_small_M7 (K := Kc) hqR hm0 hL1 hlog20 hlog2' hηl0
        (hηC (max Kc 0) hKc' (by linarith only [hC₁0]))
      have hb : Kc * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) -
          3 * (min (1 / 2 - θ) (1 / 4) / 6))) ≤
          ε / 20 * (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 3) :=
        absorb_M7 hqR hm₀ hm hL1 hc.le 3
          ((mul_le_mul_of_nonneg_right (le_max_left Kc 0) (by positivity)).trans tc)
      exact hc1.trans ((add_le_add ha hb).trans (two_mul _).symm.le)
    have hc2' : |(∑ χ ∈ nonprincipal q, M2 θ P q χ (sigma q) T) -
        3 * ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 *
          (1 / 2 + θ * I2Mstar P + JMstar P / (3 * θ))| ≤
        2 * (ε / 20 * (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 3)) := by
      have ha := cont_log_small_M7 (K := Kc) hqR hm0 hL1 hlog20 hlog2' hηl0
        (hηC (max Kc 0) hKc' (by linarith only [hC₁0]))
      have hb : Kc * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) -
          3 * (min (1 / 2 - θ) (1 / 4) / 6))) ≤
          ε / 20 * (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 3) :=
        absorb_M7 hqR hm₀ hm hL1 hc.le 3
          ((mul_le_mul_of_nonneg_right (le_max_left Kc 0) (by positivity)).trans tc)
      exact hc2.trans ((add_le_add ha hb).trans (two_mul _).symm.le)
    have h3a : C₁ * q * mw (sigma q) T * Lq q ^ 2 * Real.log (T + Real.exp 4) ≤
        ε / 20 * (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 3) :=
      absorb_log_M7 hqR hm0 hL0 hC₁0 hηl0 hlog4' (hηC C₁ hC₁0 (by linarith only [hKc'])) 2
    have h3b := absorb_M7 hqR hm₀ hm hL1 hc.le 3 tMb
    have h3 : ‖MainNu θ P q (sigma q) T (cplxAF (a2 θ P q)) -
        ((((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * Q2 θ P 0 : ℝ) : ℂ)‖ ≤
        2 * (ε / 20 * (((q : ℝ) - 2) * mw (sigma q) T * Lq q ^ 3)) :=
      hM2.trans ((add_le_add h3a h3b).trans (two_mul _).symm.le)
    have h4 := absorb_M7 hqR hm₀ hm hL1 hc.le 3 (hE2.trans tE)
    have h5 := absorb_M7 hqR hm₀ hm hL1 hc.le 3 (hE'2.trans tE'2)
    have h6 := absorb_const_M7 hm0 hL0 3 hd2
    exact s2_final_M7 (c := ε / 20) hid hc1' hc2' h3 h4 h5 h6 hX3 (by linarith only [hε])

/-! ## The trust boundary of Theorem 1.1 -/

/-- **`MomentsInput` from the hypothesis structures** (milestone M7): Theorem 7.2 from
    `ZetaRHBounds` (Lemma lem:zetaRH), `LindelofBounds` (Lemma lem:lindelof) and the conclusion
    of Lemma lem:scaling for every 0 < θ < 1/2 and every admissible P. -/
theorem momentsInput_of_bounds (hZ : ZetaRHBounds) (hL : LindelofBounds)
    (hS : ∀ (θ : ℝ) (P : Polynomial ℝ), 0 < θ → θ < 1 / 2 → AdmissibleP P →
      ScalingConclusion θ P) : MomentsInput :=
  ⟨moments_M7 hZ hL hS⟩

/-- **Theorem 1.1 from the hypothesis structures**: `ZetaRHBounds`, `LindelofBounds` and the
    conclusion of Lemma lem:scaling imply `Theorem11` (GRH ⇒ the conclusion of Theorem 1.1). -/
theorem theorem11_of_bounds (hZ : ZetaRHBounds) (hL : LindelofBounds)
    (hS : ∀ (θ : ℝ) (P : Polynomial ℝ), 0 < θ → θ < 1 / 2 → AdmissibleP P →
      ScalingConclusion θ P) : Theorem11 :=
  theorem11_of_moments (momentsInput_of_bounds hZ hL hS)

end ZetaGap.Paper1
