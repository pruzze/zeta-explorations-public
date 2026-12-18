/-
  ZetaGap/Paper1/S5TwistDefs.lean -- the objects of Theorem thm:twisted of paper 1
  (milestone M5d): Φ_κ (lines 1634-1639), the terms of the expansion of Φ_κ by
  Proposition prop:afe and the mollifiers (lines 1661-1668), the coefficients of
  Lemma lem:orth at a = mh, b = nk, the diagonal and off-diagonal parts, and the
  holomorphic extension 𝓜_κ^ext of 𝓜_κ (lines 1724-1730).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition); line
  numbers refer to that file.

  Notation. y = q^θ (`ylen`), Y = ⌊y⌋, the mollifier sums run over h, k ∈ [1, Y]; the sums
  over m, n run over p = (m,n) ∈ ℕ × ℕ (the terms with m = 0 or n = 0 vanish, `twTerm_zero_fst`,
  `twTerm_zero_snd`). The characters of parity κ are
  `(nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ)`, as in `orth` (S5Orth.lean).

  Junk values. `twTerm` contains 𝒱_κ(mn/q), a Bochner integral; it is integrable for
  mn > 0 (`integrable_VKer_line`), and the terms with mn = 0 vanish by the factor
  0^{−s₁} = 0 (Re s₁ > 0). Every tsum over p is of a summable family (`summable_twTerm`).
  `MkExt` uses no value of ζ at 1: on Re u = 1 the argument of ζ in `Dker` has real part
  ≥ 3 − 1/4, on Re u = −1/4 at most 3/4.
-/
import ZetaGap.Paper1.S5DShift
import ZetaGap.Paper1.S5Orth
import ZetaGap.Paper1.S5LemG
import ZetaGap.Paper1.S5SsumTrivial

open Complex MeasureTheory Filter Topology Set DirichletCharacter Finset

namespace ZetaGap.Paper1

/-! ## Definitions -/

/-- Φ_κ(α,β,t) := Σ_{χ≠χ₀, χ(−1)=(−1)^κ} L(1/2+α+it,χ)L(1/2+β−it,χ̄)M(1/2+it,χ)M(1/2−it,χ̄)
    (lines 1634-1639), with χ̄ = χ⁻¹. -/
noncomputable def PhiK (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (κ : ℕ) (α β : ℂ)
    (t : ℝ) : ℂ :=
  ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ),
    LFunction χ (1 / 2 + α + t * I) * LFunction χ⁻¹ (1 / 2 + β - t * I) *
      M θ P q χ (1 / 2 + t * I) * M θ P q χ⁻¹ (1 / 2 - t * I)

/-- One term of the expansion of Φ_κ before the sum over χ (lines 1661-1668):
    b(h)b(k)h^{−1/2−it}k^{−1/2+it} · m^{−s₁}n^{−s₂} 𝒱_κ(mn/q;α,β,t), p = (m,n). -/
noncomputable def twTerm (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) (h k : ℕ)
    (p : ℕ × ℕ) : ℂ :=
  (bcoef θ P q h : ℂ) * (bcoef θ P q k : ℂ) * (h : ℂ) ^ (-(1 / 2 + t * I)) *
      (k : ℂ) ^ (-(1 / 2 - t * I)) *
    ((p.1 : ℂ) ^ (-(s1 α t)) * (p.2 : ℂ) ^ (-(s2 β t)) * VK κ ((p.1 : ℝ) * p.2 / q) α β t)

/-- The character sum Σ_{χ≠χ₀, χ(−1)=(−1)^κ} χ(a)χ̄(b) as a function of a, b ∈ ℕ: the value of
    Lemma lem:orth when (ab,q) = 1, and 0 otherwise (then χ(a)χ̄(b) = 0 for every χ). -/
noncomputable def orthCoef (q κ a b : ℕ) : ℂ :=
  if Nat.Coprime (a * b) q then
    ((q : ℂ) - 1) / 2 * ((if a ≡ b [MOD q] then 1 else 0) +
      (-1) ^ κ * (if q ∣ a + b then 1 else 0)) - (if κ = 0 then 1 else 0)
  else 0

/-- The coefficient left after removing the diagonal a = b, q ∤ a, with its factor (q−1)/2. -/
noncomputable def offCoef (q κ a b : ℕ) : ℂ :=
  orthCoef q κ a b - ((q : ℂ) - 1) / 2 * (if a = b ∧ ¬ q ∣ a then 1 else 0)

/-- The first sum of Φ_κ after Lemma lem:orth (lines 1661-1668), for general (α,β):
    Σ_{h,k≤y} Σ_{m,n} b(h)b(k)h^{−1/2−it}k^{−1/2+it}m^{−s₁}n^{−s₂}𝒱_κ(mn/q) · c(mh,nk),
    c the character sum. The second sum of Φ_κ is the instance (α,β) ↦ (−β,−α). -/
noncomputable def twistSum (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) : ℂ :=
  ∑ h ∈ Icc 1 ⌊ylen θ q⌋₊, ∑ k ∈ Icc 1 ⌊ylen θ q⌋₊,
    ∑' p : ℕ × ℕ, twTerm θ P q κ α β t h k p * orthCoef q κ (p.1 * h) (p.2 * k)

/-- The diagonal mh = nk of the first sum, over all m, n (lines 1687-1705). -/
noncomputable def diagFull (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) : ℂ :=
  ∑ h ∈ Icc 1 ⌊ylen θ q⌋₊, ∑ k ∈ Icc 1 ⌊ylen θ q⌋₊,
    ∑' p : ℕ × ℕ, if p.1 * h = p.2 * k then twTerm θ P q κ α β t h k p else 0

/-- The diagonal terms with q ∣ m ("the terms with q ∣ mn ... restore them", lines 1690-1698). -/
noncomputable def diagRest (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) : ℂ :=
  ∑ h ∈ Icc 1 ⌊ylen θ q⌋₊, ∑ k ∈ Icc 1 ⌊ylen θ q⌋₊,
    ∑' p : ℕ × ℕ, if p.1 * h = p.2 * k ∧ q ∣ p.1 then twTerm θ P q κ α β t h k p else 0

/-- The off-diagonal part and the term −1_{κ=0} of Lemma lem:orth (lines 1670-1685). -/
noncomputable def offSum (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) : ℂ :=
  ∑ h ∈ Icc 1 ⌊ylen θ q⌋₊, ∑ k ∈ Icc 1 ⌊ylen θ q⌋₊,
    ∑' p : ℕ × ℕ, twTerm θ P q κ α β t h k p * offCoef q κ (p.1 * h) (p.2 * k)

/-- The holomorphic extension of 𝓜_κ (lines 1724-1730):
    𝓜_κ^ext := (D_κ − R_κ) + 𝒳_κ(D*_κ − R*_κ), with D_κ, D*_κ the integrals of the diagonal
    on Re u = 1 and R_κ, R*_κ the same integrals on Re u = −1/4. It equals 𝓜_κ for α+β ≠ 0
    (`MkExt_eq_Mk`) and is defined without any value of ζ at 1. -/
noncomputable def MkExt (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) : ℂ :=
  (lineInt (Dker θ P q κ α β t) 1 - lineInt (Dker θ P q κ α β t) (-1 / 4)) +
    XK κ q α β t * (lineInt (Dker θ P q κ (-β) (-α) t) 1 -
      lineInt (Dker θ P q κ (-β) (-α) t) (-1 / 4))

/-! ## Elementary facts -/

theorem s1_ne_zero {α : ℂ} (hα : ‖α‖ ≤ 1 / 8) (t : ℝ) : s1 α t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [s1_re, zero_re] at this
  have := abs_re_le_of_norm_le hα
  rw [abs_le] at this
  linarith

theorem s2_ne_zero {β : ℂ} (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) : s2 β t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [s2_re, zero_re] at this
  have := abs_re_le_of_norm_le hβ
  rw [abs_le] at this
  linarith

theorem twTerm_zero_fst (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) {α : ℂ} (hα : ‖α‖ ≤ 1 / 8)
    (β : ℂ) (t : ℝ) (h k : ℕ) {p : ℕ × ℕ} (hp : p.1 = 0) :
    twTerm θ P q κ α β t h k p = 0 := by
  unfold twTerm
  rw [hp, Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (s1_ne_zero hα t))]
  ring

theorem twTerm_zero_snd (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α : ℂ) {β : ℂ}
    (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) (h k : ℕ) {p : ℕ × ℕ} (hp : p.2 = 0) :
    twTerm θ P q κ α β t h k p = 0 := by
  unfold twTerm
  rw [hp, Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (s2_ne_zero hβ t))]
  ring

/-- ‖n^{−(1/2 ± it)}‖ = n^{−1/2} for n ≥ 1. -/
theorem norm_natCast_cpow_half (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (σ : ℝ) :
    ‖(n : ℂ) ^ (-((1 / 2 : ℂ) + σ * t * I))‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [norm_natCast_cpow_of_pos (by omega)]
  congr 1
  simp

/-- **The majorant of one term** (used for the interchanges, line 1669): for h, k, m, n ≥ 1 and
    ‖α‖, ‖β‖ ≤ 1/8, with C_V the constant of the last clause of Lemma lem:stirling at B = 3,
    |twTerm| ≤ |b(h)||b(k)| h^{−1/2}k^{−1/2} m^{−1/2−Re α} n^{−1/2−Re β} C_V (1+mn/(q(1+|t|)))^{−3}. -/
theorem norm_twTerm_le (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (hκ : κ ≤ 1) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) {CV : ℝ}
    (hCV : ∀ κ : ℕ, κ ≤ 1 → ∀ α β : ℂ, ‖α‖ ≤ 1 / 8 → ‖β‖ ≤ 1 / 8 → ∀ t x : ℝ, 0 < x →
      ‖VK κ x α β t‖ ≤ CV * (1 + x / (1 + |t|)) ^ (-(3 : ℝ)))
    (hq : 1 ≤ q) {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) {p : ℕ × ℕ} (hm : 1 ≤ p.1)
    (hn : 1 ≤ p.2) :
    ‖twTerm θ P q κ α β t h k p‖ ≤
      |bcoef θ P q h| * |bcoef θ P q k| * (h : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((p.1 : ℝ) ^ (-(1 / 2 + α.re)) * (p.2 : ℝ) ^ (-(1 / 2 + β.re)) *
          (CV * (1 + (p.1 : ℝ) * p.2 / q / (1 + |t|)) ^ (-(3 : ℝ)))) := by
  have hx : 0 < (p.1 : ℝ) * p.2 / q := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    have : (0 : ℝ) < p.1 := by exact_mod_cast hm
    have : (0 : ℝ) < p.2 := by exact_mod_cast hn
    positivity
  have hV := hCV κ hκ α β hα hβ t _ hx
  unfold twTerm
  simp only [norm_mul]
  have e1 : ‖(h : ℂ) ^ (-(1 / 2 + t * I))‖ = (h : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_natCast_cpow_of_pos (by omega)]; congr 1; simp
  have e2 : ‖(k : ℂ) ^ (-(1 / 2 - t * I))‖ = (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_natCast_cpow_of_pos (by omega)]; congr 1; simp
  have e3 : ‖(p.1 : ℂ) ^ (-(s1 α t))‖ = (p.1 : ℝ) ^ (-(1 / 2 + α.re)) := by
    rw [norm_natCast_cpow_of_pos (by omega)]; congr 1; simp
  have e4 : ‖(p.2 : ℂ) ^ (-(s2 β t))‖ = (p.2 : ℝ) ^ (-(1 / 2 + β.re)) := by
    rw [norm_natCast_cpow_of_pos (by omega)]; congr 1; simp
  rw [e1, e2, e3, e4, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr

/-- The terms are summable over p = (m,n) ∈ ℕ × ℕ (the interchanges of line 1669). -/
theorem summable_twTerm (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} (hq : 1 ≤ q) {κ : ℕ} (hκ : κ ≤ 1)
    {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) {h k : ℕ} (hh : 1 ≤ h)
    (hk : 1 ≤ k) : Summable (twTerm θ P q κ α β t h k) := by
  obtain ⟨CV, hCV0, hCV⟩ := exists_norm_VK_le 3 (by norm_num)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set A : ℝ := |bcoef θ P q h| * |bcoef θ P q k| * (h : ℝ) ^ (-(1 / 2 : ℝ)) *
    (k : ℝ) ^ (-(1 / 2 : ℝ)) * CV * ((1 + |t|) * q) ^ (3 : ℝ) with hA
  refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ =>
    A * (((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹))
    (summable_maj.mul_left A) ?_
  intro p
  rcases Nat.eq_zero_or_pos p.1 with hm | hm
  · rw [twTerm_zero_fst θ P q κ hα β t h k hm, norm_zero, hm]
    simp [Real.zero_rpow (by norm_num : (19 / 8 : ℝ) ≠ 0)]
  rcases Nat.eq_zero_or_pos p.2 with hn | hn
  · rw [twTerm_zero_snd θ P q κ α hβ t h k hn, norm_zero, hn]
    simp [Real.zero_rpow (by norm_num : (19 / 8 : ℝ) ≠ 0)]
  refine (norm_twTerm_le θ P q κ hκ hα hβ t hCV hq hh hk hm hn).trans ?_
  have hm1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ p.2 := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < p.1 := by linarith
  have hn0 : (0 : ℝ) < p.2 := by linarith
  obtain ⟨hα1, -⟩ := abs_le.mp (abs_re_le_of_norm_le hα)
  obtain ⟨hβ1, -⟩ := abs_le.mp (abs_re_le_of_norm_le hβ)
  have hT : (0 : ℝ) < 1 + |t| := by positivity
  -- (1 + x/(1+|t|))^{−3} ≤ ((1+|t|)q)^3 (mn)^{−3}
  have hV : (1 + (p.1 : ℝ) * p.2 / q / (1 + |t|)) ^ (-(3 : ℝ)) ≤
      ((1 + |t|) * q) ^ (3 : ℝ) * (((p.1 : ℝ) ^ (3 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (3 : ℝ))⁻¹) := by
    have hy : 0 < (p.1 : ℝ) * p.2 / q / (1 + |t|) := by positivity
    calc (1 + (p.1 : ℝ) * p.2 / q / (1 + |t|)) ^ (-(3 : ℝ))
        ≤ ((p.1 : ℝ) * p.2 / q / (1 + |t|)) ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hy (by linarith) (by norm_num)
      _ = ((1 + |t|) * q) ^ (3 : ℝ) * (((p.1 : ℝ) ^ (3 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (3 : ℝ))⁻¹) := by
          rw [Real.rpow_neg (by positivity)]
          simp only [Real.rpow_ofNat]
          field_simp
  have hm' : (p.1 : ℝ) ^ (-(1 / 2 + α.re)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
  have hn' : (p.2 : ℝ) ^ (-(1 / 2 + β.re)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have h3m : ((p.1 : ℝ) ^ (3 : ℝ))⁻¹ ≤ ((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have h3n : ((p.2 : ℝ) ^ (3 : ℝ))⁻¹ ≤ ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hB0 : 0 ≤ |bcoef θ P q h| * |bcoef θ P q k| * (h : ℝ) ^ (-(1 / 2 : ℝ)) *
      (k : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hpos1 : 0 ≤ (p.1 : ℝ) ^ (-(1 / 2 + α.re)) := by positivity
  have hpos2 : 0 ≤ (p.2 : ℝ) ^ (-(1 / 2 + β.re)) := by positivity
  have hpos3 : 0 ≤ (1 + (p.1 : ℝ) * p.2 / q / (1 + |t|)) ^ (-(3 : ℝ)) := by positivity
  calc |bcoef θ P q h| * |bcoef θ P q k| * (h : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((p.1 : ℝ) ^ (-(1 / 2 + α.re)) * (p.2 : ℝ) ^ (-(1 / 2 + β.re)) *
          (CV * (1 + (p.1 : ℝ) * p.2 / q / (1 + |t|)) ^ (-(3 : ℝ))))
      ≤ |bcoef θ P q h| * |bcoef θ P q k| * (h : ℝ) ^ (-(1 / 2 : ℝ)) *
          (k : ℝ) ^ (-(1 / 2 : ℝ)) * (1 * 1 * (CV * (((1 + |t|) * q) ^ (3 : ℝ) *
            (((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹)))) := by
        gcongr
        calc (1 + (p.1 : ℝ) * p.2 / q / (1 + |t|)) ^ (-(3 : ℝ))
            ≤ ((1 + |t|) * q) ^ (3 : ℝ) * (((p.1 : ℝ) ^ (3 : ℝ))⁻¹ *
              ((p.2 : ℝ) ^ (3 : ℝ))⁻¹) := hV
          _ ≤ _ := by gcongr
    _ = A * (((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹) := by
        rw [hA]; ring

end ZetaGap.Paper1
