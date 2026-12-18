/-
  ZetaGap/Paper1/S5AFE.lean -- Proposition prop:afe, the approximate functional
  equation for L(s₁,χ)L(s₂,χ̄) (lines 1471-1490; milestone M5a).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.

  The proof is the paper's (lines 1482-1490). I(z₁,z₂) := (2πi)^{−1}∫_{(2)}
  Ξ(z₁+u,χ)Ξ(z₂+u,χ̄)G(u) du/u (`Ifun`). Moving the line to Re u = −2 crosses
  only u = 0, with residue Ξ(z₁,χ)Ξ(z₂,χ̄) (`lineInt_shift_simple_pole`,
  S5PoleShift.lean, with the Gaussian bound of S5XiBound.lean); on the new line
  u = −v and the functional equation twice give −I(1−z₂,1−z₁), so that
  Ξ(z₁,χ)Ξ(z₂,χ̄) = I(z₁,z₂) + I(1−z₂,1−z₁) (`afe_identity`). On Re u = 2 the
  L-functions are Dirichlet series (Mathlib's `LFunction_eq_LSeries`), the
  product is a double series, and the interchange of Σ_{m,n} and ∫ is
  justified by the crude vertical bound for g_κ against the Gaussian
  (`Ifun_eq_tsum`). Dividing by γ_κ(s₁)γ_κ(s₂) gives the proposition, the
  second term carrying 𝒳_κ (`gammaK_ratio_eq_XK`).

  The double sums are stated over ℕ × ℕ (`afeTerm`) and, in the paper's form,
  as iterated sums Σ_m Σ_n (`afe`); the terms with m = 0 or n = 0 vanish
  since χ(0) = 0 for q > 1, so Σ_{m,n ≥ 1} = Σ_{m,n ∈ ℕ}. The paper's
  χ(m)χ̄(n)/(m^{s₁}n^{s₂}) is `χ m * χ⁻¹ n / (m ^ s₁ * n ^ s₂)` with Mathlib's
  cpow (0 ^ s = 0 for s ≠ 0: the m = 0 term is 0 in any reading).
-/
import ZetaGap.Paper1.S5XiBound
import ZetaGap.Paper1.S5PoleShift

open Complex MeasureTheory Filter Topology Set DirichletCharacter

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## I(z₁,z₂) and the contour-shift identity (lines 1483-1486) -/

/-- I(z₁,z₂) := (2πi)^{−1}∫_{(2)} Ξ(z₁+u,χ)Ξ(z₂+u,χ̄)G(u) du/u (line 1483). -/
noncomputable def Ifun (χ : DirichletCharacter ℂ q) (z₁ z₂ : ℂ) : ℂ :=
  lineInt (fun u => XiL χ (z₁ + u) * XiL χ⁻¹ (z₂ + u) * Gfun u / u) 2

theorem Gfun_zero : Gfun 0 = 1 := by simp [Gfun]

theorem Gfun_neg (u : ℂ) : Gfun (-u) = Gfun u := by simp [Gfun]

/-- Φ(−v) = Ξ((1−s₂)+v,χ) Ξ((1−s₁)+v,χ̄) G(v): the functional equation applied twice
    (lines 1485-1486), ε(χ)ε(χ̄) = 1. -/
theorem afePhi_neg (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (α β : ℂ) (t : ℝ)
    (v : ℂ) :
    afePhi χ α β t (-v) = afePhi χ (-β) (-α) t v := by
  have hprim := isPrimitive_of_prime hq hχ
  have hprim' : (χ⁻¹).IsPrimitive := by
    rw [isPrimitive_def, conductor_inv]; exact hprim
  unfold afePhi
  have e1 : s1 α t + -v = 1 - (1 - s1 α t + v) := by ring
  have e2 : s2 β t + -v = 1 - (1 - s2 β t + v) := by ring
  rw [e1, e2, XiL_one_sub hprim, XiL_one_sub hprim', inv_inv, Gfun_neg, one_sub_s1, one_sub_s2]
  have hε := rootNumber_mul_rootNumber_inv hq.one_lt hprim
  calc rootNumber χ * XiL χ⁻¹ (s2 (-α) t + v) * (rootNumber χ⁻¹ * XiL χ (s1 (-β) t + v)) *
        Gfun v
      = (rootNumber χ * rootNumber χ⁻¹) *
          (XiL χ (s1 (-β) t + v) * XiL χ⁻¹ (s2 (-α) t + v) * Gfun v) := by ring
    _ = _ := by rw [hε, one_mul]

/-- I(z₁,z₂) is the line integral of Φ(u)/u on Re u = 2. -/
theorem Ifun_eq_lineInt_afePhi (χ : DirichletCharacter ℂ q) (α β : ℂ) (t : ℝ) :
    Ifun χ (s1 α t) (s2 β t) = lineInt (fun u => afePhi χ α β t u / (u - 0)) 2 := by
  unfold Ifun afePhi
  congr 1
  funext u
  rw [sub_zero]

/-- **The identity Ξ(s₁,χ)Ξ(s₂,χ̄) = I(s₁,s₂) + I(1−s₂,1−s₁)** (line 1486), for q prime,
    χ ≠ 1, |α|,|β| ≤ 1/8. -/
theorem afe_identity (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    XiL χ (s1 α t) * XiL χ⁻¹ (s2 β t) =
      Ifun χ (s1 α t) (s2 β t) + Ifun χ (1 - s2 β t) (1 - s1 α t) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_afePhi_le hq hχ hα hβ t
  set Φ := afePhi χ α β t with hΦ
  -- the shift across u = 0
  have hBint : Integrable fun y : ℝ => K * Real.exp (-(1 / 2) * y ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K
  have hlim : Tendsto (fun y : ℝ => -(1 / 2) * y ^ 2) atTop atBot :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg
      (by norm_num : (-(1 / 2) : ℝ) < 0)
  have hlim' : Tendsto (fun y : ℝ => -(1 / 2) * y ^ 2) atBot atBot := by
    have h1 : Tendsto (fun y : ℝ => y ^ 2) atBot atTop := by
      have : (fun y : ℝ => y ^ 2) = fun y => (-y) ^ 2 := by funext y; ring
      rw [this]
      exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_neg_atBot_atTop
    exact h1.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0)
  have hBtop : Tendsto (fun y : ℝ => K * Real.exp (-(1 / 2) * y ^ 2)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp hlim).const_mul K
    simpa using this
  have hBbot : Tendsto (fun y : ℝ => K * Real.exp (-(1 / 2) * y ^ 2)) atBot (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp hlim').const_mul K
    simpa using this
  have hshift := lineInt_shift_simple_pole (Φ := Φ) (a := -2) (b := 2) (p := 0)
    (by simp) (by simp) (U := Set.univ) (differentiable_afePhi hχ α β t).differentiableOn
    (fun _ _ _ => trivial) (B := fun y => K * Real.exp (-(1 / 2) * y ^ 2))
    (fun x y h1 h2 => hK x y h1 h2) hBint hBtop hBbot
  -- Φ(0) = Ξ(s₁)Ξ(s₂)
  have hΦ0 : Φ 0 = XiL χ (s1 α t) * XiL χ⁻¹ (s2 β t) := by
    simp [hΦ, afePhi, Gfun_zero]
  -- the line Re u = −2, reflected: lineInt F (−2) = −I(1−s₂,1−s₁)
  have hrefl : lineInt (fun u => Φ u / (u - 0)) (-2) = -Ifun χ (1 - s2 β t) (1 - s1 α t) := by
    rw [one_sub_s2, one_sub_s1, Ifun_eq_lineInt_afePhi]
    unfold lineInt
    rw [← mul_neg, ← integral_neg]
    congr 1
    rw [← integral_neg_eq_self]
    congr 1
    funext y
    have e : ((-2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I = -(((2 : ℝ) : ℂ) + (y : ℂ) * I) := by
      push_cast; ring
    rw [e]
    beta_reduce
    rw [sub_zero, sub_zero, hΦ, afePhi_neg hq hχ, div_neg]
  rw [Ifun_eq_lineInt_afePhi, ← hΦ0, ← hshift, hrefl]
  ring

/-! ## The Dirichlet series on Re u = 2 (lines 1487-1488) -/

omit [NeZero q] in
/-- χ(0) = 0 for q > 1. -/
theorem char_zero_eq_zero (hq : 1 < q) (χ : DirichletCharacter ℂ q) : χ 0 = 0 := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  exact MulChar.map_nonunit χ not_isUnit_zero

omit [NeZero q] in
theorem char_natCast_zero (hq : 1 < q) (χ : DirichletCharacter ℂ q) : χ ((0 : ℕ) : ZMod q) = 0 := by
  rw [Nat.cast_zero]; exact char_zero_eq_zero hq χ

/-- L(s,χ) = Σ_m χ(m) m^{−s} for Re s > 1, q > 1. -/
theorem LFunction_eq_tsum (hq : 1 < q) (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s = ∑' m : ℕ, χ m * (m : ℂ) ^ (-s) := by
  rw [LFunction_eq_LSeries χ hs]
  unfold LSeries
  congr 1
  funext m
  exact LSeries.term_def₀ (char_natCast_zero hq χ) s m

omit [NeZero q] in
/-- ‖χ(m) m^{−s}‖ ≤ (m^{Re s})⁻¹. -/
theorem norm_char_mul_cpow_le (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re ≠ 0) (m : ℕ) :
    ‖χ m * (m : ℂ) ^ (-s)‖ ≤ ((m : ℝ) ^ s.re)⁻¹ := by
  rw [norm_mul, norm_natCast_cpow_of_re_ne_zero m (by simpa using hs), neg_re,
    Real.rpow_neg (Nat.cast_nonneg m)]
  calc ‖χ m‖ * ((m : ℝ) ^ s.re)⁻¹ ≤ 1 * ((m : ℝ) ^ s.re)⁻¹ :=
        mul_le_mul_of_nonneg_right (norm_le_one χ _) (by positivity)
    _ = _ := one_mul _

omit [NeZero q] in
theorem summable_norm_char_mul_cpow (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Summable fun m : ℕ => ‖χ m * (m : ℂ) ^ (-s)‖ := by
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _)
    (fun m => norm_char_mul_cpow_le χ (by linarith) m) ?_
  exact Real.summable_nat_rpow_inv.mpr hs

/-- L(s₁+u,χ)L(s₂+u,χ̄) = Σ_{(m,n)} χ(m)χ̄(n) m^{−(s₁+u)} n^{−(s₂+u)} for Re(s₁+u), Re(s₂+u) > 1. -/
theorem LFunction_mul_LFunction_eq_tsum (hq : 1 < q) (χ : DirichletCharacter ℂ q) {w₁ w₂ : ℂ}
    (h₁ : 1 < w₁.re) (h₂ : 1 < w₂.re) :
    LFunction χ w₁ * LFunction χ⁻¹ w₂ =
      ∑' p : ℕ × ℕ, (χ p.1 * (p.1 : ℂ) ^ (-w₁)) * (χ⁻¹ p.2 * (p.2 : ℂ) ^ (-w₂)) := by
  rw [LFunction_eq_tsum hq χ h₁, LFunction_eq_tsum hq χ⁻¹ h₂]
  exact tsum_mul_tsum_of_summable_norm (summable_norm_char_mul_cpow χ h₁)
    (summable_norm_char_mul_cpow χ⁻¹ h₂)

/-! ## The terms of the double series -/

/-- The integrand of one term: χ(m)χ̄(n) m^{−s₁} n^{−s₂} · g_κ(u)(π mn/q)^{−u}G(u)/u. -/
noncomputable def afeKer (κ : ℕ) (χ : DirichletCharacter ℂ q) (α β : ℂ) (t : ℝ) (p : ℕ × ℕ)
    (u : ℂ) : ℂ :=
  χ p.1 * χ⁻¹ p.2 * (p.1 : ℂ) ^ (-(s1 α t)) * (p.2 : ℂ) ^ (-(s2 β t)) *
    VKer κ ((p.1 : ℝ) * p.2 / q) α β t u

/-- One term of the double series: χ(m)χ̄(n) m^{−s₁} n^{−s₂} 𝒱_κ(mn/q;α,β,t). -/
noncomputable def afeTerm (κ : ℕ) (χ : DirichletCharacter ℂ q) (α β : ℂ) (t : ℝ) (p : ℕ × ℕ) :
    ℂ :=
  χ p.1 * χ⁻¹ p.2 * (p.1 : ℂ) ^ (-(s1 α t)) * (p.2 : ℂ) ^ (-(s2 β t)) *
    VK κ ((p.1 : ℝ) * p.2 / q) α β t

omit [NeZero q] in
theorem afeKer_eq_zero_of_fst (hq : 1 < q) (κ : ℕ) (χ : DirichletCharacter ℂ q) (α β : ℂ) (t : ℝ)
    {p : ℕ × ℕ} (hp : p.1 = 0) (u : ℂ) : afeKer κ χ α β t p u = 0 := by
  unfold afeKer; rw [hp, char_natCast_zero hq χ]; ring

omit [NeZero q] in
theorem afeKer_eq_zero_of_snd (hq : 1 < q) (κ : ℕ) (χ : DirichletCharacter ℂ q) (α β : ℂ) (t : ℝ)
    {p : ℕ × ℕ} (hp : p.2 = 0) (u : ℂ) : afeKer κ χ α β t p u = 0 := by
  unfold afeKer; rw [hp, char_natCast_zero hq χ⁻¹]; ring

omit [NeZero q] in
theorem afeTerm_eq_zero_of_fst (hq : 1 < q) (κ : ℕ) (χ : DirichletCharacter ℂ q) (α β : ℂ)
    (t : ℝ) {p : ℕ × ℕ} (hp : p.1 = 0) : afeTerm κ χ α β t p = 0 := by
  unfold afeTerm; rw [hp, char_natCast_zero hq χ]; ring

omit [NeZero q] in
theorem afeTerm_eq_zero_of_snd (hq : 1 < q) (κ : ℕ) (χ : DirichletCharacter ℂ q) (α β : ℂ)
    (t : ℝ) {p : ℕ × ℕ} (hp : p.2 = 0) : afeTerm κ χ α β t p = 0 := by
  unfold afeTerm; rw [hp, char_natCast_zero hq χ⁻¹]; ring

/-- (π · mn/q)^{−u} = (q/π)^u m^{−u} n^{−u} for m, n ≥ 1 (the computation of line 1488). -/
theorem pi_mul_div_cpow_neg (q : ℕ) [NeZero q] {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (u : ℂ) :
    ((Real.pi * ((m : ℝ) * n / q) : ℝ) : ℂ) ^ (-u) =
      ((q : ℂ) / Real.pi) ^ u * (m : ℂ) ^ (-u) * (n : ℂ) ^ (-u) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
  have hπ := Real.pi_pos
  have hqπ : (0 : ℝ) < q / Real.pi := by positivity
  have e : (Real.pi * ((m : ℝ) * n / q) : ℝ) = ((q : ℝ) / Real.pi)⁻¹ * ((m : ℝ) * n) := by
    field_simp
  rw [e, ofReal_mul, mul_cpow_ofReal_nonneg (inv_nonneg.mpr hqπ.le) (by positivity), ofReal_inv,
    inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hqπ.le]; exact Real.pi_ne_zero.symm), cpow_neg,
    inv_inv, ofReal_mul, ofReal_natCast, ofReal_natCast, natCast_mul_natCast_cpow]
  push_cast
  ring

/-- The termwise identity on the line: the term of the product of Dirichlet series times
    (q/π)^u g_κ(u) G(u)/u is `afeKer`. -/
theorem afeKer_eq (hq : 1 < q) (κ : ℕ) (χ : DirichletCharacter ℂ q) (α β : ℂ) (t : ℝ)
    (p : ℕ × ℕ) (u : ℂ) :
    ((q : ℂ) / Real.pi) ^ u * gK κ α β t u * Gfun u / u *
        ((χ p.1 * (p.1 : ℂ) ^ (-(s1 α t + u))) * (χ⁻¹ p.2 * (p.2 : ℂ) ^ (-(s2 β t + u)))) =
      afeKer κ χ α β t p u := by
  rcases Nat.eq_zero_or_pos p.1 with hm | hm
  · rw [afeKer_eq_zero_of_fst hq κ χ α β t hm, hm, char_natCast_zero hq χ]; ring
  rcases Nat.eq_zero_or_pos p.2 with hn | hn
  · rw [afeKer_eq_zero_of_snd hq κ χ α β t hn, hn, char_natCast_zero hq χ⁻¹]; ring
  unfold afeKer VKer
  rw [pi_mul_div_cpow_neg q hm hn]
  have hm0 : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn0 : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show -(s1 α t + u) = -(s1 α t) + -u by ring, show -(s2 β t + u) = -(s2 β t) + -u by ring,
    cpow_add _ _ hm0, cpow_add _ _ hn0]
  ring

/-- **The integrand of I(s₁,s₂) on Re u = 2 as a double series** (lines 1487-1488): for q > 1,
    |α|,|β| ≤ 1/8 and Re u = 2,
    Ξ(s₁+u,χ)Ξ(s₂+u,χ̄)G(u)/u = γ_κ(s₁)γ_κ(s₂) Σ_{(m,n)} χ(m)χ̄(n)m^{−s₁}n^{−s₂} g_κ(u)(πmn/q)^{−u}G(u)/u. -/
theorem afe_integrand_eq (hq : 1 < q) (χ : DirichletCharacter ℂ q) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8)
    (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) (y : ℝ) :
    XiL χ (s1 α t + ((2 : ℝ) + (y : ℂ) * I)) * XiL χ⁻¹ (s2 β t + ((2 : ℝ) + (y : ℂ) * I)) *
        Gfun ((2 : ℝ) + (y : ℂ) * I) / ((2 : ℝ) + (y : ℂ) * I) =
      gammaK (kappa χ) q (s1 α t) * gammaK (kappa χ) q (s2 β t) *
        ∑' p : ℕ × ℕ, afeKer (kappa χ) χ α β t p ((2 : ℝ) + (y : ℂ) * I) := by
  set u : ℂ := (2 : ℝ) + (y : ℂ) * I with hu
  have hure : u.re = 2 := by simp [hu]
  obtain ⟨hα1, hα2⟩ := abs_le.mp (abs_re_le_of_norm_le hα)
  obtain ⟨hβ1, hβ2⟩ := abs_le.mp (abs_re_le_of_norm_le hβ)
  have hκ0 : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
  have h1 : 1 < (s1 α t + u).re := by simp [hure]; linarith
  have h2 : 1 < (s2 β t + u).re := by simp [hure]; linarith
  have h1' : 0 < (s1 α t + u).re + kappa χ := by linarith
  have h2' : 0 < (s2 β t + u).re + kappa χ := by linarith
  rw [XiL_eq_gammaK_mul_of_re_pos hq χ h1', XiL_eq_gammaK_mul_of_re_pos hq χ⁻¹ (by
    rw [kappa_inv]; exact h2'), kappa_inv]
  rw [show gammaK (kappa χ) q (s1 α t + u) * LFunction χ (s1 α t + u) *
      (gammaK (kappa χ) q (s2 β t + u) * LFunction χ⁻¹ (s2 β t + u)) * Gfun u / u =
      (gammaK (kappa χ) q (s1 α t + u) * gammaK (kappa χ) q (s2 β t + u)) *
      (LFunction χ (s1 α t + u) * LFunction χ⁻¹ (s2 β t + u)) * Gfun u / u by ring]
  rw [gammaK_mul_gammaK_div (kappa χ) q hα hβ t u, LFunction_mul_LFunction_eq_tsum hq χ h1 h2]
  rw [show gammaK (kappa χ) q (s1 α t) * gammaK (kappa χ) q (s2 β t) *
      (((q : ℂ) / Real.pi) ^ u * gK (kappa χ) α β t u) *
      (∑' p : ℕ × ℕ, (χ p.1 * (p.1 : ℂ) ^ (-(s1 α t + u))) * (χ⁻¹ p.2 * (p.2 : ℂ) ^ (-(s2 β t + u))))
      * Gfun u / u =
      gammaK (kappa χ) q (s1 α t) * gammaK (kappa χ) q (s2 β t) *
      ∑' p : ℕ × ℕ, (((q : ℂ) / Real.pi) ^ u * gK (kappa χ) α β t u * Gfun u / u) *
        ((χ p.1 * (p.1 : ℂ) ^ (-(s1 α t + u))) * (χ⁻¹ p.2 * (p.2 : ℂ) ^ (-(s2 β t + u)))) by
    rw [tsum_mul_left]; ring]
  congr 1
  exact tsum_congr fun p => afeKer_eq hq (kappa χ) χ α β t p u

/-! ## Convergence: the majorant -/

/-- H(y) := ‖g_κ(2+iy)‖ e^{4−y²}/‖2+iy‖, written as ‖VKer_κ(1/π)(2+iy)‖. -/
noncomputable def afeMaj (κ : ℕ) (α β : ℂ) (t : ℝ) (y : ℝ) : ℝ :=
  ‖VKer κ (Real.pi)⁻¹ α β t ((2 : ℝ) + (y : ℂ) * I)‖

theorem afeMaj_nonneg (κ : ℕ) (α β : ℂ) (t : ℝ) (y : ℝ) : 0 ≤ afeMaj κ α β t y := norm_nonneg _

theorem integrable_afeMaj (κ : ℕ) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    Integrable (afeMaj κ α β t) :=
  (integrable_VKer_line κ (inv_pos.mpr Real.pi_pos) hα hβ t (by norm_num : (0 : ℝ) < 2)).norm

/-- ‖VKer_κ(x)(2+iy)‖ = (πx)^{−2} H(y) for x > 0. -/
theorem norm_VKer_two_eq (κ : ℕ) {x : ℝ} (hx : 0 < x) (α β : ℂ) (t : ℝ) (y : ℝ) :
    ‖VKer κ x α β t ((2 : ℝ) + (y : ℂ) * I)‖ = (Real.pi * x) ^ (-(2 : ℝ)) * afeMaj κ α β t y := by
  unfold afeMaj VKer
  have hπ := Real.pi_pos
  rw [norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pi_mul_cpow_neg hx,
    norm_pi_mul_cpow_neg (inv_pos.mpr hπ), mul_inv_cancel₀ hπ.ne']
  have hre : ((2 : ℝ) + (y : ℂ) * I).re = 2 := by simp
  rw [hre, Real.one_rpow]
  ring

/-- The majorant for the terms: ‖afeKer_{(m,n)}(2+iy)‖ ≤ (q/π)² (m^{19/8})⁻¹ (n^{19/8})⁻¹ H(y). -/
theorem norm_afeKer_le (hq : 1 < q) (κ : ℕ) (χ : DirichletCharacter ℂ q) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) (p : ℕ × ℕ) (y : ℝ) :
    ‖afeKer κ χ α β t p ((2 : ℝ) + (y : ℂ) * I)‖ ≤
      ((q : ℝ) / Real.pi) ^ 2 * (((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹) *
        afeMaj κ α β t y := by
  have hH := afeMaj_nonneg κ α β t y
  rcases Nat.eq_zero_or_pos p.1 with hm | hm
  · rw [afeKer_eq_zero_of_fst hq κ χ α β t hm, norm_zero]; positivity
  rcases Nat.eq_zero_or_pos p.2 with hn | hn
  · rw [afeKer_eq_zero_of_snd hq κ χ α β t hn, norm_zero]; positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
  have hπ := Real.pi_pos
  have hm1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ p.2 := by exact_mod_cast hn
  have hx : 0 < (p.1 : ℝ) * p.2 / q := by positivity
  obtain ⟨hα1, hα2⟩ := abs_le.mp (abs_re_le_of_norm_le hα)
  obtain ⟨hβ1, hβ2⟩ := abs_le.mp (abs_re_le_of_norm_le hβ)
  unfold afeKer
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_VKer_two_eq κ hx]
  -- the four factors
  have e1 : ‖χ p.1‖ ≤ 1 := norm_le_one χ _
  have e2 : ‖χ⁻¹ p.2‖ ≤ 1 := norm_le_one χ⁻¹ _
  have e3 : ‖(p.1 : ℂ) ^ (-(s1 α t))‖ ≤ (p.1 : ℝ) ^ (-(3 / 8 : ℝ)) := by
    rw [norm_natCast_cpow_of_pos hm, neg_re, s1_re]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have e4 : ‖(p.2 : ℂ) ^ (-(s2 β t))‖ ≤ (p.2 : ℝ) ^ (-(3 / 8 : ℝ)) := by
    rw [norm_natCast_cpow_of_pos hn, neg_re, s2_re]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have e5 : (Real.pi * ((p.1 : ℝ) * p.2 / q)) ^ (-(2 : ℝ)) =
      ((q : ℝ) / Real.pi) ^ 2 * ((p.1 : ℝ) ^ (-(2 : ℝ)) * (p.2 : ℝ) ^ (-(2 : ℝ))) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_two, Real.rpow_two, Real.rpow_two]
    field_simp
  have e6 : (p.1 : ℝ) ^ (-(3 / 8 : ℝ)) * (p.1 : ℝ) ^ (-(2 : ℝ)) = ((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_neg (by linarith)]; norm_num
  have e7 : (p.2 : ℝ) ^ (-(3 / 8 : ℝ)) * (p.2 : ℝ) ^ (-(2 : ℝ)) = ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹ := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_neg (by linarith)]; norm_num
  calc ‖χ p.1‖ * ‖χ⁻¹ p.2‖ * ‖(p.1 : ℂ) ^ (-(s1 α t))‖ * ‖(p.2 : ℂ) ^ (-(s2 β t))‖ *
        ((Real.pi * ((p.1 : ℝ) * p.2 / q)) ^ (-(2 : ℝ)) * afeMaj κ α β t y)
      ≤ 1 * 1 * (p.1 : ℝ) ^ (-(3 / 8 : ℝ)) * (p.2 : ℝ) ^ (-(3 / 8 : ℝ)) *
        ((Real.pi * ((p.1 : ℝ) * p.2 / q)) ^ (-(2 : ℝ)) * afeMaj κ α β t y) := by
        gcongr
    _ = ((q : ℝ) / Real.pi) ^ 2 * (((p.1 : ℝ) ^ (-(3 / 8 : ℝ)) * (p.1 : ℝ) ^ (-(2 : ℝ))) *
        ((p.2 : ℝ) ^ (-(3 / 8 : ℝ)) * (p.2 : ℝ) ^ (-(2 : ℝ)))) * afeMaj κ α β t y := by
        rw [e5]; ring
    _ = _ := by rw [e6, e7]

/-- The majorant Σ_{(m,n)} (m^{19/8})⁻¹(n^{19/8})⁻¹ converges. -/
theorem summable_maj :
    Summable fun p : ℕ × ℕ => ((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹ := by
  have h : Summable fun m : ℕ => ‖((m : ℝ) ^ (19 / 8 : ℝ))⁻¹‖ := by
    simp_rw [Real.norm_eq_abs]
    exact (Real.summable_nat_rpow_inv.mpr (by norm_num)).abs
  exact summable_mul_of_summable_norm h h

theorem maj_nonneg (p : ℕ × ℕ) : 0 ≤ ((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹ := by
  positivity

/-- Each term is integrable on the line. -/
theorem integrable_afeKer (hq : 1 < q) (κ : ℕ) (χ : DirichletCharacter ℂ q) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) (p : ℕ × ℕ) :
    Integrable fun y : ℝ => afeKer κ χ α β t p ((2 : ℝ) + (y : ℂ) * I) := by
  rcases Nat.eq_zero_or_pos p.1 with hm | hm
  · simp_rw [afeKer_eq_zero_of_fst hq κ χ α β t hm]; exact integrable_zero _ _ _
  rcases Nat.eq_zero_or_pos p.2 with hn | hn
  · simp_rw [afeKer_eq_zero_of_snd hq κ χ α β t hn]; exact integrable_zero _ _ _
  have hx : 0 < (p.1 : ℝ) * p.2 / q := by
    have : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
    positivity
  unfold afeKer
  exact (integrable_VKer_line κ hx hα hβ t (by norm_num : (0 : ℝ) < 2)).const_mul _

/-- Σ_{(m,n)} ∫ ‖afeKer_{(m,n)}(2+iy)‖ dy < ∞. -/
theorem summable_integral_norm_afeKer (hq : 1 < q) (κ : ℕ) (χ : DirichletCharacter ℂ q) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    Summable fun p : ℕ × ℕ => ∫ y : ℝ, ‖afeKer κ χ α β t p ((2 : ℝ) + (y : ℂ) * I)‖ := by
  have hHint := integrable_afeMaj κ hα hβ t
  refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun y => norm_nonneg _) (fun p => ?_)
    ((summable_maj.mul_left (((q : ℝ) / Real.pi) ^ 2)).mul_right (∫ y : ℝ, afeMaj κ α β t y))
  have hint := (integrable_afeKer hq κ χ hα hβ t p).norm
  calc ∫ y : ℝ, ‖afeKer κ χ α β t p ((2 : ℝ) + (y : ℂ) * I)‖
      ≤ ∫ y : ℝ, ((q : ℝ) / Real.pi) ^ 2 *
          (((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹) * afeMaj κ α β t y := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
          (hHint.const_mul _) (Eventually.of_forall fun y => norm_afeKer_le hq κ χ hα hβ t p y)
    _ = _ := by rw [integral_const_mul]

/-- The sum of the terms converges (absolutely). -/
theorem summable_afeTerm (hq : 1 < q) (κ : ℕ) (χ : DirichletCharacter ℂ q) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) : Summable (afeTerm κ χ α β t) := by
  refine Summable.of_norm_bounded
    (((summable_maj.mul_left (((q : ℝ) / Real.pi) ^ 2)).mul_right
      ((2 * Real.pi)⁻¹ * ∫ y : ℝ, afeMaj κ α β t y))) fun p => ?_
  rcases Nat.eq_zero_or_pos p.1 with hm | hm
  · rw [afeTerm_eq_zero_of_fst hq κ χ α β t hm, norm_zero]
    have : 0 ≤ ∫ y : ℝ, afeMaj κ α β t y := integral_nonneg fun y => afeMaj_nonneg κ α β t y
    have := maj_nonneg p
    positivity
  rcases Nat.eq_zero_or_pos p.2 with hn | hn
  · rw [afeTerm_eq_zero_of_snd hq κ χ α β t hn, norm_zero]
    have : 0 ≤ ∫ y : ℝ, afeMaj κ α β t y := integral_nonneg fun y => afeMaj_nonneg κ α β t y
    have := maj_nonneg p
    positivity
  have hx : 0 < (p.1 : ℝ) * p.2 / q := by
    have : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
    positivity
  -- ‖afeTerm p‖ = ‖(2π)⁻¹ ∫ afeKer p(2+iy) dy‖ ≤ (2π)⁻¹ ∫ ‖afeKer p‖
  have hVK : VK κ ((p.1 : ℝ) * p.2 / q) α β t =
      (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, VKer κ ((p.1 : ℝ) * p.2 / q) α β t ((2 : ℝ) + (y : ℂ) * I) := by
    rw [VK_eq_VKc κ hx hα hβ t (by norm_num : (0 : ℝ) < 2)]
    unfold VKc lineInt
    push_cast
    rfl
  have hterm : afeTerm κ χ α β t p = (2 * Real.pi : ℂ)⁻¹ *
      ∫ y : ℝ, afeKer κ χ α β t p ((2 : ℝ) + (y : ℂ) * I) := by
    unfold afeTerm afeKer
    rw [hVK, integral_const_mul]
    ring
  rw [hterm, norm_mul, norm_inv]
  have h2π : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2π]
  have hHint := integrable_afeMaj κ hα hβ t
  calc (2 * Real.pi)⁻¹ * ‖∫ y : ℝ, afeKer κ χ α β t p ((2 : ℝ) + (y : ℂ) * I)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖afeKer κ χ α β t p ((2 : ℝ) + (y : ℂ) * I)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∫ y : ℝ, ((q : ℝ) / Real.pi) ^ 2 *
          (((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹) * afeMaj κ α β t y := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
          (hHint.const_mul _) (Eventually.of_forall fun y => norm_afeKer_le hq κ χ hα hβ t p y)
    _ = _ := by rw [integral_const_mul]; ring

/-! ## I(s₁,s₂) as a double series -/

/-- ∫ afeKer_p(2+iy) dy = 2π afeTerm_p. -/
theorem integral_afeKer_eq (hq : 1 < q) (κ : ℕ) (χ : DirichletCharacter ℂ q) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) (p : ℕ × ℕ) :
    ∫ y : ℝ, afeKer κ χ α β t p ((2 : ℝ) + (y : ℂ) * I) = 2 * Real.pi * afeTerm κ χ α β t p := by
  rcases Nat.eq_zero_or_pos p.1 with hm | hm
  · simp_rw [afeKer_eq_zero_of_fst hq κ χ α β t hm, afeTerm_eq_zero_of_fst hq κ χ α β t hm]
    simp
  rcases Nat.eq_zero_or_pos p.2 with hn | hn
  · simp_rw [afeKer_eq_zero_of_snd hq κ χ α β t hn, afeTerm_eq_zero_of_snd hq κ χ α β t hn]
    simp
  have hx : 0 < (p.1 : ℝ) * p.2 / q := by
    have : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
    positivity
  set J : ℂ := ∫ y : ℝ, VKer κ ((p.1 : ℝ) * p.2 / q) α β t ((2 : ℝ) + (y : ℂ) * I) with hJ
  have hVK : VK κ ((p.1 : ℝ) * p.2 / q) α β t = (2 * Real.pi : ℂ)⁻¹ * J := by
    rw [VK_eq_VKc κ hx hα hβ t (by norm_num : (0 : ℝ) < 2)]
    unfold VKc lineInt
    push_cast
    rfl
  unfold afeTerm afeKer
  rw [hVK, integral_const_mul, ← hJ]
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have h2π : (2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hπ
  linear_combination (-(χ p.1 * χ⁻¹ p.2 * (p.1 : ℂ) ^ (-(s1 α t)) * (p.2 : ℂ) ^ (-(s2 β t)) * J)) *
    h2π

/-- **I(s₁,s₂) = γ_κ(s₁)γ_κ(s₂) Σ_{(m,n)} χ(m)χ̄(n) m^{−s₁} n^{−s₂} 𝒱_κ(mn/q;α,β,t)**
    (lines 1487-1488): the expansion on Re u = 2 with the interchange of sum and integral. -/
theorem Ifun_eq_tsum (hq : 1 < q) (χ : DirichletCharacter ℂ q) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8)
    (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    Ifun χ (s1 α t) (s2 β t) =
      gammaK (kappa χ) q (s1 α t) * gammaK (kappa χ) q (s2 β t) *
        ∑' p : ℕ × ℕ, afeTerm (kappa χ) χ α β t p := by
  unfold Ifun lineInt
  have hpt : ∀ y : ℝ, XiL χ (s1 α t + ((2 : ℝ) + (y : ℂ) * I)) *
      XiL χ⁻¹ (s2 β t + ((2 : ℝ) + (y : ℂ) * I)) * Gfun ((2 : ℝ) + (y : ℂ) * I) /
        ((2 : ℝ) + (y : ℂ) * I) =
      gammaK (kappa χ) q (s1 α t) * gammaK (kappa χ) q (s2 β t) *
        ∑' p : ℕ × ℕ, afeKer (kappa χ) χ α β t p ((2 : ℝ) + (y : ℂ) * I) :=
    afe_integrand_eq hq χ hα hβ t
  simp_rw [hpt]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm
    (integrable_afeKer hq (kappa χ) χ hα hβ t) (summable_integral_norm_afeKer hq (kappa χ) χ hα hβ t)]
  simp_rw [integral_afeKer_eq hq (kappa χ) χ hα hβ t]
  rw [tsum_mul_left]
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have h2π : (2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ) = 1 := inv_mul_cancel₀ hπ
  push_cast
  linear_combination (gammaK (kappa χ) q (s1 α t) * gammaK (kappa χ) q (s2 β t) *
    ∑' p : ℕ × ℕ, afeTerm (kappa χ) χ α β t p) * h2π

/-! ## The ratio of Gamma factors is 𝒳_κ -/

/-- γ_κ(1−s₂)γ_κ(1−s₁) = 𝒳_κ(α,β,t) γ_κ(s₁)γ_κ(s₂) (lines 1487-1489 with 1464-1466), for
    |α|,|β| ≤ 1/8. -/
theorem gammaK_ratio_eq_XK (κ q : ℕ) [NeZero q] {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8)
    (t : ℝ) :
    gammaK κ q (s1 (-β) t) * gammaK κ q (s2 (-α) t) =
      XK κ q α β t * (gammaK κ q (s1 α t) * gammaK κ q (s2 β t)) := by
  unfold gammaK XK
  rw [← one_sub_s2, ← one_sub_s1]
  have hden := gK_den_ne_zero κ hα hβ t
  have h0 := q_div_pi_ne_zero q
  have hp : ((q : ℂ) / Real.pi) ^ ((1 - s2 β t) / 2) * ((q : ℂ) / Real.pi) ^ ((1 - s1 α t) / 2) =
      ((q : ℂ) / Real.pi) ^ (-α - β) * (((q : ℂ) / Real.pi) ^ (s1 α t / 2) *
        ((q : ℂ) / Real.pi) ^ (s2 β t / 2)) := by
    rw [← cpow_add _ _ h0, ← cpow_add _ _ h0, ← cpow_add _ _ h0]
    congr 1
    unfold s1 s2; ring
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hden]
  linear_combination (-(Complex.Gamma ((1 - s2 β t + κ) / 2) * Complex.Gamma ((1 - s1 α t + κ) / 2)
    * Complex.Gamma ((s1 α t + κ) / 2) * Complex.Gamma ((s2 β t + κ) / 2))) * hp

/-! ## Proposition prop:afe -/

/-- **Proposition prop:afe, over ℕ × ℕ** (lines 1471-1480): for q prime, χ ≠ 1 (of parity
    κ = `kappa χ`), |α|,|β| ≤ 1/8 and real t,
    L(s₁,χ)L(s₂,χ̄) = Σ_{(m,n)} χ(m)χ̄(n) m^{−s₁}n^{−s₂} 𝒱_κ(mn/q;α,β,t)
                     + 𝒳_κ(α,β,t) Σ_{(m,n)} χ(m)χ̄(n) m^{−(1−s₂)}n^{−(1−s₁)} 𝒱_κ(mn/q;−β,−α,t). -/
theorem afe_prod (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    LFunction χ (s1 α t) * LFunction χ⁻¹ (s2 β t) =
      (∑' p : ℕ × ℕ, afeTerm (kappa χ) χ α β t p) +
        XK (kappa χ) q α β t * ∑' p : ℕ × ℕ, afeTerm (kappa χ) χ (-β) (-α) t p := by
  have hq1 := hq.one_lt
  have hβ' : ‖-β‖ ≤ 1 / 8 := by rwa [norm_neg]
  have hα' : ‖-α‖ ≤ 1 / 8 := by rwa [norm_neg]
  have hid := afe_identity hq hχ hα hβ t
  rw [one_sub_s2, one_sub_s1, Ifun_eq_tsum hq1 χ hα hβ t, Ifun_eq_tsum hq1 χ hβ' hα' t,
    gammaK_ratio_eq_XK (kappa χ) q hα hβ t] at hid
  obtain ⟨hα1, hα2⟩ := abs_le.mp (abs_re_le_of_norm_le hα)
  obtain ⟨hβ1, hβ2⟩ := abs_le.mp (abs_re_le_of_norm_le hβ)
  have hκ0 : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
  have h1 : 0 < (s1 α t).re + kappa χ := by rw [s1_re]; linarith
  have h2 : 0 < (s2 β t).re + kappa χ := by rw [s2_re]; linarith
  rw [XiL_eq_gammaK_mul_of_re_pos hq1 χ h1, XiL_eq_gammaK_mul_of_re_pos hq1 χ⁻¹ (by
    rw [kappa_inv]; exact h2), kappa_inv] at hid
  have hG : gammaK (kappa χ) q (s1 α t) * gammaK (kappa χ) q (s2 β t) ≠ 0 :=
    mul_ne_zero (gammaK_ne_zero h1) (gammaK_ne_zero h2)
  have key : gammaK (kappa χ) q (s1 α t) * gammaK (kappa χ) q (s2 β t) *
      (LFunction χ (s1 α t) * LFunction χ⁻¹ (s2 β t)) =
      gammaK (kappa χ) q (s1 α t) * gammaK (kappa χ) q (s2 β t) *
      ((∑' p : ℕ × ℕ, afeTerm (kappa χ) χ α β t p) +
        XK (kappa χ) q α β t * ∑' p : ℕ × ℕ, afeTerm (kappa χ) χ (-β) (-α) t p) := by
    linear_combination hid
  exact mul_left_cancel₀ hG key

/-- The double series as an iterated series Σ_m Σ_n. -/
theorem tsum_afeTerm_eq_iterated (hq : 1 < q) (κ : ℕ) (χ : DirichletCharacter ℂ q) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    ∑' p : ℕ × ℕ, afeTerm κ χ α β t p = ∑' m : ℕ, ∑' n : ℕ, afeTerm κ χ α β t (m, n) :=
  (summable_afeTerm hq κ χ hα hβ t).tsum_prod' fun m =>
    (summable_afeTerm hq κ χ hα hβ t).prod_factor m

omit [NeZero q] in
/-- One term in the paper's notation: χ(m)χ̄(n)/(m^{s₁}n^{s₂}) 𝒱_κ(mn/q;α,β,t). -/
theorem afeTerm_eq_div (κ : ℕ) (χ : DirichletCharacter ℂ q) (α β : ℂ) (t : ℝ) (m n : ℕ) :
    afeTerm κ χ α β t (m, n) =
      χ m * χ⁻¹ n / ((m : ℂ) ^ (s1 α t) * (n : ℂ) ^ (s2 β t)) * VK κ ((m : ℝ) * n / q) α β t := by
  unfold afeTerm
  rw [cpow_neg, cpow_neg]
  ring

/-- **Proposition prop:afe** (lines 1471-1480), in the paper's form: for q prime, non-principal
    χ of parity κ = `kappa χ`, |α|,|β| ≤ 1/8 and real t,
    L(s₁,χ)L(s₂,χ̄) = Σ_{m,n} χ(m)χ̄(n)/(m^{s₁}n^{s₂}) 𝒱_κ(mn/q;α,β,t)
        + 𝒳_κ(α,β,t) Σ_{m,n} χ(m)χ̄(n)/(m^{1−s₂}n^{1−s₁}) 𝒱_κ(mn/q;−β,−α,t),
    the sums over m, n ∈ ℕ (the terms with m = 0 or n = 0 vanish, χ(0) = 0). -/
theorem afe (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    LFunction χ (s1 α t) * LFunction χ⁻¹ (s2 β t) =
      (∑' m : ℕ, ∑' n : ℕ, χ m * χ⁻¹ n / ((m : ℂ) ^ (s1 α t) * (n : ℂ) ^ (s2 β t)) *
          VK (kappa χ) ((m : ℝ) * n / q) α β t) +
        XK (kappa χ) q α β t *
          ∑' m : ℕ, ∑' n : ℕ, χ m * χ⁻¹ n / ((m : ℂ) ^ (1 - s2 β t) * (n : ℂ) ^ (1 - s1 α t)) *
            VK (kappa χ) ((m : ℝ) * n / q) (-β) (-α) t := by
  have hq1 := hq.one_lt
  have hβ' : ‖-β‖ ≤ 1 / 8 := by rwa [norm_neg]
  have hα' : ‖-α‖ ≤ 1 / 8 := by rwa [norm_neg]
  rw [afe_prod hq hχ hα hβ t, tsum_afeTerm_eq_iterated hq1 _ χ hα hβ t,
    tsum_afeTerm_eq_iterated hq1 _ χ hβ' hα' t]
  simp_rw [afeTerm_eq_div, one_sub_s2, one_sub_s1]

end ZetaGap.Paper1
