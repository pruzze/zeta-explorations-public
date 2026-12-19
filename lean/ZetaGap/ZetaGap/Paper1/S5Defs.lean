/-
  ZetaGap/Paper1/S5Defs.lean -- the objects of Section 5 of paper 1, "The
  continuous sums" (milestone M5a): γ_κ, Ξ, G, s₁, s₂, g_κ, 𝒱_κ, 𝒳_κ
  (lines 1450-1467), the location of the poles of g_κ and the independence
  of the line Re u = c' > 0 in 𝒱_κ (lines 1468-1469).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  Conventions. The paper writes Ξ(s,χ) := γ_κ(s) L(s,χ) "an entire function";
  the product is the analytic continuation across the points where Γ((s+κ)/2)
  has a pole and L a trivial zero. Mathlib's Γ vanishes at its poles, so the
  literal product would be 0 there (junk) instead of the finite nonzero value
  of Ξ. `XiL` is therefore DEFINED as π^{κ/2} Λ_sym(s,χ), with Λ_sym the
  vendored symmetrically normalised completed L-function q^{s/2} Λ(s,χ) of
  Mathlib (`Zeta23.ThmE.completedLSym`), which is entire for χ ≠ 1 and has the
  functional equation Λ_sym(1−s,χ) = ε(χ) Λ_sym(s,χ̄); `XiL_eq_gammaK_mul` is
  the identity Ξ = γ_κ L wherever Γ_ℝ(s+κ) ≠ 0, in particular for Re(s+κ) > 0,
  which covers every point where Section 5 evaluates the product. Here χ̄ = χ⁻¹
  (Defs.lean) and κ = `kappa χ` ∈ {0,1} (ExplicitFormula.lean).

  g_κ, 𝒱_κ, 𝒳_κ are the paper's expressions verbatim. 𝒱_κ(x;α,β,t) is defined
  on the line Re u = 1 (`VK`); `VKc` is the same integral on Re u = c', and
  `VKc_eq` is the independence of c' > 0 (line 1469). (2πi)^{−1}∫_{(c')} F(u) du
  is `lineInt F c' = (2π)^{−1} ∫ F(c' + iy) dy` (ContourStatement.lean).

  Junk values. `gK` divides by Γ((s₁+κ)/2)Γ((s₂+κ)/2), nonzero for |α|,|β| ≤ 1/8
  (`gK_den_ne_zero`); the numerator Gammas vanish (Mathlib junk) exactly at the
  true poles of g_κ, all of which have Re u ≤ −3/8 (`differentiableOn_gK` is the
  statement "no pole in Re u > −3/8"). `VKer` divides by u; it is used on
  Re u = c' > 0 only. `(↑(π x))^(−u)` has base πx > 0 in every statement.
-/
import ZetaGap.Paper1.KernelDefs
import ZetaGap.Paper1.StripBounds
import ZetaGap.Paper1.LineShift

open Complex MeasureTheory Filter Topology Set DirichletCharacter

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## Definitions (lines 1450-1467) -/

/-- γ_κ(s) := (q/π)^{s/2} Γ((s+κ)/2) (line 1450). -/
noncomputable def gammaK (κ q : ℕ) (s : ℂ) : ℂ :=
  ((q : ℂ) / Real.pi) ^ (s / 2) * Complex.Gamma ((s + κ) / 2)

/-- Ξ(s,χ) (line 1451), as π^{κ/2} Λ_sym(s,χ) = π^{κ/2} q^{s/2} Λ(s,χ): the entire
    function that equals γ_κ(s) L(s,χ) off the poles of Γ((s+κ)/2) (`XiL_eq_gammaK_mul`). -/
noncomputable def XiL (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ ((kappa χ : ℂ) / 2) * Zeta23.ThmE.completedLSym χ s

/-- G(u) := e^{u²} (line 1455). -/
noncomputable def Gfun (u : ℂ) : ℂ := Complex.exp (u ^ 2)

/-- s₁ := 1/2 + α + it (line 1456). -/
noncomputable def s1 (α : ℂ) (t : ℝ) : ℂ := 1 / 2 + α + t * I

/-- s₂ := 1/2 + β − it (line 1457). -/
noncomputable def s2 (β : ℂ) (t : ℝ) : ℂ := 1 / 2 + β - t * I

/-- g_κ(u) = g_κ(u;α,β,t) := Γ((s₁+u+κ)/2)Γ((s₂+u+κ)/2) / (Γ((s₁+κ)/2)Γ((s₂+κ)/2))
    (lines 1459-1461). -/
noncomputable def gK (κ : ℕ) (α β : ℂ) (t : ℝ) (u : ℂ) : ℂ :=
  Complex.Gamma ((s1 α t + u + κ) / 2) * Complex.Gamma ((s2 β t + u + κ) / 2) /
    (Complex.Gamma ((s1 α t + κ) / 2) * Complex.Gamma ((s2 β t + κ) / 2))

/-- The integrand of 𝒱_κ: g_κ(u) (πx)^{−u} G(u) / u (lines 1462-1463). -/
noncomputable def VKer (κ : ℕ) (x : ℝ) (α β : ℂ) (t : ℝ) (u : ℂ) : ℂ :=
  gK κ α β t u * ((Real.pi * x : ℝ) : ℂ) ^ (-u) * Gfun u / u

/-- 𝒱_κ on the line Re u = c': (2πi)^{−1} ∫_{(c')} g_κ(u) (πx)^{−u} G(u) du/u. -/
noncomputable def VKc (κ : ℕ) (x : ℝ) (α β : ℂ) (t : ℝ) (c' : ℝ) : ℂ :=
  lineInt (VKer κ x α β t) c'

/-- 𝒱_κ(x;α,β,t) := (2πi)^{−1} ∫_{(1)} g_κ(u) (πx)^{−u} G(u) du/u (lines 1462-1463). -/
noncomputable def VK (κ : ℕ) (x : ℝ) (α β : ℂ) (t : ℝ) : ℂ := VKc κ x α β t 1

/-- 𝒳_κ(α,β,t) := (q/π)^{−α−β} Γ((1−s₂+κ)/2)Γ((1−s₁+κ)/2) / (Γ((s₁+κ)/2)Γ((s₂+κ)/2))
    (lines 1464-1466). -/
noncomputable def XK (κ q : ℕ) (α β : ℂ) (t : ℝ) : ℂ :=
  ((q : ℂ) / Real.pi) ^ (-α - β) *
    (Complex.Gamma ((1 - s2 β t + κ) / 2) * Complex.Gamma ((1 - s1 α t + κ) / 2)) /
    (Complex.Gamma ((s1 α t + κ) / 2) * Complex.Gamma ((s2 β t + κ) / 2))

/-! ## Real and imaginary parts -/

@[simp] theorem s1_re (α : ℂ) (t : ℝ) : (s1 α t).re = 1 / 2 + α.re := by
  simp [s1]

@[simp] theorem s1_im (α : ℂ) (t : ℝ) : (s1 α t).im = α.im + t := by
  simp [s1]

@[simp] theorem s2_re (β : ℂ) (t : ℝ) : (s2 β t).re = 1 / 2 + β.re := by
  simp [s2]

@[simp] theorem s2_im (β : ℂ) (t : ℝ) : (s2 β t).im = β.im - t := by
  simp [s2]

/-- 1 − s₂(β,t) = s₁(−β,t): the pair (1−s₂, 1−s₁) is (s₁, s₂) with (α,β) ↦ (−β,−α)
    (line 1488-1489). -/
theorem one_sub_s2 (β : ℂ) (t : ℝ) : 1 - s2 β t = s1 (-β) t := by
  unfold s1 s2; ring

theorem one_sub_s1 (α : ℂ) (t : ℝ) : 1 - s1 α t = s2 (-α) t := by
  unfold s1 s2; ring

theorem s1_add_s2 (α β : ℂ) (t : ℝ) : s1 α t + s2 β t = 1 + α + β := by
  unfold s1 s2; ring

theorem abs_re_le_of_norm_le {α : ℂ} {r : ℝ} (h : ‖α‖ ≤ r) : |α.re| ≤ r :=
  (abs_re_le_norm α).trans h

theorem abs_im_le_of_norm_le {α : ℂ} {r : ℝ} (h : ‖α‖ ≤ r) : |α.im| ≤ r :=
  (abs_im_le_norm α).trans h

/-- Re((s₁+u+κ)/2) = (1/2 + Re α + Re u + κ)/2. -/
theorem re_gK_arg1 (κ : ℕ) (α : ℂ) (t : ℝ) (u : ℂ) :
    ((s1 α t + u + κ) / 2).re = (1 / 2 + α.re + u.re + κ) / 2 := by
  simp [s1]

theorem re_gK_arg2 (κ : ℕ) (β : ℂ) (t : ℝ) (u : ℂ) :
    ((s2 β t + u + κ) / 2).re = (1 / 2 + β.re + u.re + κ) / 2 := by
  simp [s2]

theorem im_gK_arg1 (κ : ℕ) (α : ℂ) (t : ℝ) (u : ℂ) :
    ((s1 α t + u + κ) / 2).im = (α.im + t + u.im) / 2 := by
  simp [s1]

theorem im_gK_arg2 (κ : ℕ) (β : ℂ) (t : ℝ) (u : ℂ) :
    ((s2 β t + u + κ) / 2).im = (β.im - t + u.im) / 2 := by
  simp [s2]

theorem re_gK_den1 (κ : ℕ) (α : ℂ) (t : ℝ) :
    ((s1 α t + κ) / 2).re = (1 / 2 + α.re + κ) / 2 := by
  simp [s1]

theorem re_gK_den2 (κ : ℕ) (β : ℂ) (t : ℝ) :
    ((s2 β t + κ) / 2).re = (1 / 2 + β.re + κ) / 2 := by
  simp [s2]

/-! ## Nonvanishing -/

theorem q_div_pi_ne_zero (q : ℕ) [NeZero q] : ((q : ℂ) / Real.pi) ≠ 0 :=
  div_ne_zero (q_ne_zero_C (q := q)) (ofReal_ne_zero.mpr Real.pi_pos.ne')

theorem q_div_pi_cpow_ne_zero (q : ℕ) [NeZero q] (s : ℂ) : ((q : ℂ) / Real.pi) ^ s ≠ 0 := by
  rw [Ne, cpow_eq_zero_iff]; exact fun h => q_div_pi_ne_zero q h.1

/-- γ_κ(s) ≠ 0 for Re s + κ > 0. -/
theorem gammaK_ne_zero {κ q : ℕ} [NeZero q] {s : ℂ} (hs : 0 < s.re + κ) : gammaK κ q s ≠ 0 := by
  unfold gammaK
  refine mul_ne_zero (q_div_pi_cpow_ne_zero q _) (Complex.Gamma_ne_zero_of_re_pos ?_)
  simpa using (by linarith : 0 < (s.re + κ) / 2)

/-- The denominator Γ((s₁+κ)/2)Γ((s₂+κ)/2) of g_κ and 𝒳_κ is nonzero for |α|,|β| ≤ 1/8. -/
theorem gK_den_ne_zero (κ : ℕ) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    Complex.Gamma ((s1 α t + κ) / 2) * Complex.Gamma ((s2 β t + κ) / 2) ≠ 0 := by
  have hα' := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβ' := abs_le.mp (abs_re_le_of_norm_le hβ)
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  refine mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos ?_) (Complex.Gamma_ne_zero_of_re_pos ?_)
  · rw [re_gK_den1]; linarith
  · rw [re_gK_den2]; linarith

/-! ## Ξ: the entire function, its functional equation, and Ξ = γ_κ L -/

/-- Ξ(·,χ) is entire for χ ≠ 1 (line 1451). -/
theorem differentiable_XiL {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Differentiable ℂ (XiL χ) := by
  unfold XiL Zeta23.ThmE.completedLSym
  refine Differentiable.const_mul ?_ _
  refine Differentiable.mul ?_ (DirichletCharacter.differentiable_completedLFunction hχ)
  intro s
  exact ((differentiableAt_id.div_const (2 : ℂ))).const_cpow (Or.inl (q_ne_zero_C (q := q)))

/-- **The functional equation** Ξ(1−s,χ) = ε(χ) Ξ(s,χ̄) (line 1452), for primitive χ. -/
theorem XiL_one_sub {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (s : ℂ) :
    XiL χ (1 - s) = rootNumber χ * XiL χ⁻¹ s := by
  unfold XiL
  rw [Zeta23.ThmE.completedLSym_one_sub hprim s, kappa_inv]
  ring

/-- ε(χ)ε(χ̄) = 1 (line 1454): `rootNumber_mul_rootNumber_inv` (ContourDefs.lean). -/
theorem rootNumber_mul_inv_eq_one (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) : rootNumber χ * rootNumber χ⁻¹ = 1 :=
  rootNumber_mul_rootNumber_inv hq hprim

/-- (q/π)^{s/2} = q^{s/2} π^{−s/2}, with positive real bases. -/
theorem q_div_pi_cpow (q : ℕ) [NeZero q] (s : ℂ) :
    ((q : ℂ) / Real.pi) ^ s = (q : ℂ) ^ s * (Real.pi : ℂ) ^ (-s) := by
  have hπ : (0 : ℝ) ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have h1 : ((q : ℂ) / Real.pi) = (q : ℝ) * ((Real.pi⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, mul_cpow_ofReal_nonneg (Nat.cast_nonneg q) hπ, ofReal_natCast, ofReal_inv,
    inv_cpow _ _ ?_, ← cpow_neg]
  rw [arg_ofReal_of_nonneg Real.pi_pos.le]
  exact Real.pi_pos.ne

/-- **Ξ = γ_κ L** off the poles of Γ((s+κ)/2) (line 1451): for q > 1 and Γ_ℝ(s+κ) ≠ 0,
    Ξ(s,χ) = γ_κ(s) L(s,χ). -/
theorem XiL_eq_gammaK_mul (hq : 1 < q) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hγ : Gammaℝ (s + kappa χ) ≠ 0) :
    XiL χ s = gammaK (kappa χ) q s * LFunction χ s := by
  unfold XiL gammaK
  rw [completedLSym_eq hq χ hγ, Gammaℝ_def, q_div_pi_cpow]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h : (Real.pi : ℂ) ^ ((kappa χ : ℂ) / 2) * (Real.pi : ℂ) ^ (-(s + kappa χ) / 2) =
      (Real.pi : ℂ) ^ (-(s / 2)) := by
    rw [← cpow_add _ _ hπ]; congr 1; ring
  calc (Real.pi : ℂ) ^ ((kappa χ : ℂ) / 2) *
        ((q : ℂ) ^ (s / 2) * ((Real.pi : ℂ) ^ (-(s + kappa χ) / 2) *
          Complex.Gamma ((s + kappa χ) / 2)) * LFunction χ s)
      = (q : ℂ) ^ (s / 2) * ((Real.pi : ℂ) ^ ((kappa χ : ℂ) / 2) *
          (Real.pi : ℂ) ^ (-(s + kappa χ) / 2)) * Complex.Gamma ((s + kappa χ) / 2) *
          LFunction χ s := by ring
    _ = _ := by rw [h]

/-- Ξ = γ_κ L for Re s + κ > 0 (the form used on the lines of Section 5). -/
theorem XiL_eq_gammaK_mul_of_re_pos (hq : 1 < q) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re + kappa χ) :
    XiL χ s = gammaK (kappa χ) q s * LFunction χ s :=
  XiL_eq_gammaK_mul hq χ (Gammaℝ_ne_zero_of_re_pos (by simpa using hs))

/-- γ_κ(s₁+u)γ_κ(s₂+u) / (γ_κ(s₁)γ_κ(s₂)) = (q/π)^u g_κ(u) (the computation of line 1487-1488). -/
theorem gammaK_mul_gammaK_div (κ : ℕ) (q : ℕ) [NeZero q] {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8)
    (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) (u : ℂ) :
    gammaK κ q (s1 α t + u) * gammaK κ q (s2 β t + u) =
      gammaK κ q (s1 α t) * gammaK κ q (s2 β t) * (((q : ℂ) / Real.pi) ^ u * gK κ α β t u) := by
  have hden := gK_den_ne_zero κ hα hβ t
  have h1 : Complex.Gamma ((s1 α t + κ) / 2) ≠ 0 := left_ne_zero_of_mul hden
  have h2 : Complex.Gamma ((s2 β t + κ) / 2) ≠ 0 := right_ne_zero_of_mul hden
  have h0 := q_div_pi_ne_zero q
  have hp : ((q : ℂ) / Real.pi) ^ ((s1 α t + u) / 2) * ((q : ℂ) / Real.pi) ^ ((s2 β t + u) / 2) =
      ((q : ℂ) / Real.pi) ^ (s1 α t / 2) * ((q : ℂ) / Real.pi) ^ (s2 β t / 2) *
        ((q : ℂ) / Real.pi) ^ u := by
    rw [← cpow_add _ _ h0, ← cpow_add _ _ h0, ← cpow_add _ _ h0]; congr 1; ring
  have hR : gammaK κ q (s1 α t) * gammaK κ q (s2 β t) * (((q : ℂ) / Real.pi) ^ u * gK κ α β t u)
      = ((q : ℂ) / Real.pi) ^ (s1 α t / 2) * ((q : ℂ) / Real.pi) ^ (s2 β t / 2) *
        ((q : ℂ) / Real.pi) ^ u *
        (Complex.Gamma ((s1 α t + u + κ) / 2) * Complex.Gamma ((s2 β t + u + κ) / 2)) := by
    unfold gammaK gK
    field_simp
  rw [hR, ← hp]
  unfold gammaK
  ring

/-! ## The poles of g_κ (line 1468) -/

/-- A complex number with positive real part is not a nonpositive integer. -/
theorem ne_neg_nat_of_re_pos' {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith [this, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- **The poles of g_κ have real part ≤ −3/8** (line 1468): for |α|,|β| ≤ 1/8, g_κ is
    differentiable at every u with Re u > −3/8. -/
theorem differentiableAt_gK (κ : ℕ) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ)
    {u : ℂ} (hu : -3 / 8 < u.re) : DifferentiableAt ℂ (gK κ α β t) u := by
  have hα' := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβ' := abs_le.mp (abs_re_le_of_norm_le hβ)
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h1 : 0 < ((s1 α t + u + κ) / 2).re := by rw [re_gK_arg1]; linarith
  have h2 : 0 < ((s2 β t + u + κ) / 2).re := by rw [re_gK_arg2]; linarith
  unfold gK
  refine DifferentiableAt.div_const ?_ _
  refine DifferentiableAt.mul ?_ ?_
  · exact (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos' h1)).comp u
      (by fun_prop)
  · exact (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos' h2)).comp u
      (by fun_prop)

theorem differentiableOn_gK (κ : ℕ) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    DifferentiableOn ℂ (gK κ α β t) {u : ℂ | -3 / 8 < u.re} :=
  fun u hu => (differentiableAt_gK κ hα hβ t hu).differentiableWithinAt

theorem isOpen_re_gt (c : ℝ) : IsOpen {u : ℂ | c < u.re} :=
  isOpen_lt continuous_const continuous_re

/-! ## A crude bound for g_κ on vertical lines -/

/-- `norm_Gamma_le_poly` in the variable z (Re z > 0, Re z ≤ 3/2 + n), without the
    exponential factor: ‖Γ z‖ ≤ √2 Γ(Re z)(1 + 2|Im z|)^{n+1}. -/
theorem norm_Gamma_le_poly_re (n : ℕ) {z : ℂ} (hz : 0 < z.re) (hz' : z.re ≤ 3 / 2 + n) :
    ‖Complex.Gamma z‖ ≤ Real.sqrt 2 * Real.Gamma z.re * (1 + 2 * |z.im|) ^ (n + 1) := by
  have h := norm_Gamma_le_poly n hz hz' z.im
  rw [re_add_im] at h
  refine h.trans ?_
  have h1 : Real.exp (-(Real.pi * |z.im|) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := Real.pi_pos
    have := abs_nonneg z.im
    nlinarith
  have h0 : 0 ≤ Real.sqrt 2 * Real.Gamma z.re * (1 + 2 * |z.im|) ^ (n + 1) := by
    have := Real.Gamma_pos_of_pos hz
    positivity
  calc Real.sqrt 2 * Real.Gamma z.re * (1 + 2 * |z.im|) ^ (n + 1) *
        Real.exp (-(Real.pi * |z.im|) / 2)
      ≤ Real.sqrt 2 * Real.Gamma z.re * (1 + 2 * |z.im|) ^ (n + 1) * 1 :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = _ := mul_one _

/-- Γ is bounded on every compact interval [a₀, a₁] ⊂ (0, ∞). -/
theorem exists_Gamma_bound_Icc {a₀ a₁ : ℝ} (h0 : 0 < a₀) : ∃ G : ℝ, 0 ≤ G ∧
    ∀ x : ℝ, a₀ ≤ x → x ≤ a₁ → Real.Gamma x ≤ G := by
  have hc : ContinuousOn Real.Gamma (Set.Icc a₀ a₁) := by
    intro x hx
    refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt.continuousWithinAt
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    intro h
    linarith [hx.1]
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max G 0, le_max_right _ _, fun x h1 h2 => ?_⟩
  have := hG x ⟨h1, h2⟩
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-- (1 + |y|)^N ≤ e^{N²/2} e^{y²/2}: polynomials are absorbed by the Gaussian. -/
theorem one_add_abs_pow_le_exp (N : ℕ) (y : ℝ) :
    (1 + |y|) ^ N ≤ Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (y ^ 2 / 2) := by
  have h1 : 1 + |y| ≤ Real.exp |y| := one_add_abs_le_exp y
  calc (1 + |y|) ^ N ≤ (Real.exp |y|) ^ N :=
        pow_le_pow_left₀ (by positivity) h1 N
    _ = Real.exp (N * |y|) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp ((N : ℝ) ^ 2 / 2 + y ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ ((N : ℝ) - |y|) ^ 2 := sq_nonneg _
        have : |y| ^ 2 = y ^ 2 := sq_abs y
        nlinarith
    _ = _ := Real.exp_add _ _

/-- **The crude vertical bound for g_κ**: for fixed κ, α, β, t and −3/8 < a ≤ b there are C ≥ 0
    and N with ‖g_κ(c + iv)‖ ≤ C (1+|v|)^N for every a ≤ c ≤ b and real v. (Uniformity in t
    is Lemma lem:stirling(a), S5GBound.lean; this bound only serves the convergence of the
    line integrals.) -/
theorem exists_norm_gK_le_poly (κ : ℕ) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ)
    {a b : ℝ} (ha : -3 / 8 < a) (hab : a ≤ b) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ c v : ℝ, a ≤ c → c ≤ b →
      ‖gK κ α β t ((c : ℂ) + (v : ℂ) * I)‖ ≤ C * (1 + |v|) ^ N := by
  have hα' := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβ' := abs_le.mp (abs_re_le_of_norm_le hβ)
  have hαi := abs_le.mp (abs_im_le_of_norm_le hα)
  have hβi := abs_le.mp (abs_im_le_of_norm_le hβ)
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hκ1 : (κ : ℝ) ≤ κ := le_rfl
  -- the range of the real parts of the numerator Gammas
  set A₀ : ℝ := (3 / 8 + a) / 2 with hA₀
  set A₁ : ℝ := (13 / 8 + b + κ) / 2 with hA₁
  have hA₀pos : 0 < A₀ := by rw [hA₀]; linarith
  obtain ⟨G, hG0, hG⟩ := exists_Gamma_bound_Icc (a₁ := A₁) hA₀pos
  set n : ℕ := ⌈A₁⌉₊ with hn
  have hA₁n : A₁ ≤ 3 / 2 + n := by linarith [Nat.le_ceil A₁]
  have hden := gK_den_ne_zero κ hα hβ t
  have hdenpos : 0 < ‖Complex.Gamma ((s1 α t + κ) / 2) * Complex.Gamma ((s2 β t + κ) / 2)‖ :=
    norm_pos_iff.mpr hden
  refine ⟨(Real.sqrt 2 * G * (2 + |t|) ^ (n + 1)) ^ 2 /
    ‖Complex.Gamma ((s1 α t + κ) / 2) * Complex.Gamma ((s2 β t + κ) / 2)‖, 2 * (n + 1),
    by positivity, fun c v hac hcb => ?_⟩
  -- the generic bound for one numerator Gamma
  have hΓ : ∀ z : ℂ, A₀ ≤ z.re → z.re ≤ A₁ → |z.im| ≤ (1 / 8 + |t| + |v|) / 2 →
      ‖Complex.Gamma z‖ ≤ Real.sqrt 2 * G * (2 + |t|) ^ (n + 1) * (1 + |v|) ^ (n + 1) := by
    intro z hz1 hz2 hzi
    have hzpos : 0 < z.re := lt_of_lt_of_le hA₀pos hz1
    refine (norm_Gamma_le_poly_re n hzpos (hz2.trans hA₁n)).trans ?_
    have h1 : 1 + 2 * |z.im| ≤ (2 + |t|) * (1 + |v|) := by
      have := abs_nonneg t; have := abs_nonneg v
      nlinarith
    have h2 : (1 + 2 * |z.im|) ^ (n + 1) ≤ ((2 + |t|) * (1 + |v|)) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) h1 _
    rw [mul_pow] at h2
    have h3 := hG z.re hz1 hz2
    calc Real.sqrt 2 * Real.Gamma z.re * (1 + 2 * |z.im|) ^ (n + 1)
        ≤ Real.sqrt 2 * G * ((2 + |t|) ^ (n + 1) * (1 + |v|) ^ (n + 1)) := by
          gcongr
    _ = _ := by ring
  unfold gK
  rw [norm_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hdenpos, norm_mul]
  have hu : ((c : ℂ) + (v : ℂ) * I).re = c := by simp
  have hu' : ((c : ℂ) + (v : ℂ) * I).im = v := by simp
  have e1 := hΓ ((s1 α t + ((c : ℂ) + (v : ℂ) * I) + κ) / 2) (by
      rw [re_gK_arg1, hu, hA₀]; linarith) (by rw [re_gK_arg1, hu, hA₁]; linarith) (by
      rw [im_gK_arg1, hu', abs_div, Nat.abs_ofNat]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      calc |α.im + t + v| ≤ |α.im| + |t| + |v| := abs_add_three _ _ _
        _ ≤ 1 / 8 + |t| + |v| := by linarith [abs_le.mpr hαi])
  have e2 := hΓ ((s2 β t + ((c : ℂ) + (v : ℂ) * I) + κ) / 2) (by
      rw [re_gK_arg2, hu, hA₀]; linarith) (by rw [re_gK_arg2, hu, hA₁]; linarith) (by
      rw [im_gK_arg2, hu', abs_div, Nat.abs_ofNat]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      calc |β.im - t + v| ≤ |β.im| + |t| + |v| := by
            calc |β.im - t + v| = |β.im + (-t) + v| := by ring_nf
              _ ≤ |β.im| + |-t| + |v| := abs_add_three _ _ _
              _ = |β.im| + |t| + |v| := by rw [abs_neg]
        _ ≤ 1 / 8 + |t| + |v| := by linarith [abs_le.mpr hβi])
  calc ‖Complex.Gamma ((s1 α t + ((c : ℂ) + (v : ℂ) * I) + κ) / 2)‖ *
        ‖Complex.Gamma ((s2 β t + ((c : ℂ) + (v : ℂ) * I) + κ) / 2)‖
      ≤ (Real.sqrt 2 * G * (2 + |t|) ^ (n + 1) * (1 + |v|) ^ (n + 1)) *
        (Real.sqrt 2 * G * (2 + |t|) ^ (n + 1) * (1 + |v|) ^ (n + 1)) :=
        mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
    _ = (Real.sqrt 2 * G * (2 + |t|) ^ (n + 1)) ^ 2 * (1 + |v|) ^ (2 * (n + 1)) := by ring

/-! ## The integrand of 𝒱_κ on vertical lines -/

theorem norm_Gfun (u : ℂ) : ‖Gfun u‖ = Real.exp (u.re ^ 2 - u.im ^ 2) := by
  unfold Gfun
  rw [norm_exp]
  congr 1
  simp [sq]

theorem norm_pi_mul_cpow_neg {x : ℝ} (hx : 0 < x) (u : ℂ) :
    ‖((Real.pi * x : ℝ) : ℂ) ^ (-u)‖ = (Real.pi * x) ^ (-u.re) := by
  rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]

/-- The integrand VKer is differentiable on Re u > 0 (for x > 0). -/
theorem differentiableOn_VKer (κ : ℕ) {x : ℝ} (hx : 0 < x) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8)
    (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    DifferentiableOn ℂ (VKer κ x α β t) {u : ℂ | 0 < u.re} := by
  intro u hu
  have hu' : (0 : ℝ) < u.re := hu
  have hu0 : u ≠ 0 := fun h => by rw [h] at hu'; simp at hu'
  unfold VKer
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.div ?_ differentiableAt_id hu0
  refine DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) ?_
  · exact differentiableAt_gK κ hα hβ t (by linarith)
  · exact (differentiableAt_id.neg).const_cpow (Or.inl (by
      exact_mod_cast (by positivity : (Real.pi * x) ≠ 0)))
  · unfold Gfun; fun_prop

/-- The bound for VKer on the strip a ≤ Re u ≤ b (0 < a): ‖VKer(c+iv)‖ ≤ K e^{−v²/2}. -/
theorem exists_norm_VKer_le (κ : ℕ) {x : ℝ} (hx : 0 < x) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8)
    (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c v : ℝ, a ≤ c → c ≤ b →
      ‖VKer κ x α β t ((c : ℂ) + (v : ℂ) * I)‖ ≤ K * Real.exp (-(1 / 2) * v ^ 2) := by
  obtain ⟨C, N, hC0, hC⟩ := exists_norm_gK_le_poly κ hα hβ t (a := a) (b := b) (by linarith) hab
  have hπx : 0 < Real.pi * x := by positivity
  set P : ℝ := (Real.pi * x) ^ (-a) + (Real.pi * x) ^ (-b) with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨C * P * Real.exp (b ^ 2) * Real.exp ((N : ℝ) ^ 2 / 2) / a, by positivity,
    fun c v hac hcb => ?_⟩
  have hu : ((c : ℂ) + (v : ℂ) * I).re = c := by simp
  have hu' : ((c : ℂ) + (v : ℂ) * I).im = v := by simp
  have hcpos : 0 < c := lt_of_lt_of_le ha hac
  unfold VKer
  rw [norm_div, norm_mul, norm_mul, norm_Gfun, norm_pi_mul_cpow_neg hx, hu, hu']
  have h1 := hC c v hac hcb
  have h2 : (Real.pi * x) ^ (-c) ≤ P := rpow_neg_le_add hπx hac hcb
  have h3 : Real.exp (c ^ 2 - v ^ 2) ≤ Real.exp (b ^ 2) * Real.exp (-v ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : c ^ 2 ≤ b ^ 2 := by nlinarith
    linarith
  have h4 : a ≤ ‖(c : ℂ) + (v : ℂ) * I‖ := by
    have := abs_re_le_norm ((c : ℂ) + (v : ℂ) * I)
    rw [hu, abs_of_pos hcpos] at this
    linarith
  have h5 : (1 + |v|) ^ N * Real.exp (-v ^ 2) ≤ Real.exp ((N : ℝ) ^ 2 / 2) *
      Real.exp (-(1 / 2) * v ^ 2) := by
    have := one_add_abs_pow_le_exp N v
    calc (1 + |v|) ^ N * Real.exp (-v ^ 2)
        ≤ Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (v ^ 2 / 2) * Real.exp (-v ^ 2) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hnorm_pos : 0 < ‖(c : ℂ) + (v : ℂ) * I‖ := lt_of_lt_of_le ha h4
  rw [div_le_iff₀ hnorm_pos]
  calc ‖gK κ α β t ((c : ℂ) + (v : ℂ) * I)‖ * (Real.pi * x) ^ (-c) * Real.exp (c ^ 2 - v ^ 2)
      ≤ (C * (1 + |v|) ^ N) * P * (Real.exp (b ^ 2) * Real.exp (-v ^ 2)) := by
        gcongr
    _ = C * P * Real.exp (b ^ 2) * ((1 + |v|) ^ N * Real.exp (-v ^ 2)) := by ring
    _ ≤ C * P * Real.exp (b ^ 2) * (Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = C * P * Real.exp (b ^ 2) * Real.exp ((N : ℝ) ^ 2 / 2) / a * Real.exp (-(1 / 2) * v ^ 2) *
          a := by field_simp
    _ ≤ C * P * Real.exp (b ^ 2) * Real.exp ((N : ℝ) ^ 2 / 2) / a * Real.exp (-(1 / 2) * v ^ 2) *
          ‖(c : ℂ) + (v : ℂ) * I‖ := by gcongr

theorem continuous_VKer_line (κ : ℕ) {x : ℝ} (hx : 0 < x) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8)
    (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) {c : ℝ} (hc : 0 < c) :
    Continuous (fun v : ℝ => VKer κ x α β t ((c : ℂ) + (v : ℂ) * I)) := by
  have hmap : Continuous (fun v : ℝ => (c : ℂ) + (v : ℂ) * I) := by fun_prop
  refine (differentiableOn_VKer κ hx hα hβ t).continuousOn.comp_continuous hmap fun v => ?_
  show 0 < ((c : ℂ) + (v : ℂ) * I).re
  simpa using hc

/-- The integrand of 𝒱_κ is integrable on every line Re u = c > 0 ("absolute convergence"). -/
theorem integrable_VKer_line (κ : ℕ) {x : ℝ} (hx : 0 < x) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8)
    (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : ℝ => VKer κ x α β t ((c : ℂ) + (v : ℂ) * I)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_VKer_le κ hx hα hβ t hc le_rfl (b := c)
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K).mono'
    (continuous_VKer_line κ hx hα hβ t hc).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  exact hK c v le_rfl le_rfl

/-- **Independence of the line** (line 1469): for x > 0 and c, c' > 0,
    𝒱_κ on Re u = c equals 𝒱_κ on Re u = c'. -/
theorem VKc_eq (κ : ℕ) {x : ℝ} (hx : 0 < x) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8)
    (t : ℝ) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    VKc κ x α β t c = VKc κ x α β t c' := by
  -- reduce to a ≤ b
  have key : ∀ a b : ℝ, 0 < a → a ≤ b → VKc κ x α β t a = VKc κ x α β t b := by
    intro a b ha hab
    unfold VKc lineInt
    congr 1
    obtain ⟨K, hK0, hK⟩ := exists_norm_VKer_le κ hx hα hβ t ha hab
    have hBint : Integrable fun v : ℝ => K * Real.exp (-(1 / 2) * v ^ 2) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K
    have hlim : Tendsto (fun v : ℝ => -(1 / 2) * v ^ 2) atTop atBot := by
      have h1 : Tendsto (fun v : ℝ => v ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      have := h1.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0)
      exact this
    have hlim' : Tendsto (fun v : ℝ => -(1 / 2) * v ^ 2) atBot atBot := by
      have h1 : Tendsto (fun v : ℝ => v ^ 2) atBot atTop := by
        have : (fun v : ℝ => v ^ 2) = fun v => (-v) ^ 2 := by funext v; ring
        rw [this]
        exact (tendsto_pow_atTop (by norm_num)).comp tendsto_neg_atBot_atTop
      exact h1.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0)
    have hBtop : Tendsto (fun v : ℝ => K * Real.exp (-(1 / 2) * v ^ 2)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp hlim).const_mul K
      simpa using this
    have hBbot : Tendsto (fun v : ℝ => K * Real.exp (-(1 / 2) * v ^ 2)) atBot (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp hlim').const_mul K
      simpa using this
    exact lineIntegral_shift hab (differentiableOn_VKer κ hx hα hβ t)
      (fun s h1 _ => by show 0 < s.re; linarith) (fun c v h1 h2 => hK c v h1 h2) hBint hBtop hBbot
  rcases le_or_gt c c' with h | h
  · exact key c c' hc h
  · exact (key c' c hc' h.le).symm

/-- 𝒱_κ(x;α,β,t) = (2πi)^{−1}∫_{(c')} g_κ(u)(πx)^{−u}G(u) du/u for every c' > 0 (line 1469). -/
theorem VK_eq_VKc (κ : ℕ) {x : ℝ} (hx : 0 < x) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8)
    (t : ℝ) {c' : ℝ} (hc' : 0 < c') : VK κ x α β t = VKc κ x α β t c' :=
  VKc_eq κ hx hα hβ t one_pos hc'

end ZetaGap.Paper1
