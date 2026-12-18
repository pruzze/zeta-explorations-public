/-
  ZetaGap/Paper1/ContourIdentity.lean -- Proposition 2.4 (the contour identity)
  of paper 1, milestone M3a (pace test): the integrands G₁, G₂ of the proof and
  the residue theorem on a finite rectangle (eq:G12 before U → ∞), for every
  non-principal χ mod prime q.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  What is proved here (lines 406-430 of the proof of Proposition 2.4):

  * the regularisation of ℓ_κ at s = 0, 1 for even χ: with
      Xreg χ s := ε(χ̄) q^{s−1/2} Γ_ℝ(s+κ+2(1−κ))/Γ_ℝ(1−s+κ+2(1−κ))
    one has X(1−s,χ̄) = Xreg(s) · ((1−s)/s)^{1−κ}, Xreg holomorphic and
    zero-free on −1 < Re s < 2, and ℓ_κ = Xreg'/Xreg − (1−κ)(1/s + 1/(1−s))
    (Lemma 2.1(b),(c), lines 209-215: "ℓ₀(s) = −1/s + O(1) as s → 0 and
    (s−1)^{-1} + a₀ + O(s−1) as s → 1"; "for odd χ ... holomorphic and zero-free");
  * "Since w̃ vanishes to order 2 at s = 0 and s = 1, G₁ and G₂ are holomorphic
    there" (lines 429-430): off {0,1}, G₁ = g₁ + (L'/L) g₂ with g₁ holomorphic
    on the strip and g₂ = L' M w̃ entire; likewise G₂ = (L'/L) · g with g
    holomorphic on the strip;
  * the residue theorem on the rectangle −1/2 ≤ Re s ≤ 3/2, U₁ ≤ Im s ≤ U₂
    (U₁, U₂ ≠ 0 not ordinates of zeros), lines 441-448, with the residues at
    the zeros (lines 413-420): (1/2πi)∮ G₁ = Σ_ρ m_ρ w̃(ρ) L'(ρ,χ) M(ρ,χ) and
    (1/2πi)∮ G₂ = −Σ_ρ m_ρ w̃(ρ) L'(ρ,χ) M(ρ,χ) L'(1−ρ,χ̄) M(1−ρ,χ̄), the sums
    over the zeros of L(·,χ) in the strip with U₁ ≤ Im ρ ≤ U₂. (The paper
    computes Res_ρ G₁ = 0 for m ≥ 2 by hand; the weighted argument principle
    gives m_ρ g₂(ρ) directly, which is the term of S₁ with multiplicity since
    L'(ρ) = 0 when m_ρ ≥ 2.)

  NOT proved here (see PAPER1-M3a.md): the passage U → ∞ (the bound
  (L'/L)(x ± iU_j) ≪ log²(qj) on good horizontal lines, Davenport ch. 16,
  lines 432-437), the absolute convergence of S₁, S₂ and of the line
  integrals, and the identification of the line integrals with R₁, I₁(χ̄),
  I₂, M₁ + M₂ (lines 441-479).
-/
import ZetaGap.Paper1.ContourDefs
import ZetaGap.Paper1.WeightEntire
import ZetaGap.Paper1.Statement
import ZetaGap.Upstream.Analytic.RectangleLogDeriv

open DirichletCharacter Complex MeasureTheory Set

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## The regularisation of X and ℓ_κ -/

/-- The open strip −1 < Re s < 2 on which Xreg is holomorphic and zero-free. -/
def Omega : Set ℂ := {s | -1 < s.re ∧ s.re < 2}

theorem isOpen_Omega : IsOpen Omega :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

/-- Γ_ℝ(z) ≠ 0 for Re z > −1, z ≠ 0. -/
theorem Gammaℝ_ne_zero_of_re_gt {z : ℂ} (hz : -1 < z.re) (h0 : z ≠ 0) : Gammaℝ z ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  have hre : z.re = -(2 * n) := by
    have := congrArg Complex.re hn; simpa using this
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0; apply h0; simpa using hn
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    linarith

/-- The two Gamma factors of X(1−s,χ̄) are nonzero on the strip away from 0 and 1. -/
theorem Gammaℝ_strip_ne_zero (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ∈ Omega) (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) : Gammaℝ (s + kappa χ) ≠ 0 ∧ Gammaℝ (1 - s + kappa χ) ≠ 0 := by
  have hκ := kappa_le_one χ
  obtain ⟨h1, h2⟩ := hs
  constructor
  · apply Gammaℝ_ne_zero_of_re_gt
    · simp only [add_re, natCast_re]; linarith [(Nat.cast_nonneg (kappa χ) : (0 : ℝ) ≤ kappa χ)]
    · intro h
      interval_cases hκ' : kappa χ
      · apply hs0; simpa using h
      · have := congrArg Complex.re h
        simp at this
        linarith
  · apply Gammaℝ_ne_zero_of_re_gt
    · simp only [add_re, sub_re, one_re, natCast_re]
      linarith [(Nat.cast_nonneg (kappa χ) : (0 : ℝ) ≤ kappa χ)]
    · intro h
      interval_cases hκ' : kappa χ
      · apply hs1
        have : (1 : ℂ) - s = 0 := by simpa using h
        linear_combination -this
      · have := congrArg Complex.re h
        simp at this
        linarith

/-- Xreg(s) := ε(χ̄) q^{s−1/2} Γ_ℝ(s+κ+2(1−κ)) / Γ_ℝ(1−s+κ+2(1−κ)): for odd χ this is
    X(1−s,χ̄) itself, for even χ it is X(1−s,χ̄) · s/(1−s) (the pole at 0 and the
    zero at 1 removed; Lemma 2.1(c)). -/
noncomputable def Xreg (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  rootNumber χ⁻¹ * (q : ℂ) ^ (s - 1 / 2) * Gammaℝ (s + kappa χ + 2 * (1 - kappa χ)) /
    Gammaℝ (1 - s + kappa χ + 2 * (1 - kappa χ))

theorem Gammaℝ_arg1_ne_zero (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ∈ Omega) :
    Gammaℝ (s + kappa χ + 2 * (1 - kappa χ)) ≠ 0 := by
  apply Gammaℝ_ne_zero_of_re_pos
  have hκ' : (kappa χ : ℝ) ≤ 1 := by exact_mod_cast kappa_le_one χ
  have : (s + kappa χ + 2 * (1 - kappa χ)).re = s.re + kappa χ + 2 * (1 - kappa χ) := by simp
  rw [this]; linarith [hs.1]

theorem Gammaℝ_arg2_ne_zero (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ∈ Omega) :
    Gammaℝ (1 - s + kappa χ + 2 * (1 - kappa χ)) ≠ 0 := by
  apply Gammaℝ_ne_zero_of_re_pos
  have hκ' : (kappa χ : ℝ) ≤ 1 := by exact_mod_cast kappa_le_one χ
  have : (1 - s + kappa χ + 2 * (1 - kappa χ)).re = 1 - s.re + kappa χ + 2 * (1 - kappa χ) := by
    simp
  rw [this]; linarith [hs.2]

theorem Xreg_ne_zero (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) {s : ℂ}
    (hs : s ∈ Omega) : Xreg χ s ≠ 0 := by
  unfold Xreg
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (rootNumber_inv_ne_zero hq hprim) (qpow_ne_zero _))
    (Gammaℝ_arg1_ne_zero χ hs)) (Gammaℝ_arg2_ne_zero χ hs)

theorem differentiableOn_Xreg (χ : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (Xreg χ) Omega := by
  intro s hs
  have hq0 := q_ne_zero_C (q := q)
  have hd1 : DifferentiableAt ℂ (fun s : ℂ => (q : ℂ) ^ (s - 1 / 2)) s :=
    (differentiableAt_id.sub_const _).const_cpow (Or.inl hq0)
  have hd2 : DifferentiableAt ℂ (fun s : ℂ => Gammaℝ (s + kappa χ + 2 * (1 - kappa χ))) s :=
    (differentiableAt_Gammaℝ_of_ne_zero (Gammaℝ_arg1_ne_zero χ hs)).comp s
      ((differentiableAt_id.add_const _).add_const _)
  have hd3 : DifferentiableAt ℂ (fun s : ℂ => Gammaℝ (1 - s + kappa χ + 2 * (1 - kappa χ))) s :=
    (differentiableAt_Gammaℝ_of_ne_zero (Gammaℝ_arg2_ne_zero χ hs)).comp s
      (((differentiableAt_id.const_sub _).add_const _).add_const _)
  exact (((hd1.const_mul _).mul hd2).div hd3 (Gammaℝ_arg2_ne_zero χ hs)).differentiableWithinAt

theorem analyticOnNhd_Xreg (χ : DirichletCharacter ℂ q) : AnalyticOnNhd ℂ (Xreg χ) Omega :=
  (differentiableOn_Xreg χ).analyticOnNhd isOpen_Omega

/-- ℓ_reg := Xreg'/Xreg, holomorphic on the strip. -/
noncomputable def ellReg (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ := logDeriv (Xreg χ) s

theorem differentiableOn_ellReg (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    DifferentiableOn ℂ (ellReg χ) Omega := by
  have h1 : DifferentiableOn ℂ (deriv (Xreg χ)) Omega :=
    (analyticOnNhd_Xreg χ).deriv.differentiableOn
  have : ellReg χ = fun s => deriv (Xreg χ) s / Xreg χ s := rfl
  rw [this]
  exact h1.div (differentiableOn_Xreg χ) fun s hs => Xreg_ne_zero hq hprim hs

/-- X(1−s,χ̄) = Xreg(s) · ((1−s)/s)^{1−κ} for s ≠ 0, 1 (Lemma 2.1(c), lines 212-215). -/
theorem Xbar_eq_Xreg (χ : DirichletCharacter ℂ q) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Xbar χ s = Xreg χ s * ((1 - s) / s) ^ (1 - kappa χ) := by
  have hκ := kappa_le_one χ
  unfold Xbar Xreg
  interval_cases h : kappa χ
  · simp only [Nat.cast_zero, add_zero, sub_zero, mul_one, tsub_zero, pow_one]
    have hs1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    rw [Gammaℝ_add_two hs0, Gammaℝ_add_two hs1']
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    rcases ne_or_eq (Gammaℝ (1 - s)) 0 with hG | hG
    · field_simp
    · rw [hG]; simp
  · simp

/-- logDeriv of ((1−s)/s)^n at s ≠ 0, 1. -/
theorem logDeriv_ratio_pow (n : ℕ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv (fun z : ℂ => ((1 - z) / z) ^ n) s = (n : ℂ) * (-(1 / (1 - s)) - 1 / s) := by
  have hs1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => 1 - z) s := differentiableAt_id.const_sub _
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => z) s := differentiableAt_id
  have hdf : DifferentiableAt ℂ (fun z : ℂ => (1 - z) / z) s := hd1.div hd2 hs0
  rw [logDeriv_fun_pow hdf n]
  show (n : ℂ) * logDeriv ((fun z : ℂ => 1 - z) / fun z : ℂ => z) s = _
  rw [logDeriv_div (f := fun z : ℂ => 1 - z) (g := fun z : ℂ => z) s hs1' hs0 hd1 hd2,
    logDeriv_apply, logDeriv_apply, ((hasDerivAt_id' s).const_sub (1 : ℂ)).deriv,
    (hasDerivAt_id' s).deriv]
  ring

/-- ℓ_κ(s) = ℓ_reg(s) − (1−κ)(1/s + 1/(1−s)) on the strip, s ≠ 0, 1
    (Lemma 2.1(b), lines 209-211). -/
theorem ell_eq_ellReg (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) {s : ℂ}
    (hs : s ∈ Omega) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ell (kappa χ) q s = ellReg χ s - (1 - kappa χ) * (1 / s + 1 / (1 - s)) := by
  have hκ := kappa_le_one χ
  have hs1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  obtain ⟨hγ, hγ'⟩ := Gammaℝ_strip_ne_zero χ hs hs0 hs1
  have hev : Xbar χ =ᶠ[nhds s] fun z => Xreg χ z * ((1 - z) / z) ^ (1 - kappa χ) := by
    have h0 : ∀ᶠ z in nhds s, z ≠ 0 := isOpen_ne.mem_nhds hs0
    have h1 : ∀ᶠ z in nhds s, z ≠ 1 := isOpen_ne.mem_nhds hs1
    filter_upwards [h0, h1] with z hz0 hz1
    exact Xbar_eq_Xreg χ hz0 hz1
  have hdX : DifferentiableAt ℂ (Xreg χ) s :=
    (differentiableOn_Xreg χ).differentiableAt (isOpen_Omega.mem_nhds hs)
  have hdpow : DifferentiableAt ℂ (fun z : ℂ => ((1 - z) / z) ^ (1 - kappa χ)) s :=
    ((differentiableAt_id.const_sub _).div differentiableAt_id hs0).pow _
  have hpow0 : ((1 - s) / s) ^ (1 - kappa χ) ≠ 0 := pow_ne_zero _ (div_ne_zero hs1' hs0)
  rw [← logDeriv_Xbar hq hprim hγ hγ', logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds,
    ← logDeriv_apply]
  show logDeriv (Xreg χ * fun z : ℂ => ((1 - z) / z) ^ (1 - kappa χ)) s = _
  rw [logDeriv_mul s (Xreg_ne_zero hq hprim hs) hpow0 hdX hdpow,
    logDeriv_ratio_pow _ hs0 hs1]
  unfold ellReg
  rw [Nat.cast_sub hκ]
  push_cast
  ring

/-! ## The integrands G₁, G₂ and their regular parts -/

section Integrands

variable (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ)

/-- G₁(s) := [ℓ_κ² L + 2ℓ_κ L' + (L'/L) L'](s,χ) M(s,χ) w̃(s) (lines 407-408, first form). -/
noncomputable def G1 (s : ℂ) : ℂ :=
  (ell (kappa χ) q s ^ 2 * LFunction χ s + 2 * ell (kappa χ) q s * deriv (LFunction χ) s +
    logDeriv (LFunction χ) s * deriv (LFunction χ) s) * M θ P q χ s * wtilde σ T s

/-- G₂(s) := X(1−s,χ̄) (L'/L)(s,χ) L'(s,χ)² M(s,χ) M(1−s,χ̄) w̃(s) (lines 409-410). -/
noncomputable def G2 (s : ℂ) : ℂ :=
  Xbar χ s * logDeriv (LFunction χ) s * deriv (LFunction χ) s ^ 2 * M θ P q χ s *
    M θ P q χ⁻¹ (1 - s) * wtilde σ T s

/-- g₂ := L' M w̃, entire. -/
noncomputable def g2 (s : ℂ) : ℂ := deriv (LFunction χ) s * M θ P q χ s * wtilde σ T s

/-- Preg(s) := ℓ_reg(s) s(1−s) − (1−κ) = ℓ_κ(s) s(1−s) for s ≠ 0, 1. -/
noncomputable def Preg (s : ℂ) : ℂ := ellReg χ s * (s * (1 - s)) - (1 - kappa χ)

/-- The regular form of [ℓ_κ²L + 2ℓ_κL'] M w̃: (Preg² L + 2 Preg s(1−s) L') M hw((s−1/2)/i). -/
noncomputable def g1reg (s : ℂ) : ℂ :=
  (Preg q χ s ^ 2 * LFunction χ s + 2 * Preg q χ s * (s * (1 - s)) * deriv (LFunction χ) s) *
    M θ P q χ s * hw σ T ((s - 1 / 2) / I)

/-- The regular form of X(1−s,χ̄) L'² M M̄ w̃: Xreg s^{1+κ} (1−s)^{3−κ} hw L'² M M̄. -/
noncomputable def gReg2 (s : ℂ) : ℂ :=
  Xreg χ s * (s ^ (1 + kappa χ) * (1 - s) ^ (3 - kappa χ)) * hw σ T ((s - 1 / 2) / I) *
    deriv (LFunction χ) s ^ 2 * M θ P q χ s * M θ P q χ⁻¹ (1 - s)

end Integrands

variable {θ : ℝ} {P : Polynomial ℝ} {χ : DirichletCharacter ℂ q} {σ T : ℝ}

theorem ell_mul_eq_Preg (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ} (hs : s ∈ Omega) (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) : ell (kappa χ) q s * (s * (1 - s)) = Preg q χ s := by
  rw [ell_eq_ellReg hq hprim hs hs0 hs1]
  unfold Preg
  have hs1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

/-- G₁ = g₁ + (L'/L) g₂ on the strip off {0, 1}. -/
theorem G1_eq (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ} (hs : s ∈ Omega) (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) :
    G1 θ P q χ σ T s = g1reg θ P q χ σ T s + logDeriv (LFunction χ) s * g2 θ P q χ σ T s := by
  unfold G1 g1reg g2
  rw [wtilde_eq, ← ell_mul_eq_Preg hq hprim hs hs0 hs1]
  ring

/-- X(1−s,χ̄) w̃(s) = Xreg(s) s^{1+κ}(1−s)^{3−κ} hw((s−1/2)/i) for s ≠ 0, 1. -/
theorem Xbar_mul_wtilde (χ : DirichletCharacter ℂ q) (σ T : ℝ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Xbar χ s * wtilde σ T s =
      Xreg χ s * (s ^ (1 + kappa χ) * (1 - s) ^ (3 - kappa χ)) * hw σ T ((s - 1 / 2) / I) := by
  rw [Xbar_eq_Xreg χ hs0 hs1, wtilde_eq]
  have hκ := kappa_le_one χ
  interval_cases h : kappa χ
  · simp only [tsub_zero, pow_one, add_zero]
    field_simp
  · simp only [tsub_self, pow_zero, mul_one]
    ring

/-- G₂ = (L'/L) · gReg2 on the strip off {0, 1}. -/
theorem G2_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    G2 θ P q χ σ T s = logDeriv (LFunction χ) s * gReg2 θ P q χ σ T s := by
  unfold G2 gReg2
  rw [← Xbar_mul_wtilde χ σ T hs0 hs1]
  ring

/-- gReg2 at a point s ≠ 0, 1: X(1−s,χ̄) L'(s)² M(s) M(1−s,χ̄) w̃(s). -/
theorem gReg2_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    gReg2 θ P q χ σ T s = Xbar χ s * deriv (LFunction χ) s ^ 2 * M θ P q χ s *
      M θ P q χ⁻¹ (1 - s) * wtilde σ T s := by
  unfold gReg2
  rw [← Xbar_mul_wtilde χ σ T hs0 hs1]
  ring

/-- gReg2 vanishes at s = 0 (the factor s^{1+κ}). -/
theorem gReg2_zero : gReg2 θ P q χ σ T 0 = 0 := by
  unfold gReg2
  rw [zero_pow (by omega)]
  ring

/-! ## Holomorphy -/

theorem differentiable_M (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (M θ P q χ) := by
  have h : M θ P q χ = fun s => ∑ n ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      (bcoef θ P q n : ℂ) * χ n * (n : ℂ) ^ (-s) := rfl
  rw [h]
  apply Differentiable.fun_sum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (by omega : n ≠ 0)
  exact (differentiable_id.neg.const_cpow (Or.inl hn0)).const_mul _

theorem differentiable_deriv_LFunction (hχ : χ ≠ 1) : Differentiable ℂ (deriv (LFunction χ)) := by
  have := (LFunction_analyticOnNhd hχ).deriv
  exact differentiableOn_univ.mp this.differentiableOn

theorem differentiable_g2 (hχ : χ ≠ 1) (hσ : 0 < σ) : Differentiable ℂ (g2 θ P q χ σ T) :=
  ((differentiable_deriv_LFunction hχ).mul (differentiable_M θ P q χ)).mul
    (differentiable_wtilde hσ T)

theorem differentiable_hw_shift (hσ : 0 < σ) (T : ℝ) :
    Differentiable ℂ fun s : ℂ => hw σ T ((s - 1 / 2) / I) :=
  (differentiable_hw hσ T).comp ((differentiable_id.sub_const _).div_const _)

theorem differentiableOn_g1reg (hq : 1 < q) (hprim : χ.IsPrimitive) (hσ : 0 < σ) :
    DifferentiableOn ℂ (g1reg θ P q χ σ T) Omega := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hP : DifferentiableOn ℂ (Preg q χ) Omega := by
    have : Preg q χ = fun s => ellReg χ s * (s * (1 - s)) - (1 - kappa χ) := rfl
    rw [this]
    exact ((differentiableOn_ellReg hq hprim).mul
      (differentiableOn_id.mul (differentiableOn_id.const_sub _))).sub (differentiableOn_const _)
  have hL : DifferentiableOn ℂ (LFunction χ) Omega := (differentiable_LFunction hχ).differentiableOn
  have hL' : DifferentiableOn ℂ (deriv (LFunction χ)) Omega :=
    (differentiable_deriv_LFunction hχ).differentiableOn
  have hM : DifferentiableOn ℂ (M θ P q χ) Omega := (differentiable_M θ P q χ).differentiableOn
  have hh : DifferentiableOn ℂ (fun s : ℂ => hw σ T ((s - 1 / 2) / I)) Omega :=
    (differentiable_hw_shift hσ T).differentiableOn
  have : g1reg θ P q χ σ T = fun s =>
      (Preg q χ s ^ 2 * LFunction χ s + 2 * Preg q χ s * (s * (1 - s)) * deriv (LFunction χ) s) *
        M θ P q χ s * hw σ T ((s - 1 / 2) / I) := rfl
  rw [this]
  exact ((((hP.pow 2).mul hL).add (((hP.const_mul 2).mul
    (differentiableOn_id.mul (differentiableOn_id.const_sub _))).mul hL')).mul hM).mul hh

theorem differentiableOn_gReg2 (hq : 1 < q) (hprim : χ.IsPrimitive) (hσ : 0 < σ) :
    DifferentiableOn ℂ (gReg2 θ P q χ σ T) Omega := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hL' : DifferentiableOn ℂ (deriv (LFunction χ)) Omega :=
    (differentiable_deriv_LFunction hχ).differentiableOn
  have hM : DifferentiableOn ℂ (M θ P q χ) Omega := (differentiable_M θ P q χ).differentiableOn
  have hM' : DifferentiableOn ℂ (fun s => M θ P q χ⁻¹ (1 - s)) Omega :=
    ((differentiable_M θ P q χ⁻¹).comp (differentiable_id.const_sub _)).differentiableOn
  have hh : DifferentiableOn ℂ (fun s : ℂ => hw σ T ((s - 1 / 2) / I)) Omega :=
    (differentiable_hw_shift hσ T).differentiableOn
  have : gReg2 θ P q χ σ T = fun s =>
      Xreg χ s * (s ^ (1 + kappa χ) * (1 - s) ^ (3 - kappa χ)) * hw σ T ((s - 1 / 2) / I) *
        deriv (LFunction χ) s ^ 2 * M θ P q χ s * M θ P q χ⁻¹ (1 - s) := rfl
  rw [this]
  exact (((((differentiableOn_Xreg χ).mul ((differentiableOn_id.pow _).mul
    ((differentiableOn_id.const_sub _).pow _))).mul hh).mul (hL'.pow 2)).mul hM).mul hM'

/-! ## The rectangle and its border -/

/-- "U is a good height for χ": U ≠ 0 and no zero of L(·,χ) has ordinate U
    (the paper's U_j, lines 434-436, are good heights). -/
def GoodHeight (χ : DirichletCharacter ℂ q) (U : ℝ) : Prop :=
  U ≠ 0 ∧ ∀ ρ : ℂ, LFunction χ ρ = 0 → ρ.im ≠ U

/-- The zeros of L(·,χ) in the strip with U₁ ≤ Im ρ ≤ U₂. -/
def zerosRect (χ : DirichletCharacter ℂ q) (U₁ U₂ : ℝ) : Set ℂ :=
  {ρ | IsZero χ ρ ∧ U₁ ≤ ρ.im ∧ ρ.im ≤ U₂}

theorem zerosRect_finite (hχ : χ ≠ 1) (U₁ U₂ : ℝ) : (zerosRect χ U₁ U₂).Finite := by
  refine (zerosUpTo_finite hχ (max |U₁| |U₂|)).subset ?_
  intro ρ ⟨h, h1, h2⟩
  refine ⟨h, ?_⟩
  rw [abs_le]
  constructor
  · linarith [neg_abs_le U₁, le_max_left |U₁| |U₂|]
  · linarith [le_abs_self U₂, le_max_right |U₁| |U₂|]

/-- The corners of the rectangle −1/2 ≤ Re s ≤ 3/2, U₁ ≤ Im s ≤ U₂. -/
noncomputable def cornerL (U₁ : ℝ) : ℂ := ⟨-1 / 2, U₁⟩
noncomputable def cornerR (U₂ : ℝ) : ℂ := ⟨3 / 2, U₂⟩

theorem mem_rect_iff {U₁ U₂ : ℝ} (hU : U₁ ≤ U₂) (s : ℂ) :
    s ∈ Rectangle (cornerL U₁) (cornerR U₂) ↔
      -1 / 2 ≤ s.re ∧ s.re ≤ 3 / 2 ∧ U₁ ≤ s.im ∧ s.im ≤ U₂ :=
  mem_Rect (by simp [cornerL, cornerR]; norm_num) (by simpa [cornerL, cornerR] using hU) s

theorem rect_subset_Omega {U₁ U₂ : ℝ} (hU : U₁ ≤ U₂) :
    Rectangle (cornerL U₁) (cornerR U₂) ⊆ Omega := by
  intro s hs
  obtain ⟨h1, h2, _, _⟩ := (mem_rect_iff hU s).mp hs
  exact ⟨by linarith, by linarith⟩

/-- On the border of the rectangle: Re s ∈ {−1/2, 3/2} or Im s ∈ {U₁, U₂}, with the
    other coordinate in range. -/
theorem mem_border_cases {U₁ U₂ : ℝ} (hU : U₁ ≤ U₂) {s : ℂ}
    (hs : s ∈ RectangleBorder (cornerL U₁) (cornerR U₂)) :
    (s.im = U₁ ∨ s.im = U₂) ∧ (-1 / 2 ≤ s.re ∧ s.re ≤ 3 / 2) ∨
    (s.re = -1 / 2 ∨ s.re = 3 / 2) ∧ (U₁ ≤ s.im ∧ s.im ≤ U₂) := by
  unfold RectangleBorder at hs
  simp only [cornerL, cornerR, mem_union, mem_reProdIm, mem_singleton_iff] at hs
  rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2), uIcc_of_le hU] at hs
  simp only [mem_Icc] at hs
  rcases hs with ((h | h) | h) | h
  · exact Or.inl ⟨Or.inl h.2, h.1⟩
  · exact Or.inr ⟨Or.inl h.1, h.2⟩
  · exact Or.inl ⟨Or.inr h.2, h.1⟩
  · exact Or.inr ⟨Or.inr h.1, h.2⟩

theorem border_subset_Omega {U₁ U₂ : ℝ} (hU : U₁ ≤ U₂) :
    RectangleBorder (cornerL U₁) (cornerR U₂) ⊆ Omega :=
  (rectangleBorder_subset_rectangle _ _).trans (rect_subset_Omega hU)

/-- Border points are neither 0 nor 1 (good heights are ≠ 0). -/
theorem border_ne_zero_one {U₁ U₂ : ℝ} (hU : U₁ ≤ U₂) (h₁ : GoodHeight χ U₁) (h₂ : GoodHeight χ U₂)
    {s : ℂ} (hs : s ∈ RectangleBorder (cornerL U₁) (cornerR U₂)) : s ≠ 0 ∧ s ≠ 1 := by
  rcases mem_border_cases hU hs with ⟨him, _⟩ | ⟨hre, _⟩
  · constructor
    · intro h; rw [h] at him; simp only [zero_im] at him
      rcases him with h | h
      · exact h₁.1 h.symm
      · exact h₂.1 h.symm
    · intro h; rw [h] at him; simp only [one_im] at him
      rcases him with h | h
      · exact h₁.1 h.symm
      · exact h₂.1 h.symm
  · constructor
    · intro h; rw [h] at hre; simp only [zero_re] at hre; rcases hre with h | h <;> norm_num at h
    · intro h; rw [h] at hre; simp only [one_re] at hre; rcases hre with h | h <;> norm_num at h

/-- L(·,χ) does not vanish on the border (Lemma 2.1(a) on the vertical sides,
    good heights on the horizontal sides). -/
theorem LFunction_ne_zero_border (hq : q.Prime) (hχ : χ ≠ 1) {U₁ U₂ : ℝ} (hU : U₁ ≤ U₂)
    (h₁ : GoodHeight χ U₁) (h₂ : GoodHeight χ U₂) :
    ∀ s ∈ RectangleBorder (cornerL U₁) (cornerR U₂), LFunction χ s ≠ 0 := by
  intro s hs h0
  have hprim := isPrimitive_of_prime hq hχ
  have hq1 := hq.one_lt
  rcases mem_border_cases hU hs with ⟨him, _⟩ | ⟨hre, _⟩
  · rcases him with him | him
    · exact h₁.2 s h0 him
    · exact h₂.2 s h0 him
  · rcases hre with hre | hre
    · refine LFunction_ne_zero_of_re_nonpos hq1 hprim (by rw [hre]; norm_num) ?_ h0
      apply Gammaℝ_ne_zero_of_re_eq (x := -1 / 2 + kappa χ) (by simp [hre])
      intro n hn
      have hκ := kappa_le_one χ
      interval_cases hk : kappa χ
      · norm_num at hn
        have : (n : ℝ) * 4 = 1 := by linarith
        have hz : (n * 4 : ℤ) = 1 := by exact_mod_cast this
        omega
      · norm_num at hn
        have : (n : ℝ) * 4 = -1 := by linarith
        have hz : (n * 4 : ℤ) = -1 := by exact_mod_cast this
        omega
    · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [hre]; norm_num) h0

/-! ## The residue theorem on the rectangle -/

/-- The finite zero set of L(·,χ) in the closed rectangle. -/
theorem zeros_rect_finite (hχ : χ ≠ 1) {U₁ U₂ : ℝ} (hU : U₁ ≤ U₂) :
    (Rectangle (cornerL U₁) (cornerR U₂) ∩ LFunction χ ⁻¹' {0}).Finite := by
  apply Zeta23.Analytic.finite_zeros_rectangle
    ((LFunction_analyticOnNhd hχ).mono (Set.subset_univ _)) (x := cornerR U₂)
  · rw [mem_rect_iff hU]
    exact ⟨by norm_num [cornerR], by norm_num [cornerR], hU, le_rfl⟩
  · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [cornerR]; norm_num)

/-- Σ over the zeros in the closed rectangle of ord_ρ · g(ρ) equals the sum over the
    strip zeros with U₁ ≤ Im ρ ≤ U₂, for a weight g vanishing at 0 (the only possible
    zero of L in the rectangle outside the open strip is s = 0, even χ). -/
theorem sum_zeros_rect_eq (hq : q.Prime) (hχ : χ ≠ 1) {U₁ U₂ : ℝ} (hU : U₁ ≤ U₂)
    (g : ℂ → ℂ) (hg0 : g 0 = 0) :
    ∑ ρ ∈ (zeros_rect_finite hχ hU).toFinset, (analyticOrderNatAt (LFunction χ) ρ : ℂ) * g ρ =
      ∑ ρ ∈ (zerosRect_finite hχ U₁ U₂).toFinset, (mult χ ρ : ℂ) * g ρ := by
  have hprim := isPrimitive_of_prime hq hχ
  symm
  apply Finset.sum_subset
  · intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ ⊢
    obtain ⟨⟨h0, hre0, hre1⟩, h1, h2⟩ := hρ
    refine ⟨(mem_rect_iff hU ρ).mpr ⟨by linarith, by linarith, h1, h2⟩, h0⟩
  · intro ρ hρ hρ'
    rw [Set.Finite.mem_toFinset] at hρ hρ'
    obtain ⟨hrect, h0⟩ := hρ
    obtain ⟨hre0, _, h1, h2⟩ := (mem_rect_iff hU ρ).mp hrect
    by_cases hρ0 : ρ = 0
    · rw [hρ0, hg0]; ring
    · exfalso
      exact hρ' ⟨isZero_of_LFunction_eq_zero hq.one_lt hprim h0 hre0 hρ0, h1, h2⟩

/-- **The residue theorem for G₁ on the rectangle** (lines 441-448, first half of
    (eq:G12) before U → ∞): (1/2πi)∮ G₁ = Σ_ρ m_ρ w̃(ρ) L'(ρ,χ) M(ρ,χ) over the zeros
    with U₁ ≤ Im ρ ≤ U₂, for every non-principal χ mod prime q, 0 < σ, and good
    heights U₁ ≤ U₂. -/
theorem rect_identity_G1 (hq : q.Prime) (hχ : χ ≠ 1) (hσ : 0 < σ) {U₁ U₂ : ℝ} (hU : U₁ ≤ U₂)
    (h₁ : GoodHeight χ U₁) (h₂ : GoodHeight χ U₂) :
    RectangleIntegral' (G1 θ P q χ σ T) (cornerL U₁) (cornerR U₂) =
      ∑ ρ ∈ (zerosRect_finite hχ U₁ U₂).toFinset,
        (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ := by
  have hprim := isPrimitive_of_prime hq hχ
  have hq1 := hq.one_lt
  have hre : (cornerL U₁).re ≤ (cornerR U₂).re := by simp [cornerL, cornerR]; norm_num
  have him : (cornerL U₁).im ≤ (cornerR U₂).im := by simpa [cornerL, cornerR] using hU
  have hborder := LFunction_ne_zero_border hq hχ hU h₁ h₂
  -- G₁ = g₁ + (L'/L) g₂ on the border
  have hEq : Set.EqOn (G1 θ P q χ σ T)
      (g1reg θ P q χ σ T + fun s => logDeriv (LFunction χ) s * g2 θ P q χ σ T s)
      (RectangleBorder (cornerL U₁) (cornerR U₂)) := by
    intro s hs
    obtain ⟨hs0, hs1⟩ := border_ne_zero_one hU h₁ h₂ hs
    exact G1_eq hq1 hprim (border_subset_Omega hU hs) hs0 hs1
  -- border integrability of the two pieces
  have hcont1 : ContinuousOn (g1reg θ P q χ σ T) (Rectangle (cornerL U₁) (cornerR U₂)) :=
    ((differentiableOn_g1reg hq1 hprim hσ).mono (rect_subset_Omega hU)).continuousOn
  have hcont2 : ContinuousOn (fun s => logDeriv (LFunction χ) s * g2 θ P q χ σ T s)
      (RectangleBorder (cornerL U₁) (cornerR U₂)) := by
    have hL : ContinuousOn (LFunction χ) (RectangleBorder (cornerL U₁) (cornerR U₂)) :=
      (differentiable_LFunction hχ).continuous.continuousOn
    have hL' : ContinuousOn (deriv (LFunction χ)) (RectangleBorder (cornerL U₁) (cornerR U₂)) :=
      (differentiable_deriv_LFunction hχ).continuous.continuousOn
    have hg : ContinuousOn (g2 θ P q χ σ T) (RectangleBorder (cornerL U₁) (cornerR U₂)) :=
      (differentiable_g2 hχ hσ).continuous.continuousOn
    have : (fun s => logDeriv (LFunction χ) s * g2 θ P q χ σ T s) =
        fun s => deriv (LFunction χ) s / LFunction χ s * g2 θ P q χ σ T s := rfl
    rw [this]
    exact (hL'.div hL hborder).mul hg
  have hadd := RectangleBorderIntegrable.add (z := cornerL U₁) (w := cornerR U₂)
    hcont1.rectangleBorderIntegrable (ContinuousOn.rectangleBorder_integrable hcont2)
  have hvan : RectangleIntegral (g1reg θ P q χ σ T) (cornerL U₁) (cornerR U₂) = 0 :=
    HolomorphicOn.vanishesOnRectangle (differentiableOn_g1reg hq1 hprim hσ) (rect_subset_Omega hU)
  -- the argument principle for the (L'/L) g₂ part
  have hZ := zeros_rect_finite hχ hU
  have hres := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv (f := LFunction χ)
    (g := g2 θ P q χ σ T) hre him ((LFunction_analyticOnNhd hχ).mono (Set.subset_univ _))
    ((fun z _ => (differentiable_g2 hχ hσ).analyticAt z) : AnalyticOnNhd ℂ (g2 θ P q χ σ T) _)
    hborder hZ.toFinset
    (fun s hs => by rw [Set.Finite.mem_toFinset]; exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩)
    (fun s hs => by rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hs; exact hs.1)
  have hcomm : (fun s => logDeriv (LFunction χ) s * g2 θ P q χ σ T s) =
      fun s => g2 θ P q χ σ T s * logDeriv (LFunction χ) s := by
    funext s; ring
  rw [RectangleIntegral'_congr hEq]
  unfold RectangleIntegral'
  rw [hadd, hvan, zero_add, hcomm]
  change RectangleIntegral' _ _ _ = _
  rw [hres, sum_zeros_rect_eq hq hχ hU _ (by unfold g2; rw [wtilde_zero]; ring)]
  apply Finset.sum_congr rfl
  intro ρ _
  unfold g2 LpM
  ring

/-- **The residue theorem for G₂ on the rectangle** (lines 441-448, second half of
    (eq:G12) before U → ∞, with the residues of lines 413-420):
    (1/2πi)∮ G₂ = −Σ_ρ m_ρ w̃(ρ) L'(ρ,χ) M(ρ,χ) L'(1−ρ,χ̄) M(1−ρ,χ̄). -/
theorem rect_identity_G2 (hq : q.Prime) (hχ : χ ≠ 1) (hσ : 0 < σ) {U₁ U₂ : ℝ} (hU : U₁ ≤ U₂)
    (h₁ : GoodHeight χ U₁) (h₂ : GoodHeight χ U₂) :
    RectangleIntegral' (G2 θ P q χ σ T) (cornerL U₁) (cornerR U₂) =
      -∑ ρ ∈ (zerosRect_finite hχ U₁ U₂).toFinset,
        (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ * LpM θ P q χ⁻¹ (1 - ρ) := by
  have hprim := isPrimitive_of_prime hq hχ
  have hq1 := hq.one_lt
  have hre : (cornerL U₁).re ≤ (cornerR U₂).re := by simp [cornerL, cornerR]; norm_num
  have him : (cornerL U₁).im ≤ (cornerR U₂).im := by simpa [cornerL, cornerR] using hU
  have hborder := LFunction_ne_zero_border hq hχ hU h₁ h₂
  have hEq : Set.EqOn (G2 θ P q χ σ T)
      (fun s => gReg2 θ P q χ σ T s * logDeriv (LFunction χ) s)
      (RectangleBorder (cornerL U₁) (cornerR U₂)) := by
    intro s hs
    obtain ⟨hs0, hs1⟩ := border_ne_zero_one hU h₁ h₂ hs
    rw [G2_eq hs0 hs1]; ring
  have hZ := zeros_rect_finite hχ hU
  have hg : AnalyticOnNhd ℂ (gReg2 θ P q χ σ T) (Rectangle (cornerL U₁) (cornerR U₂)) :=
    ((differentiableOn_gReg2 hq1 hprim hσ).analyticOnNhd isOpen_Omega).mono (rect_subset_Omega hU)
  have hres := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv (f := LFunction χ)
    (g := gReg2 θ P q χ σ T) hre him ((LFunction_analyticOnNhd hχ).mono (Set.subset_univ _)) hg
    hborder hZ.toFinset
    (fun s hs => by rw [Set.Finite.mem_toFinset]; exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩)
    (fun s hs => by rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hs; exact hs.1)
  rw [RectangleIntegral'_congr hEq, hres, sum_zeros_rect_eq hq hχ hU _ gReg2_zero,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ
  obtain ⟨⟨h0, hre0, hre1⟩, _, _⟩ := hρ
  have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hre1; simp at hre1
  have hΩ : ρ ∈ Omega := ⟨by linarith, by linarith⟩
  obtain ⟨hγ, hγ'⟩ := Gammaℝ_strip_ne_zero χ hΩ hρ0 hρ1
  -- (eq:FEdiff) at the zero: L'(1−ρ,χ̄) = −X(1−ρ,χ̄) L'(ρ,χ)
  have hFE := deriv_LFunction_one_sub hq1 hprim hγ hγ'
  rw [h0, mul_zero, add_zero] at hFE
  rw [gReg2_eq hρ0 hρ1]
  unfold LpM
  rw [hFE]
  ring

end ZetaGap.Paper1
