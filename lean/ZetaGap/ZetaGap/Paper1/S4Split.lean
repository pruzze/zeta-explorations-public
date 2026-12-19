/-
  ZetaGap/Paper1/S4Split.lean -- the sentence after Proposition prop:exact of paper 1 and the
  definitions (eq:split), (eq:Main) (Section 4.1, lines 805-816; milestone M6b):

    "With a = a_ν in Proposition prop:exact, I = I_ν; since χ ↦ χ̄ permutes the non-principal
     characters, Σ_χ I₁(χ̄) = Σ_χ I₁(χ). Write
         Σ_{χ≠χ₀} I_ν(χ) = Main_ν + E_ν + E'_ν,                                  (eq:split)
     where E'_ν is the second line of Proposition prop:exact,
         Main_ν := ((q−1)/q) Σ_{k≤y} (b(k)/k) Σ_{(n,q)=1} a_ν(n) (μ(K_n)/φ(K_n)) W(n/kq),
         K_n := k/(n,k),                                                          (eq:Main)
     and E_ν is the rest of the first line."

  The identification I = I_ν is the identity of Dirichlet series on Re s > 1 (line 381-382):
      Σ_n a₁(n)χ(n)n^{−s} = (L'/L)(s,χ) L'(s,χ),
      Σ_n a₂(n)χ(n)n^{−s} = (L'/L)(s,χ) L'(s,χ)² M(s,χ),
  for a₁ = Λ*log, a₂ = −Λ*log*log*b (S4Coef.lean), proved from Mathlib's L-series of a
  convolution (`LSeries_convolution'`), the twisted von Mangoldt series
  (`LSeries_twist_vonMangoldt_eq`) and the derivative of an L-series (`LSeries_deriv`).
  With it, `Iexact` (S4Exact.lean) at a = a₁, a₂ is exactly Section 2's `I1`, `I2`
  (ContourStatement.lean): `Iexact_a1_eq_I1`, `Iexact_a2_eq_I2`.

  E_ν "the rest of the first line" is defined (`Enu`) as the first line with μ(K_n)/φ(K_n)
  subtracted from e(∓n q̄/k) inside the n-sum, the form in which the paper uses it in
  (eq:decomp) (line 913-921: "E_ν is the sum over k ≤ y and both signs of b(k)(q−1)/(qk)
  times the right side of (eq:decomp)"); `Enu_eq_rest` proves that it is the first line minus
  Main_ν, so it is the paper's E_ν. The n-series are absolutely convergent (`summable_column`),
  so none of the `tsum`s is Lean's junk value.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Eprime

open DirichletCharacter Complex MeasureTheory Finset Filter LSeries ArithmeticFunction
open scoped LSeries.notation

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## The Dirichlet series of a₁ and a₂ (line 381-382) -/

/-- The complex sequence of a real arithmetic function. -/
noncomputable def cplxAF (f : ArithmeticFunction ℝ) : ℕ → ℂ := fun n => ((f n : ℝ) : ℂ)

theorem cplx_mul (f g : ArithmeticFunction ℝ) : cplxAF (f * g) = cplxAF f ⍟ cplxAF g := by
  rw [LSeries.convolution_def]; funext n
  simp only [cplxAF, ArithmeticFunction.mul_apply]; push_cast; rfl

theorem cplx_neg (f : ArithmeticFunction ℝ) : cplxAF (-f) = -cplxAF f := by
  funext n; simp [cplxAF]

theorem cplx_vonMangoldt : cplxAF vonMangoldt = ↗Λ := rfl

theorem cplx_log : cplxAF ArithmeticFunction.log = ↗Complex.log := by
  funext n; simp only [cplxAF, ArithmeticFunction.log_apply]
  rw [Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]

omit [NeZero q] in
/-- `Aser a χ s` (S4Exact.lean) is Mathlib's L-series of χ·a when a(0) = 0. -/
theorem Aser_eq_LSeries (a : ℕ → ℂ) (ha0 : a 0 = 0) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    Aser a χ s = LSeries (↗χ * a) s := by
  unfold Aser LSeries
  congr 1; funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, Pi.mul_apply, div_eq_mul_inv]; ring

omit [NeZero q] in
theorem logMul_twist (χ : DirichletCharacter ℂ q) : logMul ↗χ = ↗χ * ↗Complex.log := by
  funext n; simp [logMul, mul_comm]

theorem abscissa_twist_lt (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    abscissaOfAbsConv ↗χ < s.re := by
  rw [abscissaOfAbsConv_eq_one (NeZero.ne q)]; exact_mod_cast hs

/-- Σ_n χ(n) log n n^{−s} = −L'(s,χ) for Re s > 1. -/
theorem LSeries_twist_log_eq (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (↗χ * ↗Complex.log) s = -deriv (LFunction χ) s := by
  rw [deriv_LFunction_eq_deriv_LSeries χ hs, LSeries_deriv (abscissa_twist_lt χ hs), logMul_twist,
    neg_neg]

theorem LSeriesSummable_twist_log (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (↗χ * ↗Complex.log) s := by
  rw [← logMul_twist]; exact LSeriesSummable_logMul_of_lt_re (abscissa_twist_lt χ hs)

/-- **A₁(s,χ) = (L'/L)(s,χ) L'(s,χ)** for Re s > 1 (line 381-382). -/
theorem Aser_a1_eq (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Aser (fun n => ((a1 n : ℝ) : ℂ)) χ s = logDeriv (LFunction χ) s * deriv (LFunction χ) s := by
  change Aser (cplxAF a1) χ s = _
  rw [Aser_eq_LSeries _ (by simp [cplxAF]), a1, cplx_mul, cplx_vonMangoldt, cplx_log,
    ← mul_convolution_distrib, LSeries_convolution' (LSeriesSummable_twist_vonMangoldt χ hs)
      (LSeriesSummable_twist_log χ hs), LSeries_twist_vonMangoldt_eq χ hs,
    LSeries_twist_log_eq χ hs, logDeriv_apply, ← LFunction_eq_LSeries χ hs,
    ← deriv_LFunction_eq_deriv_LSeries χ hs]
  ring

/-- Σ_n b(n)χ(n)n^{−s} = M(s,χ) for every s (b(n) = 0 for n > y and n = 0). -/
theorem LSeries_twist_b_eq (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    LSeries (↗χ * cplxAF (bArith θ P q)) s = M θ P q χ s := by
  have hy0 : (0 : ℝ) ≤ ylen θ q := by unfold ylen; positivity
  unfold LSeries M
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊ylen θ q⌋₊)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [LSeries.term_of_ne_zero hn0, Pi.mul_apply, Complex.cpow_neg, div_eq_mul_inv]
    simp only [cplxAF, bArith_apply]; ring
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0]
      have hlt : ylen θ q < n := by
        rw [Finset.mem_Icc, not_and_or] at hn
        rcases hn with h | h
        · omega
        · exact (Nat.floor_lt hy0).mp (not_le.mp h)
      simp [cplxAF, bArith_apply, bcoef, not_le.mpr hlt]

omit [NeZero q] in
theorem LSeriesSummable_twist_b (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    LSeriesSummable (↗χ * cplxAF (bArith θ P q)) s := by
  have hy0 : (0 : ℝ) ≤ ylen θ q := by unfold ylen; positivity
  refine summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊ylen θ q⌋₊) fun n hn => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [LSeries.term_of_ne_zero hn0]
    have hlt : ylen θ q < n := by
      rw [Finset.mem_Icc, not_and_or] at hn
      rcases hn with h | h
      · omega
      · exact (Nat.floor_lt hy0).mp (not_le.mp h)
    simp [cplxAF, bArith_apply, bcoef, not_le.mpr hlt]

/-- **A₂(s,χ) = (L'/L)(s,χ) L'(s,χ)² M(s,χ)** for Re s > 1 (line 381-382). -/
theorem Aser_a2_eq (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    Aser (fun n => ((a2 θ P q n : ℝ) : ℂ)) χ s =
      logDeriv (LFunction χ) s * deriv (LFunction χ) s ^ 2 * M θ P q χ s := by
  change Aser (cplxAF (a2 θ P q)) χ s = _
  have hΛ := LSeriesSummable_twist_vonMangoldt χ hs
  have hlog := LSeriesSummable_twist_log χ hs
  have hb := LSeriesSummable_twist_b θ P χ s
  have h1 := hΛ.convolution hlog
  rw [mul_convolution_distrib] at h1
  have h2 := h1.convolution hlog
  rw [mul_convolution_distrib] at h2
  rw [Aser_eq_LSeries _ (by simp [cplxAF]), a2, cplx_neg, cplx_mul, cplx_mul, cplx_mul,
    cplx_vonMangoldt, cplx_log, mul_neg, LSeries_neg, ← mul_convolution_distrib,
    LSeries_convolution' h2 hb, ← mul_convolution_distrib, LSeries_convolution' h1 hlog,
    ← mul_convolution_distrib, LSeries_convolution' hΛ hlog, LSeries_twist_vonMangoldt_eq χ hs,
    LSeries_twist_log_eq χ hs, LSeries_twist_b_eq, logDeriv_apply, ← LFunction_eq_LSeries χ hs,
    ← deriv_LFunction_eq_deriv_LSeries χ hs]
  ring

/-! ## I = I_ν (line 805) -/

/-- **With a = a₁ in Proposition prop:exact, I = I₁** (line 805): `Iexact` at a₁ is Section 2's
    `I1` (ContourStatement.lean), for every character χ and all θ, P, σ, T. -/
theorem Iexact_a1_eq_I1 (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) (σ T : ℝ) :
    Iexact θ P q χ σ T (fun n => ((a1 n : ℝ) : ℂ)) = I1 θ P q χ σ T := by
  unfold Iexact I1 lineInt
  congr 2; funext t
  have hs : 1 < ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)).re := by simp; norm_num
  beta_reduce
  rw [Aser_a1_eq χ hs]

/-- **With a = a₂ in Proposition prop:exact, I = I₂** (line 805): `Iexact` at a₂ is Section 2's
    `I2` (ContourStatement.lean; its integrand is `G2`). -/
theorem Iexact_a2_eq_I2 (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) (σ T : ℝ) :
    Iexact θ P q χ σ T (fun n => ((a2 θ P q n : ℝ) : ℂ)) = I2 θ P q χ σ T := by
  unfold Iexact I2 lineInt G2
  congr 2; funext t
  have hs : 1 < ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)).re := by simp; norm_num
  beta_reduce
  rw [Aser_a2_eq θ P χ hs]
  ring

omit [NeZero q] in
/-- **χ ↦ χ̄ permutes the non-principal characters** (lines 805-806):
    Σ_{χ≠χ₀} f(χ̄) = Σ_{χ≠χ₀} f(χ), with χ̄ = χ⁻¹. -/
theorem sum_nonprincipal_inv {β : Type*} [AddCommMonoid β] (f : DirichletCharacter ℂ q → β) :
    ∑ χ ∈ nonprincipal q, f χ⁻¹ = ∑ χ ∈ nonprincipal q, f χ := by
  refine Finset.sum_nbij' (fun χ => χ⁻¹) (fun χ => χ⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro χ hχ
    simp only [nonprincipal, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
    exact inv_ne_one.mpr hχ
  · intro χ hχ
    simp only [nonprincipal, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
    exact inv_ne_one.mpr hχ
  · intro χ _; exact inv_inv χ
  · intro χ _; exact inv_inv χ
  · intro χ _; rfl

/-- Σ_{χ≠χ₀} I₁(χ̄) = Σ_{χ≠χ₀} I₁(χ) (lines 805-806). -/
theorem sum_I1_inv (θ : ℝ) (P : Polynomial ℝ) (σ T : ℝ) :
    ∑ χ ∈ nonprincipal q, I1 θ P q χ⁻¹ σ T = ∑ χ ∈ nonprincipal q, I1 θ P q χ σ T :=
  sum_nonprincipal_inv (fun χ => I1 θ P q χ σ T)

/-! ## μ(K_n)/φ(K_n), Main_ν and E_ν (lines 811-816) -/

/-- K_n := k/(n,k) (line 813). -/
def Kn (k n : ℕ) : ℕ := k / Nat.gcd n k

/-- μ(K_n)/φ(K_n) as a complex number (line 812). For k ≥ 1, K_n ≥ 1 and φ(K_n) ≥ 1. -/
noncomputable def muPhi (k n : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius (Kn k n) : ℤ) : ℂ) / ((Nat.totient (Kn k n) : ℕ) : ℂ)

theorem Kn_pos {k : ℕ} (hk : 0 < k) (n : ℕ) : 0 < Kn k n :=
  Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right n k)) (Nat.gcd_pos_of_pos_right n hk)

theorem norm_muPhi_le {k : ℕ} (hk : 0 < k) (n : ℕ) : ‖muPhi k n‖ ≤ 1 := by
  unfold muPhi
  have hK := Kn_pos hk n
  have hφ : (1 : ℝ) ≤ (Nat.totient (Kn k n) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hK
  rw [norm_div, Complex.norm_natCast, Complex.norm_intCast]
  have hμ : |((ArithmeticFunction.moebius (Kn k n) : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [div_le_one (by linarith)]; linarith

/-- **Main_ν** (eq:Main, lines 811-813), for a general coefficient a:
    ((q−1)/q) Σ_{k≤y} (b(k)/k) Σ_{(n,q)=1} a(n) (μ(K_n)/φ(K_n)) W(n/kq), W = W_+ + W_−. -/
noncomputable def MainNu (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (σ T : ℝ) (a : ℕ → ℂ) : ℂ :=
  ((q : ℂ) - 1) / q * ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (bcoef θ P q k : ℂ) / k *
    ∑' n : ℕ, (if Nat.Coprime n q then a n * muPhi k n * Wsum σ T (n / (k * q)) else 0)

/-- **E_ν** (line 816, "the rest of the first line"), written as in (eq:decomp) (lines 913-921):
    ((q−1)/q) Σ_{k≤y} (b(k)/k) Σ_{(n,q)=1} a(n) [(e(−n q̄/k) − μ(K_n)/φ(K_n)) W_+(n/kq)
                                                 + (e(n q̄/k) − μ(K_n)/φ(K_n)) W_−(n/kq)].
    `Enu_eq_rest` shows it is the first line of Proposition prop:exact minus Main_ν. -/
noncomputable def Enu (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (σ T : ℝ) (a : ℕ → ℂ)
    (qb : ℕ → ℤ) : ℂ :=
  ((q : ℂ) - 1) / q * ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (bcoef θ P q k : ℂ) / k *
    ∑' n : ℕ, (if Nat.Coprime n q then a n *
      ((e (-((n : ℝ) * (qb k : ℝ)) / k) - muPhi k n) * W σ T 1 (n / (k * q)) +
       (e ((n : ℝ) * (qb k : ℝ) / k) - muPhi k n) * W σ T (-1) (n / (k * q))) else 0)

/-- The first line of Proposition prop:exact (lines 784-786), as in `exact_formula`. -/
noncomputable def firstLine (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (σ T : ℝ)
    (a : ℕ → ℂ) (qb : ℕ → ℤ) : ℂ :=
  ((q : ℂ) - 1) / q * ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (bcoef θ P q k : ℂ) / k *
    ∑' n : ℕ, (if Nat.Coprime n q then a n *
      (e (-((n : ℝ) * (qb k : ℝ)) / k) * W σ T 1 (n / (k * q)) +
       e ((n : ℝ) * (qb k : ℝ) / k) * W σ T (-1) (n / (k * q))) else 0)

/-! ## Summability of the columns -/

/-- For bounded c₁, c₂ the column Σ_{(n,q)=1} a(n)(c₁(n) W_+(n/kq) + c₂(n) W_−(n/kq))
    converges absolutely (Lemma 3.2 at c' = 3/2 and Σ|a(n)|n^{−3/2} < ∞). -/
theorem summable_column {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (hq : q.Prime)
    {a : ℕ → ℂ} (ha : SummableCoef a) {k : ℕ} (hk : 0 < k) (c₁ c₂ : ℕ → ℂ) {C₀ : ℝ}
    (hc₁ : ∀ n, ‖c₁ n‖ ≤ C₀) (hc₂ : ∀ n, ‖c₂ n‖ ≤ C₀) :
    Summable fun n : ℕ => ‖if Nat.Coprime n q then
      a n * (c₁ n * W σ T 1 (n / (k * q)) + c₂ n * W σ T (-1) (n / (k * q))) else 0‖ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (hc₁ 0)
  set C := C₀ * (Acal σ T 1 (3 / 2) + Acal σ T (-1) (3 / 2)) *
    (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) with hC
  have hA1 := Acal_nonneg σ T 1 (3 / 2)
  have hA2 := Acal_nonneg σ T (-1) (3 / 2)
  refine (ha.mul_left C).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ¬ Nat.Coprime 0 q := by
      rw [Nat.coprime_zero_left]; exact hq.one_lt.ne'
    simp only [this, ite_false, norm_zero]
    exact mul_nonneg (by positivity) (SummableCoef.nonneg a 0)
  · have h1 := norm_V_at_le hσ0 hσ1 hT (by simp : |(1 : ℝ)| = 1) hq.pos hk hn
    have h2 := norm_V_at_le hσ0 hσ1 hT (by simp : |(-1 : ℝ)| = 1) hq.pos hk hn
    have hp : 0 ≤ (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) := by positivity
    have hnp : 0 ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
    split_ifs
    · rw [norm_mul]
      calc ‖a n‖ * ‖c₁ n * W σ T 1 (n / (k * q)) + c₂ n * W σ T (-1) (n / (k * q))‖
          ≤ ‖a n‖ * (C₀ * ‖V σ T 1 (n / (k * q))‖ + C₀ * ‖V σ T (-1) (n / (k * q))‖) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_W, norm_W]
            gcongr
            · exact hc₁ n
            · exact hc₂ n
        _ ≤ ‖a n‖ * (C₀ * (Acal σ T 1 (3 / 2) * (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) *
              (n : ℝ) ^ (-(3 / 2 : ℝ))) + C₀ * (Acal σ T (-1) (3 / 2) *
              (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)))) := by
            gcongr
        _ = C * (‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [hC]; ring
    · rw [norm_zero]; exact mul_nonneg (by positivity) (SummableCoef.nonneg a n)

/-- **E_ν is the rest of the first line** (line 816): first line = Main_ν + E_ν. -/
theorem Enu_eq_rest {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) {a : ℕ → ℂ} (ha : SummableCoef a) (qb : ℕ → ℤ) :
    firstLine θ P q σ T a qb = MainNu θ P q σ T a + Enu θ P q σ T a qb := by
  unfold firstLine MainNu Enu
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  rw [← mul_add]
  congr 1
  have hM : Summable fun n : ℕ => (if Nat.Coprime n q then
      a n * muPhi k n * Wsum σ T (n / (k * q)) else 0) := by
    refine Summable.of_norm ((summable_column hσ0 hσ1 hT hq ha hk1 (fun n => muPhi k n)
      (fun n => muPhi k n) (norm_muPhi_le hk1) (norm_muPhi_le hk1)).congr fun n => ?_)
    split_ifs
    · unfold Wsum; ring_nf
    · rfl
  have hE : Summable fun n : ℕ => (if Nat.Coprime n q then a n *
      ((e (-((n : ℝ) * (qb k : ℝ)) / k) - muPhi k n) * W σ T 1 (n / (k * q)) +
       (e ((n : ℝ) * (qb k : ℝ) / k) - muPhi k n) * W σ T (-1) (n / (k * q))) else 0) := by
    refine Summable.of_norm (summable_column hσ0 hσ1 hT hq ha hk1 _ _ (C₀ := 2)
      (fun n => ?_) (fun n => ?_))
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_e]; linarith [norm_muPhi_le hk1 n]
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_e]; linarith [norm_muPhi_le hk1 n]
  rw [← hM.tsum_add hE]
  congr 1; funext n
  split_ifs
  · unfold Wsum; ring
  · ring

/-! ## (eq:split) (lines 807-810) -/

/-- **(eq:split)** for a general coefficient (lines 807-810): under the hypotheses of
    Proposition prop:exact, Σ_{χ≠χ₀} I(χ) = Main + E + E'. -/
theorem split_general {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (hy : ylen θ q < q) {a : ℕ → ℂ} (ha : SummableCoef a)
    (qb : ℕ → ℤ) (hqb : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k]) :
    ∑ χ ∈ nonprincipal q, Iexact θ P q χ σ T a =
      MainNu θ P q σ T a + Enu θ P q σ T a qb + Eprime θ P q σ T a := by
  rw [← Enu_eq_rest hσ0 hσ1 hT θ P hq ha qb, exact_formula_Eprime hσ0 hσ1 hT θ P hq hy ha qb hqb]
  rfl

/-- **(eq:split) for ν = 1** (lines 805-810): Σ_{χ≠χ₀} I₁(χ̄) = Σ_{χ≠χ₀} I₁(χ)
    = Main₁ + E₁ + E'₁, with a₁ = Λ*log. The left side is the sum over χ of the term
    I₁(χ̄) of Proposition 2.4 (`ContourIdentityProp`). -/
theorem split_one {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (hy : ylen θ q < q)
    (qb : ℕ → ℤ) (hqb : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k]) :
    ∑ χ ∈ nonprincipal q, I1 θ P q χ⁻¹ σ T =
      MainNu θ P q σ T (fun n => ((a1 n : ℝ) : ℂ)) + Enu θ P q σ T (fun n => ((a1 n : ℝ) : ℂ)) qb +
        Eprime θ P q σ T (fun n => ((a1 n : ℝ) : ℂ)) := by
  rw [sum_I1_inv, ← split_general hσ0 hσ1 hT θ P hq hy summableCoef_a1 qb hqb]
  exact Finset.sum_congr rfl fun χ _ => (Iexact_a1_eq_I1 θ P χ σ T).symm

/-- **(eq:split) for ν = 2** (lines 805-810): Σ_{χ≠χ₀} I₂(χ) = Main₂ + E₂ + E'₂, with
    a₂ = −Λ*log*log*b. -/
theorem split_two {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (hy : ylen θ q < q)
    (qb : ℕ → ℤ) (hqb : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k]) :
    ∑ χ ∈ nonprincipal q, I2 θ P q χ σ T =
      MainNu θ P q σ T (fun n => ((a2 θ P q n : ℝ) : ℂ)) +
        Enu θ P q σ T (fun n => ((a2 θ P q n : ℝ) : ℂ)) qb +
        Eprime θ P q σ T (fun n => ((a2 θ P q n : ℝ) : ℂ)) := by
  rw [← split_general hσ0 hσ1 hT θ P hq hy (summableCoef_a2 θ P q) qb hqb]
  exact Finset.sum_congr rfl fun χ _ => (Iexact_a2_eq_I2 θ P χ σ T).symm

end ZetaGap.Paper1
