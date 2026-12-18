/-
  ZetaGap/Paper1/LConj.lean -- Schwarz reflection for Dirichlet L-functions
  (milestone M3c): L(s̄, χ̄) = conj L(s, χ) for χ ≠ 1, with χ̄ = χ⁻¹, hence
  L'(s̄, χ̄) = conj L'(s, χ), M(s̄, χ̄) = conj M(s, χ) (the b(n) are real) and
  L'(s̄,χ̄) M(s̄,χ̄) = conj(L'(s,χ) M(s,χ)). On the line Re s = 1/2 one has
  1 − s = s̄, which is the identity behind Lemma 7.3 (lines 2116-2118,
  2127-2129): "L'(1−ρ,χ̄) M(1−ρ,χ̄) = conj(L'(ρ,χ) M(ρ,χ))".

  Proof of the reflection: on Re s > 1 it is the Dirichlet series term by
  term (conj χ(n) = χ⁻¹(n), conj n^{-s} = n^{-s̄}); both sides are entire
  (Mathlib's `DifferentiableAt.conj_conj`), so the identity theorem extends
  it to ℂ.
-/
import ZetaGap.Paper1.Statement
import ZetaGap.Paper1.EFSeries

open DirichletCharacter Complex Set Filter Topology
open ComplexConjugate

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-- conj(n^s) = n^{s̄} for a natural number n. -/
theorem natCast_cpow_conj (n : ℕ) (s : ℂ) : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
  have harg : ((n : ℂ)).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ harg, Complex.conj_natCast]

omit [NeZero q] in
/-- The Dirichlet series term: term(χ⁻¹, s̄, n) = conj term(χ, s, n). -/
theorem term_inv_conj (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    LSeries.term (fun m => χ⁻¹ m) (conj s) n = conj (LSeries.term (fun m => χ m) s n) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', map_div₀,
      conj_apply_eq_inv, natCast_cpow_conj]

/-- The reflection on Re s > 1, from the Dirichlet series. -/
theorem LFunction_inv_conj_of_one_lt (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LFunction χ⁻¹ (conj s) = conj (LFunction χ s) := by
  have hs' : 1 < (conj s).re := by rwa [Complex.conj_re]
  rw [LFunction_eq_LSeries χ⁻¹ hs', LFunction_eq_LSeries χ hs]
  unfold LSeries
  conv_rhs => rw [starRingEnd_apply, tsum_star]
  refine tsum_congr fun n => ?_
  rw [← starRingEnd_apply]
  exact term_inv_conj χ s n

/-- conj ∘ L(χ) ∘ conj is entire for χ ≠ 1. -/
theorem differentiable_conj_LFunction_conj {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Differentiable ℂ (conj ∘ LFunction χ ∘ conj) := fun z => by
  have := ((differentiable_LFunction hχ) (conj z)).conj_conj
  simpa using this

/-- **Schwarz reflection**: L(s̄, χ̄) = conj L(s, χ) for χ ≠ 1 and every s. -/
theorem LFunction_inv_conj {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (s : ℂ) :
    LFunction χ⁻¹ (conj s) = conj (LFunction χ s) := by
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hf : AnalyticOnNhd ℂ (LFunction χ⁻¹) univ := LFunction_analyticOnNhd hχ'
  have hg : AnalyticOnNhd ℂ (conj ∘ LFunction χ ∘ conj) univ :=
    fun z _ => (differentiable_conj_LFunction_conj hχ).analyticAt z
  have hev : LFunction χ⁻¹ =ᶠ[𝓝 (2 : ℂ)] (conj ∘ LFunction χ ∘ conj) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    filter_upwards [hopen.mem_nhds h2] with z hz
    simp only [Function.comp]
    have := LFunction_inv_conj_of_one_lt χ (s := conj z) (by simpa using hz)
    simpa using this
  have := hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (mem_univ 2) hev
    (mem_univ (conj s))
  simpa using this

/-- The reflection as an identity of functions. -/
theorem LFunction_inv_eq_conj {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    LFunction χ⁻¹ = conj ∘ LFunction χ ∘ conj := by
  funext s
  have := LFunction_inv_conj hχ (conj s)
  simpa using this

/-- L'(s̄, χ̄) = conj L'(s, χ). -/
theorem deriv_LFunction_inv_conj {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (s : ℂ) :
    deriv (LFunction χ⁻¹) (conj s) = conj (deriv (LFunction χ) s) := by
  rw [LFunction_inv_eq_conj hχ, deriv_conj_conj]
  simp [Function.comp]

/-- M(s̄, χ̄) = conj M(s, χ): the coefficients b(n) are real. -/
theorem M_inv_conj (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    M θ P q χ⁻¹ (conj s) = conj (M θ P q χ s) := by
  unfold M
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_mul, Complex.conj_ofReal, conj_apply_eq_inv, ← natCast_cpow_conj, map_neg]

/-- L'(s̄,χ̄) M(s̄,χ̄) = conj(L'(s,χ) M(s,χ)). -/
theorem LpM_inv_conj (θ : ℝ) (P : Polynomial ℝ) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (s : ℂ) : LpM θ P q χ⁻¹ (conj s) = conj (LpM θ P q χ s) := by
  unfold LpM
  rw [deriv_LFunction_inv_conj hχ, M_inv_conj, map_mul]

/-- On the critical line, 1 − ρ = ρ̄. -/
theorem one_sub_eq_conj {ρ : ℂ} (h : ρ.re = 1 / 2) : 1 - ρ = conj ρ := by
  apply Complex.ext
  · simp [h]; norm_num
  · simp

end ZetaGap.Paper1
