/-
  ZetaGap/Paper1/S5SsumDecomp.lean -- the sum S(ξ,η) of Lemma lem:Ssum (line 1559 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`) and its decomposition over the common
  divisors of h and k (milestone M5c):

      S(ξ,η) := Σ_{h,k ≤ y} b(h)b(k)(h,k)^{1+ξ+η} / (h^{1+ξ} k^{1+η})          (line 1559)

             = Σ_{d ≤ y} J_c(d) U_d(ξ) U_d(η),   c = 1+ξ+η,

  where J_c := (n ↦ n^c) * μ (Dirichlet convolution), so that Σ_{d | g} J_c(d) = g^c, and
  U_d(ξ) := Σ_{h ≤ y, d | h} b(h) h^{−1−ξ}. This is the first step of the proof of
  Lemma lem:Ssum(b) used here; it replaces the paper's double Mellin integral and Euler
  product (lines 1577-1588) by single Mellin integrals (see PAPER1-M5c.md, Deviation 1).
-/
import ZetaGap.Paper1.S5BMellin
import ZetaGap.Paper1.S5Divisor

open Complex

namespace ZetaGap.Paper1

/-- **S(ξ,η)** (line 1559): Σ_{h,k ≤ y} b(h)b(k)(h,k)^{1+ξ+η}/(h^{1+ξ}k^{1+η}), the sums
    over the integers 1 ≤ h, k ≤ y = q^θ. -/
noncomputable def Ssum (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (ξ η : ℂ) : ℂ :=
  ∑ h ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
    (bcoef θ P q h : ℂ) * (bcoef θ P q k : ℂ) * ((Nat.gcd h k : ℕ) : ℂ) ^ (1 + ξ + η) /
      ((h : ℂ) ^ (1 + ξ) * (k : ℂ) ^ (1 + η))

/-- J_c(d) := Σ_{ab = d} μ(a) b^c, the Dirichlet convolution of μ with n ↦ n^c. -/
noncomputable def Jfun (c : ℂ) (d : ℕ) : ℂ :=
  ∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℂ) * (x.2 : ℂ) ^ c

/-- U_d(ξ) := Σ_{h ≤ y, d | h} b(h) h^{−1−ξ}. -/
noncomputable def Ud (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (ξ : ℂ) (d : ℕ) : ℂ :=
  ∑ h ∈ (Finset.Icc 1 ⌊ylen θ q⌋₊).filter (fun h => d ∣ h),
    (bcoef θ P q h : ℂ) / (h : ℂ) ^ (1 + ξ)

/-- Möbius inversion: Σ_{d | n} J_c(d) = n^c for n ≥ 1. -/
theorem sum_divisors_Jfun (c : ℂ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, Jfun c d = (n : ℂ) ^ c := by
  have := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ) (f := Jfun c)
    (g := fun n => (n : ℂ) ^ c)).2 (fun m _ => rfl)
  exact this n hn

/-- |J_c(d)| ≤ τ(d) d^{Re c} for Re c ≥ 0. -/
theorem norm_Jfun_le {c : ℂ} (hc : 0 ≤ c.re) (d : ℕ) :
    ‖Jfun c d‖ ≤ (d.divisors.card : ℝ) * (d : ℝ) ^ c.re := by
  unfold Jfun
  have hcard : d.divisorsAntidiagonal.card = d.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  calc ‖∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℂ) * (x.2 : ℂ) ^ c‖
      ≤ ∑ x ∈ d.divisorsAntidiagonal,
          ‖(ArithmeticFunction.moebius x.1 : ℂ) * (x.2 : ℂ) ^ c‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ d.divisorsAntidiagonal, (d : ℝ) ^ c.re := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := Nat.mem_divisorsAntidiagonal.1 hx
        have hx2 : 0 < x.2 := Nat.pos_of_ne_zero fun h => by
          rw [h, mul_zero] at hx'; exact hx'.2 hx'.1.symm
        have hx2d : x.2 ≤ d := by
          rw [← hx'.1]
          exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun h => by
            rw [h, zero_mul] at hx'; exact hx'.2 hx'.1.symm)
        rw [norm_mul, norm_natCast_cpow_of_pos hx2]
        have hmu : ‖(ArithmeticFunction.moebius x.1 : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        calc ‖(ArithmeticFunction.moebius x.1 : ℂ)‖ * (x.2 : ℝ) ^ c.re
            ≤ 1 * (x.2 : ℝ) ^ c.re := mul_le_mul_of_nonneg_right hmu (by positivity)
          _ ≤ (d : ℝ) ^ c.re := by
              rw [one_mul]
              exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx2d) hc
    _ = (d.divisors.card : ℝ) * (d : ℝ) ^ c.re := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- The divisors of (h,k) are the d ∈ [1,N] dividing both, for 1 ≤ h, k ≤ N. -/
theorem divisors_gcd_eq_filter {N h k : ℕ} (hh : h ∈ Finset.Icc 1 N) (hk : k ∈ Finset.Icc 1 N) :
    (Nat.gcd h k).divisors = (Finset.Icc 1 N).filter (fun d => d ∣ h ∧ d ∣ k) := by
  have hh' := Finset.mem_Icc.1 hh
  have hk' := Finset.mem_Icc.1 hk
  have hg : Nat.gcd h k ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos h1 (by omega)
    exact ⟨⟨hd0, (Nat.le_of_dvd (by omega) h1).trans hh'.2⟩, h1, h2⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨⟨h1, h2⟩, hg⟩

/-- **The decomposition of S over common divisors**:
    S(ξ,η) = Σ_{1 ≤ d ≤ y} J_{1+ξ+η}(d) U_d(ξ) U_d(η). -/
theorem Ssum_eq_sum_Ud (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (ξ η : ℂ) :
    Ssum θ P q ξ η = ∑ d ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      Jfun (1 + ξ + η) d * Ud θ P q ξ d * Ud θ P q η d := by
  set I := Finset.Icc 1 ⌊ylen θ q⌋₊ with hI
  set A : ℕ → ℂ := fun h => (bcoef θ P q h : ℂ) / (h : ℂ) ^ (1 + ξ) with hA
  set B : ℕ → ℂ := fun k => (bcoef θ P q k : ℂ) / (k : ℂ) ^ (1 + η) with hB
  have hterm : ∀ h ∈ I, ∀ k ∈ I,
      (bcoef θ P q h : ℂ) * (bcoef θ P q k : ℂ) * ((Nat.gcd h k : ℕ) : ℂ) ^ (1 + ξ + η) /
        ((h : ℂ) ^ (1 + ξ) * (k : ℂ) ^ (1 + η))
      = ∑ d ∈ I, if d ∣ h ∧ d ∣ k then Jfun (1 + ξ + η) d * A h * B k else 0 := by
    intro h hh k hk
    have hg : 0 < Nat.gcd h k := Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.1 hh).1
    have h1 : (∑ d ∈ I, if d ∣ h ∧ d ∣ k then Jfun (1 + ξ + η) d * A h * B k else 0)
        = ∑ d ∈ (Nat.gcd h k).divisors, Jfun (1 + ξ + η) d * A h * B k := by
      rw [divisors_gcd_eq_filter hh hk, Finset.sum_filter]
    rw [h1, ← Finset.sum_mul, ← Finset.sum_mul, sum_divisors_Jfun _ hg]
    simp only [hA, hB]
    ring
  unfold Ssum
  rw [Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun k hk => hterm h hh k hk]
  unfold Ud
  simp_rw [Finset.sum_filter]
  have hR : ∀ d ∈ I, Jfun (1 + ξ + η) d * (∑ h ∈ I, if d ∣ h then A h else 0) *
        (∑ k ∈ I, if d ∣ k then B k else 0)
      = ∑ h ∈ I, ∑ k ∈ I, if d ∣ h ∧ d ∣ k then Jfun (1 + ξ + η) d * A h * B k else 0 := by
    intro d _
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : d ∣ h <;> by_cases h2 : d ∣ k <;> simp only [h1, h2, and_self, and_true,
      and_false, ite_true, ite_false, mul_zero, zero_mul]
    ring
  rw [Finset.sum_congr rfl hR]
  have hswap : ∀ h ∈ I, (∑ k ∈ I, ∑ d ∈ I,
      if d ∣ h ∧ d ∣ k then Jfun (1 + ξ + η) d * A h * B k else 0)
      = ∑ d ∈ I, ∑ k ∈ I, if d ∣ h ∧ d ∣ k then Jfun (1 + ξ + η) d * A h * B k else 0 :=
    fun h _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap]
  exact Finset.sum_comm

end ZetaGap.Paper1
