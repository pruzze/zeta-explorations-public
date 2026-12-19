/-
  ZetaGap/Paper1/S5BMellin.lean -- the Mellin form of the mollifier coefficients used
  in the proof of Lemma lem:Ssum (lines 1558-1561 and 1577-1580 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M5b):

      P̂(z) := Σ_{j=1}^J p_j j!/(log y)^j z^{−j−1}           (line 1560),

  and, since (2πi)^{−1}∫_{(1)} x^z z^{−j−1} dz = 1_{x>1}(log x)^j/j! for j ≥ 1 and
  P(0) = 0 (line 1577),

      b(h) = μ(h) (2πi)^{−1} ∫_{(c)} (y/h)^z P̂(z) dz         (every h ≥ 1, c > 0).

  The second display is the step of the paper from the finite sum S(ξ,η) to its double
  Mellin integral; it is stated in the paper only through its consequence. Here
  P = Σ_j p_j x^j has p_j = `P.coeff j`, J = `P.natDegree`, y = `ylen θ q` = q^θ, and
  b = `bcoef θ P q` (Defs.lean, lines 224-226).
-/
import ZetaGap.Paper1.S5Perron
import ZetaGap.Paper1.Defs

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-- P̂(z) := Σ_{j=1}^J p_j j!/(Ly)^j z^{−j−1} (line 1560, with Ly = log y). -/
noncomputable def Phat (P : Polynomial ℝ) (Ly : ℝ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 P.natDegree,
    (P.coeff j : ℂ) * (j.factorial : ℂ) / (Ly : ℂ) ^ j * (z ^ (j + 1))⁻¹

/-- P(x) = Σ_{j=1}^J p_j x^j when P(0) = 0. -/
theorem eval_eq_sum_Icc {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) (x : ℝ) :
    P.eval x = ∑ j ∈ Finset.Icc 1 P.natDegree, P.coeff j * x ^ j := by
  rw [Polynomial.eval_eq_sum_range, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), Polynomial.coeff_zero_eq_eval_zero, hP0,
    zero_mul, zero_add, zero_add]
  rfl

/-- **The Perron integral against P̂**: for Ly > 0, c > 0, x > 0,
    (2πi)^{−1}∫_{(c)} x^z P̂(z) dz = 1_{x>1} Σ_{j=1}^J p_j (log x / Ly)^j. -/
theorem lineInt_cpow_mul_Phat (P : Polynomial ℝ) {Ly : ℝ} (hLy : 0 < Ly) {c : ℝ} (hc : 0 < c)
    {x : ℝ} (hx : 0 < x) :
    lineInt (fun z => (x : ℂ) ^ z * Phat P Ly z) c
      = ((if 1 < x then ∑ j ∈ Finset.Icc 1 P.natDegree, P.coeff j * (Real.log x / Ly) ^ j
          else 0 : ℝ) : ℂ) := by
  have hterm : ∀ j ∈ Finset.Icc 1 P.natDegree,
      Integrable (fun t : ℝ => (P.coeff j : ℂ) * (j.factorial : ℂ) / (Ly : ℂ) ^ j *
        perronKer j x ((c : ℂ) + t * I)) := fun j hj =>
    (integrable_perronKer (Finset.mem_Icc.1 hj).1 hc hx).const_mul _
  have hfun : (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) * Phat P Ly ((c : ℂ) + t * I))
      = fun t : ℝ => ∑ j ∈ Finset.Icc 1 P.natDegree, (P.coeff j : ℂ) * (j.factorial : ℂ) /
          (Ly : ℂ) ^ j * perronKer j x ((c : ℂ) + t * I) := by
    funext t
    unfold Phat perronKer
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold lineInt
  rw [hfun, integral_finsetSum _ hterm, Finset.mul_sum]
  have hj : ∀ j ∈ Finset.Icc 1 P.natDegree,
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ, (P.coeff j : ℂ) * (j.factorial : ℂ) / (Ly : ℂ) ^ j *
          perronKer j x ((c : ℂ) + t * I)
        = (P.coeff j : ℂ) * (j.factorial : ℂ) / (Ly : ℂ) ^ j *
          (((if 1 < x then Real.log x ^ j / (j.factorial : ℝ) else 0 : ℝ) : ℂ)) := by
    intro j hj
    rw [integral_const_mul, ← perron_lineInt (Finset.mem_Icc.1 hj).1 hc hx]
    unfold lineInt
    push_cast
    ring
  rw [Finset.sum_congr rfl hj]
  have hLy' : (Ly : ℂ) ≠ 0 := by exact_mod_cast hLy.ne'
  split_ifs with h1
  · push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    field_simp
    rw [div_pow]
    field_simp
  · simp

/-- **b(h) as a Mellin integral** (lines 1577-1580): for θ > 0, q ≥ 2, P with P(0) = 0,
    h ≥ 1 and c > 0, b(h) = μ(h)(2πi)^{−1}∫_{(c)} (y/h)^z P̂(z) dz with y = q^θ and
    P̂ formed with log y. -/
theorem bcoef_eq_lineInt {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {h : ℕ} (hh : 1 ≤ h) {c : ℝ} (hc : 0 < c) :
    (bcoef θ P q h : ℂ) = (ArithmeticFunction.moebius h : ℂ) *
      lineInt (fun z => ((ylen θ q / h : ℝ) : ℂ) ^ z * Phat P (Real.log (ylen θ q)) z) c := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy1 : 1 < ylen θ q := Real.one_lt_rpow hq1 hθ
  have hy0 : 0 < ylen θ q := by linarith
  have hLy : 0 < Real.log (ylen θ q) := Real.log_pos hy1
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  rw [lineInt_cpow_mul_Phat P hLy hc (div_pos hy0 hh0)]
  unfold bcoef
  have hlog : Real.log (ylen θ q / h) = Real.log (ylen θ q / h) := rfl
  by_cases hlt : 1 < ylen θ q / h
  · have hle : (h : ℝ) ≤ ylen θ q := by
      rw [lt_div_iff₀ hh0, one_mul] at hlt; exact hlt.le
    rw [ite_eq_left hle, ite_eq_left hlt, eval_eq_sum_Icc hP0]
    push_cast
    ring
  · rw [ite_eq_right hlt]
    by_cases hle : (h : ℝ) ≤ ylen θ q
    · rw [ite_eq_left hle]
      have heq : ylen θ q / h = 1 := by
        have : ylen θ q / h ≥ 1 := by rw [ge_iff_le, le_div_iff₀ hh0, one_mul]; exact hle
        linarith [not_lt.1 hlt]
      rw [heq, Real.log_one, zero_div, hP0]
      simp
    · rw [ite_eq_right hle]
      simp

end ZetaGap.Paper1
