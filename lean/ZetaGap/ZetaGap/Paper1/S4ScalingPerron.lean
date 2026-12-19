/-
  ZetaGap/Paper1/S4ScalingPerron.lean -- the Perron formula for the mollifier coefficients and
  𝒟 as a w-line integral of 𝒢 (paper 1, lines 1166-1170 and 1256-1260; milestone M6f; Opus
  helper, statements fixed by the prover).

  * `lineInt_perronKerS4_cpow`, `bcoef_eq_lineInt_kerS4`: b(n) = μ(n)(2πi)⁻¹∫_{(1)} K(w)n^{−w}dw,
    K = Σ_j p_j j!(log y)^{−j} y^w w^{−j−1} (`perronKerS4`), for P(0) = 0;
  * `calD_Dser_eq_lineInt`: for 6/5 ≤ Re s ≤ 3/2, 𝒟(s) = (2πi)⁻¹∫_{(1)} K(w) 𝒢_a(s,w) dw for a
    coefficient a of growth n^{1/20} (absolute convergence, Fubini, the terms kl > y vanish);
  * `exists_norm_a1_le`, `exists_norm_a2_le`.
  The name `bcoef_eq_lineInt` is taken by S5BMellin (a different statement).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingDefs
import ZetaGap.Paper1.S5Perron

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-- log y = θ log q. -/
private theorem log_ylen {θ : ℝ} {q : ℕ} (hq : 2 ≤ q) : Real.log (ylen θ q) = θ * Lq q := by
  unfold ylen Lq
  rw [Real.log_rpow (by exact_mod_cast (show 0 < q by omega))]

private theorem ylen_pos (θ : ℝ) {q : ℕ} (hq : 2 ≤ q) : 0 < ylen θ q := by
  unfold ylen; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < q by omega)) θ

/-- e^{θLw} n^{−w} = (y/n)^w. -/
private theorem exp_mul_cpow_eq {θ : ℝ} {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    Complex.exp (((θ * Lq q : ℝ) : ℂ) * w) * (n : ℂ) ^ (-w) =
      (((ylen θ q / n : ℝ)) : ℂ) ^ w := by
  have hy := ylen_pos θ hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 < ylen θ q / n := div_pos hy hn0
  have h1 : (((ylen θ q / n : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2, ← Complex.ofReal_log hx.le,
    ← Complex.natCast_log, Real.log_div hy.ne' hn0.ne', log_ylen hq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The pointwise expansion K(w) n^{−w} = Σ_j p_j j!(θL)^{−j} perronKer j (y/n) w. -/
theorem scPer_ker_mul_cpow {θ : ℝ} {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ) {n : ℕ}
    (hn : 1 ≤ n) (w : ℂ) :
    perronKerS4 θ (Lq q) P w * (n : ℂ) ^ (-w) =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        ((P.coeff j * (j.factorial : ℝ) / (θ * Lq q) ^ j : ℝ) : ℂ) *
          perronKer j (ylen θ q / n) w := by
  unfold perronKerS4 perronKer
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← exp_mul_cpow_eq hq hn w]
  push_cast
  ring

/-- K(1+it) n^{−1−it} is integrable in t (n ≥ 1, P(0) = 0). -/
theorem scPer_integrable_ker_mul_cpow {θ : ℝ} {q : ℕ} (hq : 2 ≤ q) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun t : ℝ => perronKerS4 θ (Lq q) P ((1 : ℝ) + t * I) *
      (n : ℂ) ^ (-(((1 : ℝ) : ℂ) + t * I))) := by
  have hx : 0 < ylen θ q / n := div_pos (ylen_pos θ hq) (by exact_mod_cast hn)
  simp_rw [scPer_ker_mul_cpow hq P hn]
  refine integrable_finsetSum _ fun j _ => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [← Polynomial.coeff_zero_eq_eval_zero] at hP0
    simp [hP0]
  · exact (integrable_perronKer hj one_pos hx).const_mul _

/-- The Perron formula for the mollifier coefficients (line 1170): for n ≥ 1,
    (2πi)⁻¹∫_{(1)} K(w) n^{−w} dw = P(log(y/n)/log y) for n ≤ y and 0 for n > y, where
    K = perronKerS4 θ L P is Σ_j p_j j!(log y)^{−j} y^w w^{−j−1}. -/
theorem lineInt_perronKerS4_cpow {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    lineInt (fun w => perronKerS4 θ (Lq q) P w * (n : ℂ) ^ (-w)) 1 =
      ((if (n : ℝ) ≤ ylen θ q then P.eval (Real.log (ylen θ q / n) / Real.log (ylen θ q))
        else 0 : ℝ) : ℂ) := by
  have hy := ylen_pos θ hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 < ylen θ q / n := div_pos hy hn0
  have hL : 0 < Lq q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hθL : θ * Lq q ≠ 0 := (mul_pos hθ hL).ne'
  have hc0 : P.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hP0
  set u := Real.log (ylen θ q / n) / Real.log (ylen θ q) with hu
  -- termwise
  have hterm : ∀ j ∈ Finset.range (P.natDegree + 1),
      ((P.coeff j * (j.factorial : ℝ) / (θ * Lq q) ^ j : ℝ) : ℂ) *
        lineInt (perronKer j (ylen θ q / n)) 1 =
      ((if (n : ℝ) ≤ ylen θ q then P.coeff j * u ^ j else 0 : ℝ) : ℂ) := by
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hc0]
    rw [perron_lineInt hj one_pos hx]
    by_cases h1 : 1 < ylen θ q / n
    · have hle : (n : ℝ) ≤ ylen θ q := by
        rw [lt_div_iff₀ hn0, one_mul] at h1; exact h1.le
      rw [ite_eq_left h1, ite_eq_left hle, hu, log_ylen hq]
      have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
      rw [← Complex.ofReal_mul]
      congr 1
      rw [div_pow]
      field_simp
    · rw [ite_eq_right h1]
      by_cases hle : (n : ℝ) ≤ ylen θ q
      · have heq : ylen θ q / n = 1 := by
          rw [not_lt, div_le_one hn0] at h1
          rw [div_eq_one_iff_eq hn0.ne']; linarith
        rw [ite_eq_left hle, hu, heq, Real.log_one, zero_div, zero_pow hj.ne']
        simp
      · rw [ite_eq_right hle]; simp
  -- the integral of the finite sum
  have hint : ∀ j ∈ Finset.range (P.natDegree + 1), Integrable (fun t : ℝ =>
      ((P.coeff j * (j.factorial : ℝ) / (θ * Lq q) ^ j : ℝ) : ℂ) *
        perronKer j (ylen θ q / n) ((1 : ℝ) + t * I)) := by
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hc0]
    · exact (integrable_perronKer hj one_pos hx).const_mul _
  calc lineInt (fun w => perronKerS4 θ (Lq q) P w * (n : ℂ) ^ (-w)) 1
      = ∑ j ∈ Finset.range (P.natDegree + 1),
          ((P.coeff j * (j.factorial : ℝ) / (θ * Lq q) ^ j : ℝ) : ℂ) *
            lineInt (perronKer j (ylen θ q / n)) 1 := by
        unfold lineInt
        simp_rw [scPer_ker_mul_cpow hq P hn]
        rw [integral_finsetSum _ hint, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]; ring
    _ = ∑ j ∈ Finset.range (P.natDegree + 1),
          ((if (n : ℝ) ≤ ylen θ q then P.coeff j * u ^ j else 0 : ℝ) : ℂ) :=
        Finset.sum_congr rfl hterm
    _ = _ := by
        rw [Polynomial.eval_eq_sum_range]
        split_ifs <;> simp

/-- Hence b(n) = μ(n) (2πi)⁻¹∫_{(1)} K(w) n^{−w} dw for n ≥ 1. -/
theorem bcoef_eq_lineInt_kerS4 {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    ((bcoef θ P q n : ℝ) : ℂ) = ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
      lineInt (fun w => perronKerS4 θ (Lq q) P w * (n : ℂ) ^ (-w)) 1 := by
  rw [lineInt_perronKerS4_cpow hθ hq hP0 hn]
  unfold bcoef
  split_ifs <;> push_cast <;> ring


/-! ## 𝒟 as a w-line integral of 𝒢 -/

/-- The (k,l)-coefficient of 𝒢_a with the w-dependence (kl)^{−w} removed. -/
private noncomputable def gCo (a : ℕ → ℂ) (q : ℕ) (s : ℂ) (p : ℕ × ℕ) : ℂ :=
  if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Squarefree p.1 ∧ Squarefree p.2 ∧ Nat.Coprime p.1 p.2 then
    ((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * (p.1 : ℂ) ^ (s - 1) /
      ((Nat.totient p.1 : ℕ) : ℂ) * (p.2 : ℂ) ^ (-1 : ℂ) * Dser a p.2 (p.1 * q) s
  else 0

private theorem gfeu_term_eq (a : ℕ → ℂ) (q : ℕ) (s w : ℂ) (k l : ℕ) :
    (if 1 ≤ k ∧ 1 ≤ l ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l then
      ((ArithmeticFunction.moebius l : ℤ) : ℂ) * (k : ℂ) ^ (s - 1 - w) /
        ((Nat.totient k : ℕ) : ℂ) * (l : ℂ) ^ (-1 - w) * Dser a l (k * q) s
    else 0) = gCo a q s (k, l) * (((k * l : ℕ) : ℂ)) ^ (-w) := by
  unfold gCo
  dsimp only
  split_ifs with h
  · have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hl : (l : ℂ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    rw [show s - 1 - w = (s - 1) + (-w) by ring, Complex.cpow_add _ _ hk,
      show (-1 - w) = (-1 : ℂ) + (-w) by ring, Complex.cpow_add _ _ hl, Nat.cast_mul,
      Complex.natCast_mul_cpow]
    ring
  · simp

private theorem coef_nonneg {a : ℕ → ℂ} {C : ℝ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ (1 / 20 : ℝ)) : 0 ≤ C := by
  have := ha 1
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at this
  exact (norm_nonneg _).trans this

/-- |D(s;l,k')| ≤ C l^{1/20} Σ_m m^{−23/20} for Re s ≥ 6/5. -/
private theorem norm_Dser_le {a : ℕ → ℂ} {C : ℝ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ (1 / 20 : ℝ)) {s : ℂ} (hs1 : 6 / 5 ≤ s.re)
    (l k' : ℕ) :
    ‖Dser a l k' s‖ ≤ C * (l : ℝ) ^ (1 / 20 : ℝ) * ∑' m : ℕ, (m : ℝ) ^ (-(23 / 20) : ℝ) := by
  have hC := coef_nonneg ha
  have hZ : Summable (fun m : ℕ => (m : ℝ) ^ (-(23 / 20) : ℝ)) :=
    Real.summable_nat_rpow.2 (by norm_num)
  unfold Dser
  refine tsum_of_norm_bounded (hZ.hasSum.mul_left (C * (l : ℝ) ^ (1 / 20 : ℝ))) fun m => ?_
  split_ifs with h
  · have hm : 0 < m := Nat.pos_of_ne_zero h.1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [norm_mul, norm_natCast_cpow_of_pos hm]
    have h1 := ha (l * m)
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h1
    have h2 : (m : ℝ) ^ (-s).re ≤ (m : ℝ) ^ (-(6 / 5) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by simp; linarith)
    calc ‖a (l * m)‖ * (m : ℝ) ^ (-s).re
        ≤ (C * ((l : ℝ) ^ (1 / 20 : ℝ) * (m : ℝ) ^ (1 / 20 : ℝ))) * (m : ℝ) ^ (-(6 / 5) : ℝ) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = C * (l : ℝ) ^ (1 / 20 : ℝ) *
            ((m : ℝ) ^ (1 / 20 : ℝ) * (m : ℝ) ^ (-(6 / 5) : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hm0]; norm_num
  · rw [norm_zero]; positivity

/-- The majorant: |gCo(k,l)| (kl)^{−1} ≤ B k^{−5/4} · C Z l^{−39/20}. -/
private theorem norm_gCo_le {a : ℕ → ℂ} {C : ℝ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ (1 / 20 : ℝ)) {s : ℂ} (hs1 : 6 / 5 ≤ s.re)
    (hs2 : s.re ≤ 3 / 2) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k : ℕ, 1 ≤ k → ((Nat.totient k : ℕ) : ℝ)⁻¹ ≤ B * (k : ℝ) ^ ((1 / 4 : ℝ) - 1))
    (q : ℕ) (p : ℕ × ℕ) :
    ‖gCo a q s p‖ * (((p.1 * p.2 : ℕ) : ℝ)) ^ (-1 : ℝ) ≤
      (B * (p.1 : ℝ) ^ (-(5 / 4) : ℝ)) *
        (C * (∑' m : ℕ, (m : ℝ) ^ (-(23 / 20) : ℝ)) * (p.2 : ℝ) ^ (-(39 / 20) : ℝ)) := by
  have hC := coef_nonneg ha
  set Z := ∑' m : ℕ, (m : ℝ) ^ (-(23 / 20) : ℝ) with hZdef
  have hZ0 : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  obtain ⟨k, l⟩ := p
  unfold gCo
  dsimp only
  split_ifs with h
  swap
  · rw [norm_zero, zero_mul]; positivity
  obtain ⟨hk, hl, hsk, hsl, _⟩ := h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hmu : ‖((ArithmeticFunction.moebius l : ℤ) : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsl
  rw [norm_mul, norm_mul, norm_div, norm_mul, hmu, norm_natCast_cpow_of_pos hk,
    norm_natCast_cpow_of_pos hl, Complex.norm_natCast, Nat.cast_mul,
    Real.mul_rpow hk0.le hl0.le]
  have hre1 : (s - 1).re = s.re - 1 := by simp
  have hre2 : (-1 : ℂ).re = -1 := by simp
  rw [hre1, hre2, one_mul, div_eq_mul_inv]
  have hD := norm_Dser_le ha hs1 l (k * q)
  rw [← hZdef] at hD
  calc (k : ℝ) ^ (s.re - 1) * ((Nat.totient k : ℕ) : ℝ)⁻¹ * (l : ℝ) ^ (-1 : ℝ) *
        ‖Dser a l (k * q) s‖ * ((k : ℝ) ^ (-1 : ℝ) * (l : ℝ) ^ (-1 : ℝ))
      ≤ (k : ℝ) ^ (s.re - 1) * (B * (k : ℝ) ^ ((1 / 4 : ℝ) - 1)) * (l : ℝ) ^ (-1 : ℝ) *
        (C * (l : ℝ) ^ (1 / 20 : ℝ) * Z) * ((k : ℝ) ^ (-1 : ℝ) * (l : ℝ) ^ (-1 : ℝ)) := by
        gcongr
        exact hB k hk
    _ = B * ((k : ℝ) ^ (s.re - 1) * (k : ℝ) ^ ((1 / 4 : ℝ) - 1) * (k : ℝ) ^ (-1 : ℝ)) *
        (C * Z * ((l : ℝ) ^ (-1 : ℝ) * (l : ℝ) ^ (1 / 20 : ℝ) * (l : ℝ) ^ (-1 : ℝ))) := by ring
    _ = B * (k : ℝ) ^ (s.re - 1 + ((1 / 4 : ℝ) - 1) + (-1 : ℝ)) *
        (C * Z * (l : ℝ) ^ ((-1 : ℝ) + 1 / 20 + (-1 : ℝ))) := by
        rw [Real.rpow_add hk0, Real.rpow_add hk0, Real.rpow_add hl0, Real.rpow_add hl0]
    _ ≤ _ := by
        have e : ((-1 : ℝ) + 1 / 20 + (-1 : ℝ)) = -(39 / 20) := by norm_num
        rw [e]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)) hB0) (by positivity)

/-- The norm of a (kl)-term on the line Re w = 1. -/
private theorem norm_gCo_line (a : ℕ → ℂ) (q : ℕ) (s : ℂ) (t : ℝ) (p : ℕ × ℕ) :
    ‖gCo a q s p * ((p.1 * p.2 : ℕ) : ℂ) ^ (-(((1 : ℝ) : ℂ) + t * I))‖ =
      ‖gCo a q s p‖ * ((p.1 * p.2 : ℕ) : ℝ) ^ (-1 : ℝ) := by
  by_cases hp : 1 ≤ p.1 * p.2
  · rw [norm_mul, norm_natCast_cpow_of_pos (by omega)]
    congr 2
    simp
  · have h0 : gCo a q s p = 0 := by
      unfold gCo
      rw [ite_eq_right]
      rintro ⟨h1, h2, -⟩
      exact hp (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    simp [h0]

/-- The (k,l)-term of the w-integral, after the Perron formula. -/
private theorem gCo_mul_lineInt {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (a : ℕ → ℂ) (s : ℂ) (k l : ℕ) :
    gCo a q s (k, l) *
        lineInt (fun w => perronKerS4 θ (Lq q) P w * ((k * l : ℕ) : ℂ) ^ (-w)) 1 =
      if (k, l) ∈ Finset.Icc 1 ⌊ylen θ q⌋₊ ×ˢ Finset.Icc 1 ⌊ylen θ q⌋₊ then
        (if k * l ≤ ⌊ylen θ q⌋₊ ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l then
          (bcoef θ P q (k * l) : ℂ) * ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
            (k : ℂ) ^ (s - 1) / ((l : ℂ) * ((Nat.totient k : ℕ) : ℂ)) * Dser a l (k * q) s
        else 0)
      else 0 := by
  have hy0 : 0 ≤ ylen θ q := (ylen_pos θ hq).le
  unfold gCo
  dsimp only
  by_cases h : 1 ≤ k ∧ 1 ≤ l ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l
  swap
  · rw [ite_eq_right h, zero_mul]
    split_ifs with h1 h2
    · exfalso; apply h
      simp only [Finset.mem_product, Finset.mem_Icc] at h1
      exact ⟨h1.1.1, h1.2.1, h2.2⟩
    · rfl
    · rfl
  rw [ite_eq_left h]
  obtain ⟨hk, hl, hsk, hsl, hcop⟩ := h
  have hkl : 1 ≤ k * l := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hL := lineInt_perronKerS4_cpow hθ hq hP0 hkl
  by_cases hle : ((k * l : ℕ) : ℝ) ≤ ylen θ q
  · have hY : k * l ≤ ⌊ylen θ q⌋₊ := (Nat.le_floor_iff hy0).2 hle
    have hkY : k ≤ ⌊ylen θ q⌋₊ := le_trans (Nat.le_mul_of_pos_right k (by omega)) hY
    have hlY : l ≤ ⌊ylen θ q⌋₊ := le_trans (Nat.le_mul_of_pos_left l (by omega)) hY
    have hmem : (k, l) ∈ Finset.Icc 1 ⌊ylen θ q⌋₊ ×ˢ Finset.Icc 1 ⌊ylen θ q⌋₊ := by
      simp only [Finset.mem_product, Finset.mem_Icc]; exact ⟨⟨hk, hkY⟩, hl, hlY⟩
    rw [ite_eq_left hmem, ite_eq_left ⟨hY, hsk, hsl, hcop⟩, bcoef_eq_lineInt_kerS4 hθ hq hP0 hkl]
    have hmul : ArithmeticFunction.moebius (k * l) =
        ArithmeticFunction.moebius k * ArithmeticFunction.moebius l :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    have hsq : ArithmeticFunction.moebius k ^ 2 = 1 :=
      ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsk
    have hsqC : ((ArithmeticFunction.moebius k : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
    have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    rw [hmul, Complex.cpow_neg_one]
    generalize lineInt (fun w => perronKerS4 θ (Lq q) P w * ((k * l : ℕ) : ℂ) ^ (-w)) 1 = L
    push_cast
    linear_combination (-(((ArithmeticFunction.moebius l : ℤ) : ℂ) * (k : ℂ) ^ (s - 1) /
      ((Nat.totient k : ℕ) : ℂ) * (l : ℂ)⁻¹ * Dser a l (k * q) s * L)) * hsqC
  · rw [hL, ite_eq_right hle]
    simp only [Complex.ofReal_zero, mul_zero]
    split_ifs with h1 h2
    · exfalso; apply hle
      exact le_trans (by exact_mod_cast h2.1) (Nat.floor_le hy0)
    · rfl
    · rfl

/-- **𝒟 as a w-line integral of 𝒢** (lines 1256-1260, the step "Perron formula for b and absolute
    convergence"), for a general coefficient a of polynomial growth n^{1/20}: for
    6/5 ≤ Re s ≤ 3/2,
      𝒟(s) = (2πi)⁻¹∫_{(1)} K(w) 𝒢_a(s,w) dw. -/
theorem calD_Dser_eq_lineInt {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {a : ℕ → ℂ} {C : ℝ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ (1 / 20 : ℝ)) {s : ℂ} (hs1 : 6 / 5 ≤ s.re)
    (hs2 : s.re ≤ 3 / 2) :
    calD θ P q (Dser a) s = lineInt (fun w => perronKerS4 θ (Lq q) P w * GfEu a q s w) 1 := by
  have hq2 := hq.two_le
  obtain ⟨B, hB1, hB⟩ := exists_totient_inv_le (δ := 1 / 4) (by norm_num)
  have hC := coef_nonneg ha
  set Z := ∑' m : ℕ, (m : ℝ) ^ (-(23 / 20) : ℝ) with hZdef
  have hZ0 : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  set M : ℕ × ℕ → ℝ := fun p =>
    (B * (p.1 : ℝ) ^ (-(5 / 4) : ℝ)) * (C * Z * (p.2 : ℝ) ^ (-(39 / 20) : ℝ)) with hMdef
  have hM : Summable M :=
    Summable.mul_of_nonneg (f := fun k : ℕ => B * (k : ℝ) ^ (-(5 / 4) : ℝ))
      (g := fun l : ℕ => C * Z * (l : ℝ) ^ (-(39 / 20) : ℝ))
      ((Real.summable_nat_rpow.2 (by norm_num)).mul_left B)
      ((Real.summable_nat_rpow.2 (by norm_num)).mul_left (C * Z))
      (fun k => by positivity) (fun l => by positivity)
  have hGM : ∀ p, ‖gCo a q s p‖ * (((p.1 * p.2 : ℕ) : ℝ)) ^ (-1 : ℝ) ≤ M p :=
    fun p => norm_gCo_le ha hs1 hs2 (by linarith) hB q p
  have hsum : ∀ t : ℝ, Summable (fun p : ℕ × ℕ =>
      gCo a q s p * ((p.1 * p.2 : ℕ) : ℂ) ^ (-(((1 : ℝ) : ℂ) + t * I))) := fun t =>
    Summable.of_norm_bounded hM fun p => (norm_gCo_line a q s t p).le.trans (hGM p)
  have hG : ∀ t : ℝ, GfEu a q s (((1 : ℝ) : ℂ) + t * I) = ∑' p : ℕ × ℕ,
      gCo a q s p * ((p.1 * p.2 : ℕ) : ℂ) ^ (-(((1 : ℝ) : ℂ) + t * I)) := by
    intro t
    unfold GfEu
    simp_rw [gfeu_term_eq]
    exact ((hsum t).tsum_prod' fun k => (hsum t).prod_factor k).symm
  set K : ℝ → ℂ := fun t => perronKerS4 θ (Lq q) P (((1 : ℝ) : ℂ) + t * I) with hKdef
  set h : ℕ × ℕ → ℝ → ℂ := fun p t =>
    gCo a q s p * (K t * ((p.1 * p.2 : ℕ) : ℂ) ^ (-(((1 : ℝ) : ℂ) + t * I))) with hhdef
  have hint : ∀ p, Integrable (h p) := by
    intro p
    by_cases hp : 1 ≤ p.1 * p.2
    · exact (scPer_integrable_ker_mul_cpow hq2 hP0 hp).const_mul _
    · have h0 : gCo a q s p = 0 := by
        unfold gCo
        rw [ite_eq_right]
        rintro ⟨h1, h2, -⟩
        exact hp (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
      simp only [hhdef, h0, zero_mul]
      exact integrable_zero _ _ _
  have hnorm : ∀ p, ∫ t, ‖h p t‖ =
      (‖gCo a q s p‖ * ((p.1 * p.2 : ℕ) : ℝ) ^ (-1 : ℝ)) * ∫ t, ‖K t‖ := by
    intro p
    have : ∀ t, ‖h p t‖ = (‖gCo a q s p‖ * ((p.1 * p.2 : ℕ) : ℝ) ^ (-1 : ℝ)) * ‖K t‖ := by
      intro t
      rw [← norm_gCo_line a q s t p]
      simp only [hhdef, norm_mul]
      ring
    simp_rw [this]
    exact integral_const_mul _ _
  have hsumI : Summable (fun p => ∫ t, ‖h p t‖) := by
    simp_rw [hnorm]
    exact (hM.mul_right _).of_nonneg_of_le
      (fun p => mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
      (fun p => mul_le_mul_of_nonneg_right (hGM p) (integral_nonneg fun _ => norm_nonneg _))
  have hpt : ∀ t : ℝ, K t * GfEu a q s (((1 : ℝ) : ℂ) + t * I) = ∑' p, h p t := by
    intro t
    rw [hG t, ← tsum_mul_left]
    congr 1
    funext p
    simp only [hhdef]
    ring
  have hT : ∀ p : ℕ × ℕ, (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t, h p t =
      gCo a q s p * lineInt (fun w => perronKerS4 θ (Lq q) P w *
        ((p.1 * p.2 : ℕ) : ℂ) ^ (-w)) 1 := by
    intro p
    simp only [hhdef, hKdef, lineInt]
    rw [integral_const_mul]
    ring
  have hlhs : lineInt (fun w => perronKerS4 θ (Lq q) P w * GfEu a q s w) 1 =
      ∑' p : ℕ × ℕ, gCo a q s p * lineInt (fun w => perronKerS4 θ (Lq q) P w *
        ((p.1 * p.2 : ℕ) : ℂ) ^ (-w)) 1 := by
    have e1 : lineInt (fun w => perronKerS4 θ (Lq q) P w * GfEu a q s w) 1 =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t, ∑' p, h p t := by
      unfold lineInt
      congr 1
      exact integral_congr_ae (Eventually.of_forall hpt)
    rw [e1, ← integral_tsum_of_summable_integral_norm hint hsumI, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [← hT p]
  rw [hlhs]
  have hS : ∀ p ∉ Finset.Icc 1 ⌊ylen θ q⌋₊ ×ˢ Finset.Icc 1 ⌊ylen θ q⌋₊,
      gCo a q s p * lineInt (fun w => perronKerS4 θ (Lq q) P w *
        ((p.1 * p.2 : ℕ) : ℂ) ^ (-w)) 1 = 0 := by
    rintro ⟨k, l⟩ hp
    exact (gCo_mul_lineInt hθ hq2 hP0 a s k l).trans (ite_eq_right hp)
  rw [tsum_eq_sum hS, Finset.sum_product]
  unfold calD
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
  exact ((gCo_mul_lineInt hθ hq2 hP0 a s k l).trans
    (ite_eq_left (Finset.mem_product.2 ⟨hk, hl⟩))).symm


/-- (log n)^k ≤ ε^{−k} n^{εk}, from log n ≤ ε⁻¹ n^ε. -/
private theorem log_nat_pow_le (n : ℕ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Real.log n ^ k ≤ (1 / ε) ^ k * (n : ℝ) ^ (ε * k) := by
  have h0 := Real.log_natCast_nonneg n
  have h1 : Real.log n ≤ (1 / ε) * (n : ℝ) ^ ε := by
    have := Real.log_le_rpow_div (Nat.cast_nonneg n) hε
    rw [div_eq_mul_inv] at this; rw [one_div]; linarith
  calc Real.log n ^ k ≤ ((1 / ε) * (n : ℝ) ^ ε) ^ k := pow_le_pow_left₀ h0 h1 k
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε), ← Real.rpow_mul (Nat.cast_nonneg n)]

/-- The growth bounds of the two coefficients. -/
theorem exists_norm_a1_le : ∃ C : ℝ, ∀ n : ℕ, ‖cplxAF a1 n‖ ≤ C * (n : ℝ) ^ (1 / 20 : ℝ) := by
  refine ⟨(1 / (1 / 40 : ℝ)) ^ 2, fun n => ?_⟩
  unfold cplxAF
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (abs_a1_le n).trans ((log_nat_pow_le n 2 (ε := 1 / 40) (by norm_num)).trans
    (le_of_eq ?_))
  norm_num

/-- τ₃(n) ≤ τ(n)². -/
private theorem tau3_le_sq (n : ℕ) : (tau3 n : ℝ) ≤ (n.divisors.card : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tau3]
  have : tau3 n ≤ n.divisors.card ^ 2 := by
    unfold tau3
    calc ∑ d ∈ n.divisors, d.divisors.card ≤ ∑ d ∈ n.divisors, n.divisors.card :=
          Finset.sum_le_sum fun d hd => Finset.card_le_card
            (Nat.divisors_subset_of_dvd hn.ne' (Nat.mem_divisors.1 hd).1)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, sq]
  exact_mod_cast this

/-- The growth bounds of the two coefficients (a₂). -/
theorem exists_norm_a2_le (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, ‖cplxAF (a2 θ P q) n‖ ≤ C * (n : ℝ) ^ (1 / 20 : ℝ) := by
  obtain ⟨D, hD1, hD⟩ := exists_card_divisors_le (1 / 80) (by norm_num)
  refine ⟨Pbound P * D ^ 2 * (1 / (1 / 120 : ℝ)) ^ 3, fun n => ?_⟩
  unfold cplxAF
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  refine (abs_a2_le θ P q n).trans ?_
  have hP := Pbound_nonneg P
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (tau3 n : ℝ) ≤ D ^ 2 * (n : ℝ) ^ (1 / 40 : ℝ) := by
    refine (tau3_le_sq n).trans ?_
    calc (n.divisors.card : ℝ) ^ 2 ≤ (D * (n : ℝ) ^ (1 / 80 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hD n hn) 2
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 80 : ℝ)), ← Real.rpow_mul hn0]
        norm_num
  have hl := log_nat_pow_le n 3 (ε := 1 / 120) (by norm_num)
  have hl' : Real.log n ^ 3 ≤ (1 / (1 / 120 : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 40 : ℝ) :=
    hl.trans (le_of_eq (by norm_num))
  calc Pbound P * (tau3 n : ℝ) * Real.log n ^ 3
      ≤ Pbound P * (D ^ 2 * (n : ℝ) ^ (1 / 40 : ℝ)) *
          ((1 / (1 / 120 : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 40 : ℝ)) := by
        gcongr
    _ = Pbound P * D ^ 2 * (1 / (1 / 120 : ℝ)) ^ 3 *
          ((n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ)) := by ring
    _ = _ := by
        rw [← Real.rpow_add' hn0 (by norm_num)]; norm_num


end ZetaGap.Paper1
