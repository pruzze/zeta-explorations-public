/-
  ZetaGap/Paper1/S5LPartial.lean -- L(1/2+it,χ) and L'(1/2+it,χ) by partial summation
  (milestone M5e), the analytic input of Lemma lem:trivial for |t| > q (lines 1808-1813 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`):

      "For |t| > q, partial summation with |Σ_{n≤u} χ(n)| ≤ q, with the sum split at
       n = q(1+|t|), gives L^{(j)}(1/2+it,χ) ≪ (q(1+|t|))^{1/2}(log q(1+|t|))^j for j ≤ 1."

  Contents (χ a non-principal character mod q, Mathlib's `LFunction`):
  * `LFunction_eq_head_add_tail_lp`: for Re s > 0 and N ∈ ℕ,
        L(s,χ) = Σ_{n=1}^{N} χ(n) n^{−s} + s ∫_1^∞ A_N(t) t^{−s−1} dt,
    A_N(t) = Σ_{N < k ≤ t} χ(k), |A_N| ≤ 2q, A_N = 0 on t < N+1. Proved for Re s > 1 by
    Mathlib's Abel summation (`LSeries_eq_mul_integral'`) applied to the tail coefficients,
    and continued to Re s > 0 by the identity theorem (the integral is a Mellin transform,
    `mellin_differentiableAt_of_isBigO_rpow`), as in the vendored `Zeta23.ThmE.LGrowth`;
  * `sum_rpow_neg_le_lp`: Σ_{n=1}^{N} n^{−σ} ≤ N^{1−σ}/(1−σ) for 0 < σ < 1 (Bernoulli);
  * `norm_LFunction_le_split_lp`: ‖L(s,χ)‖ ≤ N^{1−σ}/(1−σ) + ‖s‖·2q N^{−σ}/σ, 0 < σ < 1, N ≥ 1;
  * **`norm_LFunction_half_le_lp`**: ‖L(1/2+it,χ)‖ ≤ 50 (q(1+|t|))^{1/2};
  * **`norm_deriv_LFunction_half_le_lp`**: ‖L'(1/2+it,χ)‖ ≤ 50 (q(1+|t|))^{1/2}(4 + log(2q(1+|t|)))
    (N = ⌈q(1+|t|)⌉, and Cauchy's estimate on the circle of radius 1/(4 + log N) around
    1/2+it, on which N^{±r} ≤ e).
  All unconditional.
-/
import ZetaGap.Paper1.DerivBound

open Complex Set MeasureTheory Filter Topology DirichletCharacter

namespace ZetaGap.Paper1

section Tail

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The tail coefficients n ↦ χ(n)·1_{n > N}. -/
noncomputable def tailCoef_lp (χ : DirichletCharacter ℂ q) (N n : ℕ) : ℂ :=
  if N < n then χ (n : ZMod q) else 0

omit [NeZero q] in
theorem sum_tailCoef_lp (χ : DirichletCharacter ℂ q) (N n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, tailCoef_lp χ N k =
      ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) - ∑ k ∈ Finset.Icc 1 (min n N), χ (k : ZMod q) := by
  unfold tailCoef_lp
  rw [← Finset.sum_filter, eq_sub_iff_add_eq,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => N < k)]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_Icc, Finset.mem_filter, not_lt]
  omega

theorem norm_sum_tailCoef_le_lp (hχ : χ ≠ 1) (N n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, tailCoef_lp χ N k‖ ≤ 2 * q := by
  rw [sum_tailCoef_lp]
  refine (norm_sub_le _ _).trans ?_
  have h1 := Zeta23.ThmE.norm_sum_Icc_le hχ n
  have h2 := Zeta23.ThmE.norm_sum_Icc_le hχ (min n N)
  linarith

omit [NeZero q] in
theorem sum_tailCoef_eq_zero_lp {N n : ℕ} (hn : n ≤ N) :
    ∑ k ∈ Finset.Icc 1 n, tailCoef_lp χ N k = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  have : k ≤ N := (Finset.mem_Icc.mp hk).2.trans hn
  simp [tailCoef_lp, not_lt.mpr this]

/-- The kernel t ↦ 1_{t > 1} A_N(t), A_N(t) = Σ_{1 ≤ k ≤ t} χ(k)1_{k > N}. -/
noncomputable def tailKernel_lp (χ : DirichletCharacter ℂ q) (N : ℕ) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, tailCoef_lp χ N k

theorem norm_tailKernel_le_lp (hχ : χ ≠ 1) (N : ℕ) (t : ℝ) : ‖tailKernel_lp χ N t‖ ≤ 2 * q := by
  unfold tailKernel_lp
  by_cases ht : t ∈ Set.Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem ht]; exact norm_sum_tailCoef_le_lp hχ N _
  · rw [Set.indicator_of_notMem ht, norm_zero]; positivity

omit [NeZero q] in
theorem measurable_tailKernel_lp (N : ℕ) : Measurable (tailKernel_lp χ N) := by
  unfold tailKernel_lp
  refine Measurable.indicator ?_ measurableSet_Ioi
  exact (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, tailCoef_lp χ N k)).comp
    Nat.measurable_floor

theorem locallyIntegrable_tailKernel_lp (hχ : χ ≠ 1) (N : ℕ) : LocallyIntegrable (tailKernel_lp χ N) := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  refine Measure.integrableOn_of_bounded (M := 2 * (q : ℝ)) hK.measure_lt_top.ne
    (measurable_tailKernel_lp N).aestronglyMeasurable ?_
  exact Eventually.of_forall (fun t => norm_tailKernel_le_lp hχ N t)

omit [NeZero q] in
theorem mellin_tailKernel_lp (N : ℕ) (s : ℂ) :
    mellin (tailKernel_lp χ N) (-s)
      = ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, tailCoef_lp χ N k) * (t : ℂ) ^ (-(s + 1)) := by
  unfold mellin
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • tailKernel_lp χ N t
      = (Set.Ioi (1 : ℝ)).indicator
          (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, tailCoef_lp χ N k) * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    unfold tailKernel_lp
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
      congr 2; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [hpt]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi]
  norm_num

theorem differentiableAt_mellin_tailKernel_lp (hχ : χ ≠ 1) (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => mellin (tailKernel_lp χ N) (-z)) s := by
  have htop : tailKernel_lp χ N =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound (2 * (q : ℝ))
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [neg_zero, Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one]
    exact norm_tailKernel_le_lp hχ N t
  have hbot : tailKernel_lp χ N =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-(s.re + 1)))) := by
    have hev : tailKernel_lp χ N =ᶠ[𝓝[>] 0] (fun _ => (0 : ℂ)) := by
      have : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [this] with t ht
      unfold tailKernel_lp
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_Ioi, not_lt]
      exact le_of_lt ht
    exact (Asymptotics.isBigO_zero _ _).congr' hev.symm EventuallyEq.rfl
  have h := mellin_differentiableAt_of_isBigO_rpow (E := ℂ) (a := 0) (b := -(s.re + 1))
    (f := tailKernel_lp χ N) (s := -s) ((locallyIntegrable_tailKernel_lp hχ N).locallyIntegrableOn _)
    htop (by simpa using hs) hbot (by simp)
  exact h.comp s differentiableAt_id.neg

/-- The head Σ_{n=1}^{N} χ(n) n^{−s} is entire. -/
theorem differentiable_head_lp (χ : DirichletCharacter ℂ q) (N : ℕ) :
    Differentiable ℂ (fun s : ℂ => ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (n : ℂ) ^ (-s)) := by
  intro s
  refine DifferentiableAt.fun_sum fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (show n ≠ 0 by omega)
  exact (differentiableAt_id.neg.const_cpow (Or.inl hn0)).const_mul _

/-- **L(s,χ) = head + tail** on Re s > 0: for χ ≠ 1, N ∈ ℕ and Re s > 0,
    L(s,χ) = Σ_{n=1}^{N} χ(n)n^{−s} + s ∫_1^∞ A_N(t) t^{−(s+1)} dt. -/
theorem LFunction_eq_head_add_tail_lp (hχ : χ ≠ 1) (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    LFunction χ s = ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (n : ℂ) ^ (-s) +
      s * ∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, tailCoef_lp χ N k) * (t : ℂ) ^ (-(s + 1)) := by
  set G : ℂ → ℂ := fun z => ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (n : ℂ) ^ (-z) +
      z * mellin (tailKernel_lp χ N) (-z) with hG
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG_an : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    exact ((differentiable_head_lp χ N z).add (differentiableAt_id.mul
      (differentiableAt_mellin_tailKernel_lp hχ N hz))).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ (LFunction χ) {z : ℂ | 0 < z.re} :=
    ((differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have heq : ∀ z : ℂ, 1 < z.re → LFunction χ z = G z := by
    intro z hz
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖tailCoef_lp χ N k‖) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards with n
      rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
        Real.norm_of_nonneg (Nat.cast_nonneg n)]
      calc ∑ k ∈ Finset.Icc 1 n, ‖tailCoef_lp χ N k‖ ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            unfold tailCoef_lp
            split_ifs
            · exact χ.norm_le_one _
            · simp
        _ = n := by simp
    have hbd : ∀ n : ℕ, n ≠ 0 → ‖χ (n : ZMod q)‖ ≤ 1 := fun n _ => χ.norm_le_one _
    have hbdt : ∀ n : ℕ, n ≠ 0 → ‖tailCoef_lp χ N n‖ ≤ 1 := by
      intro n _; unfold tailCoef_lp; split_ifs
      · exact χ.norm_le_one _
      · simp
    have hS1 : LSeriesSummable (fun n : ℕ => χ (n : ZMod q)) z :=
      LSeriesSummable_of_bounded_of_one_lt_re hbd hz
    have hS2 : LSeriesSummable (tailCoef_lp χ N) z :=
      LSeriesSummable_of_bounded_of_one_lt_re hbdt hz
    have htail : LSeries (tailCoef_lp χ N) z = z * mellin (tailKernel_lp χ N) (-z) := by
      rw [LSeries_eq_mul_integral' (tailCoef_lp χ N) zero_le_one hz hO, mellin_tailKernel_lp]
    have hhead : LSeries (fun n : ℕ => χ (n : ZMod q)) z - LSeries (tailCoef_lp χ N) z =
        ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (n : ℂ) ^ (-z) := by
      rw [← LSeries_sub hS1 hS2, LSeries]
      rw [tsum_eq_sum (s := Finset.Icc 1 N)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 := (Finset.mem_Icc.mp hn)
        rw [LSeries.term_of_ne_zero (by omega)]
        simp only [Pi.sub_apply, tailCoef_lp, ite_eq_right (not_lt.mpr hn1.2), sub_zero]
        rw [div_eq_mul_inv, cpow_neg]
      · intro n hn
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · rw [h0, LSeries.term_zero]
        · have hN : N < n := by
            by_contra h
            exact hn (Finset.mem_Icc.mpr ⟨hpos, not_lt.mp h⟩)
          rw [LSeries.term_of_ne_zero (by omega)]
          simp [tailCoef_lp, hN]
    rw [LFunction_eq_LSeries χ hz, hG]
    simp only
    rw [← htail, ← hhead]
    ring
  have hpre : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hev : LFunction χ =ᶠ[𝓝 2] G := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz using heq z hz
  have hEq := hL_an.eqOn_of_preconnected_of_eventuallyEq hG_an hpre h2 hev hs
  rw [hEq]
  simp only [hG, mellin_tailKernel_lp]

end Tail

/-! ## Bounds -/

/-- Σ_{n=1}^{N} n^{−σ} ≤ N^{1−σ}/(1−σ) for 0 < σ < 1 (Bernoulli's inequality
    (1 − 1/m)^{1−σ} ≤ 1 − (1−σ)/m). -/
theorem sum_rpow_neg_le_lp {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (1 - σ) / (1 - σ) := by
  have hp : 0 < 1 - σ := by linarith
  induction N with
  | zero => simp [Real.zero_rpow hp.ne']
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hB := rpow_one_add_le_one_add_mul_self (s := -1 / ((n : ℝ) + 1)) (p := 1 - σ)
      (by rw [neg_div, neg_le_neg_iff, div_le_one hn1]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      hp.le (by linarith)
    have h1s : (1 + -1 / ((n : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by field_simp; ring
    rw [h1s, Real.div_rpow (Nat.cast_nonneg n) hn1.le] at hB
    set A := ((n : ℝ) + 1) ^ (1 - σ) with hA
    have hApos : 0 < A := Real.rpow_pos_of_pos hn1 _
    have hpow : ((n : ℝ) + 1) ^ (-σ) = A / ((n : ℝ) + 1) := by
      rw [hA, ← Real.rpow_sub_one hn1.ne']; ring_nf
    rw [div_le_iff₀ hApos] at hB
    push_cast
    rw [hpow]
    have hnp : (n : ℝ) ^ (1 - σ) / (1 - σ) ≤ A / (1 - σ) - A / ((n : ℝ) + 1) := by
      rw [div_le_iff₀ hp]
      have : (A / (1 - σ) - A / ((n : ℝ) + 1)) * (1 - σ) = (1 + (1 - σ) * (-1 / ((n : ℝ) + 1))) * A := by
        field_simp; ring
      rw [this]; exact hB
    linarith

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- **The split bound**: for χ ≠ 1, N ≥ 1 and 0 < σ = Re s < 1,
    ‖L(s,χ)‖ ≤ N^{1−σ}/(1−σ) + ‖s‖ · 2q N^{−σ}/σ. -/
theorem norm_LFunction_le_split_lp (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs0 : 0 < s.re)
    (hs1 : s.re < 1) :
    ‖LFunction χ s‖ ≤ (N : ℝ) ^ (1 - s.re) / (1 - s.re) +
      ‖s‖ * (2 * q * (N : ℝ) ^ (-s.re) / s.re) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [LFunction_eq_head_add_tail_lp hχ N hs0]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => ?_).trans
      (sum_rpow_neg_le_lp hs0 hs1 N))
    have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn0, neg_re]
    calc ‖χ (n : ZMod q)‖ * (n : ℝ) ^ (-s.re) ≤ 1 * (n : ℝ) ^ (-s.re) := by
          gcongr; exact χ.norm_le_one _
      _ = (n : ℝ) ^ (-s.re) := one_mul _
  · rw [norm_mul]
    gcongr
    have hsub : Set.Ioi (N : ℝ) ⊆ Set.Ioi 1 := Set.Ioi_subset_Ioi (by exact_mod_cast hN)
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub]
    · have hmaj : IntegrableOn (fun t : ℝ => 2 * (q : ℝ) * t ^ (-(s.re + 1))) (Set.Ioi N) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hN0).const_mul _
      calc ‖∫ t in Set.Ioi (N : ℝ),
            (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, tailCoef_lp χ N k) * (t : ℂ) ^ (-(s + 1))‖
          ≤ ∫ t in Set.Ioi (N : ℝ), 2 * (q : ℝ) * t ^ (-(s.re + 1)) := by
            apply norm_integral_le_of_norm_le hmaj
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := lt_trans hN0 ht
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
            have hre : (-(s + 1)).re = -(s.re + 1) := by simp
            rw [hre]
            exact mul_le_mul_of_nonneg_right (norm_sum_tailCoef_le_lp hχ N _) (by positivity)
        _ = 2 * (q : ℝ) * ∫ t in Set.Ioi (N : ℝ), t ^ (-(s.re + 1)) := integral_const_mul _ _
        _ = 2 * q * (N : ℝ) ^ (-s.re) / s.re := by
            rw [integral_Ioi_rpow_of_lt (by linarith) hN0]
            have : -(s.re + 1) + 1 = -s.re := by ring
            rw [this]
            field_simp
    · intro t ht
      have htN : t ≤ N := not_lt.mp ht.2
      rw [sum_tailCoef_eq_zero_lp (Nat.floor_le_of_le htN), zero_mul]

/-- On 1/4 ≤ Re s ≤ 3/4: ‖L(s,χ)‖ ≤ 4N^{1−σ} + 8q‖s‖N^{−σ}. -/
theorem norm_LFunction_le_strip_lp (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs0 : 1 / 4 ≤ s.re)
    (hs1 : s.re ≤ 3 / 4) :
    ‖LFunction χ s‖ ≤ 4 * (N : ℝ) ^ (1 - s.re) + 8 * q * ‖s‖ * (N : ℝ) ^ (-s.re) := by
  refine (norm_LFunction_le_split_lp hχ hN (by linarith) (by linarith)).trans ?_
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ha : 0 ≤ (N : ℝ) ^ (1 - s.re) := by positivity
  have hb : 0 ≤ (N : ℝ) ^ (-s.re) := by positivity
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : (N : ℝ) ^ (1 - s.re) / (1 - s.re) ≤ 4 * (N : ℝ) ^ (1 - s.re) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 : ‖s‖ * (2 * q * (N : ℝ) ^ (-s.re) / s.re) ≤ 8 * q * ‖s‖ * (N : ℝ) ^ (-s.re) := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    have : 0 ≤ ‖s‖ * (2 * q * (N : ℝ) ^ (-s.re)) := by positivity
    nlinarith
  linarith


/-- Near the critical line: if q(1+|t|) ≤ N, ‖s − (1/2+it)‖ ≤ r ≤ 1/4 and N^r ≤ e, then
    ‖L(s,χ)‖ ≤ 12e N^{1/2}. -/
theorem norm_LFunction_near_half_le_lp (hχ : χ ≠ 1) (t : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (hXN : (q : ℝ) * (1 + |t|) ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (hNr : (N : ℝ) ^ r ≤ Real.exp 1) {s : ℂ} (hs : ‖s - (1 / 2 + t * I)‖ ≤ r) :
    ‖LFunction χ s‖ ≤ 12 * Real.exp 1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hre : |s.re - 1 / 2| ≤ r := by
    have := Complex.abs_re_le_norm (s - (1 / 2 + t * I))
    simp only [sub_re, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero] at this
    norm_num at this
    linarith
  have hre' := abs_le.mp hre
  have hs0 : 1 / 4 ≤ s.re := by linarith
  have hs1 : s.re ≤ 3 / 4 := by linarith
  have hnorm : ‖s‖ ≤ 1 + |t| := by
    have h1 : ‖(1 / 2 : ℂ) + t * I‖ ≤ 1 / 2 + |t| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    calc ‖s‖ = ‖(s - (1 / 2 + t * I)) + (1 / 2 + t * I)‖ := by ring_nf
      _ ≤ ‖s - (1 / 2 + t * I)‖ + ‖(1 / 2 : ℂ) + t * I‖ := norm_add_le _ _
      _ ≤ 1 + |t| := by linarith
  have hhalf : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = N := by
    rw [← Real.rpow_add hN0]; norm_num
  have hhpos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN0 _
  have hA : (N : ℝ) ^ (1 - s.re) ≤ Real.exp 1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc (N : ℝ) ^ (1 - s.re) ≤ (N : ℝ) ^ ((1 / 2 : ℝ) + r) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ r := Real.rpow_add hN0 _ _
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp 1 := by gcongr
      _ = _ := mul_comm _ _
  have hB : (N : ℝ) ^ (-s.re) ≤ Real.exp 1 * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    calc (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + r) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ r := Real.rpow_add hN0 _ _
      _ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp 1 := by gcongr
      _ = _ := by rw [Real.rpow_neg hN0.le, mul_comm]
  have hqs : (q : ℝ) * ‖s‖ ≤ N := by
    calc (q : ℝ) * ‖s‖ ≤ q * (1 + |t|) := by gcongr
      _ ≤ N := hXN
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  refine (norm_LFunction_le_strip_lp hχ hN hs0 hs1).trans ?_
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hC : 8 * q * ‖s‖ * (N : ℝ) ^ (-s.re) ≤ 8 * Real.exp 1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc 8 * q * ‖s‖ * (N : ℝ) ^ (-s.re) = 8 * ((q : ℝ) * ‖s‖) * (N : ℝ) ^ (-s.re) := by ring
      _ ≤ 8 * (N : ℝ) * (Real.exp 1 * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by gcongr
      _ = 8 * Real.exp 1 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) *
            ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [hhalf]; ring
      _ = 8 * Real.exp 1 * (N : ℝ) ^ (1 / 2 : ℝ) := by field_simp
  nlinarith

/-- N = ⌈q(1+|t|)⌉ satisfies 1 ≤ N, q(1+|t|) ≤ N ≤ 2q(1+|t|). -/
theorem ceil_bounds_lp (hq : 1 ≤ q) (t : ℝ) :
    1 ≤ ⌈(q : ℝ) * (1 + |t|)⌉₊ ∧ (q : ℝ) * (1 + |t|) ≤ ⌈(q : ℝ) * (1 + |t|)⌉₊ ∧
      (⌈(q : ℝ) * (1 + |t|)⌉₊ : ℝ) ≤ 2 * ((q : ℝ) * (1 + |t|)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hX : 1 ≤ (q : ℝ) * (1 + |t|) := by nlinarith [abs_nonneg t]
  refine ⟨?_, Nat.le_ceil _, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (by
      intro h; have := Nat.le_ceil ((q : ℝ) * (1 + |t|)); rw [h] at this; push_cast at this; linarith)
  · have := Nat.ceil_lt_add_one (show 0 ≤ (q : ℝ) * (1 + |t|) by linarith)
    linarith

/-- **L on the critical line** (lines 1808-1813, j = 0): for χ ≠ 1,
    ‖L(1/2+it,χ)‖ ≤ 50 (q(1+|t|))^{1/2}. -/
theorem norm_LFunction_half_le_lp (hχ : χ ≠ 1) (t : ℝ) :
    ‖LFunction χ (1 / 2 + t * I)‖ ≤ 50 * Real.sqrt ((q : ℝ) * (1 + |t|)) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  obtain ⟨hN, hXN, hN2⟩ := ceil_bounds_lp hq t
  set N := ⌈(q : ℝ) * (1 + |t|)⌉₊
  have h := norm_LFunction_near_half_le_lp hχ t hN hXN le_rfl (by norm_num)
    (by rw [Real.rpow_zero]; exact Real.one_le_exp zero_le_one) (s := 1 / 2 + t * I)
    (by simp)
  refine h.trans ?_
  rw [← Real.sqrt_eq_rpow]
  have hs : Real.sqrt N ≤ Real.sqrt 2 * Real.sqrt ((q : ℝ) * (1 + |t|)) := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hN2
  have he := Real.exp_one_lt_d9
  have h2 : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h0 : 0 ≤ Real.sqrt ((q : ℝ) * (1 + |t|)) := Real.sqrt_nonneg _
  have h0' : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  calc 12 * Real.exp 1 * Real.sqrt N ≤ 12 * Real.exp 1 * (Real.sqrt 2 * Real.sqrt ((q : ℝ) * (1 + |t|))) := by
        gcongr
    _ ≤ 50 * Real.sqrt ((q : ℝ) * (1 + |t|)) := by
        have : 12 * Real.exp 1 * Real.sqrt 2 ≤ 50 := by nlinarith [Real.exp_pos 1]
        nlinarith

/-- **L' on the critical line** (lines 1808-1813, j = 1): for χ ≠ 1,
    ‖L'(1/2+it,χ)‖ ≤ 50 (q(1+|t|))^{1/2} (4 + log(2q(1+|t|))). -/
theorem norm_deriv_LFunction_half_le_lp (hχ : χ ≠ 1) (t : ℝ) :
    ‖deriv (LFunction χ) (1 / 2 + t * I)‖ ≤
      50 * Real.sqrt ((q : ℝ) * (1 + |t|)) * (4 + Real.log (2 * ((q : ℝ) * (1 + |t|)))) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  obtain ⟨hN, hXN, hN2⟩ := ceil_bounds_lp hq t
  set N := ⌈(q : ℝ) * (1 + |t|)⌉₊
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  set r : ℝ := 1 / (4 + Real.log N) with hr
  have hr0 : 0 < r := by positivity
  have hr4 : r ≤ 1 / 4 := by
    rw [hr]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hNr : (N : ℝ) ^ r ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hN0]
    apply Real.exp_le_exp.mpr
    rw [hr, mul_one_div, div_le_one (by positivity)]
    linarith
  have hcirc : ∀ z ∈ Metric.sphere (1 / 2 + t * I : ℂ) r,
      ‖LFunction χ z‖ ≤ 12 * Real.exp 1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    exact norm_LFunction_near_half_le_lp hχ t hN hXN hr0.le hr4 hNr hz.le
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
    (differentiable_LFunction hχ).diffContOnCl hcirc
  refine hC.trans ?_
  rw [hr, div_div_eq_mul_div, div_one, ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt N ≤ Real.sqrt 2 * Real.sqrt ((q : ℝ) * (1 + |t|)) := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hN2
  have hlog : Real.log N ≤ Real.log (2 * ((q : ℝ) * (1 + |t|))) := Real.log_le_log hN0 hN2
  have he := Real.exp_one_lt_d9
  have h2 : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h0 : 0 ≤ Real.sqrt ((q : ℝ) * (1 + |t|)) := Real.sqrt_nonneg _
  have h0' : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hk : 12 * Real.exp 1 * Real.sqrt 2 ≤ 50 := by nlinarith [Real.exp_pos 1]
  calc 12 * Real.exp 1 * Real.sqrt N * (4 + Real.log N)
      ≤ 12 * Real.exp 1 * (Real.sqrt 2 * Real.sqrt ((q : ℝ) * (1 + |t|))) *
          (4 + Real.log (2 * ((q : ℝ) * (1 + |t|)))) := by gcongr
    _ ≤ 50 * Real.sqrt ((q : ℝ) * (1 + |t|)) * (4 + Real.log (2 * ((q : ℝ) * (1 + |t|)))) := by
        have hl : 0 ≤ 4 + Real.log (2 * ((q : ℝ) * (1 + |t|))) := by linarith
        have : 12 * Real.exp 1 * (Real.sqrt 2 * Real.sqrt ((q : ℝ) * (1 + |t|))) ≤
            50 * Real.sqrt ((q : ℝ) * (1 + |t|)) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hl

end ZetaGap.Paper1
