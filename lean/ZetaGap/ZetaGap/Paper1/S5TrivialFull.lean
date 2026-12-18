/-
  ZetaGap/Paper1/S5TrivialFull.lean -- Lemma lem:trivial of paper 1 in its full form
  (milestone M5e), lines 1792-1814 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:

      Assume the Riemann hypothesis. For |t| ≤ q, the sums over χ ≠ χ₀ of |LM(1/2+it,χ)|²
      and of |L'M(1/2+it,χ)|² are ≪ qL⁸ + (y q^{1/2+ε}(1+|t|)^{1/2+ε} + q^{3/4+ε})L²;
      for |t| > q they are ≪ q²(1+|t|)y²(log q|t|)².

  M5d proved the range |t| ≤ q for q with L ≥ 24 (`lemTrivial_small_t`, S5Trivial.lean).
  Here:
  * `lemTrivial_large_t` (no RH): the range |t| > q, from the partial-summation bounds
    ‖L(1/2+it,χ)‖ ≤ 50 (q(1+|t|))^{1/2} and ‖L'(1/2+it,χ)‖ ≤ 50 (q(1+|t|))^{1/2}
    (4 + log 2q(1+|t|)) (S5LPartial.lean), |M| ≤ Σ_{n≤y}|b(n)| ≤ Pabs·y, and at most q
    characters;
  * `lemTrivial_bounded_q`: for each q the two sums are continuous in t, hence bounded on
    |t| ≤ q ("for the finitely many q with L < 24 the sums are bounded on |t| ≤ q by
    continuity", line 1802);
  * **`lemTrivial`**: the lemma as stated in the paper, for all primes q and all real t.
-/
import ZetaGap.Paper1.S5Trivial
import ZetaGap.Paper1.S5LPartial

open Complex MeasureTheory Filter Topology Set DirichletCharacter Finset

namespace ZetaGap.Paper1

/-- Σ_{n ≤ y}|b(n)| ≤ Pabs·y for θ > 0, q ≥ 2. -/
theorem Mbd_le_Pabs_mul_ylen_trf {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ) :
    Mbd θ P q ≤ Pabs P * ylen θ q := by
  unfold Mbd
  have hy0 : 0 ≤ ylen θ q := by unfold ylen; positivity
  calc ∑ n ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, |bcoef θ P q n|
      ≤ ∑ n ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, Pabs P :=
        Finset.sum_le_sum fun n hn => abs_bcoef_le_Pabs hθ hq P (Finset.mem_Icc.mp hn).1
    _ = ⌊ylen θ q⌋₊ * Pabs P := by simp
    _ ≤ ylen θ q * Pabs P := by
        have hP : 0 ≤ Pabs P := (abs_nonneg _).trans (abs_bcoef_le_Pabs hθ hq P le_rfl)
        gcongr; exact Nat.floor_le hy0
    _ = Pabs P * ylen θ q := mul_comm _ _

/-- **Lemma lem:trivial, |t| > q** (lines 1795-1796, 1808-1813; unconditional): for θ > 0
    there is K with, for every prime q and |t| > q,
    Σ_{χ≠χ₀}|LM(1/2+it,χ)|² and Σ_{χ≠χ₀}|L'M(1/2+it,χ)|² ≤ K q²(1+|t|)y²(log q|t|)². -/
theorem lemTrivial_large_t {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) :
    ∃ K : ℝ, ∀ (q : ℕ) [NeZero q], q.Prime → ∀ t : ℝ, (q : ℝ) < |t| →
      (∑ χ ∈ nonprincipal q, ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
        K * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * Real.log (q * |t|) ^ 2)) ∧
      (∑ χ ∈ nonprincipal q,
          ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
        K * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * Real.log (q * |t|) ^ 2)) := by
  refine ⟨62500 * Pabs P ^ 2, fun q _ hq t ht => ?_⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have ht2 : 2 < |t| := by linarith
  set X : ℝ := (q : ℝ) * (1 + |t|) with hX
  have hX0 : 0 ≤ X := by positivity
  have hqt4 : 4 ≤ (q : ℝ) * |t| := by nlinarith
  set ℓ := Real.log (q * |t|) with hℓ
  have hlog4 : Real.log 4 ≤ ℓ := Real.log_le_log (by norm_num) hqt4
  have hl2 := Real.log_two_gt_d9
  have hlog4' : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hℓ1 : 1 ≤ ℓ := by linarith
  -- 4 + log 2X ≤ 5 ℓ
  have h2X : 2 * X ≤ ((q : ℝ) * |t|) ^ 2 := by
    have h1 : (q : ℝ) * |t| * 4 ≤ ((q : ℝ) * |t|) * ((q : ℝ) * |t|) :=
      mul_le_mul_of_nonneg_left hqt4 (by positivity)
    have h2 : (q : ℝ) ≤ (q : ℝ) * |t| := le_mul_of_one_le_right (by positivity) (by linarith)
    rw [hX]; nlinarith
  have hlog2X : Real.log (2 * X) ≤ 2 * ℓ := by
    have hpos : 0 < 2 * X := by positivity
    calc Real.log (2 * X) ≤ Real.log (((q : ℝ) * |t|) ^ 2) := Real.log_le_log hpos h2X
      _ = 2 * ℓ := by rw [Real.log_pow, hℓ]; norm_num
  have hlogX0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by nlinarith [abs_nonneg t])
  have h45 : 4 + Real.log (2 * X) ≤ 5 * ℓ := by linarith
  -- |M| ≤ Pabs y
  have hMb : ∀ χ : DirichletCharacter ℂ q, ‖M θ P q χ (1 / 2 + t * I)‖ ≤ Pabs P * ylen θ q :=
    fun χ => (norm_M_le θ P χ (by simp)).trans (Mbd_le_Pabs_mul_ylen_trf hθ hq2 P)
  have hPy : 0 ≤ Pabs P * ylen θ q := (norm_nonneg _).trans (hMb 1)
  have hcard : ((nonprincipal q).card : ℝ) ≤ q := by
    rw [card_nonprincipal hq]; exact_mod_cast Nat.sub_le q 2
  have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX0
  have hsum : ∀ (f : DirichletCharacter ℂ q → ℝ) (B : ℝ),
      (∀ χ ∈ nonprincipal q, f χ ≤ B) → 0 ≤ B → ∑ χ ∈ nonprincipal q, f χ ≤ q * B := by
    intro f B hf hB
    calc ∑ χ ∈ nonprincipal q, f χ ≤ ∑ χ ∈ nonprincipal q, B := Finset.sum_le_sum hf
      _ = (nonprincipal q).card * B := by simp
      _ ≤ q * B := by gcongr
  have hmem : ∀ χ ∈ nonprincipal q, χ ≠ 1 := fun χ hχ => by
    unfold nonprincipal at hχ; simpa using hχ
  have hy2 : 0 ≤ ylen θ q ^ 2 := sq_nonneg _
  constructor
  · refine (hsum _ (2500 * X * (Pabs P * ylen θ q) ^ 2) (fun χ hχ => ?_) (by positivity)).trans ?_
    · rw [norm_mul, mul_pow]
      have hL := norm_LFunction_half_le_lp (hmem χ hχ) t
      have hL2 : ‖LFunction χ (1 / 2 + t * I)‖ ^ 2 ≤ 2500 * X := by
        calc _ ≤ (50 * Real.sqrt X) ^ 2 := by gcongr
          _ = 2500 * X := by rw [mul_pow, hsq]; norm_num
      exact mul_le_mul hL2 (by gcongr; exact hMb χ) (by positivity) (by positivity)
    · have : (q : ℝ) * (2500 * X * (Pabs P * ylen θ q) ^ 2) =
          2500 * Pabs P ^ 2 * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2) := by rw [hX]; ring
      rw [this]
      have hb : 0 ≤ 2500 * Pabs P ^ 2 * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2) := by positivity
      have hℓ2 : 1 ≤ ℓ ^ 2 := by nlinarith
      calc 2500 * Pabs P ^ 2 * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2)
          ≤ 2500 * Pabs P ^ 2 * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2) * ℓ ^ 2 :=
            le_mul_of_one_le_right hb hℓ2
        _ ≤ 62500 * Pabs P ^ 2 * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * ℓ ^ 2) := by
            have : 0 ≤ Pabs P ^ 2 * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2) * ℓ ^ 2 := by
              positivity
            nlinarith
  · refine (hsum _ (62500 * X * ℓ ^ 2 * (Pabs P * ylen θ q) ^ 2) (fun χ hχ => ?_)
      (by positivity)).trans ?_
    · rw [norm_mul, mul_pow]
      have hL := norm_deriv_LFunction_half_le_lp (hmem χ hχ) t
      have hL' : ‖deriv (LFunction χ) (1 / 2 + t * I)‖ ≤ 50 * Real.sqrt X * (5 * ℓ) :=
        hL.trans (by gcongr)
      have hL2 : ‖deriv (LFunction χ) (1 / 2 + t * I)‖ ^ 2 ≤ 62500 * X * ℓ ^ 2 := by
        calc _ ≤ (50 * Real.sqrt X * (5 * ℓ)) ^ 2 := by gcongr
          _ = 62500 * X * ℓ ^ 2 := by rw [mul_pow, mul_pow, hsq]; ring
      exact mul_le_mul hL2 (by gcongr; exact hMb χ) (by positivity) (by positivity)
    · rw [hX]; ring_nf; rfl

/-- For a fixed prime q, the two sums of lem:trivial are bounded on |t| ≤ q (continuity in t;
    line 1802). -/
theorem lemTrivial_bounded_q_trf (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} [NeZero q] :
    ∃ B : ℝ, ∀ t : ℝ, |t| ≤ q →
      (∑ χ ∈ nonprincipal q, ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤ B) ∧
      (∑ χ ∈ nonprincipal q,
          ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤ B) := by
  have hmem : ∀ χ ∈ nonprincipal q, χ ≠ 1 := fun χ hχ => by
    unfold nonprincipal at hχ; simpa using hχ
  have hline : Continuous (fun t : ℝ => (1 / 2 : ℂ) + t * I) := by fun_prop
  have hMc : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t : ℝ => M θ P q χ (1 / 2 + t * I)) := by
    intro χ
    unfold M
    refine continuous_finset_sum _ fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (show n ≠ 0 by omega)
    exact continuous_const.mul ((hline.neg).const_cpow (Or.inl hn0))
  have hF : Continuous (fun t : ℝ =>
      (∑ χ ∈ nonprincipal q, ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2) +
      ∑ χ ∈ nonprincipal q,
          ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2) := by
    refine (continuous_finset_sum _ fun χ hχ => ?_).add (continuous_finset_sum _ fun χ hχ => ?_)
    · exact ((((differentiable_LFunction (hmem χ hχ)).continuous.comp hline).mul
        (hMc χ)).norm).pow 2
    · have hd : Continuous (deriv (LFunction χ)) :=
        ((differentiable_LFunction (hmem χ hχ)).contDiff (n := 1)).continuous_deriv le_rfl
      exact (((hd.comp hline).mul (hMc χ)).norm).pow 2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(q : ℝ)) (b := q)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨B, fun t ht => ?_⟩
  have htm : t ∈ Set.Icc (-(q : ℝ)) q := abs_le.mp ht
  have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hB t htm))
  have h1 : 0 ≤ ∑ χ ∈ nonprincipal q,
      ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h2 : 0 ≤ ∑ χ ∈ nonprincipal q,
      ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  exact ⟨by linarith, by linarith⟩

/-- A prime q with L < 24 satisfies q < 3^24. -/
theorem lt_pow_of_Lq_lt_trf {q : ℕ} (hq : 2 ≤ q) (hL : Lq q < 24) : q < 3 ^ 24 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h1 : (q : ℝ) < Real.exp 24 := (Real.log_lt_iff_lt_exp hq0).mp hL
  have h2 : Real.exp 24 < (3 : ℝ) ^ 24 := by
    rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le
      (by norm_num)
  exact_mod_cast h1.trans h2

/-- **Lemma lem:trivial** (lines 1792-1814), in the paper's form: under `ZetaRHBounds`, for
    0 < θ < 1/2, P(0) = 0 and ε > 0 there is K such that for every prime q and real t:
    for |t| ≤ q, Σ_{χ≠χ₀}|LM(1/2+it,χ)|² and Σ_{χ≠χ₀}|L'M(1/2+it,χ)|² are
    ≤ K(qL⁸ + (y q^{1/2+ε}(1+|t|)^{1/2+ε} + q^{3/4+ε})L²); for |t| > q they are
    ≤ K q²(1+|t|)y²(log q|t|)². -/
theorem lemTrivial (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) [NeZero q], q.Prime → ∀ t : ℝ,
      (|t| ≤ q →
        (∑ χ ∈ nonprincipal q, ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
          K * (q * Lq q ^ 8 + (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
            (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 2)) ∧
        (∑ χ ∈ nonprincipal q,
            ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
          K * (q * Lq q ^ 8 + (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
            (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 2))) ∧
      ((q : ℝ) < |t| →
        (∑ χ ∈ nonprincipal q, ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
          K * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * Real.log (q * |t|) ^ 2)) ∧
        (∑ χ ∈ nonprincipal q,
            ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
          K * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * Real.log (q * |t|) ^ 2))) := by
  obtain ⟨K1, hK1⟩ := lemTrivial_small_t hZ hθ hθ2 hP0 hε
  obtain ⟨K2, hK2⟩ := lemTrivial_large_t hθ P
  -- the finitely many q with L < 24: a bound by continuity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = 3 ^ 24 := ⟨_, rfl⟩
  have hB : ∀ q ∈ Finset.range (Q + 1), ∃ B : ℝ, 0 ≤ B ∧ ∀ [NeZero q], ∀ t : ℝ, |t| ≤ q →
      (∑ χ ∈ nonprincipal q, ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤ B) ∧
      (∑ χ ∈ nonprincipal q,
          ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤ B) := by
    intro q _
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · refine ⟨0, le_rfl, fun inst => ?_⟩
      subst h0; exact absurd rfl (NeZero.ne (0 : ℕ))
    · obtain ⟨B, hB⟩ := @lemTrivial_bounded_q_trf θ P q ⟨by omega⟩
      exact ⟨max B 0, le_max_right _ _, fun t ht =>
        ⟨(hB t ht).1.trans (le_max_left _ _), (hB t ht).2.trans (le_max_left _ _)⟩⟩
  choose! B hB0 hBb using hB
  set Bmax := ∑ q ∈ Finset.range (Q + 1), B q with hBmax
  have hBle : ∀ q ∈ Finset.range (Q + 1), B q ≤ Bmax := fun q hq =>
    Finset.single_le_sum (fun i hi => hB0 i hi) hq
  have hBmax0 : 0 ≤ Bmax := Finset.sum_nonneg fun i hi => hB0 i hi
  refine ⟨max (max K1 K2) (300 * Bmax), fun q _ hq t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have hq2 : 2 ≤ q := hq.two_le
    have hL0 : Real.log 2 ≤ Lq q := Real.log_le_log (by norm_num) (by exact_mod_cast hq2)
    have hl2 := Real.log_two_gt_d9
    set R := (q : ℝ) * Lq q ^ 8 + (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
      (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 2 with hR
    have hE : 0 ≤ (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
        (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 2 := by unfold ylen; positivity
    have hR0 : 0 ≤ R := by rw [hR]; have : 0 ≤ (q : ℝ) * Lq q ^ 8 := by positivity
                           linarith
    by_cases hL : 24 ≤ Lq q
    · obtain ⟨h1, h2⟩ := hK1 q hq hL t ht
      have hK : K1 * R ≤ max (max K1 K2) (300 * Bmax) * R :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hR0
      exact ⟨h1.trans hK, h2.trans hK⟩
    · push Not at hL
      have hmem : q ∈ Finset.range (Q + 1) :=
        Finset.mem_range.mpr (by have := lt_pow_of_Lq_lt_trf hq2 hL; rw [← hQ] at this; omega)
      obtain ⟨h1, h2⟩ := hBb q hmem t ht
      have hqL : (1 : ℝ) / 300 ≤ (q : ℝ) * Lq q ^ 8 := by
        have h8 : (0.69 : ℝ) ^ 8 ≤ Lq q ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
        have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        have : (1 : ℝ) / 300 ≤ 2 * (0.69 : ℝ) ^ 8 := by norm_num
        nlinarith
      have hfin : B q ≤ max (max K1 K2) (300 * Bmax) * R := by
        calc B q ≤ Bmax := hBle q hmem
          _ = 300 * Bmax * (1 / 300) := by ring
          _ ≤ 300 * Bmax * R := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [hR]; linarith
          _ ≤ max (max K1 K2) (300 * Bmax) * R :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hR0
      exact ⟨h1.trans hfin, h2.trans hfin⟩
  · obtain ⟨h1, h2⟩ := hK2 q hq t ht
    have hR0 : 0 ≤ (q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * Real.log (q * |t|) ^ 2 := by
      positivity
    have hK : K2 * ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * Real.log (q * |t|) ^ 2) ≤
        max (max K1 K2) (300 * Bmax) *
          ((q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * Real.log (q * |t|) ^ 2) :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hR0
    exact ⟨h1.trans hK, h2.trans hK⟩

end ZetaGap.Paper1
