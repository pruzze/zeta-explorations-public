/-
  ZetaGap/GevreyOptimize.lean

  W3 of the formalization plan: the scalar core of node Z12 (the
  stretched-exponential transform decay, article Appendix A.3),
  deliberately isolated from all Fourier content.

  * `factorial_le_stirling_envelope` :  k! ≤ e·√k·(k/e)^k        (k ≥ 1)
  * `rounding_pow_le_exp`            :  (k/(m·e))^{2k} ≤ e²·e^{−2m}
                                        for m ≥ 1, m ≤ k ≤ m + 1
  * `gevrey_optimize`                :  for x ≥ 1 there is k ≥ 1 with
        (k+1)·(k!)²·9^k / x^k  ≤  e^{9/2}·(1+x)·e^{−(2/3)√x}
  * `gevrey_optimize_factorial`      :  the same without the `(k+1)`
  * `gevrey_optimize_weighted`       :  the same with a nonnegative
                                        prefactor `B` carried through

  Provenance (article Appendix A, family-theorem.tex):

  A.2 gives `‖ϱ_B^{(k+1)}‖_∞ ≤ I_b⁻¹·(k+1)·(k!)²·9^k` (Leibniz over
  `h(x)h(1−x)` with the exact evaluation `∑_j j!(k−j)! ≤ (k+1)·k!`, on
  top of the Lean-certified `cauchy_envelope_bound` form
  `‖h^{(k)}‖ ≤ (k!)²·9^k`).  A.3 then integrates by parts `k+1` times:
  `|φ̂(r)| ≤ 2·I_b⁻¹·(k+1)·(k!)²·9^k·(w|r|)^{−k}·|r|^{−1}`, and claims
  that optimizing `k ≈ ⅓√(w|r|)` yields
  `|φ̂(r)| ≤ C_ϱ·(1 + w|r|)·|r|^{−1}·e^{−(2/3)√(w|r|)}` with
  `C_ϱ = 2e^{9/2}/I_b`.  Cancelling `2·I_b⁻¹·|r|^{−1}` (and `w ≤ 1`),
  the optimization step is EXACTLY `gevrey_optimize` below at
  `x = w|r|`: constant `e^{9/2}`, exponent `c_ϱ = 2/3 = 2/√9`,
  threshold `x₀ = 1`.  The Gevrey-2 base `9` is what makes the
  exponent `2/3`; the crude Leibniz base `18` would only give
  `2/√18 = 0.4714…` (article, A.2).

  The witness is explicit: `k = ⌊√x/3⌋ + 1`.

  Deviation from the plan's W3 sketch (formalization-plan.md §5),
  with justification: the sketch omitted the polynomial prefactor and
  claimed `… ≤ B·e³·e^{−(2/3)√x}`.  That statement is FALSE for large
  `x`: by Stirling `(k!)² ≥ 2πk·(k/e)^{2k}`, so `min_k (k!)²9^k x^{−k}`
  genuinely grows like `√x·e^{−(2/3)√x}` relative to the pure
  exponential.  The article's own A.3 keeps the `(1 + w|r|)` prefactor
  (and §4's `lem:tail` consumes `F(r) = (1+wr)²r^{−2}e^{−2c_ϱ√(wr)}`),
  so the `(1+x)` form below is the faithful — and correct — statement.

  Sharpness (numerical cross-check, gevrey_constants.py /
  gevrey_decay.py): the best possible constant in this inequality is
  `≈ 17.53` (attained at `x = 1`, `k = 1`), so the article's `e^{9/2}
  ≈ 90.02` holds with a ≈5× margin; the measured transform decay
  `e^{2.85 − 1.444√β}` is stronger still (`c = 1.444` vs the provable
  `c_ϱ = 2/3`), which is expected — the theorem only needs some
  explicit `c > 0`, and `2/3` is what the IBP route proves.
-/
import Mathlib
import ZetaGap.Prelude.RealIrreducible

open Real

namespace ZetaGap

/-- Stirling-type upper bound `k! ≤ e·√k·(k/e)^k` for `k ≥ 1`.

    Mathlib's `Stirling.stirlingSeq k = k!/(√(2k)·(k/e)^k)` is
    antitone from `k = 1` on (`Stirling.stirlingSeq'_antitone`) with
    first value `e/√2` (`Stirling.stirlingSeq_one`); this is that fact
    unfolded.  The prefactor `e·√k` is what lets the optimization keep
    the `(1+x)` polynomial: the cruder `k! ≤ e·k·(k/e)^k` would leak
    an extra `√x`. -/
theorem factorial_le_stirling_envelope (k : ℕ) (hk : 0 < k) :
    (Nat.factorial k : ℝ) ≤ Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk).symm⟩
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.zero_add,
    Stirling.stirlingSeq_one] at hanti
  -- hanti : stirlingSeq (n + 1) ≤ exp 1 / √2
  have hN0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hD : (0 : ℝ) < Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))
      * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) := by positivity
  rw [Stirling.stirlingSeq, div_le_iff₀ hD] at hanti
  calc (Nat.factorial (n + 1) : ℝ)
      ≤ Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))
          * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1)) := hanti
    _ = Real.exp 1 * Real.sqrt (n + 1 : ℕ)
          * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp

/-- The floor/ceiling rounding step of the Gevrey-2 optimization: if
    `k` is within `1` above `m ≥ 1`, then
    `(k/(m·e))^{2k} ≤ e²·e^{−2m}`.

    The optimum of `k ↦ (k/(m·e))^{2k}` over the reals is `e^{−2m}` at
    `k = m`; rounding `m` up to an integer costs at most
    `e^{2(k−m)²/m} ≤ e²`.  (Sharper than the naive
    `(k/m)^{2k} ≤ e^{2k/m·(k−m)}`-then-drop bookkeeping, which would
    leak an `e^{2+o(1)}` even as `m → ∞`.) -/
theorem rounding_pow_le_exp {m : ℝ} (hm : 1 ≤ m) {k : ℕ}
    (hk1 : m ≤ (k : ℝ)) (hk2 : (k : ℝ) ≤ m + 1) :
    ((k : ℝ) / (m * Real.exp 1)) ^ (2 * k)
      ≤ Real.exp 2 * Real.exp (-(2 * m)) := by
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm
  -- base comparison  k/(m·e) ≤ e^{(k−m)/m − 1}
  have hbase : (k : ℝ) / (m * Real.exp 1)
      ≤ Real.exp (((k : ℝ) - m) / m - 1) := by
    have h1 : (k : ℝ) / m ≤ Real.exp (((k : ℝ) - m) / m) := by
      have h := Real.add_one_le_exp (((k : ℝ) - m) / m)
      have heq : ((k : ℝ) - m) / m + 1 = (k : ℝ) / m := by
        field_simp
        ring
      linarith [heq ▸ h]
    calc (k : ℝ) / (m * Real.exp 1) = (k : ℝ) / m / Real.exp 1 := by
          rw [div_div]
      _ ≤ Real.exp (((k : ℝ) - m) / m) / Real.exp 1 := by
          gcongr
      _ = Real.exp (((k : ℝ) - m) / m - 1) := by
          rw [Real.exp_sub]
  have hb0 : (0 : ℝ) ≤ (k : ℝ) / (m * Real.exp 1) := by positivity
  -- the quadratic rounding cost:  (k − m)² ≤ m
  have hθ0 : (0 : ℝ) ≤ (k : ℝ) - m := by linarith
  have hθ1 : (k : ℝ) - m ≤ 1 := by linarith
  have hsq : ((k : ℝ) - m) ^ 2 ≤ m := by nlinarith
  calc ((k : ℝ) / (m * Real.exp 1)) ^ (2 * k)
      ≤ Real.exp (((k : ℝ) - m) / m - 1) ^ (2 * k) :=
        pow_le_pow_left₀ hb0 hbase _
    _ = Real.exp (((2 * k : ℕ) : ℝ) * (((k : ℝ) - m) / m - 1)) := by
        rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (2 - 2 * m) := by
        apply Real.exp_le_exp.mpr
        have hc : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
        rw [hc]
        have h1 : 2 * (k : ℝ) * (((k : ℝ) - m) / m - 1)
            = (2 * (k : ℝ) * ((k : ℝ) - m) - 2 * (k : ℝ) * m) / m := by
          field_simp
        rw [h1, div_le_iff₀ hm0]
        nlinarith [hsq]
    _ = Real.exp 2 * Real.exp (-(2 * m)) := by
        rw [← Real.exp_add]
        ring_nf

/-- **W3 / article Appendix A.3, the optimization step** (the scalar
    core of node Z12).  From the Gevrey-2 derivative bounds — A.2's
    `‖ϱ_B^{(k+1)}‖ ≤ I_b⁻¹·(k+1)·(k!)²·9^k`, whose `(k!)²·9^k` shape is
    the Lean-certified `cauchy_envelope_bound` — integration by parts
    leaves the family `k ↦ (k+1)·(k!)²·9^k/x^k` at `x = w|r|`, and the
    choice `k = ⌊√x/3⌋ + 1` turns it into the stretched exponential
    `e^{−(2/3)√x}` with the article's constants: `c_ϱ = 2/3 = 2/√9`,
    prefactor `e^{9/2}·(1+x)` (so that `C_ϱ = 2e^{9/2}/I_b` after the
    transfer restores `2·I_b⁻¹·|r|^{−1}`), threshold `x₀ = 1`.

    The `(1+x)` cannot be removed: the discrete minimum over `k`
    genuinely carries a `√x` relative to the pure exponential. -/
theorem gevrey_optimize {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧
      ((k : ℝ) + 1) * (Nat.factorial k : ℝ) ^ 2 * 9 ^ k / x ^ k
        ≤ Real.exp (9 / 2) * (1 + x) * Real.exp (-(2 / 3 * Real.sqrt x)) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  rcases le_or_gt 9 x with h9 | h9
  · -- main branch, x ≥ 9 : take k = ⌊√x/3⌋ + 1
    set m : ℝ := Real.sqrt x / 3 with hm_def
    have hm1 : 1 ≤ m := by
      have h3 : (3 : ℝ) ≤ Real.sqrt x := by
        rw [← hsqrt9]
        exact Real.sqrt_le_sqrt h9
      rw [hm_def]
      linarith
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm1
    have hxm : x = 9 * m ^ 2 := by
      have h := Real.sq_sqrt hx0.le
      rw [hm_def, div_pow]
      norm_num
      linarith
    refine ⟨⌊m⌋₊ + 1, Nat.le_add_left 1 _, ?_⟩
    set k : ℕ := ⌊m⌋₊ + 1 with hk_def
    have hk_pos : 0 < k := Nat.succ_pos _
    have hk_ge : m ≤ (k : ℝ) := by
      have := Nat.lt_succ_floor m
      rw [hk_def]
      push_cast
      push_cast at this
      linarith
    have hk_le : (k : ℝ) ≤ m + 1 := by
      have := Nat.floor_le hm0.le
      rw [hk_def]
      push_cast
      linarith
    -- Stirling, squared:  (k!)² ≤ e²·k·((k/e)^k)²
    have hfac_sq : (Nat.factorial k : ℝ) ^ 2
        ≤ Real.exp 1 ^ 2 * (k : ℝ) * (((k : ℝ) / Real.exp 1) ^ k) ^ 2 := by
      calc (Nat.factorial k : ℝ) ^ 2
          ≤ (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (factorial_le_stirling_envelope k hk_pos) 2
        _ = Real.exp 1 ^ 2 * Real.sqrt (k : ℝ) ^ 2
              * (((k : ℝ) / Real.exp 1) ^ k) ^ 2 := by ring
        _ = Real.exp 1 ^ 2 * (k : ℝ) * (((k : ℝ) / Real.exp 1) ^ k) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg k)]
    -- power bookkeeping:  ((k/e)^k)²·9^k/x^k = (k/(m·e))^{2k}
    have hpow_id : (((k : ℝ) / Real.exp 1) ^ k) ^ 2 * 9 ^ k / x ^ k
        = ((k : ℝ) / (m * Real.exp 1)) ^ (2 * k) := by
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have e1 : (((k : ℝ) / Real.exp 1) ^ k) ^ 2
          = (((k : ℝ) / Real.exp 1) ^ 2) ^ k := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have e2 : ((k : ℝ) / (m * Real.exp 1)) ^ (2 * k)
          = (((k : ℝ) / (m * Real.exp 1)) ^ 2) ^ k := pow_mul _ 2 k
      rw [e1, e2, ← mul_pow, ← div_pow]
      congr 1
      rw [hxm]
      field_simp
    -- assemble
    have hround := rounding_pow_le_exp hm1 hk_ge hk_le
    have hkk : (k : ℝ) * ((k : ℝ) + 1) ≤ (m + 1) * (m + 2) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hpoly : (m + 1) * (m + 2) ≤ 1 + x := by
      rw [hxm]
      nlinarith
    have hexp_eq : Real.exp (-(2 * m)) = Real.exp (-(2 / 3 * Real.sqrt x)) := by
      rw [hm_def]
      ring_nf
    calc ((k : ℝ) + 1) * (Nat.factorial k : ℝ) ^ 2 * 9 ^ k / x ^ k
        ≤ ((k : ℝ) + 1) * (Real.exp 1 ^ 2 * (k : ℝ)
            * (((k : ℝ) / Real.exp 1) ^ k) ^ 2) * 9 ^ k / x ^ k := by
          gcongr
      _ = Real.exp 1 ^ 2 * ((k : ℝ) * ((k : ℝ) + 1))
            * ((((k : ℝ) / Real.exp 1) ^ k) ^ 2 * 9 ^ k / x ^ k) := by
          ring
      _ = Real.exp 1 ^ 2 * ((k : ℝ) * ((k : ℝ) + 1))
            * ((k : ℝ) / (m * Real.exp 1)) ^ (2 * k) := by
          rw [hpow_id]
      _ ≤ Real.exp 1 ^ 2 * ((k : ℝ) * ((k : ℝ) + 1))
            * (Real.exp 2 * Real.exp (-(2 * m))) := by
          gcongr
      _ = (k : ℝ) * ((k : ℝ) + 1) * Real.exp 4 * Real.exp (-(2 * m)) := by
          have h4 : Real.exp 1 ^ 2 * Real.exp 2 = Real.exp 4 := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]
            norm_num
          linear_combination ((k : ℝ) * ((k : ℝ) + 1) * Real.exp (-(2 * m))) * h4
      _ ≤ (1 + x) * Real.exp (9 / 2) * Real.exp (-(2 * m)) := by
          gcongr
          · exact hkk.trans hpoly
          · norm_num
      _ = Real.exp (9 / 2) * (1 + x) * Real.exp (-(2 / 3 * Real.sqrt x)) := by
          rw [hexp_eq]
          ring
  · -- small branch, 1 ≤ x < 9 : take k = 1
    refine ⟨1, le_refl 1, ?_⟩
    have hsx3 : Real.sqrt x ≤ 3 := by
      rw [← hsqrt9]
      exact Real.sqrt_le_sqrt h9.le
    have hlhs : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    -- LHS = 18/x ≤ 18
    have hLHS : (((1 : ℕ) : ℝ) + 1) * (Nat.factorial 1 : ℝ) ^ 2 * 9 ^ 1 / x ^ 1
        ≤ 18 := by
      simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_pow]
      rw [div_le_iff₀ hx0]
      nlinarith
    -- RHS ≥ 2·e^{5/2} ≥ 18
    have hE : (9 : ℝ) ≤ Real.exp (5 / 2) := by
      have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hh : (1.5 : ℝ) ≤ Real.exp (1 / 2) := by
        have h := Real.add_one_le_exp (1 / 2 : ℝ)
        linarith
      have h52 : Real.exp (5 / 2) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        norm_num
      nlinarith [Real.exp_pos 1]
    have hRHS : (18 : ℝ)
        ≤ Real.exp (9 / 2) * (1 + x) * Real.exp (-(2 / 3 * Real.sqrt x)) := by
      have hmono : Real.exp (-2) ≤ Real.exp (-(2 / 3 * Real.sqrt x)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg x])
      have h52 : Real.exp (9 / 2) * Real.exp (-2) = Real.exp (5 / 2) := by
        rw [← Real.exp_add]
        norm_num
      calc (18 : ℝ) ≤ 2 * Real.exp (5 / 2) := by nlinarith
        _ = Real.exp (9 / 2) * 2 * Real.exp (-2) := by
            rw [mul_comm (Real.exp (9 / 2)) 2, mul_assoc, h52]
        _ ≤ Real.exp (9 / 2) * (1 + x) * Real.exp (-(2 / 3 * Real.sqrt x)) := by
            gcongr
            linarith
    linarith [hLHS, hRHS]

/-- `gevrey_optimize` with the `(k+1)` multiplicity factor dropped on
    the left (the plan's sketched left-hand shape): a fortiori. -/
theorem gevrey_optimize_factorial {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧
      (Nat.factorial k : ℝ) ^ 2 * 9 ^ k / x ^ k
        ≤ Real.exp (9 / 2) * (1 + x) * Real.exp (-(2 / 3 * Real.sqrt x)) := by
  obtain ⟨k, hk1, hk⟩ := gevrey_optimize hx
  refine ⟨k, hk1, le_trans ?_ hk⟩
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  gcongr
  nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (Nat.factorial k : ℝ),
    pow_pos (show (0 : ℝ) < 9 by norm_num) k]

/-- `gevrey_optimize` with a nonnegative weight `B` carried through —
    the shape node Z12 will consume, with `B` standing for the
    transfer's `2·I_b⁻¹·w·…` bookkeeping (article A.3:
    `C_ϱ = 2e^{9/2}/I_b`). -/
theorem gevrey_optimize_weighted {B : ℝ} (hB : 0 ≤ B) {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧
      B * (((k : ℝ) + 1) * (Nat.factorial k : ℝ) ^ 2 * 9 ^ k / x ^ k)
        ≤ B * Real.exp (9 / 2) * (1 + x) * Real.exp (-(2 / 3 * Real.sqrt x)) := by
  obtain ⟨k, hk1, hk⟩ := gevrey_optimize hx
  refine ⟨k, hk1, ?_⟩
  calc B * (((k : ℝ) + 1) * (Nat.factorial k : ℝ) ^ 2 * 9 ^ k / x ^ k)
      ≤ B * (Real.exp (9 / 2) * (1 + x) * Real.exp (-(2 / 3 * Real.sqrt x))) :=
        mul_le_mul_of_nonneg_left hk hB
    _ = B * Real.exp (9 / 2) * (1 + x) * Real.exp (-(2 / 3 * Real.sqrt x)) := by
        ring

end ZetaGap
