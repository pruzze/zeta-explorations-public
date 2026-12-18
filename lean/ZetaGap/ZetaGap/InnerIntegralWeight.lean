/-
  ZetaGap/InnerIntegralWeight.lean

  The (R5) inner-integral weight layer of the family-averaged Theorem E
  draft — §6 step (R5), transcribing the source's (5.10) — and its
  combination with the already-proved counting layer of Lemma 4.4
  (`ZetaGap/Lemma44.lean`).  Plan node P11 (formalization-plan.md, W1).

  Weight layer (the source's (5.10), fully proved):

  * `freq_integral_norm_le_length`  :  ‖∫_a^b e^{iθτ} dτ‖ ≤ b − a   (a ≤ b)
  * `freq_integral_norm_le_two_div` :  ‖∫_a^b e^{iθτ} dτ‖ ≤ 2/|θ|   (θ ≠ 0)
  * `freq_integral_norm_le_min`     :  both at once, ≤ min T (2/|θ|)
  * `ofReal_cpow_mul_I`             :  x^{iτ} = e^{i(log x)τ}        (x > 0)
  * `cpow_weight_le_two_div` / `cpow_weight_le_min` : the same bounds
      for the pure power x^{iτ}, frequency log x
  * `inner_freq_integral_le`        :  the plan's W1 statement,
      ‖∫_a^b (n/m)^{iτ'} dτ'‖ ≤ min T (2/|log(m/n)|)      (m ≠ n)
  * `opp_sign_weight_le`            :  the same in `cpow` form
  * `same_sign_weight_le`           :  product frequency,
      ‖∫_a^b (nm)^{iτ'} dτ'‖ ≤ min T (2/log(nm))          (nm ≥ 2)
  * `same_sign_weight_le_const`     :  ≤ 2/log 4 = 1/log 2 for nm ≥ 4
  * `four_le_of_residue`            :  nm ≡ ±1 (mod q), q ≥ 5, nm ≠ 1
                                       forces nm ≥ 4 — discharges the
                                       size hypothesis on the ±1 classes

  Combination with the Lemma 4.4 counting layer (fully proved):

  * `far_pairs_weighted_sum_le`     :  case (i) with the actual
      oscillatory weight in place, ≤ (2/log 2)·(far-pairs bound)
  * `opp_sign_near_weighted_le`     :  case (iii) with the actual
      weight, matched to `opp_sign_near_pairs_le`'s explicit
      min(T,·) window — the one class where the T-branch matters
  * `same_sign_weighted_pairs_le`   :  case (iv) with the actual
      weight, ≤ (1/log 2)·(`same_sign_pairs_sum_le_sharper` bound)
  * `lemma44_weighted_total`        :  the three classes in one display.

  Deferred (P12/M2 glue, not weight content): the case-(ii) near-pair
  reindexing m = n + kq.  The counting layer's `near_pairs_bound` LHS is
  already k-indexed with the weight reduction 2/log(m/n) ≤ 4n/(kq)
  folded in (via `half_le_log_one_add`), so its weighted, m-indexed form
  needs the reindexing bijection — that glue belongs to plan node P12.
-/
import ZetaGap.Lemma44

open ArithmeticFunction Finset

namespace ZetaGap

/-! ## The core oscillatory bound: `‖∫_a^b e^{iθτ} dτ‖ ≤ min (b−a) (2/|θ|)` -/

/-- Trivial length bound: the inner integral of a pure frequency over
    `[a, b]` has modulus at most `b − a` — valid for every real
    frequency `θ`, including `θ = 0`. -/
theorem freq_integral_norm_le_length (θ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ τ in a..b, Complex.exp (θ * Complex.I * τ)‖ ≤ b - a := by
  have h : ∀ x ∈ Set.uIoc a b, ‖Complex.exp ((θ : ℂ) * Complex.I * x)‖ ≤ 1 := by
    intro x _
    have hx : (θ : ℂ) * Complex.I * x = ((θ * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hx, Complex.norm_exp_ofReal_mul_I]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const h
  rwa [one_mul, abs_of_nonneg (by linarith)] at hle

/-- Oscillation bound: for a nonzero real frequency `θ`, the inner
    integral of `e^{iθτ}` over any interval has modulus at most `2/|θ|`
    — the antiderivative `e^{iθτ}/(iθ)` evaluated at both endpoints.
    No hypotheses on the endpoints at all. -/
theorem freq_integral_norm_le_two_div {θ : ℝ} (hθ : θ ≠ 0) (a b : ℝ) :
    ‖∫ τ in a..b, Complex.exp (θ * Complex.I * τ)‖ ≤ 2 / |θ| := by
  have hc : (θ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hθ) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc, norm_div]
  have hb1 : ‖Complex.exp ((θ : ℂ) * Complex.I * b)‖ = 1 := by
    have hx : (θ : ℂ) * Complex.I * b = ((θ * b : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hx, Complex.norm_exp_ofReal_mul_I]
  have ha1 : ‖Complex.exp ((θ : ℂ) * Complex.I * a)‖ = 1 := by
    have hx : (θ : ℂ) * Complex.I * a = ((θ * a : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hx, Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖Complex.exp ((θ : ℂ) * Complex.I * b)
      - Complex.exp ((θ : ℂ) * Complex.I * a)‖ ≤ 2 := by
    calc ‖Complex.exp ((θ : ℂ) * Complex.I * b)
          - Complex.exp ((θ : ℂ) * Complex.I * a)‖
        ≤ ‖Complex.exp ((θ : ℂ) * Complex.I * b)‖
            + ‖Complex.exp ((θ : ℂ) * Complex.I * a)‖ := norm_sub_le _ _
      _ = 2 := by rw [hb1, ha1]; norm_num
  have hden : ‖(θ : ℂ) * Complex.I‖ = |θ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hden]
  have hθ' : (0 : ℝ) < |θ| := abs_pos.mpr hθ
  calc ‖Complex.exp ((θ : ℂ) * Complex.I * b)
        - Complex.exp ((θ : ℂ) * Complex.I * a)‖ / |θ|
      ≤ 2 / |θ| := by gcongr
    _ = 2 / |θ| := rfl

/-- **The core (5.10) bound**: over an interval of length at most `T`,
    the inner integral of the pure frequency `e^{iθτ}` is bounded both
    trivially and by the reciprocal of the frequency. -/
theorem freq_integral_norm_le_min {T : ℝ} {θ : ℝ} (hθ : θ ≠ 0) {a b : ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ T) :
    ‖∫ τ in a..b, Complex.exp (θ * Complex.I * τ)‖ ≤ min T (2 / |θ|) :=
  le_min ((freq_integral_norm_le_length θ hab).trans hlen)
    (freq_integral_norm_le_two_div hθ a b)

/-! ## The pure power `x^{iτ}` and its log-frequency -/

/-- For `x > 0`, the pure power `x^{iτ}` is the exponential of the
    log-frequency: `x^{iτ} = e^{i(log x)τ}`. -/
theorem ofReal_cpow_mul_I {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    (x : ℂ) ^ ((τ : ℂ) * Complex.I)
      = Complex.exp (Real.log x * Complex.I * τ) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le]
  congr 1
  ring

/-- The inner integral of `x^{iτ}` equals that of its exponential form. -/
theorem integral_cpow_mul_I_eq {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    (∫ τ in a..b, (x : ℂ) ^ ((τ : ℂ) * Complex.I))
      = ∫ τ in a..b, Complex.exp (Real.log x * Complex.I * τ) :=
  intervalIntegral.integral_congr fun τ _ => ofReal_cpow_mul_I hx τ

/-- The (5.10) reciprocal branch in `cpow` form: for `0 < x`, `x ≠ 1`,
    `‖∫_a^b x^{iτ} dτ‖ ≤ 2/|log x|` — no interval hypotheses needed. -/
theorem cpow_weight_le_two_div {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) (a b : ℝ) :
    ‖∫ τ in a..b, (x : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤ 2 / |Real.log x| := by
  have hθ : Real.log x ≠ 0 := by
    intro h
    apply hx1
    have h1 := Real.exp_log hx
    rw [h, Real.exp_zero] at h1
    exact h1.symm
  rw [integral_cpow_mul_I_eq hx]
  exact freq_integral_norm_le_two_div hθ a b

/-- The (5.10) trivial branch in `cpow` form. -/
theorem cpow_weight_le_length {x : ℝ} (hx : 0 < x) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ τ in a..b, (x : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤ b - a := by
  rw [integral_cpow_mul_I_eq hx]
  exact freq_integral_norm_le_length _ hab

/-- The full (5.10) weight in `cpow` form:
    `‖∫_a^b x^{iτ} dτ‖ ≤ min T (2/|log x|)` for `0 < x ≠ 1` and an
    interval of length at most `T`. -/
theorem cpow_weight_le_min {T : ℝ} {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ T) :
    ‖∫ τ in a..b, (x : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ min T (2 / |Real.log x|) :=
  le_min ((cpow_weight_le_length hx hab).trans hlen)
    (cpow_weight_le_two_div hx hx1 a b)

/-! ## The (R5) specializations: ratio and product frequencies -/

/-- §6 (R5) / source (5.10): the inner `τ'`-integral of the ratio
    frequency `(n/m)^{iτ'}` over an interval of length at most `T` is
    bounded both trivially and by the reciprocal of the log-frequency,
    `‖∫_a^b (n/m)^{iτ'} dτ'‖ ≤ min T (2/|log(m/n)|)` — the weight each
    opposite-sign pair `(m, n)`, `m ≠ n`, contributes to
    Lemma 4.4 (`lem:offdiag`).  Exponential form. -/
theorem inner_freq_integral_le {T : ℝ} (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hmn : m ≠ n) {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ T) :
    ‖∫ τ in a..b, Complex.exp (τ * Complex.I * Real.log ((n : ℝ) / m))‖
      ≤ min T (2 / |Real.log ((m : ℝ) / n)|) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) < (n : ℝ) / m := div_pos hn' hm'
  have hθ : Real.log ((n : ℝ) / m) ≠ 0 := by
    intro h
    apply hmn
    have h1 := Real.exp_log hx
    rw [h, Real.exp_zero] at h1
    field_simp [hm'.ne'] at h1
    exact_mod_cast h1
  have habs : |Real.log ((m : ℝ) / n)| = |Real.log ((n : ℝ) / m)| := by
    rw [show ((m : ℝ) / n) = ((n : ℝ) / m)⁻¹ by rw [inv_div], Real.log_inv,
      abs_neg]
  have hswap : (∫ τ in a..b, Complex.exp (τ * Complex.I * Real.log ((n : ℝ) / m)))
      = ∫ τ in a..b, Complex.exp (Real.log ((n : ℝ) / m) * Complex.I * τ) :=
    intervalIntegral.integral_congr fun τ _ => by congr 1; ring
  rw [habs, hswap]
  exact freq_integral_norm_le_min hθ hab hlen

/-- **Opposite-sign weight** (§6 (R5), `cpow` form): each pair `(m, n)`,
    `m ≠ n`, enters the reduced second moment through
    `‖∫_a^b (n/m)^{iτ'} dτ'‖ ≤ min T (2/|log(m/n)|)`. -/
theorem opp_sign_weight_le {T : ℝ} (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hmn : m ≠ n) {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ T) :
    ‖∫ τ in a..b, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ min T (2 / |Real.log ((m : ℝ) / n)|) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) < (n : ℝ) / m := div_pos hn' hm'
  have hx1 : (n : ℝ) / m ≠ 1 := by
    intro h
    apply hmn
    field_simp [hm'.ne'] at h
    exact_mod_cast h.symm
  have habs : |Real.log ((m : ℝ) / n)| = |Real.log ((n : ℝ) / m)| := by
    rw [show ((m : ℝ) / n) = ((n : ℝ) / m)⁻¹ by rw [inv_div], Real.log_inv,
      abs_neg]
  rw [habs]
  exact cpow_weight_le_min hx hx1 hab hlen

/-- **Same-sign weight** (§6 (R5), product frequency): the `χχ`-product
    carries the frequency `(nm)^{iτ'}`, and for `nm ≥ 2` the inner
    integral is at most `min T (2/log(nm))` — no absolute value, the
    log-frequency being positive. -/
theorem same_sign_weight_le {T : ℝ} (m n : ℕ) (hnm : 2 ≤ n * m)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ T) :
    ‖∫ τ in a..b, (((n * m : ℕ) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ min T (2 / Real.log ((n * m : ℕ) : ℝ)) := by
  have h2 : (2 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast hnm
  have hx : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by linarith
  have hx1 : ((n * m : ℕ) : ℝ) ≠ 1 := by
    intro h
    rw [h] at h2
    linarith
  have hlogpos : (0 : ℝ) < Real.log ((n * m : ℕ) : ℝ) :=
    Real.log_pos (by linarith)
  have hle := cpow_weight_le_min (T := T) hx hx1 hab hlen
  rwa [abs_of_pos hlogpos] at hle

/-- **Same-sign weight, constant form**: on the classes
    `mn ≡ ±1 (mod q)` with `q ≥ 5` one has `nm ≥ 4`, so the second
    branch is active and the weight is uniformly
    `≤ 2/log 4 = 1/log 2` — no interval hypotheses needed. -/
theorem same_sign_weight_le_const (m n : ℕ) (hnm : 4 ≤ n * m) (a b : ℝ) :
    ‖∫ τ in a..b, (((n * m : ℕ) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ 1 / Real.log 2 := by
  have h4 : (4 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast hnm
  have hx : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by linarith
  have hx1 : ((n * m : ℕ) : ℝ) ≠ 1 := by
    intro h
    rw [h] at h4
    linarith
  have hlogpos : (0 : ℝ) < Real.log ((n * m : ℕ) : ℝ) :=
    Real.log_pos (by linarith)
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4le : Real.log 4 ≤ Real.log ((n * m : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) h4
  have hlog4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  calc ‖∫ τ in a..b, (((n * m : ℕ) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ 2 / |Real.log ((n * m : ℕ) : ℝ)| := cpow_weight_le_two_div hx hx1 a b
    _ = 2 / Real.log ((n * m : ℕ) : ℝ) := by rw [abs_of_pos hlogpos]
    _ ≤ 2 / Real.log 4 :=
        div_le_div_of_nonneg_left (by norm_num) hlog4pos hlog4le
    _ = 1 / Real.log 2 := by
        rw [hlog4eq, ← div_div]
        norm_num

/-- Discharge of the size hypothesis on the same-sign classes:
    `nm ≡ 1 (mod q)` with `nm ≠ 1`, or `nm ≡ −1 (mod q)`, forces
    `nm ≥ q − 1 ≥ 4` for `q ≥ 5` — the article's "`mn ≥ q − 1` makes
    the second branch active". -/
theorem four_le_of_residue (q n m : ℕ) (hq : 5 ≤ q)
    (h : (n * m % q = 1 ∧ n * m ≠ 1) ∨ n * m % q = q - 1) : 4 ≤ n * m := by
  rcases h with ⟨h1, hne⟩ | h2
  · rcases Nat.eq_zero_or_pos (n * m / q) with h0 | hpos
    · have hdm := Nat.div_add_mod (n * m) q
      rw [h0, Nat.mul_zero] at hdm
      omega
    · have hle : q ≤ q * (n * m / q) := Nat.le_mul_of_pos_right q hpos
      have hdm := Nat.div_add_mod (n * m) q
      omega
  · have hle := Nat.mod_le (n * m) q
    omega

/-! ## Combination with the Lemma 4.4 counting layer

The three congruence classes whose counting is already machine-proved in
`ZetaGap/Lemma44.lean`, now with the actual oscillatory weight
`‖∫_a^b (·)^{iτ'} dτ'‖` in place of the constants the counting layer
factored out.  The outer `2πbL`-structure of Lemma 4.4's displays is a
scalar common to all classes and is NOT carried here — it multiplies
each of the bounds below unchanged. -/

/-- **Case (i) weighted** — far pairs `m ≥ 2n`, `m ≡ n (mod q)`, with the
    oscillatory weight in place.  Since `m/n ≥ 2` the weight is uniformly
    `≤ 2/log 2` through its reciprocal branch alone (no interval
    hypotheses), and `far_pairs_sum_le_sharp` absorbs the counting. -/
theorem far_pairs_weighted_sum_le (q X : ℕ) (hq : 0 < q) (hX : 1 ≤ X)
    (α β : ℝ) :
    ∑ n ∈ Finset.Icc 1 X,
      ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
        Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
          * ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ (2 / Real.log 2)
          * (Real.log X ^ 2 * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)
              * (2 * Real.sqrt X + 1)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- pointwise: the weight is ≤ 2/log 2 on the far class
  have hw : ∀ n ∈ Finset.Icc 1 X,
      ∀ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
      ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
        ≤ 2 / Real.log 2 := by
    intro n hn m hm
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hm' : (0 : ℝ) < m := by
      have : 0 < m := hm.1.1
      exact_mod_cast this
    have h2n : 2 * n ≤ m := hm.2.2
    have hx : (0 : ℝ) < (n : ℝ) / m := div_pos hn' hm'
    have hx1 : (n : ℝ) / m ≠ 1 := by
      intro h
      field_simp [hm'.ne'] at h
      have hmn : m = n := by exact_mod_cast h.symm
      omega
    have hmn2 : (2 : ℝ) ≤ (m : ℝ) / n := by
      rw [le_div_iff₀ hn']
      exact_mod_cast h2n
    have habs : |Real.log ((m : ℝ) / n)| = |Real.log ((n : ℝ) / m)| := by
      rw [show ((m : ℝ) / n) = ((n : ℝ) / m)⁻¹ by rw [inv_div], Real.log_inv,
        abs_neg]
    have hlogge : Real.log 2 ≤ |Real.log ((n : ℝ) / m)| := by
      rw [← habs]
      calc Real.log 2 ≤ Real.log ((m : ℝ) / n) :=
            Real.log_le_log (by norm_num) hmn2
        _ ≤ |Real.log ((m : ℝ) / n)| := le_abs_self _
    calc ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
        ≤ 2 / |Real.log ((n : ℝ) / m)| := cpow_weight_le_two_div hx hx1 α β
      _ ≤ 2 / Real.log 2 :=
          div_le_div_of_nonneg_left (by norm_num) hlog2 hlogge
  calc ∑ n ∈ Finset.Icc 1 X,
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
          Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
            * ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ ∑ n ∈ Finset.Icc 1 X,
          ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
            Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
              * (2 / Real.log 2) := by
        apply Finset.sum_le_sum
        intro n hn
        apply Finset.sum_le_sum
        intro m hm
        have ht : (0 : ℝ) ≤ Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹) := by
          have h1 := vonMangoldt_nonneg (n := m)
          have h2 := vonMangoldt_nonneg (n := n)
          positivity
        exact mul_le_mul_of_nonneg_left (hw n hn m hm) ht
    _ = (2 / Real.log 2) * ∑ n ∈ Finset.Icc 1 X,
          ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
            Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (2 / Real.log 2)
          * (Real.log X ^ 2 * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)
              * (2 * Real.sqrt X + 1)) :=
        mul_le_mul_of_nonneg_left (far_pairs_sum_le_sharp q X hq hX)
          (div_pos (by norm_num) hlog2).le

/-- **Case (iii) weighted** — the opposite-sign near-diagonal class
    `m + n ≡ 0 (mod q)`, `m = n + j`, `1 ≤ j ≤ n`, with the oscillatory
    weight in place.  This is the one class where the `min(T, ·)` window
    genuinely matters: the weight is bounded by exactly the
    `min T (2/log((n+j)/n))` that `opp_sign_near_pairs_le` consumes. -/
theorem opp_sign_near_weighted_le (q X : ℕ) (T : ℝ) (hq : 3 ≤ q)
    (hc : Nat.Coprime (q - 2) q) (hX : 1 ≤ X)
    {α β : ℝ} (hab : α ≤ β) (hlen : β - α ≤ T) :
    ∑ n ∈ Finset.Icc 1 X,
      ∑ j ∈ (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0),
        Λ (n + j) * Λ n * (Real.sqrt ((n : ℝ) * (n + j)))⁻¹
          * ‖∫ τ in α..β,
              (((n : ℝ) / (n + j) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ 4 * Real.log (2 * X)
          * (Real.log X * (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))
             + (1 + Real.log X) * ((Real.log 4 + 4) * X) / q) := by
  have hT : (0 : ℝ) ≤ T := le_trans (by linarith) hlen
  -- pointwise: the weight is exactly the min(T,·) window of case (iii)
  have hw : ∀ n ∈ Finset.Icc 1 X,
      ∀ j ∈ (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0),
      ‖∫ τ in α..β, (((n : ℝ) / (n + j) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
        ≤ min T (2 / Real.log ((n + j : ℝ) / n)) := by
    intro n hn j hj
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj.1.1
    have hnj' : (0 : ℝ) < (n : ℝ) + j := by linarith
    have hx : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + j) := div_pos hn' hnj'
    have hx1 : (n : ℝ) / ((n : ℝ) + j) ≠ 1 :=
      ne_of_lt ((div_lt_one hnj').mpr (by linarith))
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) + j) / n := by
      rw [le_div_iff₀ hn']
      linarith
    have habs : |Real.log ((n : ℝ) / ((n : ℝ) + j))|
        = Real.log (((n : ℝ) + j) / n) := by
      rw [show ((n : ℝ) / ((n : ℝ) + j)) = (((n : ℝ) + j) / n)⁻¹ by
            rw [inv_div],
        Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg hge1)]
    have hle := cpow_weight_le_min (T := T) hx hx1 hab hlen
    rwa [habs] at hle
  calc ∑ n ∈ Finset.Icc 1 X,
        ∑ j ∈ (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0),
          Λ (n + j) * Λ n * (Real.sqrt ((n : ℝ) * (n + j)))⁻¹
            * ‖∫ τ in α..β,
                (((n : ℝ) / (n + j) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ ∑ n ∈ Finset.Icc 1 X,
          ∑ j ∈ (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0),
            Λ (n + j) * Λ n * (Real.sqrt ((n : ℝ) * (n + j)))⁻¹
              * min T (2 / Real.log ((n + j : ℝ) / n)) := by
        apply Finset.sum_le_sum
        intro n hn
        apply Finset.sum_le_sum
        intro j hj
        have ht : (0 : ℝ) ≤ Λ (n + j) * Λ n
            * (Real.sqrt ((n : ℝ) * (n + j)))⁻¹ := by
          have h1 := vonMangoldt_nonneg (n := n + j)
          have h2 := vonMangoldt_nonneg (n := n)
          positivity
        exact mul_le_mul_of_nonneg_left (hw n hn j hj) ht
    _ ≤ 4 * Real.log (2 * X)
          * (Real.log X * (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))
             + (1 + Real.log X) * ((Real.log 4 + 4) * X) / q) :=
        opp_sign_near_pairs_le q X T hq hc hX hT

/-- **Case (iv) weighted** — the same-sign classes with the product
    frequency `(nm)^{iτ'}` in place.  The size hypothesis `hcls`
    (`nm ≥ 4` on the class) is what `mn ≡ ±1 (mod q)`, `q ≥ 5`,
    `mn ≠ 1` supplies via `four_le_of_residue`; the weight is then
    uniformly `≤ 1/log 2`, and the sharpened counting bound
    `same_sign_pairs_sum_le_sharper` absorbs the rest. -/
theorem same_sign_weighted_pairs_le (q X : ℕ) (hq : 0 < q) (hX : 1 ≤ X)
    (a : ℕ → ℕ)
    (hfib : ∀ v : ℕ, v < q →
      ((Finset.Icc 1 X).filter (fun m => a m % q = v)).card ≤ X / q + 1)
    (hcls : ∀ m ∈ Finset.Icc 1 X,
      ∀ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q), 4 ≤ n * m)
    (α β : ℝ) :
    ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
            Λ n * (Real.sqrt n)⁻¹
              * ‖∫ τ in α..β, (((n * m : ℕ) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ (1 / Real.log 2)
          * (Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1)
            + Real.log X * (Real.log X + (Real.log 4 + 4) / 2)
                * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ m ∈ Finset.Icc 1 X,
      Λ m * (Real.sqrt m)⁻¹
          * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
              Λ n * (Real.sqrt n)⁻¹
                * ‖∫ τ in α..β,
                    (((n * m : ℕ) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
        ≤ (1 / Real.log 2) * (Λ m * (Real.sqrt m)⁻¹
            * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
                Λ n * (Real.sqrt n)⁻¹) := by
    intro m hm
    have hm0 : (0 : ℝ) ≤ Λ m * (Real.sqrt m)⁻¹ := by
      have := vonMangoldt_nonneg (n := m)
      positivity
    have hinner : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
        Λ n * (Real.sqrt n)⁻¹
          * ‖∫ τ in α..β, (((n * m : ℕ) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
        ≤ (1 / Real.log 2)
            * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
                Λ n * (Real.sqrt n)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : (0 : ℝ) ≤ Λ n * (Real.sqrt n)⁻¹ := by
        have := vonMangoldt_nonneg (n := n)
        positivity
      calc Λ n * (Real.sqrt n)⁻¹
            * ‖∫ τ in α..β, (((n * m : ℕ) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
          ≤ Λ n * (Real.sqrt n)⁻¹ * (1 / Real.log 2) :=
            mul_le_mul_of_nonneg_left
              (same_sign_weight_le_const m n (hcls m hm n hn) α β) hn0
        _ = (1 / Real.log 2) * (Λ n * (Real.sqrt n)⁻¹) := by ring
    calc Λ m * (Real.sqrt m)⁻¹
          * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
              Λ n * (Real.sqrt n)⁻¹
                * ‖∫ τ in α..β,
                    (((n * m : ℕ) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
        ≤ Λ m * (Real.sqrt m)⁻¹ * ((1 / Real.log 2)
            * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
                Λ n * (Real.sqrt n)⁻¹) :=
          mul_le_mul_of_nonneg_left hinner hm0
      _ = (1 / Real.log 2) * (Λ m * (Real.sqrt m)⁻¹
            * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
                Λ n * (Real.sqrt n)⁻¹) := by ring
  calc ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
            Λ n * (Real.sqrt n)⁻¹
              * ‖∫ τ in α..β, (((n * m : ℕ) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ ∑ m ∈ Finset.Icc 1 X, (1 / Real.log 2) * (Λ m * (Real.sqrt m)⁻¹
          * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
              Λ n * (Real.sqrt n)⁻¹) := Finset.sum_le_sum hterm
    _ = (1 / Real.log 2) * ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
          * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
              Λ n * (Real.sqrt n)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (1 / Real.log 2)
          * (Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1)
            + Real.log X * (Real.log X + (Real.log 4 + 4) / 2)
                * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))) :=
        mul_le_mul_of_nonneg_left
          (same_sign_pairs_sum_le_sharper q X hq hX a hfib)
          (div_pos (by norm_num) hlog2).le

/-- **Lemma 4.4, weighted total**: the three congruence classes whose
    counting layer is machine-proved — far pairs (i), opposite-sign
    near-diagonal (iii), same-sign (iv) — with the actual (R5)
    oscillatory weights in place, in one display.  Case (ii) is absent
    for the reason recorded in the file header: its counting LHS
    (`near_pairs_bound`) is already k-indexed with the weight reduction
    folded in, and the m-indexed reindexing is P12 glue, not weight
    content. -/
theorem lemma44_weighted_total (q X : ℕ) (T : ℝ) (hq : 3 ≤ q)
    (hc : Nat.Coprime (q - 2) q) (hX : 1 ≤ X)
    (a : ℕ → ℕ)
    (hfib : ∀ v : ℕ, v < q →
      ((Finset.Icc 1 X).filter (fun m => a m % q = v)).card ≤ X / q + 1)
    (hcls : ∀ m ∈ Finset.Icc 1 X,
      ∀ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q), 4 ≤ n * m)
    {α β : ℝ} (hab : α ≤ β) (hlen : β - α ≤ T) :
    (∑ n ∈ Finset.Icc 1 X,
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
          Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
            * ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖)
      + (∑ n ∈ Finset.Icc 1 X,
          ∑ j ∈ (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0),
            Λ (n + j) * Λ n * (Real.sqrt ((n : ℝ) * (n + j)))⁻¹
              * ‖∫ τ in α..β,
                  (((n : ℝ) / (n + j) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖)
      + (∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
          * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
              Λ n * (Real.sqrt n)⁻¹
                * ‖∫ τ in α..β,
                    (((n * m : ℕ) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖)
      ≤ (2 / Real.log 2)
            * (Real.log X ^ 2 * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)
                * (2 * Real.sqrt X + 1))
        + 4 * Real.log (2 * X)
            * (Real.log X * (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))
               + (1 + Real.log X) * ((Real.log 4 + 4) * X) / q)
        + (1 / Real.log 2)
            * (Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1)
              + Real.log X * (Real.log X + (Real.log 4 + 4) / 2)
                  * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))) :=
  add_le_add
    (add_le_add (far_pairs_weighted_sum_le q X (by omega) hX α β)
      (opp_sign_near_weighted_le q X T hq hc hX hab hlen))
    (same_sign_weighted_pairs_le q X (by omega) hX a hfib hcls α β)

/-! ## Case (ii): the same-sign near-diagonal class, reindexed (P12 glue) -/

/-- **Case (ii) weighted, m-indexed** — the P12/M2 reindexing glue the
    week-one shift deferred.  The same-sign near-diagonal class
    `m ≡ n (mod q)`, `n < m < 2n`, carries the oscillatory weight
    `‖∫ (n/m)^{iτ'}‖ ≤ min(T, 2/log(m/n)) ≤ 4n/(m−n)`
    (`opp_sign_weight_le` + `near_diag_weight_le` at `j = m − n`); the
    reindexing `m = n + kq ↦ k` (a bijection onto its image inside
    `Icc 1 (n/q)`, since `q ∣ m − n` on the congruence class) lands the
    weighted sum on the counting layer's k-indexed engine, and
    `near_pairs_bound` finishes.  The m = n diagonal is excluded by
    `n < m`, so `opp_sign_weight_le`'s `m ≠ n` hypothesis — the W1
    sketch-falsity corner — is honest here. -/
theorem near_pairs_weighted_le (q X : ℕ) (T : ℝ) (hq : 0 < q) (hX : 1 ≤ X)
    {α β : ℝ} (hab : α ≤ β) (hlen : β - α ≤ T) :
    ∑ n ∈ Finset.Icc 1 X,
        ∑ m ∈ (Finset.Icc 1 X).filter
            (fun m => m % q = n % q ∧ n < m ∧ m < 2 * n),
          Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
            * ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ 4 * Real.log X * ((Real.log 4 + 4) * X * (1 + Real.log X) / q) := by
  have hlogX : (0 : ℝ) ≤ Real.log X :=
    Real.log_nonneg (by exact_mod_cast hX)
  -- Step 1 (termwise + reindex): each inner m-sum is at most
  -- `4 log X · Λ n · Σ_{k ≤ n/q} (kq)⁻¹`.
  have hstep : ∀ n ∈ Finset.Icc 1 X,
      ∑ m ∈ (Finset.Icc 1 X).filter
          (fun m => m % q = n % q ∧ n < m ∧ m < 2 * n),
        Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
          * ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
        ≤ 4 * Real.log X
            * (Λ n * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ) * q)⁻¹) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    set s := (Finset.Icc 1 X).filter
        (fun m => m % q = n % q ∧ n < m ∧ m < 2 * n) with hs
    -- the reindexing map and its target weight
    set φ : ℕ → ℕ := fun m => (m - n) / q with hφ
    set g : ℕ → ℝ :=
        fun k => 4 * Real.log X * Λ n * ((k : ℝ) * q)⁻¹ with hg
    have hg0 : ∀ k, 1 ≤ k → 0 ≤ g k := by
      intro k hk
      have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hkq : (0 : ℝ) < (k : ℝ) * q := by positivity
      simp only [hg]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hlogX) vonMangoldt_nonneg)
        (inv_nonneg.mpr hkq.le)
    -- the structural facts on the class: q ∣ m − n, and j = m − n ∈ [q, n]
    have hclass : ∀ m ∈ s, m % q = n % q ∧ n < m ∧ m < 2 * n ∧ m ≤ X := by
      intro m hm
      simp only [hs, Finset.mem_filter, Finset.mem_Icc] at hm
      exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2, hm.1.2⟩
    have hdvd : ∀ m ∈ s, q ∣ m - n := by
      intro m hm
      obtain ⟨hmod, hnm, -, -⟩ := hclass m hm
      exact (Nat.modEq_iff_dvd' hnm.le).mp (Nat.ModEq.symm hmod)
    have hrec : ∀ m ∈ s, m = n + q * φ m := by
      intro m hm
      obtain ⟨-, hnm, -, -⟩ := hclass m hm
      have h2 : q * ((m - n) / q) = m - n := Nat.mul_div_cancel' (hdvd m hm)
      simp only [hφ]
      rw [h2]
      omega
    -- termwise: each weighted summand is at most `g (φ m)`
    have hterm : ∀ m ∈ s,
        Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
          * ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
          ≤ g (φ m) := by
      intro m hm
      obtain ⟨hmod, hnm, hm2n, hmX⟩ := hclass m hm
      have hm1 : 1 ≤ m := le_trans hn1 hnm.le
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
      set j : ℕ := m - n with hj
      have hj1 : 1 ≤ j := by omega
      have hjn : j ≤ n := by omega
      have hmnj : m = n + j := by omega
      -- the weight: `min T (2/|log(m/n)|) ≤ 4n/j`
      have hW : ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
          ≤ 4 * n / j := by
        refine le_trans (opp_sign_weight_le m n (by omega) (by omega)
          (by omega) hab hlen) ?_
        have hcast : ((m : ℝ)) = ((n : ℝ) + (j : ℝ)) := by
          rw [hmnj]; push_cast; ring
        have hgt1 : (1 : ℝ) < (m : ℝ) / n := by
          rw [lt_div_iff₀ hn', one_mul]
          exact_mod_cast hnm
        have habs : |Real.log ((m : ℝ) / n)| = Real.log (((n : ℝ) + j) / n) := by
          rw [abs_of_pos (Real.log_pos hgt1), hcast]
        rw [habs]
        exact near_diag_weight_le n j T hj1 hjn
      -- the amplitude: `Λm·(√m√n)⁻¹ ≤ log X · n⁻¹`
      have hΛm : Λ m ≤ Real.log X := by
        refine le_trans vonMangoldt_le_log ?_
        exact Real.log_le_log hm' (by exact_mod_cast hmX)
      have hsq : (Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹ ≤ ((n : ℝ))⁻¹ := by
        have h1 : (Real.sqrt m)⁻¹ ≤ (Real.sqrt n)⁻¹ := by
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn')
            (Real.sqrt_le_sqrt (by exact_mod_cast hnm.le))
        calc (Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹
            ≤ (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ((n : ℝ))⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt hn'.le]
      -- assemble
      have hj' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have hWn : (0 : ℝ)
          ≤ ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖ :=
        norm_nonneg _
      have hkey : Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
            * ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
          ≤ Real.log X * Λ n * ((n : ℝ))⁻¹ * (4 * n / j) := by
        have hstep1 : Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
              * ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
            ≤ Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹) * (4 * n / j) :=
          mul_le_mul_of_nonneg_left hW
            (mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
              (by positivity))
        refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        calc Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
            = Λ m * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹) * Λ n := by ring
          _ ≤ Real.log X * ((n : ℝ))⁻¹ * Λ n := by
              refine mul_le_mul_of_nonneg_right ?_ vonMangoldt_nonneg
              exact mul_le_mul hΛm hsq (by positivity)
                (le_trans vonMangoldt_nonneg hΛm)
          _ = Real.log X * Λ n * ((n : ℝ))⁻¹ := by ring
      refine hkey.trans (le_of_eq ?_)
      -- `log X · Λn · n⁻¹ · (4n/j) = 4 log X · Λn · (kq)⁻¹` with `j = kq`
      have hjk : ((j : ℝ)) = ((φ m : ℝ)) * q := by
        have hjq : j = q * φ m := by
          have h2 : q * ((m - n) / q) = m - n := Nat.mul_div_cancel' (hdvd m hm)
          simp only [hφ]
          rw [h2]
        rw [hjq]; push_cast; ring
      simp only [hg]
      rw [← hjk]
      field_simp
    -- reindex: the m-sum is a sub-sum of the k-sum over `Icc 1 (n/q)`
    have himage : s.image φ ⊆ Finset.Icc 1 (n / q) := by
      intro k hk
      obtain ⟨m, hm, hmk⟩ := Finset.mem_image.mp hk
      obtain ⟨-, hnm, hm2n, -⟩ := hclass m hm
      have hrecm := hrec m hm
      subst hmk
      simp only [Finset.mem_Icc]
      constructor
      · -- k ≥ 1: m > n and q ∣ m − n force m − n ≥ q
        rcases Nat.eq_zero_or_pos (φ m) with h0 | h1
        · exfalso
          rw [h0, mul_zero, add_zero] at hrecm
          omega
        · exact h1
      · -- k ≤ n/q: m < 2n gives q·k < n
        have h2n : n + q * φ m < 2 * n := by rw [← hrecm]; exact hm2n
        have hqk : q * φ m < n :=
          (add_lt_add_iff_left n).mp (by rw [← two_mul]; exact h2n)
        exact (Nat.le_div_iff_mul_le hq).mpr
          (le_of_lt (by rw [Nat.mul_comm] at hqk; exact hqk))
    have hinj : ∀ m₁ ∈ s, ∀ m₂ ∈ s, φ m₁ = φ m₂ → m₁ = m₂ := by
      intro m₁ h₁ m₂ h₂ heq
      rw [hrec m₁ h₁, heq, ← hrec m₂ h₂]
    calc ∑ m ∈ s,
          Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
            * ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
        ≤ ∑ m ∈ s, g (φ m) := Finset.sum_le_sum hterm
      _ = ∑ k ∈ s.image φ, g k := (Finset.sum_image hinj).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 (n / q), g k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg himage ?_
          intro k hk _
          simp only [Finset.mem_Icc] at hk
          exact hg0 k hk.1
      _ = 4 * Real.log X
            * (Λ n * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ) * q)⁻¹) := by
          simp only [hg, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  -- Step 2: sum over n and hand off to the counting engine.
  calc ∑ n ∈ Finset.Icc 1 X,
        ∑ m ∈ (Finset.Icc 1 X).filter
            (fun m => m % q = n % q ∧ n < m ∧ m < 2 * n),
          Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
            * ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ ∑ n ∈ Finset.Icc 1 X,
          4 * Real.log X
            * (Λ n * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ) * q)⁻¹) :=
        Finset.sum_le_sum hstep
    _ = 4 * Real.log X
          * ∑ n ∈ Finset.Icc 1 X,
              Λ n * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ) * q)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ 4 * Real.log X
          * ((Real.log 4 + 4) * X * (1 + Real.log X) / q) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hlogX)
        exact near_pairs_bound q X hq hX

/-- **Lemma 4.4, weighted grand total**: all FOUR congruence classes with
    the actual (R5) oscillatory weights in place — far pairs (i),
    same-sign near-diagonal (ii, the reindexed class above), opposite-sign
    near-diagonal (iii), same-sign product classes (iv) — in one display.
    This closes the weighted layer of `lem:offdiag`; what remains for M2
    is the outer scalar `2πbL` and the division by `Tl`. -/
theorem lemma44_weighted_grand_total (q X : ℕ) (T : ℝ) (hq : 3 ≤ q)
    (hc : Nat.Coprime (q - 2) q) (hX : 1 ≤ X)
    (a : ℕ → ℕ)
    (hfib : ∀ v : ℕ, v < q →
      ((Finset.Icc 1 X).filter (fun m => a m % q = v)).card ≤ X / q + 1)
    (hcls : ∀ m ∈ Finset.Icc 1 X,
      ∀ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q), 4 ≤ n * m)
    {α β : ℝ} (hab : α ≤ β) (hlen : β - α ≤ T) :
    (∑ n ∈ Finset.Icc 1 X,
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
          Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
            * ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖)
      + (∑ n ∈ Finset.Icc 1 X,
          ∑ m ∈ (Finset.Icc 1 X).filter
              (fun m => m % q = n % q ∧ n < m ∧ m < 2 * n),
            Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
              * ‖∫ τ in α..β, (((n : ℝ) / m : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖)
      + (∑ n ∈ Finset.Icc 1 X,
          ∑ j ∈ (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0),
            Λ (n + j) * Λ n * (Real.sqrt ((n : ℝ) * (n + j)))⁻¹
              * ‖∫ τ in α..β,
                  (((n : ℝ) / (n + j) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖)
      + (∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
          * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
              Λ n * (Real.sqrt n)⁻¹
                * ‖∫ τ in α..β,
                    (((n * m : ℕ) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖)
      ≤ (2 / Real.log 2)
            * (Real.log X ^ 2 * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)
                * (2 * Real.sqrt X + 1))
        + 4 * Real.log X * ((Real.log 4 + 4) * X * (1 + Real.log X) / q)
        + 4 * Real.log (2 * X)
            * (Real.log X * (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))
               + (1 + Real.log X) * ((Real.log 4 + 4) * X) / q)
        + (1 / Real.log 2)
            * (Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1)
              + Real.log X * (Real.log X + (Real.log 4 + 4) / 2)
                  * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))) :=
  add_le_add
    (add_le_add
      (add_le_add (far_pairs_weighted_sum_le q X (by omega) hX α β)
        (near_pairs_weighted_le q X T (by omega) hX hab hlen))
      (opp_sign_near_weighted_le q X T hq hc hX hab hlen))
    (same_sign_weighted_pairs_le q X (by omega) hX a hfib hcls α β)

end ZetaGap
