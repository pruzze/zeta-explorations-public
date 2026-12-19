/-
  ZetaGap/CauchyEnvelope.lean

  Machine-checked analytic core of Appendix A of the family-averaged
  Theorem E draft (zeta-explorations, 2026-08-11):

  * `pow_self_le_exp_mul_factorial` :  k^k ≤ e^k · k!
  * `pow_mul_exp_neg_le`            :  s^k e^{−as} ≤ (k/(ae))^k    (s, a > 0)
  * `cauchy_envelope_bound`         :  k! (2/t)^k e^{−2/(9t)} ≤ (k!)² 9^k
  * `ap_count_le`                   :  #{n ≤ X : n % q = a} ≤ X/q + 1
  * `ap_rsqrt_sum_le`               :  (fully proved) the
                                       partial-summation engine of Lemma 4.4(i)

  The first three together give the rigorous Gevrey envelope
  ‖h^{(k)}‖_∞ ≤ (k!)² 9^k for h(t) = e^{−1/t} modulo the Cauchy integral
  formula step (analyticity on |z−t| ≤ t/2 with Re(1/z) ≥ 2/(9t)), which
  is classical complex analysis not yet wired here.
-/
import Mathlib
import ZetaGap.Prelude.RealIrreducible

open Real Finset

namespace ZetaGap

/-- `k^k ≤ e^k · k!` : the `i = k` term of the exponential series. -/
theorem pow_self_le_exp_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ Real.exp k * (Nat.factorial k : ℝ) := by
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hterm : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp k := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (k : ℝ)) (by positivity) (k + 1)
    have hone : (k : ℝ) ^ k / (Nat.factorial k : ℝ)
        ≤ ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      apply Finset.single_le_sum
        (f := fun i => (k : ℝ) ^ i / (Nat.factorial i : ℝ))
      · intro i _
        positivity
      · simp
    exact hone.trans (by simpa using hsum)
  calc (k : ℝ) ^ k
      = ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) * (Nat.factorial k : ℝ) := by
        field_simp
    _ ≤ Real.exp k * (Nat.factorial k : ℝ) := by
        exact mul_le_mul_of_nonneg_right hterm hfac.le

/-- The Laplace-maximum inequality: for `s, a > 0`, `k ≥ 1`,
    `s^k · e^{−as} ≤ (k/(a·e))^k`.  (Sharp at `s = k/a`.) -/
theorem pow_mul_exp_neg_le (k : ℕ) (hk : 0 < k) {a s : ℝ}
    (ha : 0 < a) (hs : 0 < s) :
    s ^ k * Real.exp (-(a * s)) ≤ ((k : ℝ) / (a * Real.exp 1)) ^ k := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set u : ℝ := a * s / k with hu
  have hu0 : 0 < u := by positivity
  have h1 : u ≤ Real.exp u / Real.exp 1 := by
    have h := Real.add_one_le_exp (u - 1)
    have : u ≤ Real.exp (u - 1) := by linarith
    rwa [Real.exp_sub] at this
  have h2 : s ≤ ((k : ℝ) / (a * Real.exp 1)) * Real.exp u := by
    have hs_eq : s = (k : ℝ) * u / a := by
      rw [hu]
      field_simp [hk'.ne', ha.ne']
    rw [hs_eq]
    calc (k : ℝ) * u / a ≤ (k : ℝ) * (Real.exp u / Real.exp 1) / a := by
          gcongr
      _ = ((k : ℝ) / (a * Real.exp 1)) * Real.exp u := by
          field_simp
  have h3 : s ^ k ≤ (((k : ℝ) / (a * Real.exp 1)) * Real.exp u) ^ k :=
    pow_le_pow_left₀ hs.le h2 k
  have h4 : (((k : ℝ) / (a * Real.exp 1)) * Real.exp u) ^ k
      = ((k : ℝ) / (a * Real.exp 1)) ^ k * Real.exp (a * s) := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 1
    rw [hu]
    field_simp [hk'.ne']
  calc s ^ k * Real.exp (-(a * s))
      ≤ (((k : ℝ) / (a * Real.exp 1)) * Real.exp u) ^ k * Real.exp (-(a * s)) := by
        exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = ((k : ℝ) / (a * Real.exp 1)) ^ k
          * (Real.exp (a * s) * Real.exp (-(a * s))) := by
        rw [h4]; ring
    _ = ((k : ℝ) / (a * Real.exp 1)) ^ k := by
        rw [← Real.exp_add]; simp

/-- Appendix A.1, analytic core:
    `k! · (2/t)^k · e^{−2/(9t)} ≤ (k!)² · 9^k` for `t > 0`, `k ≥ 1`.
    (With the Cauchy integral formula on the disk `|z−t| ≤ t/2` this gives
    `‖h^{(k)}‖_∞ ≤ (k!)² 9^k` for `h(t) = e^{−1/t}`.) -/
theorem cauchy_envelope_bound (k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    (Nat.factorial k : ℝ) * (2 / t) ^ k * Real.exp (-(2 / (9 * t)))
      ≤ (Nat.factorial k : ℝ) ^ 2 * 9 ^ k := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have harg : -(2 / (9 * t)) = -((2 / 9) * (1 / t)) := by ring
  have h1 : (1 / t) ^ k * Real.exp (-((2 / 9) * (1 / t)))
      ≤ ((k : ℝ) / ((2 / 9) * Real.exp 1)) ^ k :=
    pow_mul_exp_neg_le k hk (by norm_num) (by positivity)
  have h2 : (2 / t) ^ k * Real.exp (-(2 / (9 * t)))
      ≤ (9 : ℝ) ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
    rw [harg]
    have e1 : (2 / t : ℝ) ^ k = 2 ^ k * (1 / t) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [e1, mul_assoc]
    calc (2 : ℝ) ^ k * ((1 / t) ^ k * Real.exp (-((2 / 9) * (1 / t))))
        ≤ (2 : ℝ) ^ k * ((k : ℝ) / ((2 / 9) * Real.exp 1)) ^ k := by
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (9 : ℝ) ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          have : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          field_simp
  have h3 : ((k : ℝ) / Real.exp 1) ^ k ≤ (Nat.factorial k : ℝ) := by
    have hker : ((k : ℝ) / Real.exp 1) ^ k
        = (k : ℝ) ^ k / Real.exp k := by
      rw [div_pow, ← Real.exp_natCast_mul]
      norm_num
    rw [hker, div_le_iff₀ (Real.exp_pos _)]
    calc (k : ℝ) ^ k ≤ Real.exp k * (Nat.factorial k : ℝ) :=
          pow_self_le_exp_mul_factorial k
      _ = (Nat.factorial k : ℝ) * Real.exp k := by ring
  calc (Nat.factorial k : ℝ) * (2 / t) ^ k * Real.exp (-(2 / (9 * t)))
      = (Nat.factorial k : ℝ) * ((2 / t) ^ k * Real.exp (-(2 / (9 * t)))) := by
        ring
    _ ≤ (Nat.factorial k : ℝ) * ((9 : ℝ) ^ k * ((k : ℝ) / Real.exp 1) ^ k) := by
        exact mul_le_mul_of_nonneg_left h2 hfac.le
    _ ≤ (Nat.factorial k : ℝ) * ((9 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 9 ^ k by positivity)
        exact mul_le_mul_of_nonneg_left this hfac.le
    _ = (Nat.factorial k : ℝ) ^ 2 * 9 ^ k := by ring

/-- AP-counting: at most `X/q + 1` integers in `[1, X]` lie in a fixed
    residue class mod `q` (the crude count behind Lemma 4.4(i)). -/
theorem ap_count_le (q X a : ℕ) (hq : 0 < q) :
    ((Finset.Icc 1 X).filter (fun n => n % q = a)).card ≤ X / q + 1 := by
  have hinj : Set.InjOn (fun n => n / q)
      ((Finset.Icc 1 X).filter (fun n => n % q = a)) := by
    intro m hm n hn hmn
    simp only [Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_Icc] at hm hn
    dsimp only at hmn
    have h1 := Nat.div_add_mod m q
    have h2 := Nat.div_add_mod n q
    rw [hmn] at h1
    omega
  have hmaps : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a),
      n / q ∈ Finset.range (X / q + 1) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_range]
    have : n / q ≤ X / q := Nat.div_le_div_right hn.1.2
    omega
  calc ((Finset.Icc 1 X).filter (fun n => n % q = a)).card
      ≤ (Finset.range (X / q + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = X / q + 1 := Finset.card_range _

/-- Harmonic square-root sum: `∑_{i<J} 1/√(i+1) ≤ 2√J`. -/
theorem sum_inv_sqrt_le (J : ℕ) :
    ∑ i ∈ Finset.range J, (Real.sqrt (i + 1))⁻¹ ≤ 2 * Real.sqrt J := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ha : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hb : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) :=
      Real.sqrt_pos.mpr (by positivity)
    have hab : Real.sqrt n ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have ha2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
    have hb2 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    have key : (Real.sqrt ((n : ℝ) + 1))⁻¹
        ≤ 2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt n := by
      rw [← one_div, div_le_iff₀ hb]
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]
    have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    calc ∑ i ∈ Finset.range n, (Real.sqrt (i + 1))⁻¹
          + (Real.sqrt ((n : ℕ) + 1 : ℝ))⁻¹
        ≤ 2 * Real.sqrt n + (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
          linarith [ih]
      _ ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by linarith [key]
      _ = 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [hcast]

/-- The partial-summation engine of Lemma 4.4(i):
    `∑_{n ≤ X, n ≡ a (q)} n^{−1/2} ≤ 2√X/q + 1`. -/
theorem ap_rsqrt_sum_le (q X : ℕ) (a : ℕ) (hq : 0 < q) (ha : 0 < a) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q),
        (Real.sqrt n)⁻¹
      ≤ 2 * Real.sqrt X / q + 1 := by
  set S := (Finset.Icc 1 X).filter (fun n => n % q = a % q) with hS
  set g : ℕ → ℝ := fun j => if j = 0 then 1 else (Real.sqrt (q * j))⁻¹ with hg
  have hg0 : ∀ j, 0 ≤ g j := by
    intro j
    rw [hg]
    dsimp only
    split <;> positivity
  -- termwise domination: (√n)⁻¹ ≤ g (n / q) on S
  have hdom : ∀ n ∈ S, (Real.sqrt n)⁻¹ ≤ g (n / q) := by
    intro n hn
    rw [hS] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [hg]
    dsimp only
    split
    · -- n/q = 0 : use n ≥ 1
      have h1 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hn.1.1)
      have hpos : (0 : ℝ) < Real.sqrt n := by linarith
      calc (Real.sqrt n)⁻¹ ≤ 1⁻¹ := by gcongr
        _ = 1 := by norm_num
    · -- n/q = j ≥ 1 : use n ≥ q * (n/q)
      have hle : (q * (n / q) : ℕ) ≤ n := Nat.mul_div_le n q
      have hjpos : 0 < n / q := Nat.pos_of_ne_zero (by assumption)
      have hqj : (0 : ℝ) < Real.sqrt (q * (n / q) : ℕ) := by
        apply Real.sqrt_pos.mpr
        exact_mod_cast Nat.mul_pos hq hjpos
      have : Real.sqrt (q * (n / q) : ℕ) ≤ Real.sqrt n :=
        Real.sqrt_le_sqrt (by exact_mod_cast hle)
      calc (Real.sqrt n)⁻¹ ≤ (Real.sqrt (q * (n / q) : ℕ))⁻¹ := by gcongr
        _ = (Real.sqrt ((q : ℝ) * (n / q : ℕ)))⁻¹ := by push_cast; ring_nf
  -- inject into quotient space
  have hinj : ∀ m ∈ S, ∀ n ∈ S, m / q = n / q → m = n := by
    intro m hm n hn hmn
    rw [hS] at hm hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm hn
    have h1 := Nat.div_add_mod m q
    have h2 := Nat.div_add_mod n q
    rw [hmn] at h1
    omega
  have hsub : S.image (· / q) ⊆ Finset.range (X / q + 1) := by
    intro j hj
    simp only [Finset.mem_image] at hj
    obtain ⟨n, hn, rfl⟩ := hj
    rw [hS] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_range]
    have : n / q ≤ X / q := Nat.div_le_div_right hn.1.2
    omega
  have step1 : ∑ n ∈ S, (Real.sqrt n)⁻¹ ≤ ∑ n ∈ S, g (n / q) :=
    Finset.sum_le_sum hdom
  have step2 : ∑ n ∈ S, g (n / q) = ∑ j ∈ S.image (· / q), g j :=
    (Finset.sum_image hinj).symm
  have step3 : ∑ j ∈ S.image (· / q), g j
      ≤ ∑ j ∈ Finset.range (X / q + 1), g j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hg0 j)
  -- evaluate the range sum: peel j = 0, then the sqrt algebra
  have step4 : ∑ j ∈ Finset.range (X / q + 1), g j
      ≤ 1 + 2 * Real.sqrt X / q := by
    rw [Finset.sum_range_succ']
    have hpeel : g 0 = 1 := by simp [hg]
    rw [hpeel]
    have hterm : ∀ i : ℕ, g (i + 1)
        = (Real.sqrt q)⁻¹ * (Real.sqrt (i + 1))⁻¹ := by
      intro i
      rw [hg]
      dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero i)]
      rw [show ((q : ℝ) * ((i : ℕ) + 1 : ℕ)) = (q : ℝ) * ((i : ℝ) + 1) by
        push_cast; ring]
      rw [Real.sqrt_mul (by positivity)]
      rw [mul_inv]
    have hsum : ∑ i ∈ Finset.range (X / q), g (i + 1)
        ≤ (Real.sqrt q)⁻¹ * (2 * Real.sqrt (X / q : ℕ)) := by
      calc ∑ i ∈ Finset.range (X / q), g (i + 1)
          = (Real.sqrt q)⁻¹ * ∑ i ∈ Finset.range (X / q),
              (Real.sqrt (i + 1))⁻¹ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => hterm i)
        _ ≤ (Real.sqrt q)⁻¹ * (2 * Real.sqrt (X / q : ℕ)) := by
            apply mul_le_mul_of_nonneg_left (sum_inv_sqrt_le _)
            positivity
    have hfinal : (Real.sqrt q)⁻¹ * (2 * Real.sqrt (X / q : ℕ))
        ≤ 2 * Real.sqrt X / q := by
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have hsq : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hq'
      have hcast : ((X / q : ℕ) : ℝ) ≤ (X : ℝ) / q := Nat.cast_div_le
      have h1 : Real.sqrt ((X / q : ℕ) : ℝ) ≤ Real.sqrt ((X : ℝ) / q) :=
        Real.sqrt_le_sqrt hcast
      have h2 : Real.sqrt ((X : ℝ) / q) = Real.sqrt X / Real.sqrt q :=
        Real.sqrt_div (by positivity) q
      calc (Real.sqrt q)⁻¹ * (2 * Real.sqrt (X / q : ℕ))
          ≤ (Real.sqrt q)⁻¹ * (2 * (Real.sqrt X / Real.sqrt q)) := by
            rw [← h2]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * Real.sqrt X / (Real.sqrt q * Real.sqrt q) := by
            field_simp
        _ = 2 * Real.sqrt X / q := by
            rw [Real.mul_self_sqrt hq'.le]
    linarith [hsum, hfinal]
  calc ∑ n ∈ S, (Real.sqrt n)⁻¹
      ≤ ∑ j ∈ Finset.range (X / q + 1), g j :=
        step1.trans (step2.le.trans step3)
    _ ≤ 1 + 2 * Real.sqrt X / q := step4
    _ = 2 * Real.sqrt X / q + 1 := by ring

end ZetaGap
