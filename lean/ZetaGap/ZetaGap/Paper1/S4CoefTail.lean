/-
  ZetaGap/Paper1/S4CoefTail.lean -- Lemma lem:coef, the tail sum (line 823; milestone M6a):
  for x ≥ 3 and |c(n)| ≤ B τ₃(n) (log n)^3,

      Σ_{n>x} |c(n)| n^{−3/2} ≤ tailK · B · x^{−1/2} (log x)^5,

  with the explicit constant `tailK` (the paper's ≪_P), and the series is summable. The paper
  (line 829-830) uses partial summation; here the tail is cut into the dyadic blocks
  2^j x < n ≤ 2^{j+1} x, on each of which n^{−3/2} ≤ (2^j x)^{−1} n^{−1/2} and the finite-sum
  bound of `S4CoefSums.lean` applies with x' = 2^{j+1} x; the block bounds
  8√2 B x^{−1/2} (log x)^5 (j+2)^5 2^{−j/2} are summed with (j+2)^5 ≤ K₀ 2^{j/4}
  (from y^5/5! ≤ e^y) and the geometric series Σ 2^{−j/4} = (1 − 2^{−1/4})^{−1}.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4CoefSums

open Finset

namespace ZetaGap.Paper1

/-! ## The constants -/

/-- K₀ := 120 · 4^5 · √2 / (log 2)^5, with (j+2)^5 ≤ K₀ 2^{j/4} for every j ≥ 0. -/
noncomputable def tailK0 : ℝ := 120 * 4 ^ 5 * Real.sqrt 2 / (Real.log 2) ^ 5

/-- The ratio r := 2^{−1/4} of the geometric series. -/
noncomputable def tailR : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))

/-- tailK := 8√2 K₀ / (1 − 2^{−1/4}). -/
noncomputable def tailK : ℝ := 8 * Real.sqrt 2 * tailK0 / (1 - tailR)

theorem tailR_pos : 0 < tailR := by unfold tailR; positivity

theorem tailR_lt_one : tailR < 1 := by
  unfold tailR
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem tailK0_pos : 0 < tailK0 := by
  unfold tailK0
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

theorem tailK_pos : 0 < tailK := by
  unfold tailK
  have := tailR_lt_one; have := tailK0_pos
  have h : 0 < 1 - tailR := by linarith
  positivity

/-- (j+2)^5 ≤ K₀ 2^{j/4} (from y^5/5! ≤ e^y at y = (j+2) log 2 / 4). -/
theorem pow_five_le_tailK0_mul (j : ℕ) :
    ((j : ℝ) + 2) ^ 5 ≤ tailK0 * (2 : ℝ) ^ ((j : ℝ) / 4) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set y : ℝ := ((j : ℝ) + 2) * Real.log 2 / 4 with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 := Real.pow_div_factorial_le_exp y hy0 5
  have hfac : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac] at h1
  -- e^y = 2^{(j+2)/4} = √2 · 2^{j/4}
  have hexp : Real.exp y = Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 4) := by
    rw [hy, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    congr 1; ring
  rw [hexp] at h1
  -- y^5 = ((j+2) log 2)^5 / 4^5
  have hy5 : y ^ 5 = ((j : ℝ) + 2) ^ 5 * (Real.log 2) ^ 5 / 4 ^ 5 := by rw [hy]; ring
  rw [hy5] at h1
  have hl5 : 0 < (Real.log 2) ^ 5 := by positivity
  have key : ((j : ℝ) + 2) ^ 5 * (Real.log 2) ^ 5 ≤
      120 * 4 ^ 5 * (Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 4)) := by
    rw [div_div, div_le_iff₀ (by positivity)] at h1
    linarith
  unfold tailK0
  rw [div_mul_eq_mul_div, le_div_iff₀ hl5]
  linarith [key]

/-! ## The dyadic blocks -/

/-- Block j: ⌊2^j x⌋₊ < n ≤ ⌊2^{j+1} x⌋₊. -/
noncomputable def block (x : ℝ) (j : ℕ) : Finset ℕ := Ioc ⌊(2 : ℝ) ^ j * x⌋₊ ⌊(2 : ℝ) ^ (j + 1) * x⌋₊

theorem floor_block_mono {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    ⌊(2 : ℝ) ^ j * x⌋₊ ≤ ⌊(2 : ℝ) ^ (j + 1) * x⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hx)

/-- Σ over (⌊x⌋₊, ⌊2^{J+1}x⌋₊] is the sum over the blocks j ≤ J. -/
theorem sum_Ioc_eq_sum_blocks {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℝ) (J : ℕ) :
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊(2 : ℝ) ^ (J + 1) * x⌋₊, f n = ∑ j ∈ range (J + 1), ∑ n ∈ block x j, f n := by
  induction J with
  | zero => simp [block]
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold block
    rw [Finset.sum_Ioc_consecutive f _ (floor_block_mono hx (J + 1))]
    exact Nat.floor_mono (by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (J + 1) := one_le_pow₀ (by norm_num)
      nlinarith)

/-- The bound for one block, from the finite-sum bound at x' = 2^{j+1} x. -/
theorem sum_block_le {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ n, |c n| ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3) {x : ℝ} (hx : 3 ≤ x) (j : ℕ) :
    ∑ n ∈ block x j, |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      8 * Real.sqrt 2 * B * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 5 *
        (((j : ℝ) + 2) ^ 5 * (2 : ℝ) ^ (-((j : ℝ) / 2))) := by
  have hx0 : 0 < x := by linarith
  have hlx := one_le_log_of_three_le hx
  set X : ℝ := (2 : ℝ) ^ (j + 1) * x with hX
  have hX3 : 3 ≤ X := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    rw [hX]; nlinarith
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j * x := by positivity
  -- on the block, n^{-3/2} ≤ (2^j x)^{-1} n^{-1/2}
  have hterm : ∀ n ∈ block x j, |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      ((2 : ℝ) ^ j * x)⁻¹ * (|c n| * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro n hn
    have hn' := (mem_Ioc.mp hn).1
    have hnx : (2 : ℝ) ^ j * x < n := (Nat.floor_lt h2j.le).mp hn'
    have hn0 : (0 : ℝ) < n := h2j.trans hnx
    have hsplit : (n : ℝ) ^ (-(3 / 2 : ℝ)) = (n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; norm_num
    rw [hsplit]
    have : (n : ℝ)⁻¹ ≤ ((2 : ℝ) ^ j * x)⁻¹ := inv_anti₀ h2j hnx.le
    have h0 : 0 ≤ |c n| * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    calc |c n| * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        = (n : ℝ)⁻¹ * (|c n| * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ ((2 : ℝ) ^ j * x)⁻¹ * (|c n| * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right this h0
  have hsub : block x j ⊆ Icc 1 ⌊X⌋₊ := by
    intro n hn
    rw [mem_Icc]
    have := mem_Ioc.mp hn
    exact ⟨by omega, this.2⟩
  -- log X ≤ (j+2) log x
  have hlogX : Real.log X ≤ ((j : ℝ) + 2) * Real.log x := by
    rw [hX, Real.log_mul (by positivity) hx0.ne', Real.log_pow]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    push_cast
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  -- √X = √2 · 2^{j/2} √x and (2^j x)^{-1} √X = √2 · 2^{-j/2} x^{-1/2}
  have hsqrtX : Real.sqrt X = Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 2) * Real.sqrt x := by
    rw [hX, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow (2 : ℝ), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hcoef : ((2 : ℝ) ^ j * x)⁻¹ * Real.sqrt X =
      Real.sqrt 2 * (2 : ℝ) ^ (-((j : ℝ) / 2)) * x ^ (-(1 / 2 : ℝ)) := by
    rw [hsqrtX]
    have e1 : (2 : ℝ) ^ ((j : ℝ) / 2) * ((2 : ℝ) ^ j)⁻¹ = (2 : ℝ) ^ (-((j : ℝ) / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have e2 : Real.sqrt x * x⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hx0]; norm_num
    calc ((2 : ℝ) ^ j * x)⁻¹ * (Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 2) * Real.sqrt x)
        = Real.sqrt 2 * ((2 : ℝ) ^ ((j : ℝ) / 2) * ((2 : ℝ) ^ j)⁻¹) * (Real.sqrt x * x⁻¹) := by
          rw [mul_inv]; ring
      _ = _ := by rw [e1, e2]
  calc ∑ n ∈ block x j, |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ))
      ≤ ∑ n ∈ block x j, ((2 : ℝ) ^ j * x)⁻¹ * (|c n| * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ((2 : ℝ) ^ j * x)⁻¹ * ∑ n ∈ block x j, |c n| * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ ((2 : ℝ) ^ j * x)⁻¹ * ∑ n ∈ Icc 1 ⌊X⌋₊, |c n| * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by positivity
    _ ≤ ((2 : ℝ) ^ j * x)⁻¹ * (8 * B * Real.sqrt X * (Real.log X) ^ 5) :=
        mul_le_mul_of_nonneg_left (sum_weighted_le hB hc hX3) (by positivity)
    _ ≤ ((2 : ℝ) ^ j * x)⁻¹ * (8 * B * Real.sqrt X * (((j : ℝ) + 2) * Real.log x) ^ 5) := by
        gcongr
    _ = (((2 : ℝ) ^ j * x)⁻¹ * Real.sqrt X) * (8 * B * (((j : ℝ) + 2) * Real.log x) ^ 5) := by ring
    _ = _ := by rw [hcoef]; ring

/-- The sum of the block bounds over j < J+1 is at most K₀/(1 − r). -/
theorem sum_block_coeff_le (J : ℕ) :
    ∑ j ∈ range (J + 1), ((j : ℝ) + 2) ^ 5 * (2 : ℝ) ^ (-((j : ℝ) / 2)) ≤ tailK0 / (1 - tailR) := by
  have hr0 := tailR_pos
  have hr1 := tailR_lt_one
  calc ∑ j ∈ range (J + 1), ((j : ℝ) + 2) ^ 5 * (2 : ℝ) ^ (-((j : ℝ) / 2))
      ≤ ∑ j ∈ range (J + 1), tailK0 * tailR ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := pow_five_le_tailK0_mul j
        have h2 : (2 : ℝ) ^ ((j : ℝ) / 4) * (2 : ℝ) ^ (-((j : ℝ) / 2)) = tailR ^ j := by
          unfold tailR
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
        have hp : 0 ≤ (2 : ℝ) ^ (-((j : ℝ) / 2)) := by positivity
        calc ((j : ℝ) + 2) ^ 5 * (2 : ℝ) ^ (-((j : ℝ) / 2))
            ≤ tailK0 * (2 : ℝ) ^ ((j : ℝ) / 4) * (2 : ℝ) ^ (-((j : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right h1 hp
          _ = tailK0 * tailR ^ j := by rw [mul_assoc, h2]
    _ = tailK0 * ∑ j ∈ range (J + 1), tailR ^ j := by rw [Finset.mul_sum]
    _ ≤ tailK0 * (1 / (1 - tailR)) := by
        apply mul_le_mul_of_nonneg_left _ tailK0_pos.le
        rw [Finset.range_eq_Ico]
        have := geom_sum_Ico_le_of_lt_one hr0.le hr1 (m := 0) (n := J + 1)
        rwa [pow_zero] at this
    _ = tailK0 / (1 - tailR) := by ring

/-! ## The tail bound -/

/-- The finite-set form: for every finite s ⊂ ℕ,
    Σ_{n ∈ s, n > x} |c(n)| n^{−3/2} ≤ tailK · B · x^{−1/2} (log x)^5. -/
theorem sum_tail_finset_le {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ n, |c n| ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3) {x : ℝ} (hx : 3 ≤ x) (s : Finset ℕ) :
    ∑ n ∈ s, (if x < n then |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) ≤
      tailK * B * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 5 := by
  have hx0 : 0 ≤ x := by linarith
  have hlx := one_le_log_of_three_le hx
  obtain ⟨J, hsJ⟩ : ∃ J : ℕ, ∀ n ∈ s, n ≤ J := ⟨s.sup id, fun n hn => Finset.le_sup (f := id) hn⟩
  -- the filtered sum lies in (⌊x⌋₊, ⌊2^{J+1} x⌋₊]
  have hsub : s.filter (fun n : ℕ => x < (n : ℝ)) ⊆ Ioc ⌊x⌋₊ ⌊(2 : ℝ) ^ (J + 1) * x⌋₊ := by
    intro n hn
    rw [mem_filter] at hn
    rw [mem_Ioc, Nat.floor_lt hx0, Nat.le_floor_iff (by positivity)]
    refine ⟨hn.2, ?_⟩
    have h1 : (n : ℝ) ≤ J := by exact_mod_cast hsJ n hn.1
    have h2 : (J : ℝ) + 1 ≤ (2 : ℝ) ^ (J + 1) := by
      have := Nat.lt_two_pow_self (n := J + 1)
      exact_mod_cast this.le
    nlinarith
  rw [← Finset.sum_filter]
  calc ∑ n ∈ s.filter (fun n : ℕ => x < (n : ℝ)), |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ))
      ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊(2 : ℝ) ^ (J + 1) * x⌋₊, |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by positivity
    _ = ∑ j ∈ range (J + 1), ∑ n ∈ block x j, |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        sum_Ioc_eq_sum_blocks hx0 _ J
    _ ≤ ∑ j ∈ range (J + 1), 8 * Real.sqrt 2 * B * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 5 *
          (((j : ℝ) + 2) ^ 5 * (2 : ℝ) ^ (-((j : ℝ) / 2))) :=
        Finset.sum_le_sum fun j _ => sum_block_le hB hc hx j
    _ = 8 * Real.sqrt 2 * B * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 5 *
          ∑ j ∈ range (J + 1), ((j : ℝ) + 2) ^ 5 * (2 : ℝ) ^ (-((j : ℝ) / 2)) := by
        rw [Finset.mul_sum]
    _ ≤ 8 * Real.sqrt 2 * B * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 5 * (tailK0 / (1 - tailR)) :=
        mul_le_mul_of_nonneg_left (sum_block_coeff_le J)
          (mul_nonneg (by positivity) (pow_nonneg (by linarith) 5))
    _ = tailK * B * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 5 := by unfold tailK; ring

/-- **Lemma lem:coef, the tail** (line 823, with the explicit constant tailK · B):
    Σ_{n>x} |c(n)| n^{−3/2} ≤ tailK · B · x^{−1/2} (log x)^5 for x ≥ 3, when
    |c(n)| ≤ B τ₃(n) (log n)^3. The left side is a `tsum`; its summability is
    `summable_abs_mul_rpow` below, so the bound is not satisfied by a junk 0. -/
theorem tsum_tail_le {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ n, |c n| ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3) {x : ℝ} (hx : 3 ≤ x) :
    ∑' n : ℕ, (if x < n then |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) ≤
      tailK * B * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 5 :=
  tsum_le_of_sum_le' (mul_nonneg (by have := tailK_pos; positivity)
    (pow_nonneg (by linarith [one_le_log_of_three_le hx]) 5)) (sum_tail_finset_le hB hc hx)

/-- The series Σ_n |c(n)| n^{−3/2} converges when |c(n)| ≤ B τ₃(n) (log n)^3. -/
theorem summable_abs_mul_rpow {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ n, |c n| ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3) :
    Summable fun n : ℕ => |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  refine summable_of_sum_range_le (c := tailK * B * (3 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log 3) ^ 5 +
    8 * B * Real.sqrt 3 * (Real.log 3) ^ 5)
    (fun n => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) fun N => ?_
  have hsplit : ∀ n : ℕ, |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) =
      (if (3 : ℝ) < n then |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) +
      (if (3 : ℝ) < n then 0 else |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro n; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun n _ => hsplit n), Finset.sum_add_distrib]
  refine add_le_add (sum_tail_finset_le hB hc le_rfl _) ?_
  -- the terms with n ≤ 3
  have h3 : ∀ n ∈ range N, (if (3 : ℝ) < n then (0 : ℝ) else |c n| * (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      (if n ∈ Icc 1 3 then |c n| * (n : ℝ) ^ (-(1 / 2 : ℝ)) else 0) := by
    intro n _
    split_ifs with h1 h2 h2
    · positivity
    · exact le_rfl
    · -- n ≤ 3 and 1 ≤ n: n^{-3/2} ≤ n^{-1/2}
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp h2).1
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    · -- n = 0: the term is |c 0| · 0^{-3/2} = 0
      have h3 : (n : ℝ) ≤ 3 := not_lt.mp h1
      have h3' : n ≤ 3 := by exact_mod_cast h3
      have hn0 : n = 0 := by
        rw [mem_Icc] at h2
        omega
      subst hn0; simp
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.sum_filter]
  calc ∑ n ∈ (range N).filter (fun n => n ∈ Icc 1 3), |c n| * (n : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ ∑ n ∈ Icc 1 3, |c n| * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (mem_filter.mp hn).2)
          fun n _ _ => by positivity
    _ = ∑ n ∈ Icc 1 ⌊(3 : ℝ)⌋₊, |c n| * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [show ⌊(3 : ℝ)⌋₊ = 3 by norm_num]
    _ ≤ 8 * B * Real.sqrt 3 * (Real.log 3) ^ 5 := sum_weighted_le hB hc le_rfl

/-- Lemma lem:coef's tail for ν = 1: Σ_{n>x} |a₁(n)| n^{−3/2} ≤ tailK x^{−1/2} (log x)^5. -/
theorem tsum_tail_a1_le {x : ℝ} (hx : 3 ≤ x) :
    ∑' n : ℕ, (if x < n then |a1 n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) ≤
      tailK * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 5 := by
  have := tsum_tail_le (c := fun n => a1 n) (B := 1) zero_le_one
    (fun n => by rw [one_mul]; exact (abs_a1_le n).trans (log_sq_le_tau3_mul n)) hx
  simpa using this

/-- Lemma lem:coef's tail for ν = 2: Σ_{n>x} |a₂(n)| n^{−3/2} ≤ tailK B_P x^{−1/2} (log x)^5. -/
theorem tsum_tail_a2_le (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {x : ℝ} (hx : 3 ≤ x) :
    ∑' n : ℕ, (if x < n then |a2 θ P q n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) ≤
      tailK * Pbound P * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 5 :=
  tsum_tail_le (Pbound_nonneg P) (abs_a2_le θ P q) hx

theorem summable_abs_a1_rpow : Summable fun n : ℕ => |a1 n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
  summable_abs_mul_rpow (c := fun n => a1 n) zero_le_one
    (fun n => by rw [one_mul]; exact (abs_a1_le n).trans (log_sq_le_tau3_mul n))

theorem summable_abs_a2_rpow (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) :
    Summable fun n : ℕ => |a2 θ P q n| * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
  summable_abs_mul_rpow (Pbound_nonneg P) (abs_a2_le θ P q)

end ZetaGap.Paper1
