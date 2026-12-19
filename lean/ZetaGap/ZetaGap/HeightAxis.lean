/-
  ZetaGap/HeightAxis.lean

  Kernel stamps for the elementary pieces of the height-axis campaign
  (repository directory experiment-height-axis/, 22-23 Aug 2026):

  W1's empty bottom (WALL1-EXPLORATION.md Constraint A; VERDICT-W1 row (a)):

  * `residPlus` / `residMinus`   :  the least positive residues r_±(m)
        of ±m⁻¹ (mod q), as `ZMod.val` of the field inverse.
  * `residPlus_pos/lt`, `residMinus_pos/lt` :  1 ≤ r_±(m) ≤ q − 1,
        justifying "least positive residue".
  * `w1_plus_lower`              :  q + 1 ≤ m·r₊(m)   (q prime, 2 ≤ m, q ∤ m)
  * `w1_minus_lower`             :  q − 1 ≤ m·r₋(m)   (q prime, q ∤ m)
  * `w1_empty_bottom`            :  both classes at once: q − 1 ≤ m·r for
        2 ≤ m — the exact-arithmetic emptiness below the hyperbola.
  * `w1_minus_attained`          :  2·r₋(2) = q − 1 for odd prime q —
        the minus class attains q − 1, so the bound is sharp.
  * `residPlus_one`              :  r₊(1) = 1 — the m = 1 edge case the
        proposition excludes (it carries Λ(1) = 0 in the sum).

  W1's divisor lens, structural half (WALL1-EXPLORATION.md §3.1;
  VERDICT-W1 row (b)):

  * `lens_witness_plus/minus`    :  every lens pair m·r_±(m) ≤ qW yields
        k ∈ [1, W] with m ∣ kq ± 1 — the injection (m, ε) ↦ (k, ε, m).
  * `lens_card_le_plus/minus`    :  hence the lens count is at most
        ∑_{k ≤ W} d(kq ± 1)  (subset of a biUnion of divisor sets).
  * `lens_count_le`              :  both classes together ≤ 2·W·D under a
        HYPOTHESIS-carried maximal divisor bound
        `hd : ∀ n, 0 < n → n ≤ 2qW → d(n) ≤ D`
        (Nicolas–Robin 1983 stays a paper-level citation; per the
        standing rule it is not formalized here).

  K-box envelope arithmetic (TAIL-REWRITE.md §5):

  * `kboxF` / `kboxPhi`          :  F(x) = 4x⁻²·min(1, (K/(wx))^{2K}) and
        Φ(D) = K·log(wD/K)  (the memo's log⁺ agrees with log on the
        stated domain wD ≥ K).
  * `kboxG_eval`                 :  ∫_D^∞ F = 4/((2K+1)D)·(K/(wD))^{2K}
        exactly, for wD ≥ K   (Mathlib rpow improper integral).
  * `kboxIntG_eval`              :  ∫_D^∞ G = 4/(2K(2K+1))·(K/(wD))^{2K}
        exactly (iterated), for K ≥ 1, wD ≥ K.
  * `kbox_exp_neg_two_phi`       :  e^{−2Φ(D)} = (K/(wD))^{2K}.
  * `kbox_col_constant_le_one`   :  4/((2K+1)D) + 4/(2K(2K+1)) ≤ 2/K ≤ 1
        for K ≥ 2, D ≥ 1 — hence C_col ≤ 1.
  * `kbox_E4`                    :  (E4) with C_col = 1:
        G(D) + ∫_D^∞ G ≤ e^{−2Φ(D)}  for K ≥ 2, D ≥ 1, wD ≥ K.
  * `kbox_doubling`              :  F(D) ≤ e^{(2K+2)/D}·F(D+1) on wD ≥ K —
        the (E2) doubling bound.
  * `kbox_phi_at_suppression`    :  2Φ(D₀) = 2K at D₀ = eK/w.
  * `kbox_S_holds`               :  with K = ⌈(λl/4)(1+ε₀/4)⌉ the
        suppression condition (S): (λl/2)(1+ε₀/4) ≤ 2Φ(D₀).

  Everything Weil-shaped (the bulk completion, §3.2) is deliberately
  absent: the Weil bound is not in Mathlib and stays a paper-level
  import, per VERDICT-W1's recommendation for the Lean arm.
-/
import Mathlib
import ZetaGap.Prelude.RealIrreducible

open MeasureTheory

namespace ZetaGap

/-! ## W1's empty bottom -/

/-- The least positive residue `r₊(m)` of `m⁻¹ (mod q)`, as the `ZMod.val`
    of the field inverse.  For `q` prime and `q ∤ m` this lies in `[1, q−1]`
    (`residPlus_pos`, `residPlus_lt`) and satisfies `m·r₊(m) ≡ 1 (mod q)`. -/
noncomputable def residPlus (q m : ℕ) : ℕ := ((m : ZMod q)⁻¹).val

/-- The least positive residue `r₋(m)` of `−m⁻¹ (mod q)`. -/
noncomputable def residMinus (q m : ℕ) : ℕ := (-(m : ZMod q)⁻¹).val

/-- Arithmetic core, plus class: a natural `P ≥ 2` with `P % q = 1` is at
    least `q + 1` (it is `kq + 1` with `k ≥ 1`). -/
theorem succ_le_of_mod_eq_one {q P : ℕ} (hP : 2 ≤ P)
    (h : P % q = 1) : q + 1 ≤ P := by
  have hdm := Nat.div_add_mod P q
  rw [h] at hdm
  rcases Nat.eq_zero_or_pos (P / q) with h0 | h1
  · rw [h0] at hdm; omega
  · have : q * 1 ≤ q * (P / q) := Nat.mul_le_mul_left q h1
    omega

/-- Arithmetic core, minus class: a natural with `P % q = q − 1` is at
    least `q − 1`. -/
theorem pred_le_of_mod_eq_pred {q P : ℕ} (h : P % q = q - 1) :
    q - 1 ≤ P := h ▸ Nat.mod_le P q

section resid

variable {q m : ℕ}

private theorem cast_ne_zero_of_not_dvd (hmq : ¬ q ∣ m) :
    (m : ZMod q) ≠ 0 := by
  simpa [CharP.cast_eq_zero_iff (ZMod q) q m] using hmq

/-- `m · r₊(m) ≡ 1 (mod q)` for `q` prime, `q ∤ m`. -/
theorem residPlus_modEq (hq : q.Prime) (hmq : ¬ q ∣ m) :
    m * residPlus q m ≡ 1 [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  have hm0 : (m : ZMod q) ≠ 0 := cast_ne_zero_of_not_dvd hmq
  have hval : ((residPlus q m : ℕ) : ZMod q) = (m : ZMod q)⁻¹ := by
    simp [residPlus, ZMod.natCast_val, ZMod.cast_id]
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [hval]
  exact ZMod.mul_inv_of_unit _ (isUnit_iff_ne_zero.mpr hm0)

/-- `m · r₋(m) ≡ q − 1 (mod q)` for `q` prime, `q ∤ m`. -/
theorem residMinus_modEq (hq : q.Prime) (hmq : ¬ q ∣ m) :
    m * residMinus q m ≡ q - 1 [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  have hm0 : (m : ZMod q) ≠ 0 := cast_ne_zero_of_not_dvd hmq
  have hval : ((residMinus q m : ℕ) : ZMod q) = -(m : ZMod q)⁻¹ := by
    simp [residMinus, ZMod.natCast_val, ZMod.cast_id]
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [hval, Nat.cast_sub hq.one_le]
  push_cast
  rw [ZMod.natCast_self, zero_sub, mul_neg,
    ZMod.mul_inv_of_unit _ (isUnit_iff_ne_zero.mpr hm0)]

/-- `r₊(m) ≥ 1` — the residue is positive. -/
theorem residPlus_pos (hq : q.Prime) (hmq : ¬ q ∣ m) :
    0 < residPlus q m := by
  have : Fact q.Prime := ⟨hq⟩
  have hm0 : (m : ZMod q) ≠ 0 := cast_ne_zero_of_not_dvd hmq
  refine Nat.pos_of_ne_zero (fun h0 => ?_)
  exact inv_ne_zero hm0 ((ZMod.val_eq_zero _).mp h0)

/-- `r₋(m) ≥ 1` — the residue is positive. -/
theorem residMinus_pos (hq : q.Prime) (hmq : ¬ q ∣ m) :
    0 < residMinus q m := by
  have : Fact q.Prime := ⟨hq⟩
  have hm0 : (m : ZMod q) ≠ 0 := cast_ne_zero_of_not_dvd hmq
  refine Nat.pos_of_ne_zero (fun h0 => ?_)
  exact neg_ne_zero.mpr (inv_ne_zero hm0) ((ZMod.val_eq_zero _).mp h0)

/-- `r₊(m) ≤ q − 1`. -/
theorem residPlus_lt (hq : q.Prime) : residPlus q m < q := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  exact ZMod.val_lt _

/-- `r₋(m) ≤ q − 1`. -/
theorem residMinus_lt (hq : q.Prime) : residMinus q m < q := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  exact ZMod.val_lt _

/-- **W1 empty bottom, plus class**: for `q` prime, `q ∤ m`, `m ≥ 2`,
    the plus class sits strictly above the hyperbola: `m·r₊(m) ≥ q + 1`. -/
theorem w1_plus_lower (hq : q.Prime) (hm : 2 ≤ m) (hmq : ¬ q ∣ m) :
    q + 1 ≤ m * residPlus q m := by
  have hmod : (m * residPlus q m) % q = 1 % q := residPlus_modEq hq hmq
  rw [Nat.mod_eq_of_lt hq.one_lt] at hmod
  have hP : 2 ≤ m * residPlus q m := by
    calc 2 = 2 * 1 := by omega
    _ ≤ m * residPlus q m := Nat.mul_le_mul hm (residPlus_pos hq hmq)
  exact succ_le_of_mod_eq_one hP hmod

/-- **W1 empty bottom, minus class**: for `q` prime, `q ∤ m`,
    `m·r₋(m) ≥ q − 1`.  (Holds already for `m = 1`, where `r₋(1) = q − 1`.) -/
theorem w1_minus_lower (hq : q.Prime) (hmq : ¬ q ∣ m) :
    q - 1 ≤ m * residMinus q m := by
  have hq2 := hq.two_le
  have hmod : (m * residMinus q m) % q = (q - 1) % q := residMinus_modEq hq hmq
  rw [Nat.mod_eq_of_lt (by omega : q - 1 < q)] at hmod
  exact pred_le_of_mod_eq_pred hmod

/-- **W1 empty bottom, both classes** (WALL1-EXPLORATION Constraint A):
    for `q` prime, `2 ≤ m`, `q ∤ m`, both products sit at or above `q − 1`;
    the plus class in fact clears `q + 1`. -/
theorem w1_empty_bottom (hq : q.Prime) (hm : 2 ≤ m) (hmq : ¬ q ∣ m) :
    q - 1 ≤ m * residMinus q m ∧ q + 1 ≤ m * residPlus q m :=
  ⟨w1_minus_lower hq hmq, w1_plus_lower hq hm hmq⟩

end resid

/-- The `m = 1` edge case: `r₊(1) = 1`, so `1·r₊(1) = 1 < q − 1`; this is
    why Proposition W1 restricts to `m ≥ 2` (the `m = 1` term of the sum
    carries `Λ(1) = 0`, `ArithmeticFunction.vonMangoldt_apply_one`). -/
theorem residPlus_one (q : ℕ) (hq : q.Prime) : residPlus q 1 = 1 := by
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  simp [residPlus, ZMod.val_one]

/-- **Sharpness of the minus class**: for an odd prime `q`, the pair
    `m = 2`, `r₋(2) = (q−1)/2` attains `2·r₋(2) = q − 1` exactly. -/
theorem w1_minus_attained (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    2 * residMinus q 2 = q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, ht⟩ := hq.odd_of_ne_two hq2
  -- `n := t` is `(q−1)/2`; show `−(2 : ZMod q)⁻¹ = n` and take `val`s.
  have h2dvd : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have h20 : ((2 : ℕ) : ZMod q) ≠ 0 := cast_ne_zero_of_not_dvd h2dvd
  have h2n : ((2 : ℕ) : ZMod q) * (t : ZMod q) = -1 := by
    have hcast : ((2 * t : ℕ) : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
      congr 1; omega
    rw [Nat.cast_sub hq.one_le] at hcast
    push_cast at hcast ⊢
    rw [hcast, ZMod.natCast_self, zero_sub]
  have hinv : ((2 : ℕ) : ZMod q)⁻¹ = -(t : ZMod q) :=
    inv_eq_of_mul_eq_one_right (by rw [mul_neg, h2n, neg_neg])
  have hval : residMinus q 2 = t := by
    unfold residMinus
    rw [hinv, neg_neg, ZMod.val_cast_of_lt (by omega : t < q)]
  omega

/-! ## W1's divisor lens, structural half -/

/-- **Lens witness, plus class**: a lens pair `m·r₊(m) ≤ qW` produces
    `k ∈ [1, W]` with `m ∣ kq + 1` — the injection `(m, +) ↦ (k, +, m)`
    of WALL1-EXPLORATION §3.1 (the witness is `k = (m·r₊(m))/q`, and `m`
    itself is recoverable from the image, so the map is injective). -/
theorem lens_witness_plus {q W m : ℕ} (hq : q.Prime) (hm : 2 ≤ m)
    (hmq : ¬ q ∣ m) (hlens : m * residPlus q m ≤ q * W) :
    ∃ k, 1 ≤ k ∧ k ≤ W ∧ m ∣ k * q + 1 := by
  have hq2 := hq.two_le
  have hmod : (m * residPlus q m) % q = 1 % q := residPlus_modEq hq hmq
  rw [Nat.mod_eq_of_lt hq.one_lt] at hmod
  have hlow : q + 1 ≤ m * residPlus q m := w1_plus_lower hq hm hmq
  have hdm := Nat.div_add_mod (m * residPlus q m) q
  rw [hmod] at hdm
  obtain ⟨k, hkdef⟩ : ∃ k, q * k + 1 = m * residPlus q m := ⟨_, hdm⟩
  clear hdm
  refine ⟨k, ?_, ?_, ?_⟩
  · -- 1 ≤ k: k = 0 would force m·r₊(m) = 1 < q + 1
    rcases Nat.eq_zero_or_pos k with h0 | h1
    · subst h0; simp at hkdef; omega
    · exact h1
  · -- k ≤ W from q·k + 1 ≤ q·W
    have hqk : q * k ≤ q * W := by omega
    exact Nat.le_of_mul_le_mul_left hqk hq.pos
  · -- m ∣ k·q + 1 = m·r₊(m)
    have heq : k * q + 1 = m * residPlus q m := by rw [mul_comm]; exact hkdef
    rw [heq]; exact dvd_mul_right m _

/-- **Lens witness, minus class**: a lens pair `m·r₋(m) ≤ qW` produces
    `k ∈ [1, W]` with `m ∣ kq − 1` — the injection `(m, −) ↦ (k, −, m)`. -/
theorem lens_witness_minus {q W m : ℕ} (hq : q.Prime)
    (hmq : ¬ q ∣ m) (hlens : m * residMinus q m ≤ q * W) :
    ∃ k, 1 ≤ k ∧ k ≤ W ∧ m ∣ k * q - 1 := by
  have hq2 := hq.two_le
  have hmod : (m * residMinus q m) % q = (q - 1) % q := residMinus_modEq hq hmq
  rw [Nat.mod_eq_of_lt (by omega : q - 1 < q)] at hmod
  have hdm := Nat.div_add_mod (m * residMinus q m) q
  rw [hmod] at hdm
  obtain ⟨j, hjdef⟩ : ∃ j, q * j + (q - 1) = m * residMinus q m := ⟨_, hdm⟩
  clear hdm
  have hsucc : q * (j + 1) = m * residMinus q m + 1 := by
    rw [Nat.mul_succ]; omega
  refine ⟨j + 1, by omega, ?_, ?_⟩
  · -- j + 1 ≤ W: otherwise (j+1)q − 1 ≥ qW + q − 1 > qW
    by_contra hgt
    have hW1 : W + 1 ≤ j + 1 := by omega
    have hmono : q * (W + 1) ≤ q * (j + 1) := Nat.mul_le_mul_left q hW1
    have hWsucc : q * (W + 1) = q * W + q := Nat.mul_succ q W
    omega
  · -- m ∣ (j+1)q − 1 = m·r₋(m)
    have heq : (j + 1) * q - 1 = m * residMinus q m := by
      rw [mul_comm (j + 1) q]; omega
    rw [heq]; exact dvd_mul_right m _

/-- **Lens count, plus class**: the number of `m ∈ [2, X]`, `X < q`, whose
    plus pair lies in the lens `m·r₊(m) ≤ qW` is at most
    `∑_{k=1}^{W} d(kq + 1)` — every such `m` is a divisor of some `kq + 1`,
    `k ≤ W` (polylog-many integers). -/
theorem lens_card_le_plus (q W X : ℕ) (hq : q.Prime) (hX : X < q) :
    (((Finset.Icc 2 X).filter (fun m => m * residPlus q m ≤ q * W)).card)
      ≤ ∑ k ∈ Finset.Icc 1 W, (k * q + 1).divisors.card := by
  have hsub : ((Finset.Icc 2 X).filter (fun m => m * residPlus q m ≤ q * W))
      ⊆ (Finset.Icc 1 W).biUnion (fun k => (k * q + 1).divisors) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm2, hmX⟩, hlens⟩ := hm
    have hmq : ¬ q ∣ m := fun h =>
      absurd (Nat.le_of_dvd (by omega) h) (by omega)
    obtain ⟨k, hk1, hkW, hdvd⟩ := lens_witness_plus hq hm2 hmq hlens
    rw [Finset.mem_biUnion]
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkW⟩,
      Nat.mem_divisors.mpr ⟨hdvd, by positivity⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- **Lens count, minus class**: at most `∑_{k=1}^{W} d(kq − 1)`. -/
theorem lens_card_le_minus (q W X : ℕ) (hq : q.Prime) (hX : X < q) :
    (((Finset.Icc 2 X).filter (fun m => m * residMinus q m ≤ q * W)).card)
      ≤ ∑ k ∈ Finset.Icc 1 W, (k * q - 1).divisors.card := by
  have hsub : ((Finset.Icc 2 X).filter (fun m => m * residMinus q m ≤ q * W))
      ⊆ (Finset.Icc 1 W).biUnion (fun k => (k * q - 1).divisors) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm2, hmX⟩, hlens⟩ := hm
    have hmq : ¬ q ∣ m := fun h =>
      absurd (Nat.le_of_dvd (by omega) h) (by omega)
    obtain ⟨k, hk1, hkW, hdvd⟩ := lens_witness_minus hq hmq hlens
    rw [Finset.mem_biUnion]
    have hkq : 1 ≤ k * q := le_trans hq.one_le
      (le_trans (Nat.le_mul_of_pos_left q hk1) le_rfl)
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkW⟩,
      Nat.mem_divisors.mpr ⟨hdvd, by
        have := hq.two_le
        have : 2 ≤ k * q := le_trans this (Nat.le_mul_of_pos_left q hk1)
        omega⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- **Lens count, both classes** (WALL1-EXPLORATION §3.1): under a
    hypothesis-carried maximal divisor bound `d(n) ≤ D` for `n ≤ 2qW`
    (Nicolas–Robin 1983 at the paper level), the lens holds at most
    `2·W·D` pairs.  The `2qW` reach suffices: `kq + 1 ≤ qW + 1 ≤ 2qW`
    and `kq − 1 < qW ≤ 2qW` for `k ≤ W`, `1 ≤ W`. -/
theorem lens_count_le (q W X D : ℕ) (hq : q.Prime) (hX : X < q) (hW : 1 ≤ W)
    (hd : ∀ n, 0 < n → n ≤ 2 * q * W → n.divisors.card ≤ D) :
    (((Finset.Icc 2 X).filter (fun m => m * residPlus q m ≤ q * W)).card)
      + (((Finset.Icc 2 X).filter (fun m => m * residMinus q m ≤ q * W)).card)
      ≤ 2 * W * D := by
  have hq2 := hq.two_le
  have hplus := lens_card_le_plus q W X hq hX
  have hminus := lens_card_le_minus q W X hq hX
  have hsum_plus : ∑ k ∈ Finset.Icc 1 W, (k * q + 1).divisors.card ≤ W * D := by
    calc ∑ k ∈ Finset.Icc 1 W, (k * q + 1).divisors.card
        ≤ ∑ _k ∈ Finset.Icc 1 W, D := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [Finset.mem_Icc] at hk
          refine hd _ (by omega) ?_
          -- k·q + 1 ≤ q·W + 1 ≤ 2·q·W
          have h1 : k * q ≤ q * W := by
            calc k * q ≤ W * q := Nat.mul_le_mul_right q hk.2
              _ = q * W := mul_comm W q
          have h2 : 2 * 1 ≤ q * W := Nat.mul_le_mul hq2 hW
          have h3 : 2 * q * W = 2 * (q * W) := by ring
          omega
      _ = W * D := by rw [Finset.sum_const, Nat.card_Icc]; simp
  have hsum_minus : ∑ k ∈ Finset.Icc 1 W, (k * q - 1).divisors.card ≤ W * D := by
    calc ∑ k ∈ Finset.Icc 1 W, (k * q - 1).divisors.card
        ≤ ∑ _k ∈ Finset.Icc 1 W, D := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [Finset.mem_Icc] at hk
          have hkq : 2 ≤ k * q := le_trans hq2 (Nat.le_mul_of_pos_left q hk.1)
          refine hd _ (by omega) ?_
          -- k·q − 1 ≤ q·W ≤ 2·q·W
          have h1 : k * q ≤ q * W := by
            calc k * q ≤ W * q := Nat.mul_le_mul_right q hk.2
              _ = q * W := mul_comm W q
          have h3 : 2 * q * W = 2 * (q * W) := by ring
          omega
      _ = W * D := by rw [Finset.sum_const, Nat.card_Icc]; simp
  have hWD : 2 * W * D = W * D + W * D := by ring
  omega

/-! ## K-box envelope arithmetic (TAIL-REWRITE §5) -/

/-- The K-box envelope `F(x) = 4x⁻²·min(1, (K/(wx))^{2K})`
    (TAIL-REWRITE §5; the power branch is active for `wx ≥ K`). -/
noncomputable def kboxF (K : ℕ) (w x : ℝ) : ℝ :=
  4 / x ^ 2 * min 1 (((K : ℝ) / (w * x)) ^ (2 * K))

/-- The K-box suppression exponent `Φ(D) = K·log(wD/K)` (equal to the
    memo's `K·log⁺(wD/K)` on the stated domain `wD ≥ K`). -/
noncomputable def kboxPhi (K : ℕ) (w D : ℝ) : ℝ :=
  K * Real.log (w * D / K)

/-- On the power branch (`wx ≥ K`), the min in `kboxF` resolves. -/
theorem kboxF_eq_of_le (K : ℕ) {w x : ℝ} (hw : 0 < w) (hx : 0 < x)
    (hKx : (K : ℝ) ≤ w * x) :
    kboxF K w x = 4 / x ^ 2 * ((K : ℝ) / (w * x)) ^ (2 * K) := by
  unfold kboxF
  rw [min_eq_right (pow_le_one₀ (by positivity)
    ((div_le_one (by positivity)).mpr hKx))]

/-- `e^{−2Φ(D)} = (K/(wD))^{2K}` — the suppression exponent in algebraic
    form (K ≥ 1, w, D > 0). -/
theorem kbox_exp_neg_two_phi (K : ℕ) (hK : 1 ≤ K) {w D : ℝ} (hw : 0 < w)
    (hD : 0 < D) :
    Real.exp (-(2 * kboxPhi K w D)) = ((K : ℝ) / (w * D)) ^ (2 * K) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : -(2 * kboxPhi K w D)
      = ((2 * K : ℕ) : ℝ) * Real.log ((w * D / (K : ℝ))⁻¹) := by
    unfold kboxPhi
    rw [Real.log_inv]
    push_cast
    ring
  rw [h1, Real.exp_natCast_mul,
    Real.exp_log (by positivity : (0 : ℝ) < (w * D / (K : ℝ))⁻¹), inv_div]

/-- **Exact tail integral** (TAIL-REWRITE §5, (E4) first half):
    `∫_D^∞ F(u) du = 4/((2K+1)D) · (K/(wD))^{2K}` for `wD ≥ K`, `D > 0`.
    With `kbox_exp_neg_two_phi` this is the memo's
    `G(D) = 4/((2K+1)D)·e^{−2Φ(D)}`. -/
theorem kboxG_eval (K : ℕ) {w D : ℝ} (hw : 0 < w) (hD : 0 < D)
    (hKD : (K : ℝ) ≤ w * D) :
    ∫ u in Set.Ioi D, kboxF K w u
      = 4 / ((2 * (K : ℝ) + 1) * D) * ((K : ℝ) / (w * D)) ^ (2 * K) := by
  have hcongr : Set.EqOn (kboxF K w)
      (fun u => (4 * ((K : ℝ) / w) ^ (2 * K)) * u ^ (-(2 * (K : ℝ) + 2)))
      (Set.Ioi D) := by
    intro u hu
    have hu0 : 0 < u := hD.trans hu
    have hKu : (K : ℝ) ≤ w * u :=
      hKD.trans (by nlinarith [Set.mem_Ioi.mp hu])
    rw [kboxF_eq_of_le K hw hu0 hKu]
    have hr : u ^ (-(2 * (K : ℝ) + 2)) = (u ^ (2 * K + 2) : ℝ)⁻¹ := by
      rw [show -(2 * (K : ℝ) + 2) = -(((2 * K + 2 : ℕ) : ℝ)) by push_cast; ring,
        Real.rpow_neg hu0.le, Real.rpow_natCast]
    simp only [hr]
    have hcancel : u ^ (2 * K) * u⁻¹ ^ (2 * K) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hu0.ne', one_pow]
    field_simp [hu0.ne', hw.ne']
    linear_combination ((K : ℝ) ^ (2 * K) * u ^ 2 * w⁻¹ ^ (2 * K)) * hcancel
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_rpow_of_lt (by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      linarith : -(2 * (K : ℝ) + 2) < -1) hD]
  have h1 : -(2 * (K : ℝ) + 2) + 1 = -(((2 * K + 1 : ℕ) : ℝ)) := by
    push_cast; ring
  rw [h1, Real.rpow_neg hD.le, Real.rpow_natCast]
  have hden : (2 * (K : ℝ) + 1) ≠ 0 := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have hcancelD : D ^ (2 * K) * D⁻¹ ^ (2 * K) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hD.ne', one_pow]
  push_cast
  field_simp [hD.ne', hw.ne', hden]
  linear_combination (-((K : ℝ) ^ (2 * K) * w⁻¹ ^ (2 * K) * D)) * hcancelD

/-- **Exact iterated tail integral** (TAIL-REWRITE §5, (E4) second half):
    `∫_D^∞ G(u) du = 4/(2K(2K+1)) · (K/(wD))^{2K}` for `K ≥ 1`, `wD ≥ K`,
    `D > 0`, with `G(u) = ∫_u^∞ F`. -/
theorem kboxIntG_eval (K : ℕ) (hK : 1 ≤ K) {w D : ℝ} (hw : 0 < w)
    (hD : 0 < D) (hKD : (K : ℝ) ≤ w * D) :
    ∫ u in Set.Ioi D, (∫ v in Set.Ioi u, kboxF K w v)
      = 4 / (2 * (K : ℝ) * (2 * (K : ℝ) + 1)) * ((K : ℝ) / (w * D)) ^ (2 * K) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hcongr : Set.EqOn (fun u => ∫ v in Set.Ioi u, kboxF K w v)
      (fun u => (4 * ((K : ℝ) / w) ^ (2 * K) / (2 * (K : ℝ) + 1))
        * u ^ (-(2 * (K : ℝ) + 1)))
      (Set.Ioi D) := by
    intro u hu
    have hu0 : 0 < u := hD.trans hu
    have hKu : (K : ℝ) ≤ w * u :=
      hKD.trans (by nlinarith [Set.mem_Ioi.mp hu])
    simp only
    rw [kboxG_eval K hw hu0 hKu]
    have hr : u ^ (-(2 * (K : ℝ) + 1)) = (u ^ (2 * K + 1) : ℝ)⁻¹ := by
      rw [show -(2 * (K : ℝ) + 1) = -(((2 * K + 1 : ℕ) : ℝ)) by push_cast; ring,
        Real.rpow_neg hu0.le, Real.rpow_natCast]
    rw [hr]
    have hden : (2 * (K : ℝ) + 1) ≠ 0 := by linarith
    have hcancel : u ^ (2 * K) * u⁻¹ ^ (2 * K) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hu0.ne', one_pow]
    field_simp [hu0.ne', hw.ne', hden]
    linear_combination ((K : ℝ) ^ (2 * K) * u * w⁻¹ ^ (2 * K)) * hcancel
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -(2 * (K : ℝ) + 1) < -1) hD]
  have h1 : -(2 * (K : ℝ) + 1) + 1 = -(((2 * K : ℕ) : ℝ)) := by
    push_cast; ring
  rw [h1, Real.rpow_neg hD.le, Real.rpow_natCast]
  have hden : (2 * (K : ℝ) + 1) ≠ 0 := by linarith
  have hcancelD : D ^ (2 * K) * D⁻¹ ^ (2 * K) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hD.ne', one_pow]
  push_cast
  field_simp [hD.ne', hw.ne', hden, hK0.ne']
  linear_combination (-((K : ℝ) ^ (2 * K) * w⁻¹ ^ (2 * K))) * hcancelD

/-- **The collection constant is at most 1** (TAIL-REWRITE §5, `C_col ≤ 1`):
    `4/((2K+1)D) + 4/(2K(2K+1)) = (≤) 2/K ≤ 1` for `K ≥ 2`, `D ≥ 1`. -/
theorem kbox_col_constant_le_one (K : ℕ) (hK : 2 ≤ K) {D : ℝ} (hD : 1 ≤ D) :
    4 / ((2 * (K : ℝ) + 1) * D) + 4 / (2 * (K : ℝ) * (2 * (K : ℝ) + 1)) ≤ 1 := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hden : (0 : ℝ) < 2 * (K : ℝ) + 1 := by linarith
  have h1 : 4 / ((2 * (K : ℝ) + 1) * D) ≤ 4 / (2 * (K : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left (by norm_num) hden
    nlinarith
  have h2 : 4 / (2 * (K : ℝ) + 1) + 4 / (2 * (K : ℝ) * (2 * (K : ℝ) + 1))
      = 2 / (K : ℝ) := by
    field_simp
    ring
  have h3 : 2 / (K : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

/-- **(E4) with `C_col = 1`** (TAIL-REWRITE §5): for `K ≥ 2`, `D ≥ 1`,
    `wD ≥ K`,
    `G(D) + ∫_D^∞ G(u) du ≤ e^{−2Φ(D)}` — the one instantiation where the
    `D₀`-prefactor genuinely disappears. -/
theorem kbox_E4 (K : ℕ) (hK : 2 ≤ K) {w D : ℝ} (hw : 0 < w) (hD : 1 ≤ D)
    (hKD : (K : ℝ) ≤ w * D) :
    (∫ u in Set.Ioi D, kboxF K w u)
      + (∫ u in Set.Ioi D, (∫ v in Set.Ioi u, kboxF K w v))
      ≤ Real.exp (-(2 * kboxPhi K w D)) := by
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  have hK1 : 1 ≤ K := le_trans one_le_two hK
  rw [kboxG_eval K hw hD0 hKD, kboxIntG_eval K hK1 hw hD0 hKD,
    kbox_exp_neg_two_phi K hK1 hw hD0]
  have hE : (0 : ℝ) ≤ ((K : ℝ) / (w * D)) ^ (2 * K) := by positivity
  calc 4 / ((2 * (K : ℝ) + 1) * D) * ((K : ℝ) / (w * D)) ^ (2 * K)
        + 4 / (2 * (K : ℝ) * (2 * (K : ℝ) + 1)) * ((K : ℝ) / (w * D)) ^ (2 * K)
      = (4 / ((2 * (K : ℝ) + 1) * D) + 4 / (2 * (K : ℝ) * (2 * (K : ℝ) + 1)))
          * ((K : ℝ) / (w * D)) ^ (2 * K) := by ring
    _ ≤ 1 * ((K : ℝ) / (w * D)) ^ (2 * K) :=
        mul_le_mul_of_nonneg_right (kbox_col_constant_le_one K hK hD) hE
    _ = ((K : ℝ) / (w * D)) ^ (2 * K) := one_mul _

/-- **(E2) doubling bound** (TAIL-REWRITE §5):
    `F(D) ≤ e^{(2K+2)/D}·F(D+1)` on the power branch `wD ≥ K`. -/
theorem kbox_doubling (K : ℕ) {w D : ℝ} (hw : 0 < w) (hD : 0 < D)
    (hKD : (K : ℝ) ≤ w * D) :
    kboxF K w D ≤ Real.exp ((2 * (K : ℝ) + 2) / D) * kboxF K w (D + 1) := by
  have hD1 : 0 < D + 1 := by linarith
  have hKD1 : (K : ℝ) ≤ w * (D + 1) := hKD.trans (by nlinarith)
  rw [kboxF_eq_of_le K hw hD hKD, kboxF_eq_of_le K hw hD1 hKD1]
  have hratio : ((D + 1) / D) ^ (2 * K + 2) ≤ Real.exp ((2 * (K : ℝ) + 2) / D) := by
    have hstep : (D + 1) / D ≤ Real.exp (1 / D) := by
      have h := Real.add_one_le_exp (1 / D)
      have heq : (D + 1) / D = 1 + 1 / D := by
        rw [add_div, div_self hD.ne']
      rw [heq]
      linarith
    calc ((D + 1) / D) ^ (2 * K + 2)
        ≤ (Real.exp (1 / D)) ^ (2 * K + 2) :=
          pow_le_pow_left₀ (by positivity) hstep _
      _ = Real.exp ((2 * (K : ℝ) + 2) / D) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          push_cast
          ring
  have hFpos : (0 : ℝ) ≤ 4 / (D + 1) ^ 2 * ((K : ℝ) / (w * (D + 1))) ^ (2 * K) := by
    positivity
  have hid : 4 / D ^ 2 * ((K : ℝ) / (w * D)) ^ (2 * K)
      = ((D + 1) / D) ^ (2 * K + 2)
        * (4 / (D + 1) ^ 2 * ((K : ℝ) / (w * (D + 1))) ^ (2 * K)) := by
    simp only [div_pow, mul_pow]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right hratio hFpos

/-- **The suppression identity** (TAIL-REWRITE §5): at `D₀ = eK/w`,
    `Φ(D₀) = K` exactly, i.e. `2Φ(D₀) = 2K`. -/
theorem kbox_phi_at_suppression (K : ℕ) (hK : 1 ≤ K) {w : ℝ} (hw : 0 < w) :
    kboxPhi K w (Real.exp 1 * K / w) = K := by
  have hK0 : ((K : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < K := by exact_mod_cast hK
    exact this.ne'
  unfold kboxPhi
  have harg : w * (Real.exp 1 * K / w) / K = Real.exp 1 := by
    field_simp
  rw [harg, Real.log_exp, mul_one]

/-- **The (S) condition holds at the memo's choice** (TAIL-REWRITE §5):
    with `K = ⌈(λl/4)(1+ε₀/4)⌉` and `D₀ = eK/w`,
    `(λl/2)(1+ε₀/4) ≤ 2Φ(D₀)` — the suppression condition (S) of §3. -/
theorem kbox_S_holds (lam l eps0 : ℝ) {w : ℝ} (hw : 0 < w)
    (hpos : 0 < lam * l / 4 * (1 + eps0 / 4)) :
    lam * l / 2 * (1 + eps0 / 4)
      ≤ 2 * kboxPhi (⌈lam * l / 4 * (1 + eps0 / 4)⌉₊) w
          (Real.exp 1 * (⌈lam * l / 4 * (1 + eps0 / 4)⌉₊ : ℝ) / w) := by
  have hK1 : 1 ≤ ⌈lam * l / 4 * (1 + eps0 / 4)⌉₊ := Nat.ceil_pos.mpr hpos
  rw [kbox_phi_at_suppression _ hK1 hw]
  have hceil := Nat.le_ceil (lam * l / 4 * (1 + eps0 / 4))
  calc lam * l / 2 * (1 + eps0 / 4)
      = 2 * (lam * l / 4 * (1 + eps0 / 4)) := by ring
    _ ≤ 2 * (⌈lam * l / 4 * (1 + eps0 / 4)⌉₊ : ℝ) := by linarith

end ZetaGap
