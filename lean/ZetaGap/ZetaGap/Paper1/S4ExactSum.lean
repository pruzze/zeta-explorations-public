/-
  ZetaGap/Paper1/S4ExactSum.lean -- Proposition prop:exact of paper 1 (lines 778-803;
  milestone M6a), the sum over the non-principal characters: from `Iexact_eq`
  (S4Exact.lean), Lemma 4.1 (M1's `sum_gaussSum_mul`, `sum_gaussSum_mul_neg`,
  `sum_gaussSum_mul_zero`), Lemma 4.2 (M1's `e_mul_inv_eq`) and W_±(r) = e(±r) V_±(r),

      Σ_{χ≠χ₀} I(χ) = ((q−1)/q) Σ_{k≤y} (b(k)/k) Σ_{(n,q)=1} a(n)
                          [e(−n q̄/k) W_+(n/kq) + e(n q̄/k) W_−(n/kq)]
                      + (1/q) Σ_{k≤y} (b(k)/k) Σ_{(n,q)=1} a(n) [V_+(n/kq) + V_−(n/kq)]

  (`exact_formula`). The inverse k̄ of k modulo q is `kbar q k = ((k : ZMod q)⁻¹).val`
  (line 755: k k̄ ≡ 1 (mod q)); the inverse q̄ of q modulo k is any `qb k` with
  q·qb k ≡ 1 (mod k) (line 770). "(n,q) = 1" is `Nat.Coprime n q`, which for q prime is
  q ∤ n, i.e. (n : ZMod q) ≠ 0 (Lemma 4.1's condition).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Exact

open DirichletCharacter Complex MeasureTheory Finset Filter

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## The inverse k̄ of k modulo q and e(n k̄/q) (lines 754-757) -/

/-- k̄ := the integer representative of (k mod q)⁻¹ (line 755: k k̄ ≡ 1 (mod q)). -/
noncomputable def kbar (q k : ℕ) : ℤ := (((k : ZMod q)⁻¹).val : ℤ)

/-- k k̄ ≡ 1 (mod q) for q prime and q ∤ k. -/
theorem kbar_spec (hq : q.Prime) {k : ℕ} (hk : (k : ZMod q) ≠ 0) :
    (k : ℤ) * kbar q k ≡ 1 [ZMOD q] := by
  have := Fact.mk hq
  rw [← ZMod.intCast_eq_intCast_iff]
  unfold kbar
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact mul_inv_cancel₀ hk

/-- (n mod q)(k mod q)⁻¹ = (n k̄ mod q). -/
theorem natCast_mul_inv_eq (hq : q.Prime) (n k : ℕ) :
    (n : ZMod q) * (k : ZMod q)⁻¹ = (((n : ℤ) * kbar q k : ℤ) : ZMod q) := by
  have := Fact.mk hq
  unfold kbar
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- e(n k̄/q) as the standard additive character at n k⁻¹ (Lemma 4.1's right side). -/
theorem stdAddChar_mul_inv_eq (hq : q.Prime) (n k : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (k : ZMod q)⁻¹) = e ((n : ℝ) * (kbar q k : ℝ) / q) := by
  rw [natCast_mul_inv_eq hq, ZMod.stdAddChar_coe]
  unfold e
  congr 1; push_cast; ring

theorem stdAddChar_neg_mul_inv_eq (hq : q.Prime) (n k : ℕ) :
    ZMod.stdAddChar (-((n : ZMod q) * (k : ZMod q)⁻¹)) =
      e (-((n : ℝ) * (kbar q k : ℝ)) / q) := by
  rw [natCast_mul_inv_eq hq, ← Int.cast_neg, ZMod.stdAddChar_coe]
  unfold e
  congr 1; push_cast; ring

/-- ‖e(x)‖ = 1. -/
theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-! ## W_±(r) = e(±r) V_±(r) (line 495) -/

theorem e_mul_V_eq_W (σ T : ℝ) (r : ℝ) : e r * V σ T 1 r = W σ T 1 r := by
  unfold W e; congr 1; push_cast; ring

theorem e_neg_mul_V_eq_W (σ T : ℝ) (r : ℝ) : e (-r) * V σ T (-1) r = W σ T (-1) r := by
  unfold W e; congr 1; push_cast; ring

theorem e_zero : e 0 = 1 := by unfold e; simp

theorem e_neg_mul_W_eq_V (σ T : ℝ) (r : ℝ) : e (-r) * W σ T 1 r = V σ T 1 r := by
  rw [← e_mul_V_eq_W, ← mul_assoc, ← e_add, neg_add_cancel, e_zero, one_mul]

theorem e_mul_W_eq_V (σ T : ℝ) (r : ℝ) : e r * W σ T (-1) r = V σ T (-1) r := by
  rw [← e_neg_mul_V_eq_W, ← mul_assoc, ← e_add, add_neg_cancel, e_zero, one_mul]

/-! ## The sum over χ ≠ χ₀ of one (k,n) term (Lemma 4.1, lines 800-802) -/

/-- Lemma 4.1 applied to the (k,n) term: for q ∤ k,
    Σ_{χ≠χ₀} cKN(χ) [V_+ + χ(−1) V_−] = (b(k)/(qk)) a(n) [((q−1)e(n k̄/q) + 1) V_+ +
    ((q−1)e(−n k̄/q) + 1) V_−] if q ∤ n, and 0 if q ∣ n. -/
theorem sum_cKN_mul (hq : q.Prime) (θ : ℝ) (P : Polynomial ℝ) (a : ℕ → ℂ) (σ T : ℝ) {k : ℕ}
    (hk : (k : ZMod q) ≠ 0) (n : ℕ) (r : ℝ) :
    ∑ χ ∈ nonprincipal q, cKN θ P q χ a k n * (V σ T 1 r + χ (-1) * V σ T (-1) r) =
      if (n : ZMod q) = 0 then 0 else
        (bcoef θ P q k : ℂ) / ((q : ℂ) * k) * a n *
          ((((q : ℂ) - 1) * ZMod.stdAddChar ((n : ZMod q) * (k : ZMod q)⁻¹) + 1) * V σ T 1 r +
           (((q : ℂ) - 1) * ZMod.stdAddChar (-((n : ZMod q) * (k : ZMod q)⁻¹)) + 1) *
             V σ T (-1) r) := by
  have := Fact.mk hq
  have h : ∀ χ : DirichletCharacter ℂ q,
      cKN θ P q χ a k n * (V σ T 1 r + χ (-1) * V σ T (-1) r) =
        (bcoef θ P q k : ℂ) / ((q : ℂ) * k) * a n *
          ((gaussSum χ⁻¹ ZMod.stdAddChar * χ n * χ⁻¹ k) * V σ T 1 r +
           (gaussSum χ⁻¹ ZMod.stdAddChar * χ n * χ⁻¹ k * χ (-1)) * V σ T (-1) r) := by
    intro χ; unfold cKN; ring
  rw [Finset.sum_congr rfl fun χ _ => h χ, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul]
  by_cases hn : (n : ZMod q) = 0
  · rw [ite_eq_left hn]
    have h0 := sum_gaussSum_mul_zero hq (k : ZMod q)
    rw [hn, h0.1, h0.2]; ring
  · rw [ite_eq_right hn, sum_gaussSum_mul hq hn hk, sum_gaussSum_mul_neg hq hn hk]

/-! ## Summability of the columns -/

/-- The (k,n) terms of `Iexact_eq` are summable in n (from the dominating series). -/
theorem summable_cKN_mul {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (χ : DirichletCharacter ℂ q) {a : ℕ → ℂ}
    (ha : SummableCoef a) {k : ℕ} (hk : 0 < k) :
    Summable fun n : ℕ => cKN θ P q χ a k n *
      (V σ T 1 (n / (k * q)) + χ (-1) * V σ T (-1) (n / (k * q))) := by
  have := Fact.mk hq
  have hhas := hasSum_integral_of_summable_integral_norm
    (fun n => integrable_Gkn hσ0 hσ1 hT θ P hq χ a hk n)
    ((ha.mul_left (rowC θ P q χ σ T k)).of_nonneg_of_le
      (fun n => integral_nonneg fun t => norm_nonneg _)
      (fun n => integral_norm_Gkn_le hσ0 hσ1 hT θ P hq χ a hk n))
  have h2 : Summable fun n : ℕ => 2 * Real.pi * (cKN θ P q χ a k n *
      (V σ T 1 (n / (k * q)) + χ (-1) * V σ T (-1) (n / (k * q)))) := by
    refine hhas.summable.congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ t : ℝ, Gkn θ P q χ σ T a k 0 (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = 0 := by
        intro t; unfold Gkn; simp [MulChar.map_zero]
      simp only [h0, integral_zero]
      unfold cKN; simp [MulChar.map_zero]
    · exact integral_Gkn_eq hσ0 hσ1 hT θ P hq χ a hk hn
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  refine (h2.mul_left (2 * Real.pi : ℂ)⁻¹).congr fun n => ?_
  rw [← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

/-- ‖V_ε(n/(kq))‖ ≤ 𝒜_ε(3/2) (2π/(kq))^{−3/2} n^{−3/2} for n ≥ 1 (Lemma 3.2 at c' = 3/2). -/
theorem norm_V_at_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ} (hε : |ε| = 1)
    (hq : 0 < q) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ‖V σ T ε (n / (k * q))‖ ≤
      Acal σ T ε (3 / 2) * (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hr : (0 : ℝ) < n / (k * q) := by positivity
  refine (norm_V_le_Acal hσ0 hσ1 hT hε hr (by norm_num : (0 : ℝ) < 3 / 2)).trans (le_of_eq ?_)
  have hpow : (2 * Real.pi * (n / (k * q))) ^ (-(3 / 2 : ℝ)) =
      (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
  rw [hpow, mul_assoc]

/-- The W-column of the right side is summable. -/
theorem summable_W_column {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (hq : q.Prime)
    {a : ℕ → ℂ} (ha : SummableCoef a) {k : ℕ} (hk : 0 < k) (c₁ c₂ : ℕ → ℝ) :
    Summable fun n : ℕ => if Nat.Coprime n q then
      a n * (e (c₁ n) * W σ T 1 (n / (k * q)) + e (c₂ n) * W σ T (-1) (n / (k * q))) else 0 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  set C := (Acal σ T 1 (3 / 2) + Acal σ T (-1) (3 / 2)) * (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ))
    with hC
  refine (ha.mul_left C).of_norm_bounded fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ¬ Nat.Coprime 0 q := by
      rw [Nat.coprime_zero_left]; exact hq.one_lt.ne'
    simp [this]
  · have h1 := norm_V_at_le hσ0 hσ1 hT (by simp : |(1 : ℝ)| = 1) hq.pos hk hn
    have h2 := norm_V_at_le hσ0 hσ1 hT (by simp : |(-1 : ℝ)| = 1) hq.pos hk hn
    have hA1 := Acal_nonneg σ T 1 (3 / 2)
    have hA2 := Acal_nonneg σ T (-1) (3 / 2)
    have hp : 0 ≤ (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) := by positivity
    have hnp : 0 ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
    have hbound : ‖a n * (e (c₁ n) * W σ T 1 (n / (k * q)) + e (c₂ n) * W σ T (-1) (n / (k * q)))‖ ≤
        C * (‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      rw [norm_mul]
      calc ‖a n‖ * ‖e (c₁ n) * W σ T 1 (n / (k * q)) + e (c₂ n) * W σ T (-1) (n / (k * q))‖
          ≤ ‖a n‖ * (‖V σ T 1 (n / (k * q))‖ + ‖V σ T (-1) (n / (k * q))‖) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_mul, norm_mul, norm_e, norm_e, norm_W, norm_W, one_mul, one_mul]
        _ ≤ ‖a n‖ * (Acal σ T 1 (3 / 2) * (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) *
              (n : ℝ) ^ (-(3 / 2 : ℝ)) + Acal σ T (-1) (3 / 2) *
              (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
            gcongr
        _ = C * (‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [hC]; ring
    split_ifs
    · exact hbound
    · simp only [norm_zero]
      exact mul_nonneg (by positivity) (SummableCoef.nonneg a n)

/-- The V-column of the right side is summable. -/
theorem summable_V_column {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (hq : q.Prime)
    {a : ℕ → ℂ} (ha : SummableCoef a) {k : ℕ} (hk : 0 < k) :
    Summable fun n : ℕ => if Nat.Coprime n q then
      a n * (V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))) else 0 := by
  have h := summable_W_column hσ0 hσ1 hT hq ha hk (fun n => -((n : ℝ) / (k * q)))
    (fun n => (n : ℝ) / (k * q))
  refine h.congr fun n => ?_
  split_ifs
  · congr 1
    rw [e_neg_mul_W_eq_V, e_mul_W_eq_V]
  · rfl

/-! ## Proposition prop:exact (lines 778-790) -/

/-- The pointwise identity of lines 801-803 for one (k,n) with (n,q) = 1: Lemma 4.1's right
    side, Lemma 4.2 and W_± = e(±r)V_± give the paper's form. -/
theorem term_identity (hq : q.Prime) (θ : ℝ) (P : Polynomial ℝ) (a : ℕ → ℂ) (σ T : ℝ) {k : ℕ}
    (hk : 0 < k) (hkq : (k : ZMod q) ≠ 0) (hkcop : Nat.Coprime k q) {qb : ℤ}
    (hqb : (q : ℤ) * qb ≡ 1 [ZMOD k]) {n : ℕ} (hn : (n : ZMod q) ≠ 0) :
    (bcoef θ P q k : ℂ) / ((q : ℂ) * k) * a n *
        ((((q : ℂ) - 1) * ZMod.stdAddChar ((n : ZMod q) * (k : ZMod q)⁻¹) + 1) *
            V σ T 1 (n / (k * q)) +
         (((q : ℂ) - 1) * ZMod.stdAddChar (-((n : ZMod q) * (k : ZMod q)⁻¹)) + 1) *
            V σ T (-1) (n / (k * q))) =
      ((q : ℂ) - 1) / q * ((bcoef θ P q k : ℂ) / k *
        (a n * (e (-((n : ℝ) * (qb : ℝ)) / k) * W σ T 1 (n / (k * q)) +
                e ((n : ℝ) * (qb : ℝ) / k) * W σ T (-1) (n / (k * q))))) +
      1 / q * ((bcoef θ P q k : ℂ) / k *
        (a n * (V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))))) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.pos.ne'
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkk := kbar_spec hq hkq
  -- Lemma 4.2 for n and for −n
  have h42 := e_mul_inv_eq (n := (n : ℤ)) hk hq.pos hkcop hkk hqb
  have h42' := e_mul_inv_eq (n := -(n : ℤ)) hk hq.pos hkcop hkk hqb
  rw [stdAddChar_mul_inv_eq hq, stdAddChar_neg_mul_inv_eq hq]
  have e1 : e ((n : ℝ) * (kbar q k : ℝ) / q) =
      e (-((n : ℝ) * (qb : ℝ)) / k) * e ((n : ℝ) / (k * q)) := by
    simp only [Int.cast_natCast] at h42
    rw [h42, neg_mul]
  have e2 : e (-((n : ℝ) * (kbar q k : ℝ)) / q) =
      e ((n : ℝ) * (qb : ℝ) / k) * e (-((n : ℝ) / (k * q))) := by
    push_cast at h42'
    rw [show -((n : ℝ) * (kbar q k : ℝ)) / q = -(n : ℝ) * (kbar q k : ℝ) / q by rw [neg_mul],
      show -((n : ℝ) / (k * q)) = -(n : ℝ) / (k * q) by rw [neg_div], h42']
    first | rfl | simp only [neg_neg]
  rw [e1, e2, ← e_mul_V_eq_W, ← e_neg_mul_V_eq_W]
  field_simp
  ring

/-- Lemma 4.1's condition in the form of the statement: for q prime, "(n,q) = 1" is
    "(n : ZMod q) ≠ 0". -/
theorem coprime_iff_natCast_ne_zero (hq : q.Prime) (n : ℕ) :
    Nat.Coprime n q ↔ (n : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]

/-- **Proposition prop:exact** (lines 778-790). Let q be prime, 0 < σ ≤ 1, T > 0, y = q^θ < q,
    a : ℕ → ℂ with Σ_n |a(n)| n^{−3/2} < ∞, and let q̄ = qb k satisfy q·q̄ ≡ 1 (mod k) for
    each 1 ≤ k ≤ y. Then
      Σ_{χ≠χ₀} I(χ) = ((q−1)/q) Σ_{k≤y} (b(k)/k) Σ_{(n,q)=1} a(n)
                          [e(−n q̄/k) W_+(n/kq) + e(n q̄/k) W_−(n/kq)]
                      + (1/q) Σ_{k≤y} (b(k)/k) Σ_{(n,q)=1} a(n) [V_+(n/kq) + V_−(n/kq)],
    with I(χ) = `Iexact θ P q χ σ T a` (lines 780-781), W_± = `W σ T (±1)`,
    V_± = `V σ T (±1)` (M4b), b = `bcoef`, e = `e`, and "(n,q) = 1" = `Nat.Coprime n q`. -/
theorem exact_formula {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (hy : ylen θ q < q) {a : ℕ → ℂ} (ha : SummableCoef a)
    (qb : ℕ → ℤ) (hqb : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k]) :
    ∑ χ ∈ nonprincipal q, Iexact θ P q χ σ T a =
      ((q : ℂ) - 1) / q * ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (bcoef θ P q k : ℂ) / k *
        ∑' n : ℕ, (if Nat.Coprime n q then a n *
          (e (-((n : ℝ) * (qb k : ℝ)) / k) * W σ T 1 (n / (k * q)) +
           e ((n : ℝ) * (qb k : ℝ) / k) * W σ T (-1) (n / (k * q))) else 0) +
      1 / q * ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (bcoef θ P q k : ℂ) / k *
        ∑' n : ℕ, (if Nat.Coprime n q then
          a n * (V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))) else 0) := by
  have := Fact.mk hq
  simp_rw [Iexact_eq hσ0 hσ1 hT θ P hq _ ha]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hky⟩ := Finset.mem_Icc.mp hk
  have hkq' : k < q := by
    have h0 : (0 : ℝ) ≤ ylen θ q := by unfold ylen; positivity
    have h1 : (k : ℝ) ≤ ylen θ q := (Nat.le_floor_iff h0).mp hky
    exact_mod_cast h1.trans_lt hy
  have hkq : (k : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hk1 h) (not_le.mpr hkq')
  have hkcop : Nat.Coprime k q := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
    exact fun h => absurd (Nat.le_of_dvd hk1 h) (not_le.mpr hkq')
  rw [← Summable.tsum_finsetSum fun χ _ => summable_cKN_mul hσ0 hσ1 hT θ P hq χ ha hk1]
  simp_rw [sum_cKN_mul hq θ P a σ T hkq]
  have hpt : ∀ n : ℕ, (if (n : ZMod q) = 0 then (0 : ℂ) else
      (bcoef θ P q k : ℂ) / ((q : ℂ) * k) * a n *
        ((((q : ℂ) - 1) * ZMod.stdAddChar ((n : ZMod q) * (k : ZMod q)⁻¹) + 1) *
            V σ T 1 (n / (k * q)) +
         (((q : ℂ) - 1) * ZMod.stdAddChar (-((n : ZMod q) * (k : ZMod q)⁻¹)) + 1) *
            V σ T (-1) (n / (k * q)))) =
      ((q : ℂ) - 1) / q * ((bcoef θ P q k : ℂ) / k * (if Nat.Coprime n q then a n *
          (e (-((n : ℝ) * (qb k : ℝ)) / k) * W σ T 1 (n / (k * q)) +
           e ((n : ℝ) * (qb k : ℝ) / k) * W σ T (-1) (n / (k * q))) else 0)) +
      1 / q * ((bcoef θ P q k : ℂ) / k * (if Nat.Coprime n q then
          a n * (V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))) else 0)) := by
    intro n
    by_cases hn : (n : ZMod q) = 0
    · have hnc : ¬ Nat.Coprime n q := by rw [coprime_iff_natCast_ne_zero hq]; exact not_not.mpr hn
      simp [hn, hnc]
    · have hnc : Nat.Coprime n q := (coprime_iff_natCast_ne_zero hq n).mpr hn
      rw [ite_eq_right hn, ite_eq_left hnc, ite_eq_left hnc]
      exact term_identity hq θ P a σ T hk1 hkq hkcop (hqb k hk) hn
  simp_rw [hpt]
  have hW := summable_W_column hσ0 hσ1 hT hq ha hk1 (fun n => -((n : ℝ) * (qb k : ℝ)) / k)
    (fun n => (n : ℝ) * (qb k : ℝ) / k)
  have hV := summable_V_column hσ0 hσ1 hT hq ha hk1
  rw [Summable.tsum_add ((hW.mul_left _).mul_left _) ((hV.mul_left _).mul_left _),
    (hW.mul_left _).tsum_mul_left, hW.tsum_mul_left, (hV.mul_left _).tsum_mul_left,
    hV.tsum_mul_left]

end ZetaGap.Paper1
