/-
  ZetaGap/Paper1/S4Eprime.lean -- Proposition prop:Eprime of paper 1 (lines 833-845;
  milestone M6a): with E'_ν the second line of Proposition prop:exact (line 810),

      E'_ν = (1/q) Σ_{k≤y} (b(k)/k) Σ_{(n,q)=1} a_ν(n) [V_+(n/kq) + V_−(n/kq)],

  if T ≤ q and y < q then |E'_ν| ≤ EC · B_P · B_ν · e^{1/σ²} y (1+T)^{3/2} L^5, where B₁ = 1,
  B₂ = B_P are the constants of Lemma lem:coef and EC is explicit (the paper's ≪_P). The
  proof is the paper's (lines 837-844): fix k ≤ y, put X := kq(1+T), drop the condition
  (n,q) = 1; by (eq:Vbounds) (M4b's `norm_V_le_half`, `norm_V_le_three_halves`) and Lemma
  lem:coef the terms n ≤ X contribute ≪ T (kq)^{1/2} X^{1/2} (log X)^5 and the terms n > X
  contribute ≪ e^{1/σ²} T (1+T) (kq)^{3/2} X^{−1/2} (log X)^5, both = T(1+T)^{1/2} kq (log X)^5
  up to constants; multiply by |b(k)|/(kq) ≤ B_P/(kq), sum over k ≤ y, and use log X ≤ 4L.

  Stated for a general coefficient a with ‖a(n)‖ ≤ B τ₃(n) log³ n (`Eprime_le`), then for
  a = a₁ (B = 1) and a = a₂ (B = B_P). Hypotheses: q prime, q ≥ 3 (so that X ≥ 3, the range of
  Lemma lem:coef's sums), 0 < σ, 0 < T, σ admissible for T (for (eq:Vbounds)), T ≤ q, y < q.
  `Admissible` (WeightTail.lean) uses c₂ = 600, larger than the paper's c₂ (about 29.3), so it
  is stronger than the paper's admissibility and `Eprime_le` is weaker than the paper on
  σ ∈ (1/2400, about 1/117]; the standing σ = ωL^{−1/2} is admissible in Lean's sense for
  large q (`eventually_admissible_M7`).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ExactSum
import ZetaGap.Paper1.S4CoefTail

open DirichletCharacter Complex MeasureTheory Finset Filter

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## E'_ν (line 810) -/

/-- E' := (1/q) Σ_{k≤y} (b(k)/k) Σ_{(n,q)=1} a(n) [V_+(n/kq) + V_−(n/kq)], the second line of
    Proposition prop:exact (lines 787-788, 810), for a general coefficient a. -/
noncomputable def Eprime (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (σ T : ℝ) (a : ℕ → ℂ) : ℂ :=
  1 / q * ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (bcoef θ P q k : ℂ) / k *
    ∑' n : ℕ, (if Nat.Coprime n q then
      a n * (V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))) else 0)

/-- Proposition prop:exact with the second line named E' (eq:split, line 808: the first line
    is Main_ν + E_ν). -/
theorem exact_formula_Eprime {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (hy : ylen θ q < q) {a : ℕ → ℂ} (ha : SummableCoef a)
    (qb : ℕ → ℤ) (hqb : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k]) :
    ∑ χ ∈ nonprincipal q, Iexact θ P q χ σ T a =
      ((q : ℂ) - 1) / q * ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (bcoef θ P q k : ℂ) / k *
        ∑' n : ℕ, (if Nat.Coprime n q then a n *
          (e (-((n : ℝ) * (qb k : ℝ)) / k) * W σ T 1 (n / (k * q)) +
           e ((n : ℝ) * (qb k : ℝ) / k) * W σ T (-1) (n / (k * q))) else 0) +
      Eprime θ P q σ T a :=
  exact_formula hσ0 hσ1 hT θ P hq hy ha qb hqb

/-- The hypothesis Σ_n |a(n)| n^{−3/2} < ∞ of Proposition prop:exact for a = a₁ (line 805:
    "with a = a_ν in Proposition prop:exact"), from Lemma lem:coef. -/
theorem summableCoef_a1 : SummableCoef (fun n => ((a1 n : ℝ) : ℂ)) :=
  summable_abs_a1_rpow.congr fun n => by rw [Complex.norm_real, Real.norm_eq_abs]

/-- The same for a = a₂. -/
theorem summableCoef_a2 (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) :
    SummableCoef (fun n => ((a2 θ P q n : ℝ) : ℂ)) :=
  (summable_abs_a2_rpow θ P q).congr fun n => by rw [Complex.norm_real, Real.norm_eq_abs]

/-! ## (eq:Vbounds) at r = n/(kq) -/

omit [NeZero q] in
/-- |V_ε(n/kq)| ≤ (3/√(2π)) T (2π/(kq))^{−1/2} n^{−1/2} (the first bound of (eq:Vbounds)). -/
theorem norm_V_half_at {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) {ε : ℝ}
    (hε : |ε| = 1) (hq : 0 < q) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ‖V σ T ε (n / (k * q))‖ ≤
      3 / Real.sqrt (2 * Real.pi) * T * (2 * Real.pi / (k * q)) ^ (-(1 / 2 : ℝ)) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hr : (0 : ℝ) < n / (k * q) := by positivity
  refine (norm_V_le_half hσ0 hT hadm hε hr).trans (le_of_eq ?_)
  have : (2 * Real.pi * (n / (k * q))) ^ (-(1 / 2 : ℝ)) =
      (2 * Real.pi / (k * q)) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
  rw [this]; ring

omit [NeZero q] in
/-- |V_ε(n/kq)| ≤ VC2 e^{1/σ²} (1+T) T (2π/(kq))^{−3/2} n^{−3/2} (the second bound). -/
theorem norm_V_three_halves_at {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    {ε : ℝ} (hε : |ε| = 1) (hq : 0 < q) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ‖V σ T ε (n / (k * q))‖ ≤
      VC2 * Real.exp (1 / σ ^ 2) * (1 + T) * T * (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hr : (0 : ℝ) < n / (k * q) := by positivity
  refine (norm_V_le_three_halves hσ0 hT hadm hε hr).trans (le_of_eq ?_)
  have : (2 * Real.pi * (n / (k * q))) ^ (-(3 / 2 : ℝ)) =
      (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
  rw [this]; ring

/-! ## The arithmetic of X = kq(1+T) (lines 839-843) -/

/-- (2π/u)^{−1/2} √(uv) = u √v / √(2π) for u, v > 0. -/
theorem coefA_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (2 * Real.pi / u) ^ (-(1 / 2 : ℝ)) * Real.sqrt (u * v) = u * Real.sqrt v / Real.sqrt (2 * Real.pi) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.sqrt_mul hu.le, Real.div_rpow hp.le hu.le, Real.rpow_neg hp.le, Real.rpow_neg hu.le,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow (2 * Real.pi)]
  have hu2 : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
    rw [← Real.rpow_add hu]; norm_num
  have hu0 : 0 < u ^ (1 / 2 : ℝ) := by positivity
  have hp0 : 0 < (2 * Real.pi) ^ (1 / 2 : ℝ) := by positivity
  field_simp
  rw [sq]; exact hu2

/-- (2π/u)^{−3/2} (uv)^{−1/2} = u (2π)^{−3/2} v^{−1/2} for u, v > 0. -/
theorem coefB_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (2 * Real.pi / u) ^ (-(3 / 2 : ℝ)) * (u * v) ^ (-(1 / 2 : ℝ)) =
      u * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ)) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.div_rpow hp.le hu.le, Real.mul_rpow hu.le hv.le, Real.rpow_neg hu.le (3 / 2),
    div_inv_eq_mul]
  have : u ^ (3 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) = u := by
    rw [← Real.rpow_add hu]; norm_num
  calc (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * u ^ (3 / 2 : ℝ) * (u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ)))
      = (u ^ (3 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ))) * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ)) := by
        ring
    _ = _ := by rw [this]

/-! ## The majorant and its sum -/

/-- The majorant of the (k,n) term: 2A ‖a(n)‖ n^{−1/2} for n ≤ X, 2B' ‖a(n)‖ n^{−3/2} for n > X. -/
noncomputable def Emaj (A B' X : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  (if (n : ℝ) ≤ X then 2 * A * ‖a n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) else 0) +
  (if X < n then 2 * B' * ‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0)

theorem Emaj_nonneg {A B' : ℝ} (hA : 0 ≤ A) (hB' : 0 ≤ B') (X : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    0 ≤ Emaj A B' X a n := by
  unfold Emaj; split_ifs <;> positivity

/-- The hypothesis of Lemma lem:coef for the real coefficient ‖a(n)‖. -/
theorem abs_norm_le {a : ℕ → ℂ} {B : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3) (n : ℕ) :
    |‖a n‖| ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3 := by
  rw [abs_of_nonneg (norm_nonneg _)]; exact ha n

theorem summable_Emaj {A B' X : ℝ} (_hA : 0 ≤ A) (hB' : 0 ≤ B') {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ n, ‖a n‖ ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3) : Summable (Emaj A B' X a) := by
  unfold Emaj
  refine Summable.add ?_ ?_
  · refine summable_of_ne_finset_zero (s := Finset.Icc 0 ⌊X⌋₊) fun n hn => ?_
    rw [ite_eq_right]
    intro h
    exact hn (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor h⟩)
  · refine ((summable_abs_mul_rpow hB (abs_norm_le ha)).mul_left (2 * B')).of_nonneg_of_le
      (fun n => by split_ifs <;> positivity) fun n => ?_
    split_ifs
    · rw [abs_of_nonneg (norm_nonneg _)]; ring_nf; exact le_rfl
    · positivity

/-- Σ_n Emaj ≤ 16 A B √X (log X)^5 + 2 B' tailK B X^{−1/2} (log X)^5 for X ≥ 3 (Lemma lem:coef). -/
theorem tsum_Emaj_le {A B' X : ℝ} (hA : 0 ≤ A) (hB' : 0 ≤ B') {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ n, ‖a n‖ ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3) (hX : 3 ≤ X) :
    ∑' n : ℕ, Emaj A B' X a n ≤
      2 * A * (8 * B * Real.sqrt X * (Real.log X) ^ 5) +
      2 * B' * (tailK * B * X ^ (-(1 / 2 : ℝ)) * (Real.log X) ^ 5) := by
  have hX0 : 0 ≤ X := by linarith
  unfold Emaj
  have hs1 : Summable fun n : ℕ => (if (n : ℝ) ≤ X then 2 * A * ‖a n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 0 ⌊X⌋₊) fun n hn => ?_
    rw [ite_eq_right]; intro h; exact hn (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor h⟩)
  have hs2 : Summable fun n : ℕ => (if X < n then 2 * B' * ‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) := by
    refine ((summable_abs_mul_rpow hB (abs_norm_le ha)).mul_left (2 * B')).of_nonneg_of_le
      (fun n => by split_ifs <;> positivity) fun n => ?_
    split_ifs
    · rw [abs_of_nonneg (norm_nonneg _)]; ring_nf; exact le_rfl
    · positivity
  rw [hs1.tsum_add hs2]
  refine add_le_add ?_ ?_
  · -- the finite part, over 1 ≤ n ≤ ⌊X⌋₊
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X⌋₊) (fun n hn => ?_)]
    · calc ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (if (n : ℝ) ≤ X then 2 * A * ‖a n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) else 0)
          = 2 * A * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, |‖a n‖| * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            have := (Finset.mem_Icc.mp hn).2
            rw [ite_eq_left ((Nat.le_floor_iff hX0).mp this), abs_of_nonneg (norm_nonneg _)]; ring
        _ ≤ 2 * A * (8 * B * Real.sqrt X * (Real.log X) ^ 5) :=
            mul_le_mul_of_nonneg_left (sum_weighted_le hB (abs_norm_le ha) hX) (by positivity)
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
      rcases hn with hn | hn
      · have : n = 0 := by omega
        subst this; simp
      · rw [ite_eq_right]; exact not_le.mpr ((Nat.floor_lt hX0).mp hn)
  · -- the tail
    have := tsum_tail_le hB (abs_norm_le ha) hX
    calc ∑' n : ℕ, (if X < n then 2 * B' * ‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0)
        = 2 * B' * ∑' n : ℕ, (if X < n then |‖a n‖| * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) := by
          rw [← tsum_mul_left]
          congr 1; funext n
          split_ifs
          · rw [abs_of_nonneg (norm_nonneg _)]; ring
          · ring
      _ ≤ 2 * B' * (tailK * B * X ^ (-(1 / 2 : ℝ)) * (Real.log X) ^ 5) :=
          mul_le_mul_of_nonneg_left this (by positivity)

/-! ## The inner sum for one k (lines 837-843) -/

omit [NeZero q] in
/-- The (k,n) term is dominated by the majorant with A = (3/√(2π)) T (2π/(kq))^{−1/2},
    B' = VC2 e^{1/σ²} (1+T) T (2π/(kq))^{−3/2}, X = kq(1+T). -/
theorem norm_term_le_Emaj {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) (hq : q.Prime)
    (a : ℕ → ℂ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ‖(if Nat.Coprime n q then a n * (V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))) else 0)‖ ≤
      Emaj (3 / Real.sqrt (2 * Real.pi) * T * (2 * Real.pi / (k * q)) ^ (-(1 / 2 : ℝ)))
        (VC2 * Real.exp (1 / σ ^ 2) * (1 + T) * T * (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)))
        ((k : ℝ) * q * (1 + T)) a n := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hA : 0 ≤ 3 / Real.sqrt (2 * Real.pi) * T * (2 * Real.pi / (k * q)) ^ (-(1 / 2 : ℝ)) := by
    positivity
  have hB' : 0 ≤ VC2 * Real.exp (1 / σ ^ 2) * (1 + T) * T * (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) := by
    have := tailC_pos 5; unfold VC2; positivity
  split_ifs with hc
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Nat.coprime_zero_left] at hc; exact absurd hc hq.one_lt.ne'
      · exact hn
    rw [norm_mul]
    have h1 := norm_V_half_at hσ0 hT hadm (by simp : |(1 : ℝ)| = 1) hq.pos hk hn
    have h2 := norm_V_half_at hσ0 hT hadm (by simp : |(-1 : ℝ)| = 1) hq.pos hk hn
    have h3 := norm_V_three_halves_at hσ0 hT hadm (by simp : |(1 : ℝ)| = 1) hq.pos hk hn
    have h4 := norm_V_three_halves_at hσ0 hT hadm (by simp : |(-1 : ℝ)| = 1) hq.pos hk hn
    have hsum := norm_add_le (V σ T 1 (n / (k * q))) (V σ T (-1) (n / (k * q)))
    unfold Emaj
    by_cases hX : (n : ℝ) ≤ (k : ℝ) * q * (1 + T)
    · -- n ≤ X: the first bound
      rw [ite_eq_left hX, ite_eq_right (not_lt.mpr hX), add_zero]
      have : ‖V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))‖ ≤
          2 * (3 / Real.sqrt (2 * Real.pi) * T * (2 * Real.pi / (k * q)) ^ (-(1 / 2 : ℝ))) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
      calc ‖a n‖ * ‖V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))‖
          ≤ ‖a n‖ * (2 * (3 / Real.sqrt (2 * Real.pi) * T * (2 * Real.pi / (k * q)) ^ (-(1 / 2 : ℝ))) *
              (n : ℝ) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = _ := by ring
    · -- n > X: the second bound
      rw [ite_eq_right hX, ite_eq_left (not_le.mp hX), zero_add]
      have : ‖V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))‖ ≤
          2 * (VC2 * Real.exp (1 / σ ^ 2) * (1 + T) * T * (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ))) *
            (n : ℝ) ^ (-(3 / 2 : ℝ)) := by linarith
      calc ‖a n‖ * ‖V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))‖
          ≤ ‖a n‖ * (2 * (VC2 * Real.exp (1 / σ ^ 2) * (1 + T) * T *
              (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ))) * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = _ := by ring
  · rw [norm_zero]; exact Emaj_nonneg hA hB' _ a n

omit [NeZero q] in
/-- The inner series of E' converges absolutely for every k ≥ 1 (so the `tsum` in `Eprime` is
    the paper's sum, not Lean's junk value 0). -/
theorem summable_norm_Eprime_term {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    (hq : q.Prime) {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ n, ‖a n‖ ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3) {k : ℕ} (hk : 0 < k) :
    Summable fun n : ℕ => ‖(if Nat.Coprime n q then
      a n * (V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))) else 0)‖ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hA : 0 ≤ 3 / Real.sqrt (2 * Real.pi) * T * (2 * Real.pi / (k * q)) ^ (-(1 / 2 : ℝ)) := by
    positivity
  have hB' : 0 ≤ VC2 * Real.exp (1 / σ ^ 2) * (1 + T) * T * (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) := by
    have := tailC_pos 5; unfold VC2; positivity
  exact (summable_Emaj (X := (k : ℝ) * q * (1 + T)) hA hB' hB ha).of_nonneg_of_le
    (fun n => norm_nonneg _) (norm_term_le_Emaj hσ0 hT hadm hq a hk)

/-- The constant of the inner sum: 24/π + 2 VC2 tailK (2π)^{−3/2}. -/
noncomputable def EC0 : ℝ := 24 / Real.pi + 2 * VC2 * tailK * (2 * Real.pi) ^ (-(3 / 2 : ℝ))

theorem EC0_pos : 0 < EC0 := by
  unfold EC0 VC2
  have := tailK_pos; have := tailC_pos 5
  positivity

omit [NeZero q] in
/-- **The inner sum for one k** (lines 837-843): for 1 ≤ k, q ≥ 3 prime, σ admissible for T,
    |Σ_{(n,q)=1} a(n) [V_+(n/kq) + V_−(n/kq)]| ≤ EC0 · B · e^{1/σ²} T (1+T)^{1/2} kq (log X)^5
    with X = kq(1+T). -/
theorem norm_inner_tsum_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    (hq : q.Prime) (hq3 : 3 ≤ q) {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ n, ‖a n‖ ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3) {k : ℕ} (hk : 0 < k) :
    ‖∑' n : ℕ, (if Nat.Coprime n q then
        a n * (V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))) else 0)‖ ≤
      EC0 * B * Real.exp (1 / σ ^ 2) * T * Real.sqrt (1 + T) * ((k : ℝ) * q) *
        (Real.log ((k : ℝ) * q * (1 + T))) ^ 5 := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set A := 3 / Real.sqrt (2 * Real.pi) * T * (2 * Real.pi / (k * q)) ^ (-(1 / 2 : ℝ)) with hAdef
  set B' := VC2 * Real.exp (1 / σ ^ 2) * (1 + T) * T * (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ))
    with hB'def
  set X := (k : ℝ) * q * (1 + T) with hXdef
  have hA : 0 ≤ A := by positivity
  have hB' : 0 ≤ B' := by rw [hB'def]; have := tailC_pos 5; unfold VC2; positivity
  have hX3 : 3 ≤ X := by
    rw [hXdef]
    have hkq : (3 : ℝ) ≤ k * q := by nlinarith
    have : (k : ℝ) * q * 1 ≤ (k : ℝ) * q * (1 + T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hX0 : 0 < X := by linarith
  have hmaj := norm_term_le_Emaj hσ0 hT hadm hq a hk
  have hsumm := summable_Emaj (X := X) hA hB' hB ha
  have hsn : Summable fun n : ℕ => ‖(if Nat.Coprime n q then
      a n * (V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))) else 0)‖ :=
    hsumm.of_nonneg_of_le (fun n => norm_nonneg _) hmaj
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  refine (hsn.tsum_le_tsum hmaj hsumm).trans ?_
  refine (tsum_Emaj_le hA hB' hB ha hX3).trans ?_
  -- the arithmetic: A √X = 3 T kq √(1+T)/(2π), B' X^{-1/2} = VC2 e^{1/σ²} T kq √(1+T) (2π)^{-3/2}
  have hu : (0 : ℝ) < (k : ℝ) * q := by positivity
  have hv : (0 : ℝ) < 1 + T := by linarith
  have e1 : A * Real.sqrt X = 3 / Real.sqrt (2 * Real.pi) * T * ((k : ℝ) * q * Real.sqrt (1 + T) /
      Real.sqrt (2 * Real.pi)) := by
    rw [hAdef, hXdef, mul_assoc, coefA_eq hu hv]
  have e2 : B' * X ^ (-(1 / 2 : ℝ)) = VC2 * Real.exp (1 / σ ^ 2) * (1 + T) * T *
      ((k : ℝ) * q * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * (1 + T) ^ (-(1 / 2 : ℝ))) := by
    rw [hB'def, hXdef, mul_assoc, coefB_eq hu hv]
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hsq' : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hv2 : (1 + T) * (1 + T) ^ (-(1 / 2 : ℝ)) = Real.sqrt (1 + T) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rw [show (1 + T) * (1 + T) ^ (-(1 / 2 : ℝ)) =
      (1 + T) ^ (1 : ℝ) * (1 + T) ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hv]; norm_num
  have e1' : A * Real.sqrt X = 3 / (2 * Real.pi) * T * ((k : ℝ) * q) * Real.sqrt (1 + T) := by
    rw [e1, show 3 / Real.sqrt (2 * Real.pi) * T * ((k : ℝ) * q * Real.sqrt (1 + T) /
        Real.sqrt (2 * Real.pi)) = 3 * T * ((k : ℝ) * q) * Real.sqrt (1 + T) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) by field_simp, hsq]
    ring
  have e2' : B' * X ^ (-(1 / 2 : ℝ)) = VC2 * Real.exp (1 / σ ^ 2) * T * ((k : ℝ) * q) *
      Real.sqrt (1 + T) * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) := by
    rw [e2, ← hv2]; ring
  calc 2 * A * (8 * B * Real.sqrt X * (Real.log X) ^ 5) +
        2 * B' * (tailK * B * X ^ (-(1 / 2 : ℝ)) * (Real.log X) ^ 5)
      = 16 * B * (Real.log X) ^ 5 * (A * Real.sqrt X) +
        2 * tailK * B * (Real.log X) ^ 5 * (B' * X ^ (-(1 / 2 : ℝ))) := by ring
    _ = 16 * B * (Real.log X) ^ 5 * (3 / (2 * Real.pi) * T * ((k : ℝ) * q) * Real.sqrt (1 + T)) +
        2 * tailK * B * (Real.log X) ^ 5 * (VC2 * Real.exp (1 / σ ^ 2) * T * ((k : ℝ) * q) *
          Real.sqrt (1 + T) * (2 * Real.pi) ^ (-(3 / 2 : ℝ))) := by rw [e1', e2']
    _ ≤ 16 * B * (Real.log X) ^ 5 * (3 / (2 * Real.pi) * T * ((k : ℝ) * q) * Real.sqrt (1 + T)) *
          Real.exp (1 / σ ^ 2) +
        2 * tailK * B * (Real.log X) ^ 5 * (VC2 * Real.exp (1 / σ ^ 2) * T * ((k : ℝ) * q) *
          Real.sqrt (1 + T) * (2 * Real.pi) ^ (-(3 / 2 : ℝ))) := by
        -- the terms n ≤ X carry no factor e^{1/σ²}; use 1 ≤ e^{1/σ²}
        have h1 : (1 : ℝ) ≤ Real.exp (1 / σ ^ 2) := Real.one_le_exp (by positivity)
        have h0 : 0 ≤ 16 * B * (Real.log X) ^ 5 * (3 / (2 * Real.pi) * T * ((k : ℝ) * q) *
            Real.sqrt (1 + T)) := by
          have : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
          positivity
        nlinarith
    _ = _ := by unfold EC0; ring

/-! ## Proposition prop:Eprime (lines 833-835) -/

/-- The constant of Proposition prop:Eprime: EC := 4^5 · EC0 (from log X ≤ 4L). -/
noncomputable def EC : ℝ := 4 ^ 5 * EC0

/-- log X ≤ 4 L for X = kq(1+T) with 1 ≤ k < q, T ≤ q, q ≥ 2 (line 844). -/
theorem log_X_le {q : ℕ} (hq2 : 2 ≤ q) {k : ℕ} (hk : 0 < k) (hkq : k < q) {T : ℝ} (hT : 0 < T)
    (hTq : T ≤ q) : Real.log ((k : ℝ) * q * (1 + T)) ≤ 4 * Lq q := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hkR : (k : ℝ) ≤ q := by exact_mod_cast hkq.le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hX : (k : ℝ) * q * (1 + T) ≤ (q : ℝ) ^ 4 := by
    calc (k : ℝ) * q * (1 + T) ≤ (q : ℝ) * q * (q + q) := by gcongr; linarith
      _ = 2 * (q : ℝ) ^ 3 := by ring
      _ ≤ (q : ℝ) * (q : ℝ) ^ 3 := by gcongr
      _ = (q : ℝ) ^ 4 := by ring
  unfold Lq
  calc Real.log ((k : ℝ) * q * (1 + T)) ≤ Real.log ((q : ℝ) ^ 4) :=
        Real.log_le_log (by positivity) hX
    _ = 4 * Real.log q := by rw [Real.log_pow]; norm_num

/-- **Proposition prop:Eprime, general form** (lines 833-835): for q ≥ 3 prime, σ admissible
    for T, T ≤ q, y < q, and a coefficient a with ‖a(n)‖ ≤ B τ₃(n) log³ n,
    |E'| ≤ EC · B_P · B · e^{1/σ²} y (1+T)^{3/2} L^5. The coefficient hypothesis forces
    a(0) = a(1) = 0 (log 1 = 0, and Lean's log 0 = 0), as for a₁, a₂. `Admissible` has
    c₂ = 600 and is stronger than the paper's admissibility (see the file header). -/
theorem Eprime_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (hq3 : 3 ≤ q) (hTq : T ≤ q) (hy : ylen θ q < q) {a : ℕ → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ n, ‖a n‖ ≤ B * (tau3 n : ℝ) * (Real.log n) ^ 3) :
    ‖Eprime θ P q σ T a‖ ≤
      EC * Pbound P * B * Real.exp (1 / σ ^ 2) * ylen θ q * (1 + T) ^ (3 / 2 : ℝ) * Lq q ^ 5 := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq0 : (0 : ℝ) < q := by linarith
  have hy0 : 0 ≤ ylen θ q := by unfold ylen; positivity
  have hL : 0 ≤ Lq q := Real.log_nonneg (by linarith)
  have hP := Pbound_nonneg P
  have hE := EC0_pos
  -- the bound for one k
  have hk_bound : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      ‖(bcoef θ P q k : ℂ) / k * ∑' n : ℕ, (if Nat.Coprime n q then
        a n * (V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))) else 0)‖ ≤
      4 ^ 5 * EC0 * Pbound P * B * Real.exp (1 / σ ^ 2) * q * (1 + T) ^ (3 / 2 : ℝ) * Lq q ^ 5 := by
    intro k hk
    obtain ⟨hk1, hky⟩ := Finset.mem_Icc.mp hk
    have hkq : k < q := by
      have h1 : (k : ℝ) ≤ ylen θ q := (Nat.le_floor_iff hy0).mp hky
      exact_mod_cast h1.trans_lt hy
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hlog := log_X_le (by omega) hk1 hkq hT hTq
    have hlog0 : 0 ≤ Real.log ((k : ℝ) * q * (1 + T)) := Real.log_nonneg (by
      have hkq1 : (1 : ℝ) ≤ (k : ℝ) * q := by nlinarith
      have : (k : ℝ) * q * 1 ≤ (k : ℝ) * q * (1 + T) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith)
    have hinner := norm_inner_tsum_le hσ0 hT hadm hq hq3 hB ha hk1
    have hb : ‖(bcoef θ P q k : ℂ) / k‖ ≤ Pbound P / k := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (abs_bcoef_le θ P q k) (by positivity)
    have hT32 : T * Real.sqrt (1 + T) ≤ (1 + T) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hlog5 : (Real.log ((k : ℝ) * q * (1 + T))) ^ 5 ≤ (4 * Lq q) ^ 5 :=
      pow_le_pow_left₀ hlog0 hlog 5
    rw [norm_mul]
    calc ‖(bcoef θ P q k : ℂ) / k‖ * ‖∑' n : ℕ, (if Nat.Coprime n q then
            a n * (V σ T 1 (n / (k * q)) + V σ T (-1) (n / (k * q))) else 0)‖
        ≤ (Pbound P / k) * (EC0 * B * Real.exp (1 / σ ^ 2) * T * Real.sqrt (1 + T) * ((k : ℝ) * q) *
            (Real.log ((k : ℝ) * q * (1 + T))) ^ 5) :=
          mul_le_mul hb hinner (norm_nonneg _) (by positivity)
      _ = EC0 * Pbound P * B * Real.exp (1 / σ ^ 2) * q * (T * Real.sqrt (1 + T)) *
            (Real.log ((k : ℝ) * q * (1 + T))) ^ 5 := by
          field_simp
      _ ≤ EC0 * Pbound P * B * Real.exp (1 / σ ^ 2) * q * (1 + T) ^ (3 / 2 : ℝ) * (4 * Lq q) ^ 5 := by
          gcongr
      _ = 4 ^ 5 * EC0 * Pbound P * B * Real.exp (1 / σ ^ 2) * q * (1 + T) ^ (3 / 2 : ℝ) * Lq q ^ 5 := by
          ring
  unfold Eprime
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ hk_bound) (by positivity))).trans ?_
  rw [nsmul_eq_mul, Nat.card_Icc]
  have hcard : ((⌊ylen θ q⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ ylen θ q := by
    rw [Nat.add_sub_cancel]; exact Nat.floor_le hy0
  have hC : 0 ≤ 4 ^ 5 * EC0 * Pbound P * B * Real.exp (1 / σ ^ 2) * q * (1 + T) ^ (3 / 2 : ℝ) *
      Lq q ^ 5 := by positivity
  calc 1 / (q : ℝ) * (((⌊ylen θ q⌋₊ + 1 - 1 : ℕ) : ℝ) *
        (4 ^ 5 * EC0 * Pbound P * B * Real.exp (1 / σ ^ 2) * q * (1 + T) ^ (3 / 2 : ℝ) * Lq q ^ 5))
      ≤ 1 / (q : ℝ) * (ylen θ q *
        (4 ^ 5 * EC0 * Pbound P * B * Real.exp (1 / σ ^ 2) * q * (1 + T) ^ (3 / 2 : ℝ) * Lq q ^ 5)) := by
        gcongr
    _ = EC * Pbound P * B * Real.exp (1 / σ ^ 2) * ylen θ q * (1 + T) ^ (3 / 2 : ℝ) * Lq q ^ 5 := by
        unfold EC; field_simp

/-- **Proposition prop:Eprime for ν = 1** (a₁ = Λ*log, B₁ = 1):
    |E'₁| ≤ EC · B_P · e^{1/σ²} y (1+T)^{3/2} L^5. -/
theorem Eprime_a1_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (hq3 : 3 ≤ q) (hTq : T ≤ q) (hy : ylen θ q < q) :
    ‖Eprime θ P q σ T (fun n => ((a1 n : ℝ) : ℂ))‖ ≤
      EC * Pbound P * Real.exp (1 / σ ^ 2) * ylen θ q * (1 + T) ^ (3 / 2 : ℝ) * Lq q ^ 5 := by
  have := Eprime_le hσ0 hT hadm θ P hq hq3 hTq hy (a := fun n => ((a1 n : ℝ) : ℂ)) (B := 1)
    zero_le_one (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact (abs_a1_le n).trans (log_sq_le_tau3_mul n))
  simpa using this

/-- **Proposition prop:Eprime for ν = 2** (a₂ = −Λ*log*log*b, B₂ = B_P):
    |E'₂| ≤ EC · B_P² · e^{1/σ²} y (1+T)^{3/2} L^5. -/
theorem Eprime_a2_le {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (hq3 : 3 ≤ q) (hTq : T ≤ q) (hy : ylen θ q < q) :
    ‖Eprime θ P q σ T (fun n => ((a2 θ P q n : ℝ) : ℂ))‖ ≤
      EC * Pbound P * Pbound P * Real.exp (1 / σ ^ 2) * ylen θ q * (1 + T) ^ (3 / 2 : ℝ) *
        Lq q ^ 5 :=
  Eprime_le hσ0 hT hadm θ P hq hq3 hTq hy (Pbound_nonneg P) (fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_a2_le θ P q n)

end ZetaGap.Paper1
