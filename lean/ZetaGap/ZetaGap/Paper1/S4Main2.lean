/-
  ZetaGap/Paper1/S4Main2.lean -- the opening of Section 4.4 "The principal characters" of
  paper 1, the identity (eq:Main2) (lines 1071-1080; milestone M6d):

    "In (eq:Main) write g = (n,k), k = k'g, n = mg; since b(k) = 0 unless k is squarefree,
     (k',g) = 1, (m,k') = 1 and K_n = k'. Renaming k' as k and g as l (as in [CGG, (8.1)]),
     and using that (m,q) = 1 if and only if (n,q) = 1 because l ≤ y < q,
         Main_ν = ((q−1)/q) Σ_{kl≤y} (b(kl)/(kl)) (μ(k)/φ(k)) Σ_{(m,kq)=1} a_ν(ml) W(m/kq),
                                                                                   (eq:Main2)
     the sum running over coprime squarefree k, l."

  Main_ν is `MainNu` (S4Split.lean, (eq:Main), lines 811-815). The proof follows the paper:
  for a squarefree k₀ ≤ y the n-sum is split according to l = (n, k₀) (`tsum_split_gcd`);
  the part with (n, k₀) = l is the m-sum over n = lm, on which (lm, kl) = l(m, k), so
  (n, k₀) = l if and only if (m, k) = 1, K_n = k and n/(k₀q) = m/(kq) (`gcd_part_eq`);
  (lm, q) = 1 if and only if (m, q) = 1 because 1 ≤ l ≤ y < q and q is prime. Terms with
  k₀ not squarefree vanish on both sides (b(k₀) = 0 since μ(k₀) = 0). Finally the double
  sum over k₀ ≤ y and l ∣ k₀ is re-indexed as the sum over k, l with kl ≤ y (`sum_reindex`).

  The new m-series converge absolutely (`summable_Main2_column`): a(l·) satisfies the
  hypothesis Σ|a(lm)| m^{−3/2} < ∞ of `summable_column` (`SummableCoef.comp_mul`).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Split

open Complex Finset

namespace ZetaGap.Paper1

/-! ## Summability of the m-columns -/

/-- If Σ|a(n)| n^{−3/2} < ∞ then Σ|a(lm)| m^{−3/2} < ∞ for every l ≥ 1. -/
theorem SummableCoef.comp_mul {a : ℕ → ℂ} (ha : SummableCoef a) {l : ℕ} (hl : 0 < l) :
    SummableCoef fun m => a (l * m) := by
  unfold SummableCoef at ha ⊢
  have hinj : Function.Injective (fun m : ℕ => l * m) := fun x y h =>
    Nat.eq_of_mul_eq_mul_left hl h
  refine ((ha.comp_injective hinj).mul_left ((l : ℝ) ^ (3 / 2 : ℝ))).congr fun m => ?_
  simp only [Function.comp_apply, Nat.cast_mul]
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  rw [Real.mul_rpow hl0.le (Nat.cast_nonneg m), Real.rpow_neg hl0.le]
  have : (l : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hl0 _).ne'
  field_simp

/-- **The m-columns of (eq:Main2) converge absolutely**: for k, l ≥ 1,
    Σ_{(m,kq)=1} a(lm) W(m/kq) is absolutely convergent. -/
theorem summable_Main2_column_norm {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {q : ℕ}
    (hq : q.Prime) {a : ℕ → ℂ} (ha : SummableCoef a) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    Summable fun m : ℕ => ‖if Nat.Coprime m (k * q) then
      a (l * m) * Wsum σ T ((m : ℝ) / ((k : ℝ) * (q : ℝ))) else 0‖ := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have h := summable_column hσ0 hσ1 hT hq (ha.comp_mul hl) hk (fun _ => 1) (fun _ => 1)
    (C₀ := 1) (fun _ => by simp) (fun _ => by simp)
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
  by_cases hm : Nat.Coprime m (k * q)
  · have hmq : Nat.Coprime m q := (Nat.coprime_mul_iff_right.mp hm).2
    rw [ite_eq_left hm, ite_eq_left hmq]
    unfold Wsum; simp only [one_mul]; exact le_rfl
  · rw [ite_eq_right hm, norm_zero]; exact norm_nonneg _

/-- **The m-columns of (eq:Main2) converge** (needed for the later manipulations of
    Main_ν). -/
theorem summable_Main2_column {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {q : ℕ}
    (hq : q.Prime) {a : ℕ → ℂ} (ha : SummableCoef a) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    Summable fun m : ℕ => (if Nat.Coprime m (k * q) then
      a (l * m) * Wsum σ T ((m : ℝ) / ((k : ℝ) * (q : ℝ))) else 0) :=
  Summable.of_norm (summable_Main2_column_norm hσ0 hσ1 hT hq ha hk hl)

/-! ## The part of the n-sum with (n, k₀) = l -/

/-- The n-term of (eq:Main) for the modulus k₀. -/
noncomputable def mainTerm (σ T : ℝ) (q : ℕ) (a : ℕ → ℂ) (k₀ n : ℕ) : ℂ :=
  if Nat.Coprime n q then a n * muPhi k₀ n * Wsum σ T (n / (k₀ * q)) else 0

/-- The m-term of (eq:Main2) (without the factor μ(k)/φ(k)). -/
noncomputable def main2Term (σ T : ℝ) (q : ℕ) (a : ℕ → ℂ) (k l m : ℕ) : ℂ :=
  if Nat.Coprime m (k * q) then a (l * m) * Wsum σ T ((m : ℝ) / ((k : ℝ) * (q : ℝ))) else 0

/-- **(lm, kl) = l if and only if (m, k) = 1, and then K_{lm} = k** (line 1072-1073): the
    term n = lm of (eq:Main) for k₀ = kl, restricted to (n, k₀) = l, is μ(k)/φ(k) times the
    m-term of (eq:Main2), provided (l, q) = 1. -/
theorem gcd_part_eq (σ T : ℝ) {q : ℕ} (a : ℕ → ℂ) {k l : ℕ} (hl : 0 < l)
    (hlq : Nat.Coprime l q) (m : ℕ) :
    (if Nat.gcd (l * m) (k * l) = l then mainTerm σ T q a (k * l) (l * m) else 0) =
      ((ArithmeticFunction.moebius k : ℤ) : ℂ) / ((Nat.totient k : ℕ) : ℂ) *
        main2Term σ T q a k l m := by
  have hg : Nat.gcd (l * m) (k * l) = l * Nat.gcd m k := by
    rw [mul_comm k l, Nat.gcd_mul_left]
  have hiff : Nat.gcd (l * m) (k * l) = l ↔ Nat.Coprime m k := by
    rw [hg, Nat.Coprime]
    constructor
    · intro h; exact (Nat.mul_eq_left hl.ne').mp h
    · intro h; rw [h, mul_one]
  have hlmq : Nat.Coprime (l * m) q ↔ Nat.Coprime m q := by
    rw [Nat.coprime_mul_iff_left]; exact ⟨fun h => h.2, fun h => ⟨hlq, h⟩⟩
  unfold mainTerm main2Term
  by_cases hmk : Nat.Coprime m k
  · rw [ite_eq_left (hiff.mpr hmk)]
    by_cases hmq : Nat.Coprime m q
    · rw [ite_eq_left (hlmq.mpr hmq), ite_eq_left (Nat.coprime_mul_iff_right.mpr ⟨hmk, hmq⟩)]
      have hK : Kn (k * l) (l * m) = k := by
        unfold Kn; rw [hiff.mpr hmk, Nat.mul_div_cancel _ hl]
      have hr : (((l * m : ℕ) : ℝ) / (((k * l : ℕ) : ℝ) * (q : ℝ))) =
          (m : ℝ) / ((k : ℝ) * (q : ℝ)) := by
        have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
        push_cast
        rw [show (k : ℝ) * l * q = l * (k * q) by ring, mul_div_mul_left _ _ hl0]
      unfold muPhi
      rw [hK, hr]; ring
    · rw [ite_eq_right (fun h => hmq (hlmq.mp h)),
        ite_eq_right (fun h => hmq (Nat.coprime_mul_iff_right.mp h).2), mul_zero]
  · rw [ite_eq_right (fun h => hmk (hiff.mp h)),
      ite_eq_right (fun h => hmk (Nat.coprime_mul_iff_right.mp h).1), mul_zero]

/-- For k₀ ≥ 1 the n-series of (eq:Main) converges. -/
theorem summable_mainTerm {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {q : ℕ}
    (hq : q.Prime) {a : ℕ → ℂ} (ha : SummableCoef a) {k₀ : ℕ} (hk₀ : 0 < k₀) :
    Summable fun n => mainTerm σ T q a k₀ n := by
  have : NeZero q := ⟨hq.ne_zero⟩
  refine Summable.of_norm ((summable_column hσ0 hσ1 hT hq ha hk₀ (fun n => muPhi k₀ n)
    (fun n => muPhi k₀ n) (norm_muPhi_le hk₀) (norm_muPhi_le hk₀)).congr fun n => ?_)
  unfold mainTerm
  split_ifs
  · unfold Wsum; ring_nf
  · rfl

/-- **Splitting the n-sum by l = (n, k₀)** (line 1072): for a squarefree k₀ ≥ 1 with every
    divisor of k₀ prime to q,
    Σ_{(n,q)=1} a(n) (μ(K_n)/φ(K_n)) W(n/k₀q)
      = Σ_{l ∣ k₀} (μ(k₀/l)/φ(k₀/l)) Σ_{(m,(k₀/l)q)=1} a(lm) W(m/((k₀/l)q)). -/
theorem tsum_split_gcd {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {q : ℕ}
    (hq : q.Prime) {a : ℕ → ℂ} (ha : SummableCoef a) {k₀ : ℕ} (hk₀ : 0 < k₀)
    (hdq : ∀ l ∈ k₀.divisors, Nat.Coprime l q) :
    ∑' n, mainTerm σ T q a k₀ n = ∑ l ∈ k₀.divisors,
      ((ArithmeticFunction.moebius (k₀ / l) : ℤ) : ℂ) / ((Nat.totient (k₀ / l) : ℕ) : ℂ) *
        ∑' m, main2Term σ T q a (k₀ / l) l m := by
  have hF := summable_mainTerm hσ0 hσ1 hT hq ha hk₀
  have hdecomp : ∀ n, mainTerm σ T q a k₀ n = ∑ l ∈ k₀.divisors,
      (if Nat.gcd n k₀ = l then mainTerm σ T q a k₀ n else 0) := by
    intro n
    rw [Finset.sum_ite_eq k₀.divisors (Nat.gcd n k₀) (fun _ => mainTerm σ T q a k₀ n),
      ite_eq_left (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n k₀, hk₀.ne'⟩)]
  rw [tsum_congr hdecomp, Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl0 : 0 < l := Nat.pos_of_mem_divisors hl
    have hlk : l ∣ k₀ := Nat.dvd_of_mem_divisors hl
    have hinj : Function.Injective (fun m : ℕ => l * m) := fun x y h =>
      Nat.eq_of_mul_eq_mul_left hl0 h
    rw [← tsum_mul_left, ← hinj.tsum_eq (f := fun n =>
      if Nat.gcd n k₀ = l then mainTerm σ T q a k₀ n else 0)]
    · refine tsum_congr fun m => ?_
      have hk : k₀ = (k₀ / l) * l := (Nat.div_mul_cancel hlk).symm
      have := gcd_part_eq σ T a (k := k₀ / l) hl0 (hdq l hl) m
      rw [← hk] at this
      exact this
    · intro n hn
      have hgl : Nat.gcd n k₀ = l := by
        by_contra h; exact hn (ite_eq_right h)
      have hln : l ∣ n := hgl ▸ Nat.gcd_dvd_left n k₀
      exact ⟨n / l, Nat.mul_div_cancel' hln⟩
  · intro l _
    refine Summable.of_norm_bounded hF.norm fun n => ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

/-! ## Re-indexing Σ_{k₀ ≤ y} Σ_{l ∣ k₀} as Σ_{kl ≤ y} -/

/-- Σ_{1≤k₀≤Y} Σ_{l∣k₀} H(k₀/l, l) = Σ_{1≤k≤Y} Σ_{1≤l≤Y} [kl ≤ Y] H(k, l). -/
theorem sum_reindex {M : Type*} [AddCommMonoid M] (Y : ℕ) (H : ℕ → ℕ → M) :
    ∑ k₀ ∈ Finset.Icc 1 Y, ∑ l ∈ k₀.divisors, H (k₀ / l) l =
      ∑ k ∈ Finset.Icc 1 Y, ∑ l ∈ Finset.Icc 1 Y, (if k * l ≤ Y then H k l else 0) := by
  have h1 : ∀ k₀ ∈ Finset.Icc 1 Y, ∑ l ∈ k₀.divisors, H (k₀ / l) l =
      ∑ l ∈ Finset.Icc 1 Y, (if l ∣ k₀ then H (k₀ / l) l else 0) := by
    intro k₀ hk₀
    have hk₀' := Finset.mem_Icc.mp hk₀
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, hne⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hk₀'.2⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [Finset.sum_congr rfl h1]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl0 : 0 < l := (Finset.mem_Icc.mp hl).1
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun k₀ => k₀ / l) (fun k => k * l) ?_ ?_ ?_ ?_ ?_
  · intro k₀ hk₀
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk₀ ⊢
    obtain ⟨⟨h1, h2⟩, hd⟩ := hk₀
    refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hl0, (Nat.div_le_self _ _).trans h2⟩, ?_⟩
    rw [Nat.div_mul_cancel hd]; exact h2
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨h1, _⟩, h3⟩ := hk
    exact ⟨⟨Nat.mul_pos h1 hl0, h3⟩, Dvd.intro_left k rfl⟩
  · intro k₀ hk₀
    simp only [Finset.mem_filter] at hk₀
    exact Nat.div_mul_cancel hk₀.2
  · intro k _
    exact Nat.mul_div_cancel k hl0
  · intro k₀ hk₀
    simp only [Finset.mem_filter] at hk₀
    rfl

/-! ## (eq:Main2) -/

/-- **(eq:Main2)** (lines 1072-1080). -/
theorem MainNu_eq_Main2 {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) {q : ℕ} [NeZero q] (hq : q.Prime) (hyq : ylen θ q < q) {a : ℕ → ℂ}
    (ha : SummableCoef a) :
    MainNu θ P q σ T a = ((q : ℂ) - 1) / q *
      ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, ∑ l ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
        (if k * l ≤ ⌊ylen θ q⌋₊ ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l then
          (bcoef θ P q (k * l) : ℂ) / ((k * l : ℕ) : ℂ) *
            (((ArithmeticFunction.moebius k : ℤ) : ℂ) / ((Nat.totient k : ℕ) : ℂ)) *
            ∑' m : ℕ, (if Nat.Coprime m (k * q) then
              a (l * m) * Wsum σ T ((m : ℝ) / ((k : ℝ) * (q : ℝ))) else 0)
        else 0) := by
  set Y := ⌊ylen θ q⌋₊ with hY
  set H : ℕ → ℕ → ℂ := fun k l =>
    if Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l then
      (bcoef θ P q (k * l) : ℂ) / ((k * l : ℕ) : ℂ) *
        (((ArithmeticFunction.moebius k : ℤ) : ℂ) / ((Nat.totient k : ℕ) : ℂ)) *
        ∑' m : ℕ, main2Term σ T q a k l m
    else 0 with hH
  have hy0 : (0 : ℝ) ≤ ylen θ q := by unfold ylen; positivity
  -- every l ≤ Y is prime to q, since 1 ≤ l ≤ y < q and q is prime
  have hlq : ∀ l, 0 < l → l ≤ Y → Nat.Coprime l q := by
    intro l hl0 hlY
    have hlt : l < q := by
      have : (l : ℝ) < q :=
        lt_of_le_of_lt ((Nat.cast_le.mpr hlY).trans (Nat.floor_le hy0)) hyq
      exact_mod_cast this
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr fun h => ?_)
    exact absurd (Nat.le_of_dvd hl0 h) (not_le.mpr hlt)
  -- the identity for one k₀
  have hk₀ : ∀ k₀ ∈ Finset.Icc 1 Y, (bcoef θ P q k₀ : ℂ) / k₀ *
      ∑' n : ℕ, (if Nat.Coprime n q then a n * muPhi k₀ n * Wsum σ T (n / (k₀ * q)) else 0) =
      ∑ l ∈ k₀.divisors, H (k₀ / l) l := by
    intro k₀ hk₀
    have hk₀' := Finset.mem_Icc.mp hk₀
    have hk₀0 : 0 < k₀ := hk₀'.1
    by_cases hsq : Squarefree k₀
    · have hdq : ∀ l ∈ k₀.divisors, Nat.Coprime l q := fun l hl =>
        hlq l (Nat.pos_of_mem_divisors hl)
          ((Nat.le_of_dvd hk₀0 (Nat.dvd_of_mem_divisors hl)).trans hk₀'.2)
      have h := tsum_split_gcd hσ0 hσ1 hT hq ha hk₀0 hdq
      unfold mainTerm at h
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hk : k₀ / l * l = k₀ := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hl)
      have hcond : Squarefree (k₀ / l) ∧ Squarefree l ∧ Nat.Coprime (k₀ / l) l := by
        have := hsq; rw [← hk, Nat.squarefree_mul_iff] at this
        exact ⟨this.2.1, this.2.2, this.1⟩
      simp only [hH, ite_eq_left hcond, hk]
      ring
    · have hb : bcoef θ P q k₀ = 0 := by
        unfold bcoef
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      rw [hb]; simp only [Complex.ofReal_zero, zero_div, zero_mul]
      refine (Finset.sum_eq_zero fun l hl => ?_).symm
      have hk : k₀ / l * l = k₀ := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hl)
      have hcond : ¬ (Squarefree (k₀ / l) ∧ Squarefree l ∧ Nat.Coprime (k₀ / l) l) := by
        rintro ⟨h1, h2, h3⟩
        exact hsq (hk ▸ Nat.squarefree_mul_iff.mpr ⟨h3, h1, h2⟩)
      simp only [hH, ite_eq_right hcond]
  unfold MainNu
  rw [Finset.sum_congr rfl hk₀, sum_reindex]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [ite_and]
  rfl

end ZetaGap.Paper1
