/-
  ZetaGap/Paper1/S4Decomp.lean -- (eq:decomp) of paper 1 and E_ν through it (Section 4.3,
  lines 908-922; milestone M6b):

    "Let k ≤ y be squarefree; then (k,q) = 1. Multiply (eq:pointwise) by a_ν(n) W_±(n/kq),
     sum over (n,q) = 1 and write n = dN; since (d,q) = 1, the condition (n,q) = 1 becomes
     (N,q) = 1, and by (eq:Vbounds) and Lemma lem:coef all the sums converge absolutely. For
     each sign
       Σ_{(n,q)=1} a_ν(n) [e(∓n q̄/k) − μ(K_n)/φ(K_n)] W_±(n/kq)
         = Σ_{K∣k, K>1} Σ*_{ψ mod K} τ(ψ̄) ψ̄(±q) Σ_{d∣k} δ(K,k,d,ψ)
             Σ_{(N,q)=1} a_ν(dN) ψ(N) W_±(dN/kq).                                 (eq:decomp)
     ... So E_ν is the sum over k ≤ y and both signs of b(k)(q−1)/(qk) times the right side
     of (eq:decomp)."

  `decomp` is (eq:decomp) for any coefficient a with Σ|a(n)|n^{−3/2} < ∞ (the hypothesis of
  Proposition prop:exact; a_ν satisfy it by `summableCoef_a1`, `summableCoef_a2`), and
  `Enu_eq_decomp` is the last sentence. Absolute convergence is proved alongside
  (`summable_column_one`, `summable_decompH`): the coefficient of a(n)W_±(n/kq) is bounded and
  Lemma 3.2 at c' = 3/2 gives |W_±(n/kq)| ≪ n^{−3/2}, so no `tsum` here is Lean's junk 0.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Delta

open DirichletCharacter Complex Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-- A column Σ_{(n,q)=1} a(n) c(n) W_ε(n/kq) with bounded c converges absolutely (ε = ±1). -/
theorem summable_column_one {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (hq : q.Prime)
    {a : ℕ → ℂ} (ha : SummableCoef a) {k : ℕ} (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (c : ℕ → ℂ) {C₀ : ℝ} (hc : ∀ n, ‖c n‖ ≤ C₀) :
    Summable fun n : ℕ => ‖if Nat.Coprime n q then
      a n * c n * W σ T (ε : ℝ) (n / (k * q)) else 0‖ := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (hc 0)
  rcases hε with rfl | rfl
  · refine (summable_column hσ0 hσ1 hT hq ha hk c (fun _ => 0) hc (fun _ => by simpa using hC₀)).congr
      fun n => ?_
    split_ifs <;> simp [mul_assoc]
  · refine (summable_column hσ0 hσ1 hT hq ha hk (fun _ => 0) c (fun _ => by simpa using hC₀) hc).congr
      fun n => ?_
    split_ifs <;> simp [mul_assoc]

/-- Σ_{d ∣ (n,k)} f(d) = Σ_{d ∣ k, d ∣ n} f(d) for k ≥ 1. -/
theorem sum_divisors_gcd {k n : ℕ} (hk : 0 < k) (f : ℕ → ℂ) :
    ∑ d ∈ (Nat.gcd n k).divisors, f d = ∑ d ∈ k.divisors, if d ∣ n then f d else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hk.ne'⟩, h1⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, Nat.gcd_ne_zero_right hk.ne'⟩

/-- The K-term of the right side of (eq:decomp) (lines 916-918). -/
noncomputable def decompTerm (σ T : ℝ) (q : ℕ) (a : ℕ → ℂ) (k : ℕ) (ε : ℤ) (K : ℕ) : ℂ :=
  if h : K ≠ 0 then
    haveI : NeZero K := ⟨h⟩
    ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ K => ψ.conductor = K),
      gaussSum ψ⁻¹ ZMod.stdAddChar * ψ⁻¹ ((ε * q : ℤ) : ZMod K) *
        ∑ d ∈ k.divisors, deltaKD K k d ψ *
          ∑' N : ℕ, (if Nat.Coprime N q then
            a (d * N) * ψ (N : ZMod K) * W σ T (ε : ℝ) ((d * N : ℕ) / (k * q)) else 0)
  else 0

/-- The (ψ, d) part of the n-th term of the left side of (eq:decomp). -/
noncomputable def decompH (σ T : ℝ) (q : ℕ) (a : ℕ → ℂ) (k : ℕ) (ε : ℤ) {K : ℕ} [NeZero K]
    (ψ : DirichletCharacter ℂ K) (d n : ℕ) : ℂ :=
  gaussSum ψ⁻¹ ZMod.stdAddChar * ψ⁻¹ ((ε * q : ℤ) : ZMod K) * deltaKD K k d ψ *
    (if Nat.Coprime n q ∧ d ∣ n then a n * ψ ((n / d : ℕ) : ZMod K) * W σ T (ε : ℝ) (n / (k * q))
      else 0)

omit [NeZero q] in
theorem term_eq_sum_decompH (σ T : ℝ) (hq : q.Prime) (a : ℕ → ℂ) {k : ℕ} (hk : 0 < k) (ε : ℤ)
    {K : ℕ} (hK0 : K ≠ 0) (n : ℕ) :
    (if Nat.Coprime n q then a n * W σ T (ε : ℝ) (n / (k * q)) * pwTerm k q ε n K else 0) =
      haveI : NeZero K := ⟨hK0⟩
      ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ K => ψ.conductor = K),
        ∑ d ∈ k.divisors, decompH σ T q a k ε ψ d n := by
  have : NeZero K := ⟨hK0⟩
  unfold pwTerm decompH
  rw [dite_eq_left hK0]
  by_cases hc : Nat.Coprime n q
  · rw [ite_eq_left hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    have hn0 : n ≠ 0 := by
      rintro rfl; rw [Nat.coprime_zero_left] at hc; exact hq.one_lt.ne' hc
    rw [sum_divisors_gcd hk, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d ∣ n
    · rw [ite_eq_left hd, ite_eq_left ⟨hc, hd⟩]; ring
    · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.2)]; ring
  · rw [ite_eq_right hc]
    symm
    refine Finset.sum_eq_zero fun ψ _ => Finset.sum_eq_zero fun d _ => ?_
    rw [ite_eq_right (fun h => hc h.1), mul_zero]

theorem summable_decompH {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (hq : q.Prime)
    {a : ℕ → ℂ} (ha : SummableCoef a) {k : ℕ} (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) (d : ℕ) :
    Summable fun n => decompH σ T q a k ε ψ d n := by
  set C := ‖gaussSum ψ⁻¹ ZMod.stdAddChar * ψ⁻¹ ((ε * q : ℤ) : ZMod K) * deltaKD K k d ψ‖
  have h := summable_column_one hσ0 hσ1 hT hq ha hk hε
    (fun n => gaussSum ψ⁻¹ ZMod.stdAddChar * ψ⁻¹ ((ε * q : ℤ) : ZMod K) * deltaKD K k d ψ *
      (if d ∣ n then ψ ((n / d : ℕ) : ZMod K) else 0)) (C₀ := C) (fun n => by
        rw [norm_mul]
        split_ifs
        · exact mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)
        · simp only [mul_zero, norm_zero]; positivity)
  refine Summable.of_norm (h.congr fun n => ?_)
  unfold decompH
  by_cases hc : Nat.Coprime n q
  · by_cases hd : d ∣ n
    · rw [ite_eq_left hc, ite_eq_left hd, ite_eq_left (And.intro hc hd)]; congr 1; ring
    · rw [ite_eq_left hc, ite_eq_right hd, ite_eq_right (fun h : n.Coprime q ∧ d ∣ n => hd h.2)]; simp
  · rw [ite_eq_right hc, ite_eq_right (fun h : n.Coprime q ∧ d ∣ n => hc h.1)]; simp

/-- **(eq:decomp)** (lines 908-919): for k squarefree with (k,q) = 1 and q q̄ ≡ 1 (mod k), each
    sign ε = ±1 (W_ε, e(−ε n q̄/k)), and Σ|a(n)|n^{−3/2} < ∞,
      Σ_{(n,q)=1} a(n)[e(−ε n q̄/k) − μ(K_n)/φ(K_n)] W_ε(n/kq)
        = Σ_{K∣k, K>1} Σ*_ψ τ(ψ̄) ψ̄(εq) Σ_{d∣k} δ(K,k,d,ψ) Σ_{(N,q)=1} a(dN) ψ(N) W_ε(dN/kq). -/
theorem decomp {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (hq : q.Prime)
    {a : ℕ → ℂ} (ha : SummableCoef a) {k : ℕ} (hk : 0 < k) (hsq : Squarefree k)
    (hkq : Nat.Coprime k q) {qbar : ℤ} (hqb : (q : ℤ) * qbar ≡ 1 [ZMOD k]) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    ∑' n : ℕ, (if Nat.Coprime n q then
        a n * ((e (-((ε : ℝ) * n * qbar) / k) - muPhi k n) * W σ T (ε : ℝ) (n / (k * q))) else 0) =
      ∑ K ∈ k.divisors.filter (1 < ·), decompTerm σ T q a k ε K := by
  -- the pointwise identity inside the n-sum
  have hpt : ∀ n : ℕ, (if Nat.Coprime n q then
      a n * ((e (-((ε : ℝ) * n * qbar) / k) - muPhi k n) * W σ T (ε : ℝ) (n / (k * q))) else 0) =
      ∑ K ∈ k.divisors.filter (1 < ·), (if Nat.Coprime n q then
        a n * W σ T (ε : ℝ) (n / (k * q)) * pwTerm k q ε n K else 0) := by
    intro n
    rw [lemDelta_pointwise hk hsq hqb hε n]
    split_ifs
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      ring
    · simp
  simp_rw [hpt]
  -- summability of each K-column
  have hcolK : ∀ K ∈ k.divisors.filter (1 < ·), Summable fun n : ℕ => (if Nat.Coprime n q then
      a n * W σ T (ε : ℝ) (n / (k * q)) * pwTerm k q ε n K else 0) := by
    intro K hK
    have hK0 : K ≠ 0 := by have := (Finset.mem_filter.mp hK).2; omega
    have : NeZero K := ⟨hK0⟩
    simp_rw [term_eq_sum_decompH σ T hq a hk ε hK0]
    exact summable_sum fun ψ _ => summable_sum fun d _ =>
      summable_decompH hσ0 hσ1 hT hq ha hk hε ψ d
  rw [Summable.tsum_finsetSum hcolK]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hK0 : K ≠ 0 := by have := (Finset.mem_filter.mp hK).2; omega
  have hKk : K ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hK).1
  have : NeZero K := ⟨hK0⟩
  unfold decompTerm
  rw [dite_eq_left hK0]
  simp_rw [term_eq_sum_decompH σ T hq a hk ε hK0]
  rw [Summable.tsum_finsetSum fun ψ _ => summable_sum fun d _ =>
    summable_decompH hσ0 hσ1 hT hq ha hk hε ψ d]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Summable.tsum_finsetSum fun d _ => summable_decompH hσ0 hσ1 hT hq ha hk hε ψ d,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hdq : Nat.Coprime d q := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hd) hkq
  rw [← (Function.Injective.tsum_eq (g := fun N : ℕ => d * N)
    (fun x y h => Nat.eq_of_mul_eq_mul_left hd0 h) (f := decompH σ T q a k ε ψ d) ?_),
    ← tsum_mul_left, ← tsum_mul_left]
  · congr 1; funext N
    unfold decompH
    by_cases hc : Nat.Coprime N q
    · rw [ite_eq_left ⟨Nat.Coprime.mul_left hdq hc, dvd_mul_right d N⟩, ite_eq_left hc,
        Nat.mul_div_cancel_left _ hd0]
      push_cast; ring
    · rw [ite_eq_right (fun h => hc (Nat.Coprime.coprime_mul_left h.1)), ite_eq_right hc]; ring
  · intro n hn
    unfold decompH at hn
    by_contra hr
    apply hn
    beta_reduce
    rw [ite_eq_right, mul_zero]
    rintro ⟨_, N, rfl⟩
    exact hr ⟨N, rfl⟩

/-- **E_ν through (eq:decomp)** (lines 920-922): "E_ν is the sum over k ≤ y and both signs of
    b(k)(q−1)/(qk) times the right side of (eq:decomp)". Terms with k not squarefree vanish
    since b(k) = 0; for squarefree k ≤ y < q, (k,q) = 1. -/
theorem Enu_eq_decomp {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (hy : ylen θ q < q) {a : ℕ → ℂ} (ha : SummableCoef a)
    (qb : ℕ → ℤ) (hqb : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k]) :
    Enu θ P q σ T a qb = ((q : ℂ) - 1) / q * ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      (bcoef θ P q k : ℂ) / k * (if Squarefree k then
        (∑ K ∈ k.divisors.filter (1 < ·), decompTerm σ T q a k 1 K) +
        (∑ K ∈ k.divisors.filter (1 < ·), decompTerm σ T q a k (-1) K) else 0) := by
  unfold Enu
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hky⟩ := Finset.mem_Icc.mp hk
  split_ifs with hsq
  · congr 1
    have hkq' : k < q := by
      have h0 : (0 : ℝ) ≤ ylen θ q := by unfold ylen; positivity
      have h1 : (k : ℝ) ≤ ylen θ q := (Nat.le_floor_iff h0).mp hky
      exact_mod_cast h1.trans_lt hy
    have hkq : Nat.Coprime k q := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
      exact fun h => absurd (Nat.le_of_dvd hk1 h) (not_le.mpr hkq')
    have hc : ∀ (ε : ℤ), ε = 1 ∨ ε = -1 → ∀ n : ℕ,
        ‖e (-((ε : ℝ) * n * (qb k : ℝ)) / k) - muPhi k n‖ ≤ 2 := fun ε _ n =>
      (norm_sub_le _ _).trans (by rw [norm_e]; linarith [norm_muPhi_le hk1 n])
    have hs : ∀ (ε : ℤ), ε = 1 ∨ ε = -1 → Summable fun n : ℕ => (if Nat.Coprime n q then
        a n * ((e (-((ε : ℝ) * n * (qb k : ℝ)) / k) - muPhi k n) * W σ T (ε : ℝ) (n / (k * q)))
        else 0) := fun ε hε =>
      (summable_column_one hσ0 hσ1 hT hq ha hk1 hε _ (hc ε hε)).of_norm.congr fun n => by
        split_ifs <;> ring
    have hd1 := decomp hσ0 hσ1 hT hq ha hk1 hsq hkq (hqb k hk) (Or.inl rfl)
    have hd2 := decomp hσ0 hσ1 hT hq ha hk1 hsq hkq (hqb k hk) (Or.inr rfl)
    rw [← hd1, ← hd2, ← (hs 1 (Or.inl rfl)).tsum_add (hs (-1) (Or.inr rfl))]
    congr 1; funext n
    push_cast
    split_ifs
    · rw [show -(-1 * (n : ℝ) * (qb k : ℝ)) / k = (n : ℝ) * (qb k : ℝ) / k by ring,
        show -(1 * (n : ℝ) * (qb k : ℝ)) / k = -((n : ℝ) * (qb k : ℝ)) / k by ring]
      ring
    · ring
  · have hb : bcoef θ P q k = 0 := by
      unfold bcoef
      split_ifs
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      · rfl
    rw [hb]; simp

end ZetaGap.Paper1
