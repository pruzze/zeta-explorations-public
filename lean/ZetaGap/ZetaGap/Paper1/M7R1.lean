/-
  ZetaGap/Paper1/M7R1.lean -- Lemma lem:R1 of paper 1 (milestone M7), lines 2028-2068 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:

      Under the standing assumptions, as q → ∞,
        Σ_{χ≠χ₀} R₁(χ) = (q−1)𝔪(w)L²(1 + O(log(T+2)/L)) + O_P(e^{1/σ²}(1+T)³L²).

  The proof follows the paper. On Re s = 3/2 the integrand of R₁(χ) is
  (ℓ_κ² L M + 2ℓ_κ L'M + (L'/L)L'M) w̃ = (ℓ_κ² + E_χ) w̃, where E_χ is the Dirichlet series
  Σ_{n≥2} χ(n) n^{−s} c_κ(n;s) (`LFunction_mul_M_eq_M7` etc., M7R1Series). Summed over the
  characters of one parity, Σ_χ E_χ = Σ_{n≥2} (Σ_χ χ(n)) n^{−s} c_κ(n;s) is bounded by
  orthogonality (`norm_paritySumM7_le`, `tail_sum_le_M7`); the n = 1 part is shifted to
  Re s = 1/2 (`lineInt_ell_sq_wtilde_M7`, M7R1Shift) and integrated against w (M7R1Weight).

  The error bound obtained is weaker than the paper's in its powers of q (the factor
  (1 + q^{3/4}) in front of e^{1/σ²}, from a crude treatment of the terms n ≡ ±1 (mod q),
  and q 𝒯 from the tail of the n = 1 part); it suffices for Theorem 7.2.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.M7R1Series
import ZetaGap.Paper1.M7R1Shift
import ZetaGap.Paper1.M7R1Weight
import ZetaGap.Paper1.S4Split
import ZetaGap.Paper1.S5Orth
import ZetaGap.Paper1.S5TrivialPrep
import ZetaGap.Paper1.S5TwistExpand
import ZetaGap.Paper1.ContourProof
import ZetaGap.Paper1.EFLines
import ZetaGap.Paper1.S5Cont

open ArithmeticFunction DirichletCharacter Complex MeasureTheory Finset

namespace ZetaGap.Paper1


/-! ## The constant term b(1) = 1 -/

/-- b(1) = P(1) = 1 for θ > 0, q ≥ 2 and P admissible. -/
theorem bcoef_one_M7 {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ} (hP1 : P.eval 1 = 1) {q : ℕ}
    (hq : 2 ≤ q) : bcoef θ P q 1 = 1 := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy1 : (1 : ℝ) ≤ ylen θ q := by
    unfold ylen; exact Real.one_le_rpow hq1.le hθ.le
  have hlog : Real.log (ylen θ q) ≠ 0 := by
    unfold ylen
    rw [Real.log_rpow (by linarith)]
    exact mul_ne_zero hθ.ne' (Real.log_pos hq1).ne'
  unfold bcoef
  rw [ite_eq_left (by exact_mod_cast hy1)]
  simp [div_self hlog, hP1]

/-! ## Summability of the coefficients -/

/-- S₅ := Σ_n τ(n)(1 + log n)² n^{−5/4}. -/
noncomputable def S5M7 : ℝ :=
  ∑' n : ℕ, (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2 * (n : ℝ) ^ (-(5 / 4 : ℝ))

theorem S5M7_nonneg : 0 ≤ S5M7 :=
  tsum_nonneg fun n => by positivity

/-- A coefficient bounded by B τ(n)(1 + log n)² satisfies Σ |c(n)| n^{−3/2} < ∞. -/
theorem summableCoef_of_le_M7 {c : ℕ → ℂ} {B : ℝ}
    (hc : ∀ n, ‖c n‖ ≤ B * (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2) : SummableCoef c := by
  have hB : 0 ≤ B := by
    have := (norm_nonneg _).trans (hc 1)
    simpa using this
  refine (summable_divisors_log_M7.mul_left B).of_nonneg_of_le
    (fun n => SummableCoef.nonneg c n) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    calc ‖c n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ (B * (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2) * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
          mul_le_mul (hc n) hp (by positivity) (by positivity)
      _ = B * ((n.divisors.card : ℝ) * (1 + Real.log n) ^ 2 * (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
          ring

/-! ## Sums over one parity class -/

section Parity

variable {q : ℕ} [NeZero q]

/-- Σ_{χ of parity κ} Σ_n c(n)χ(n)n^{−s} = Σ_n c(n) (Σ_χ χ(n)) n^{−s} on Re s = 3/2. -/
theorem sum_parity_Aser_M7 (κ : ℕ) {c : ℕ → ℂ} (hc : SummableCoef c) {s : ℂ}
    (hs : s.re = 3 / 2) :
    ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ), Aser c χ s =
      ∑' n : ℕ, c n * paritySumM7 q κ n * (n : ℂ) ^ (-s) := by
  have hsum : ∀ χ : DirichletCharacter ℂ q,
      Summable fun n : ℕ => c n * χ n * (n : ℂ) ^ (-s) := fun χ =>
    Summable.of_norm (hc.of_nonneg_of_le (fun n => norm_nonneg _)
      fun n => norm_Aser_term_le c χ hs n)
  unfold Aser
  rw [← Summable.tsum_finsetSum fun χ _ => hsum χ]
  congr 1; funext n
  unfold paritySumM7
  rw [Finset.mul_sum, Finset.sum_mul]

/-- The bound for one such sum: for c(1) = 0 and |c(n)| ≤ B τ(n)(1+log n)²,
    |Σ_n c(n) (Σ_χ χ(n)) n^{−s}| ≤ B (1 + q^{3/4}) S₅ on Re s = 3/2. -/
theorem norm_parity_tsum_le_M7 (hq : q.Prime) (hq3 : 3 ≤ q) {κ : ℕ} (hκ : κ ≤ 1) {c : ℕ → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ n, ‖c n‖ ≤ B * (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2)
    (hc1 : c 1 = 0) {s : ℂ} (hs : s.re = 3 / 2) :
    ‖∑' n : ℕ, c n * paritySumM7 q κ n * (n : ℂ) ^ (-s)‖ ≤
      B * (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * S5M7 := by
  set f : ℕ → ℝ := fun n => B * ((n.divisors.card : ℝ) * (1 + Real.log n) ^ 2) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by rw [hf]; positivity
  have hfs : Summable fun n : ℕ => f n * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
    refine (summable_divisors_log_M7.mul_left B).congr fun n => ?_
    rw [hf]; ring
  obtain ⟨hsum, hle⟩ := tail_sum_le_M7 hf0 hfs (q := q) (by omega)
  have hterm : ∀ n : ℕ, ‖c n * paritySumM7 q κ n * (n : ℂ) ^ (-s)‖ ≤
      f n * (1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0)) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro n
    have hI : 0 ≤ (1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0)) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq3
      split_ifs <;> linarith
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have h0 : ‖c n * paritySumM7 q κ n * (n : ℂ) ^ (-s)‖ = 0 := by
        interval_cases n
        · have hs0 : (-s) ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp [hs] at this
          simp [Complex.zero_cpow hs0]
        · simp [hc1]
      rw [h0]
      exact mul_nonneg (mul_nonneg (hf0 n) hI) (by positivity)
    · rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re, hs]
      have h1 : ‖c n‖ ≤ f n := by rw [hf]; have := hc n; linarith
      have h2 := norm_paritySumM7_le hq hq3 hκ hn
      have hp : (0 : ℝ) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (hf0 n)) hp
  have hsum' : Summable fun n : ℕ => ‖c n * paritySumM7 q κ n * (n : ℂ) ^ (-s)‖ :=
    hsum.of_nonneg_of_le (fun n => norm_nonneg _) hterm
  calc ‖∑' n : ℕ, c n * paritySumM7 q κ n * (n : ℂ) ^ (-s)‖
      ≤ ∑' n : ℕ, ‖c n * paritySumM7 q κ n * (n : ℂ) ^ (-s)‖ := norm_tsum_le_tsum_norm hsum'
    _ ≤ ∑' n : ℕ, f n * (1 + ((q : ℝ) - 1) / 2 * (if (q : ℝ) - 1 ≤ n then 1 else 0)) *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) := Summable.tsum_le_tsum hterm hsum' hsum
    _ ≤ (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * ∑' n : ℕ, f n * (n : ℝ) ^ (-(5 / 4 : ℝ)) := hle
    _ = B * (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * S5M7 := by
        unfold S5M7
        rw [show (fun n : ℕ => f n * (n : ℝ) ^ (-(5 / 4 : ℝ))) = fun n : ℕ =>
          B * ((n.divisors.card : ℝ) * (1 + Real.log n) ^ 2 * (n : ℝ) ^ (-(5 / 4 : ℝ))) by
            funext n; rw [hf]; ring, tsum_mul_left]
        ring

/-- The number of non-principal characters of parity κ, as the parity sum at n = 1:
    (q−1)/2 − 1_{κ=0} for q ≥ 3 prime (Lemma lem:orth with a = b = 1). -/
theorem paritySumM7_one (hq : q.Prime) (hq3 : 3 ≤ q) {κ : ℕ} (hκ : κ ≤ 1) :
    paritySumM7 q κ 1 = ((q : ℂ) - 1) / 2 - (if κ = 0 then 1 else 0) := by
  have h := orth_nat hq hκ (a := 1) (b := 1) (by simp)
  have hnd : ¬ q ∣ 1 + 1 := by
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hmod : (1 : ℕ) ≡ 1 [MOD q] := Nat.ModEq.refl 1
  rw [ite_eq_left hmod, ite_eq_right hnd] at h
  have e : ∀ χ : DirichletCharacter ℂ q,
      χ ((1 : ℕ) : ZMod q) * χ⁻¹ ((1 : ℕ) : ZMod q) = χ ((1 : ℕ) : ZMod q) := by
    intro χ; simp
  rw [Finset.sum_congr rfl (fun χ _ => e χ)] at h
  unfold paritySumM7
  rw [h]; ring

end Parity

/-! ## The integrand of R₁ on Re s = 3/2 -/

section Integrand

variable {θ : ℝ} {P : Polynomial ℝ} {q : ℕ} [NeZero q]

/-- The complex coefficients of the error series: c₀ = β₀ with the n = 1 term removed,
    c₁ = β₁, c₂ = β₂. -/
noncomputable def cM7 (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (j : ℕ) (n : ℕ) : ℂ :=
  if j = 0 then (if n = 1 then 0 else ((beta0M7 θ P q n : ℝ) : ℂ))
  else if j = 1 then ((beta1M7 θ P q n : ℝ) : ℂ) else ((beta2M7 θ P q n : ℝ) : ℂ)

omit [NeZero q] in
theorem norm_cM7_le (j n : ℕ) :
    ‖cM7 θ P q j n‖ ≤ Pbound P * (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2 := by
  have hB := Pbound_nonneg P
  unfold cM7
  split_ifs
  · rw [norm_zero]; positivity
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_beta0M7_le θ P q n
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_beta1M7_le θ P q n
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_beta2M7_le θ P q n

omit [NeZero q] in
theorem cM7_one (j : ℕ) : cM7 θ P q j 1 = 0 := by
  unfold cM7
  split_ifs <;> simp_all [beta1M7_one, beta2M7_one]

omit [NeZero q] in
theorem cM7_one_eq : cM7 θ P q 1 = fun n => ((beta1M7 θ P q n : ℝ) : ℂ) := by
  funext n; simp [cM7]

omit [NeZero q] in
theorem cM7_two_eq : cM7 θ P q 2 = fun n => ((beta2M7 θ P q n : ℝ) : ℂ) := by
  funext n; simp [cM7]

omit [NeZero q] in
theorem cM7_zero_eq : cM7 θ P q 0 = fun n => if n = 1 then 0 else ((beta0M7 θ P q n : ℝ) : ℂ) := by
  funext n; simp [cM7]

/-- E_χ(s) := ℓ² Σ c₀χn^{−s} + 2ℓ Σ c₁χn^{−s} + Σ c₂χn^{−s}, the integrand of R₁ minus ℓ²w̃,
    divided by w̃. -/
noncomputable def EchiM7 (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (κ : ℕ)
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ell κ q s ^ 2 * Aser (cM7 θ P q 0) χ s + 2 * ell κ q s * Aser (cM7 θ P q 1) χ s +
    Aser (cM7 θ P q 2) χ s

/-- On Re s = 3/2: G₁(s) = (ℓ_κ(s)² + E_χ(s)) w̃(s) (lines 2037-2042). -/
theorem G1_eq_M7 (hθ : 0 < θ) (hP1 : P.eval 1 = 1) (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    (σ T : ℝ) {s : ℂ} (hs : s.re = 3 / 2) :
    G1 θ P q χ σ T s =
      (ell (kappa χ) q s ^ 2 + EchiM7 θ P q (kappa χ) χ s) * wtilde σ T s := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  have hb : ∀ n : ℕ, ‖((beta0M7 θ P q n : ℝ) : ℂ)‖ ≤
      Pbound P * (n.divisors.card : ℝ) * (1 + Real.log n) ^ 2 := by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_beta0M7_le θ P q n
  have hc0 : SummableCoef (fun n => ((beta0M7 θ P q n : ℝ) : ℂ)) := summableCoef_of_le_M7 hb
  have hsum0 : Summable fun n : ℕ => ((beta0M7 θ P q n : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-s) :=
    Summable.of_norm (hc0.of_nonneg_of_le (fun n => norm_nonneg _)
      fun n => norm_Aser_term_le (fun n => ((beta0M7 θ P q n : ℝ) : ℂ)) χ hs n)
  have hA0 : Aser (fun n => ((beta0M7 θ P q n : ℝ) : ℂ)) χ s = 1 + Aser (cM7 θ P q 0) χ s := by
    unfold Aser
    rw [hsum0.tsum_eq_add_tsum_ite 1]
    congr 1
    · rw [beta0M7_one, bcoef_one_M7 hθ hP1 hq]
      simp
    · rw [cM7_zero_eq]
      congr 1; funext n
      by_cases hn : n = 1
      · simp [hn]
      · simp [hn]
  have hA1 : Aser (fun n => ((beta1M7 θ P q n : ℝ) : ℂ)) χ s = Aser (cM7 θ P q 1) χ s := by
    rw [cM7_one_eq]
  have hA2 : Aser (fun n => ((beta2M7 θ P q n : ℝ) : ℂ)) χ s = Aser (cM7 θ P q 2) χ s := by
    rw [cM7_two_eq]
  have e1 := LFunction_mul_M_eq_M7 θ P χ hs1
  have e2 := deriv_LFunction_mul_M_eq_M7 θ P χ hs1
  have e3 := logDeriv_mul_deriv_mul_M_eq_M7 θ P χ hs1
  unfold G1 EchiM7
  have : (ell (kappa χ) q s ^ 2 * LFunction χ s + 2 * ell (kappa χ) q s * deriv (LFunction χ) s +
      logDeriv (LFunction χ) s * deriv (LFunction χ) s) * M θ P q χ s =
      ell (kappa χ) q s ^ 2 * (LFunction χ s * M θ P q χ s) +
        2 * ell (kappa χ) q s * (deriv (LFunction χ) s * M θ P q χ s) +
        logDeriv (LFunction χ) s * deriv (LFunction χ) s * M θ P q χ s := by ring
  rw [this, e1, e2, e3, hA0, hA1, hA2]
  ring

/-- The pointwise bound (lines 2041-2052): on Re s = 3/2 with |ℓ_κ(s)| ≤ E for both κ,
    |Σ_{χ≠χ₀} E_χ(s)| ≤ 2 (E+1)² B_P (1 + q^{3/4}) S₅. -/
theorem norm_sum_Echi_le_M7 (hq : q.Prime) (hq3 : 3 ≤ q) {s : ℂ} (hs : s.re = 3 / 2) {E : ℝ}
    (hE : ∀ κ : ℕ, κ ≤ 1 → ‖ell κ q s‖ ≤ E) :
    ‖∑ χ ∈ nonprincipal q, EchiM7 θ P q (kappa χ) χ s‖ ≤
      2 * ((E + 1) ^ 2 * (Pbound P * (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * S5M7)) := by
  have hB := Pbound_nonneg P
  set Q := Pbound P * (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * S5M7 with hQ
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 (by norm_num))
  have hsc : ∀ j, SummableCoef (cM7 θ P q j) := fun j =>
    summableCoef_of_le_M7 (norm_cM7_le (θ := θ) (P := P) (q := q) j)
  have hone : ∀ κ : ℕ, κ ≤ 1 →
      ‖∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ),
        EchiM7 θ P q (kappa χ) χ s‖ ≤ (E + 1) ^ 2 * Q := by
    intro κ hκ
    have hk : ∀ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ),
        EchiM7 θ P q (kappa χ) χ s = EchiM7 θ P q κ χ s := fun χ hχ => by
      rw [kappa_eq_of_parity hκ (Finset.mem_filter.1 hχ).2]
    rw [Finset.sum_congr rfl hk]
    unfold EchiM7
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_parity_Aser_M7 κ (hsc 0) hs, sum_parity_Aser_M7 κ (hsc 1) hs,
      sum_parity_Aser_M7 κ (hsc 2) hs]
    have b0 := norm_parity_tsum_le_M7 hq hq3 hκ hB (norm_cM7_le (θ := θ) (P := P) (q := q) 0)
      (cM7_one (θ := θ) (P := P) (q := q) 0) hs
    have b1 := norm_parity_tsum_le_M7 hq hq3 hκ hB (norm_cM7_le (θ := θ) (P := P) (q := q) 1)
      (cM7_one (θ := θ) (P := P) (q := q) 1) hs
    have b2 := norm_parity_tsum_le_M7 hq hq3 hκ hB (norm_cM7_le (θ := θ) (P := P) (q := q) 2)
      (cM7_one (θ := θ) (P := P) (q := q) 2) hs
    rw [← hQ] at b0 b1 b2
    have hℓ := hE κ hκ
    have hQ0 : 0 ≤ Q := by rw [hQ]; have := S5M7_nonneg; positivity
    refine norm_add₃_le.trans ?_
    have h2c : ‖(2 : ℂ)‖ = 2 := by norm_num
    simp only [norm_mul, norm_pow, h2c]
    have h1 : ‖ell κ q s‖ ^ 2 * ‖∑' n : ℕ, cM7 θ P q 0 n * paritySumM7 q κ n * (n : ℂ) ^ (-s)‖
        ≤ E ^ 2 * Q := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hℓ 2) b0 (norm_nonneg _)
          (by positivity)
    have h2 : 2 * ‖ell κ q s‖ * ‖∑' n : ℕ, cM7 θ P q 1 n * paritySumM7 q κ n * (n : ℂ) ^ (-s)‖
        ≤ 2 * E * Q := mul_le_mul (by linarith) b1 (norm_nonneg _) (by positivity)
    nlinarith
  rw [sum_nonprincipal_parity]
  refine (norm_add_le _ _).trans ?_
  have := hone 0 (by norm_num)
  have := hone 1 le_rfl
  linarith

end Integrand

/-! ## Lemma lem:R1 -/

section Main

variable {θ : ℝ} {P : Polynomial ℝ} {q : ℕ} [NeZero q]

theorem re_three_half_line_M7 (t : ℝ) : (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I).re = 3 / 2 := by
  simp

/-- R₁(χ) = (1/2πi)∫_{(3/2)} ℓ_κ² w̃ + (2π)⁻¹ ∫ E_χ(3/2+it) w̃(3/2+it) dt, with the second
    integrand integrable. -/
theorem R1_eq_M7 (hθ : 0 < θ) (hP1 : P.eval 1 = 1) (hq : q.Prime) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    Integrable (fun t : ℝ => EchiM7 θ P q (kappa χ) χ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        wtilde σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) ∧
      R1 θ P q χ σ T = lineInt (fun s => ell (kappa χ) q s ^ 2 * wtilde σ T s) (3 / 2) +
        (2 * Real.pi)⁻¹ * ∫ t : ℝ, EchiM7 θ P q (kappa χ) χ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
          wtilde σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hG : Integrable fun t : ℝ => G1 θ P q χ σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
    have h := integrable_G1_line hq hχ hσ θ P T
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only
    congr 1; push_cast; ring
  have hL := integrable_ell_sq_wtilde_M7 hq hχ hσ hT
  have hpt : ∀ t : ℝ, G1 θ P q χ σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      ell (kappa χ) q (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 *
        wtilde σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) +
      EchiM7 θ P q (kappa χ) χ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        wtilde σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := fun t => by
    rw [G1_eq_M7 hθ hP1 hq2 χ σ T (re_three_half_line_M7 t)]; ring
  have hE : Integrable (fun t : ℝ => EchiM7 θ P q (kappa χ) χ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
      wtilde σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) :=
    (hG.sub hL).congr (Filter.Eventually.of_forall fun t => by
      rw [Pi.sub_apply, hpt t]; ring)
  refine ⟨hE, ?_⟩
  unfold R1 lineInt
  rw [← mul_add, ← integral_add hL hE]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => hpt t)

/-- The sum over χ of the n = 1 parts: Σ_{χ≠χ₀} (1/2πi)∫_{(3/2)} ℓ_κ² w̃
    = ((q−1)/2 − 1) J₀ + ((q−1)/2) J₁ with J_κ := (2π)⁻¹ ∫ ℓ_κ(1/2+it)² w(t) dt. -/
theorem sum_lineInt_ell_sq_M7 (hq : q.Prime) (hq3 : 3 ≤ q) {σ T : ℝ} (hσ : 0 < σ)
    (hT : 0 < T) :
    ∑ χ ∈ nonprincipal q, lineInt (fun s => ell (kappa χ) q s ^ 2 * wtilde σ T s) (3 / 2) =
      (((q : ℂ) - 1) / 2 - 1) *
          (((2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf 0 q t ^ 2 * wR σ T t : ℝ) : ℂ) +
        ((q : ℂ) - 1) / 2 *
          (((2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf 1 q t ^ 2 * wR σ T t : ℝ) : ℂ) := by
  set J : ℕ → ℂ := fun κ => (((2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf κ q t ^ 2 * wR σ T t : ℝ) : ℂ)
    with hJ
  have h1 : ∀ χ ∈ nonprincipal q,
      lineInt (fun s => ell (kappa χ) q s ^ 2 * wtilde σ T s) (3 / 2) = J (kappa χ) :=
    fun χ hχ => lineInt_ell_sq_wtilde_M7 hq (mem_nonprincipal_sct hχ) hσ hT
  rw [Finset.sum_congr rfl h1, sum_nonprincipal_parity]
  have hpar : ∀ κ : ℕ, κ ≤ 1 →
      ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ), J (kappa χ) =
        paritySumM7 q κ 1 * J κ := by
    intro κ hκ
    rw [Finset.sum_congr rfl fun χ hχ => by
      rw [kappa_eq_of_parity hκ (Finset.mem_filter.1 hχ).2]]
    unfold paritySumM7
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp
  rw [hpar 0 (by norm_num), hpar 1 le_rfl, paritySumM7_one hq hq3 (by norm_num),
    paritySumM7_one hq hq3 le_rfl, ite_eq_left rfl, ite_eq_right one_ne_zero, sub_zero]

theorem mw_nonneg_M7 {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) : 0 ≤ mw σ T := by
  unfold mw
  exact mul_nonneg (by positivity) (integral_nonneg fun t => wR_nonneg hσ hT t)

omit [NeZero q] in
/-- |J_κ − 𝔪(w)L²| ≤ (2L + D₀)D₀ 𝔪(w) + (2π)⁻¹ 2(L+7)² 𝒯 (lines 2064-2067). -/
theorem abs_J_sub_M7 {κ : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hT : 0 < T) :
    |(2 * Real.pi)⁻¹ * (∫ t : ℝ, ellHalf κ q t ^ 2 * wR σ T t) - mw σ T * Lq q ^ 2| ≤
      (2 * Lq q + (Real.log (T + 3) + 6)) * (Real.log (T + 3) + 6) * mw σ T +
        (2 * Real.pi)⁻¹ * (2 * (Lq q + 7) ^ 2 * tailM7 σ T) := by
  have hL : 0 ≤ Lq q := Real.log_nonneg (by exact_mod_cast hq)
  have hgc : Continuous fun t => ellHalf κ q t ^ 2 := (continuous_ellHalf κ q).pow 2
  obtain ⟨hint, -⟩ := abs_integral_poly2_mul_wR_le_M7 hσ0 hσ1 hT hgc
    (K := (Lq q + 7) ^ 2) (by positivity) fun t => by
      rw [abs_of_nonneg (sq_nonneg _), ← mul_pow]
      calc ellHalf κ q t ^ 2 = |ellHalf κ q t| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (abs_ellHalf_le_sct hκ hq hL t) 2
  have e := integral_sub_const_sct hσ0 hσ1 hT hint (Lq q ^ 2)
  obtain ⟨-, hb⟩ := abs_integral_ellHalf_sq_sub_M7 hκ hq hσ0 hσ1 hT
  rw [mul_comm (mw σ T), e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  have hmw : (2 * Real.pi)⁻¹ * ∫ t, wR σ T t = mw σ T := rfl
  calc (2 * Real.pi)⁻¹ * |∫ t, (ellHalf κ q t ^ 2 - Lq q ^ 2) * wR σ T t|
      ≤ (2 * Real.pi)⁻¹ * ((2 * Lq q + (Real.log (T + 3) + 6)) * (Real.log (T + 3) + 6) *
          (∫ t, wR σ T t) + 2 * (Lq q + 7) ^ 2 * tailM7 σ T) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [← hmw]; ring

omit [NeZero q] in
/-- |J₀| ≤ (L+7)²((T+2)² 𝔪(w) + (2π)⁻¹ 𝒯) (the term −1_{κ=0}, line 2050). -/
theorem abs_J_le_M7 {κ : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hT : 0 < T) :
    |(2 * Real.pi)⁻¹ * (∫ t : ℝ, ellHalf κ q t ^ 2 * wR σ T t)| ≤
      (Lq q + 7) ^ 2 * ((T + 2) ^ 2 * mw σ T + (2 * Real.pi)⁻¹ * tailM7 σ T) := by
  have hL : 0 ≤ Lq q := Real.log_nonneg (by exact_mod_cast hq)
  have hgc : Continuous fun t => ellHalf κ q t ^ 2 := (continuous_ellHalf κ q).pow 2
  obtain ⟨-, hb⟩ := abs_integral_poly2_mul_wR_le_M7 hσ0 hσ1 hT hgc
    (K := (Lq q + 7) ^ 2) (by positivity) fun t => by
      rw [abs_of_nonneg (sq_nonneg _), ← mul_pow]
      calc ellHalf κ q t ^ 2 = |ellHalf κ q t| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (abs_ellHalf_le_sct hκ hq hL t) 2
  have hmw : (2 * Real.pi)⁻¹ * ∫ t, wR σ T t = mw σ T := rfl
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  calc (2 * Real.pi)⁻¹ * |∫ t, ellHalf κ q t ^ 2 * wR σ T t|
      ≤ (2 * Real.pi)⁻¹ * ((Lq q + 7) ^ 2 * (T + 2) ^ 2 * (∫ t, wR σ T t) +
          (Lq q + 7) ^ 2 * tailM7 σ T) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [← hmw]; ring

omit [NeZero q] in
/-- ‖w̃(3/2+it)‖ ≤ 81 e^{1/σ²} w(t) (Lemma 2.3(a), line 2046). -/
theorem norm_wtilde_three_half_le_M7 {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) (t : ℝ) :
    ‖wtilde σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 81 * Real.exp (1 / σ ^ 2) * wR σ T t := by
  have h := norm_wtilde_le_wR hσ hT (3 / 2) t
  have e : (1 + 2 * |(3 / 2 : ℝ) - 1 / 2|) ^ 4 * Real.exp (((3 / 2 : ℝ) - 1 / 2) ^ 2 / σ ^ 2) =
      81 * Real.exp (1 / σ ^ 2) := by norm_num
  rwa [e] at h

/-- The error part of Σ_χ R₁(χ) (lines 2037-2052): with Q := B_P (1 + q^{3/4}) S₅ and
    K := (L + C_ℓ + 1)²,
    |(2π)⁻¹ ∫ Σ_χ E_χ w̃| ≤ 162 Q e^{1/σ²} K ((T+2)² 𝔪(w) + (2π)⁻¹ 𝒯). -/
theorem norm_err_le_M7 (hq : q.Prime) (hq3 : 3 ≤ q) {Cℓ : ℝ} (hCℓ0 : 0 ≤ Cℓ)
    (hCℓ : ∀ κ : ℕ, κ ≤ 1 → ∀ t : ℝ,
      ‖ell κ q (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ (Lq q + Cℓ) * (1 + |t|))
    {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) :
    ‖(2 * Real.pi)⁻¹ * ∫ t : ℝ, ∑ χ ∈ nonprincipal q,
        EchiM7 θ P q (kappa χ) χ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
          wtilde σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      162 * (Pbound P * (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * S5M7) * Real.exp (1 / σ ^ 2) *
        (Lq q + Cℓ + 1) ^ 2 * ((T + 2) ^ 2 * mw σ T + (2 * Real.pi)⁻¹ * tailM7 σ T) := by
  have hq1 : 1 ≤ q := by omega
  have hL : 0 ≤ Lq q := Real.log_nonneg (by exact_mod_cast hq1)
  set Q := Pbound P * (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * S5M7 with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; have := S5M7_nonneg; have := Pbound_nonneg P; positivity
  set g : ℝ → ℝ := fun t => ((Lq q + Cℓ) * (1 + |t|) + 1) ^ 2 with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hgK : ∀ t, |g t| ≤ (Lq q + Cℓ + 1) ^ 2 * (1 + |t|) ^ 2 := fun t => by
    rw [hg, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg t]) 2
  obtain ⟨hgi, hgb⟩ := abs_integral_poly2_mul_wR_le_M7 hσ0 hσ1 hT hgc (by positivity) hgK
  have hpt : ∀ t : ℝ, ‖∑ χ ∈ nonprincipal q,
      EchiM7 θ P q (kappa χ) χ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        wtilde σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      162 * Q * Real.exp (1 / σ ^ 2) * (g t * wR σ T t) := by
    intro t
    rw [← Finset.sum_mul, norm_mul]
    have h1 := norm_sum_Echi_le_M7 (θ := θ) (P := P) hq hq3 (re_three_half_line_M7 t)
      (fun κ hκ => hCℓ κ hκ t)
    have h2 := norm_wtilde_three_half_le_M7 hσ0 hT.le t
    rw [← hQ] at h1
    have hw0 := wR_nonneg hσ0 hT t
    calc _ ≤ (2 * (((Lq q + Cℓ) * (1 + |t|) + 1) ^ 2 * Q)) *
          (81 * Real.exp (1 / σ ^ 2) * wR σ T t) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by rw [hg]; ring
  have hbi : Integrable fun t => 162 * Q * Real.exp (1 / σ ^ 2) * (g t * wR σ T t) :=
    hgi.const_mul _
  have hI := norm_integral_le_of_norm_le hbi (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at hI
  have hint0 : 0 ≤ ∫ t, g t * wR σ T t :=
    integral_nonneg fun t => mul_nonneg (by rw [hg]; positivity) (wR_nonneg hσ0 hT t)
  rw [abs_of_nonneg hint0] at hgb
  have hmw : (2 * Real.pi)⁻¹ * ∫ t, wR σ T t = mw σ T := rfl
  have hπ : 0 < (2 * Real.pi)⁻¹ := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hπ.le]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, ∑ χ ∈ nonprincipal q,
        EchiM7 θ P q (kappa χ) χ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
          wtilde σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
      ≤ (2 * Real.pi)⁻¹ * (162 * Q * Real.exp (1 / σ ^ 2) * ∫ t, g t * wR σ T t) :=
        mul_le_mul_of_nonneg_left hI hπ.le
    _ ≤ (2 * Real.pi)⁻¹ * (162 * Q * Real.exp (1 / σ ^ 2) *
          ((Lq q + Cℓ + 1) ^ 2 * (T + 2) ^ 2 * (∫ t, wR σ T t) +
            (Lq q + Cℓ + 1) ^ 2 * tailM7 σ T)) := by gcongr
    _ = _ := by rw [← hmw]; ring

end Main

/-- The arithmetic of the last step of lem:R1, on real numbers. -/
theorem R1_collapse_M7 {qr L Cℓ B S A tl m T e p π' a0 r0 r1 Er : ℝ} (hq : 3 ≤ qr)
    (hL : 0 ≤ L) (hCℓ : 0 ≤ Cℓ) (hB : 0 ≤ B) (hS : 0 ≤ S) (htl : 0 ≤ tl) (hm : 0 ≤ m)
    (hT : 0 < T) (hπ0 : 0 < π') (hπ1 : π' ≤ 1) (hp : 0 ≤ p) (he : 1 ≤ e) (_hA : 0 ≤ A)
    (h0 : |r0| ≤ A + π' * (2 * (L + 7) ^ 2 * tl))
    (h1 : |r1| ≤ A + π' * (2 * (L + 7) ^ 2 * tl))
    (hJ0 : |a0| ≤ (L + 7) ^ 2 * ((T + 2) ^ 2 * m + π' * tl))
    (hE : Er ≤ 162 * (B * (1 + p) * S) * e * (L + Cℓ + 1) ^ 2 * ((T + 2) ^ 2 * m + π' * tl)) :
    |(qr - 1) / 2 * r0 + (qr - 1) / 2 * r1 - a0| + Er ≤
      (qr - 1) * A + (8 + Cℓ + 162 * B * S) * (L + (8 + Cℓ + 162 * B * S)) ^ 2 *
        (qr * tl + (1 + p) * e * ((T + 2) ^ 2 * m + tl)) := by
  set C := 8 + Cℓ + 162 * B * S with hC
  clear_value C
  have hBS : 0 ≤ B * S := mul_nonneg hB hS
  have hq12 : 0 ≤ (qr - 1) / 2 := by linarith
  have hreal : |(qr - 1) / 2 * r0 + (qr - 1) / 2 * r1 - a0| ≤
      (qr - 1) * (A + π' * (2 * (L + 7) ^ 2 * tl)) + (L + 7) ^ 2 * ((T + 2) ^ 2 * m + π' * tl) := by
    have hab := abs_sub ((qr - 1) / 2 * r0 + (qr - 1) / 2 * r1) a0
    have hab2 := abs_add_le ((qr - 1) / 2 * r0) ((qr - 1) / 2 * r1)
    rw [abs_mul, abs_mul, abs_of_nonneg hq12] at hab2
    have := mul_le_mul_of_nonneg_left h0 hq12
    have := mul_le_mul_of_nonneg_left h1 hq12
    linarith
  have hY1 : 1 ≤ (1 + p) * e := by nlinarith
  have hX0 : 0 ≤ (T + 2) ^ 2 * m + π' * tl := by positivity
  have hX' : (T + 2) ^ 2 * m + π' * tl ≤ (T + 2) ^ 2 * m + tl := by nlinarith
  have hLC : (L + 7) ^ 2 ≤ (L + C) ^ 2 := pow_le_pow_left₀ (by linarith) (by rw [hC]; linarith) 2
  have hLC' : (L + Cℓ + 1) ^ 2 ≤ (L + C) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by rw [hC]; linarith) 2
  have t1 : (qr - 1) * (π' * (2 * (L + 7) ^ 2 * tl)) ≤ 8 * (L + C) ^ 2 * (qr * tl) := by
    have h7 : 0 ≤ (L + 7) ^ 2 * tl := by positivity
    have : (qr - 1) * π' ≤ qr := by nlinarith
    calc (qr - 1) * (π' * (2 * (L + 7) ^ 2 * tl)) = ((qr - 1) * π') * (2 * ((L + 7) ^ 2 * tl)) := by
          ring
      _ ≤ qr * (2 * ((L + C) ^ 2 * tl)) := by gcongr
      _ = 2 * ((L + C) ^ 2 * (qr * tl)) := by ring
      _ ≤ 8 * ((L + C) ^ 2 * (qr * tl)) := by
          have : 0 ≤ (L + C) ^ 2 * (qr * tl) := by positivity
          linarith
      _ = 8 * (L + C) ^ 2 * (qr * tl) := by ring
  set X := (T + 2) ^ 2 * m + tl with hX
  set Y := (1 + p) * e with hY
  clear_value X Y
  have hXX : 0 ≤ X := le_trans hX0 hX'
  have t2 : (L + 7) ^ 2 * ((T + 2) ^ 2 * m + π' * tl) ≤ (L + C) ^ 2 * (Y * X) := by
    calc _ ≤ (L + C) ^ 2 * X := mul_le_mul hLC hX' hX0 (sq_nonneg _)
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hXX hY1) (sq_nonneg _)
  have t3 : 162 * (B * (1 + p) * S) * e * (L + Cℓ + 1) ^ 2 * ((T + 2) ^ 2 * m + π' * tl) ≤
      162 * (B * S) * (L + C) ^ 2 * (Y * X) := by
    have e1 : 162 * (B * (1 + p) * S) * e * (L + Cℓ + 1) ^ 2 * ((T + 2) ^ 2 * m + π' * tl) =
        (162 * (B * S) * Y) * ((L + Cℓ + 1) ^ 2 * ((T + 2) ^ 2 * m + π' * tl)) := by
      rw [hY]; ring
    have e2 : 162 * (B * S) * (L + C) ^ 2 * (Y * X) = (162 * (B * S) * Y) * ((L + C) ^ 2 * X) := by
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hLC' hX' hX0 (sq_nonneg _)) (by positivity)
  have hYX : 0 ≤ Y * X := mul_nonneg (by linarith) hXX
  have hL2 : 0 ≤ (L + C) ^ 2 := sq_nonneg _
  have hfin : 8 * (L + C) ^ 2 * (qr * tl) + (L + C) ^ 2 * (Y * X) +
      162 * (B * S) * (L + C) ^ 2 * (Y * X) ≤ C * (L + C) ^ 2 * (qr * tl + Y * X) := by
    have hq0 : 0 ≤ qr * tl := by positivity
    have a1 : 8 * ((L + C) ^ 2 * (qr * tl)) ≤ C * ((L + C) ^ 2 * (qr * tl)) :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by positivity)
    have a2 : (1 + 162 * (B * S)) * ((L + C) ^ 2 * (Y * X)) ≤ C * ((L + C) ^ 2 * (Y * X)) :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by positivity)
    linarith
  have k1 := add_le_add hreal hE
  have k2 := add_le_add (add_le_add t1 t2) t3
  have k3 := add_le_add k2 (le_refl ((qr - 1) * A))
  clear t1 t2 t3 hreal hE h0 h1 hJ0 hX' hLC hLC'
  linarith

/-- **Lemma lem:R1** (lines 2028-2034), in the form proved here: for θ > 0 and P admissible
    there is C (depending on P) such that for every prime q ≥ 3, 0 < σ ≤ 1 and T > 0,
      |Σ_{χ≠χ₀} R₁(χ) − (q−1)𝔪(w)L²|
        ≤ (q−1)𝔪(w)(2L + D₀)D₀ + C(L+C)² (q 𝒯 + (1 + q^{3/4}) e^{1/σ²} ((T+2)²𝔪(w) + 𝒯)),
    with D₀ = log(T+3) + 6 and 𝒯 = `tailM7 σ T`. The first term is the paper's relative error
    (q−1)𝔪(w)L² O(log(T+2)/L); the second replaces the paper's O_P(e^{1/σ²}(1+T)³L²) by a
    bound with the extra factors q (on the tail 𝒯 of the n = 1 term) and 1 + q^{3/4} (on the
    terms n ≥ 2), which is what the crude treatment of n ≡ ±1 (mod q) gives; it is o(q𝔪(w)L)
    in the window of Theorem 1.1, which is all Theorem 7.2 uses. -/
theorem lemR1_M7 {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ} (hP : AdmissibleP P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q], q.Prime → 3 ≤ q → ∀ σ T : ℝ, 0 < σ → σ ≤ 1 →
      0 < T →
      ‖(∑ χ ∈ nonprincipal q, R1 θ P q χ σ T) -
          ((((q : ℝ) - 1) * mw σ T * Lq q ^ 2 : ℝ) : ℂ)‖ ≤
        ((q : ℝ) - 1) * mw σ T *
            ((2 * Lq q + (Real.log (T + 3) + 6)) * (Real.log (T + 3) + 6)) +
          C * (Lq q + C) ^ 2 * ((q : ℝ) * tailM7 σ T +
            (1 + (q : ℝ) ^ (3 / 4 : ℝ)) * Real.exp (1 / σ ^ 2) *
              ((T + 2) ^ 2 * mw σ T + tailM7 σ T)) := by
  obtain ⟨Cℓ, hCℓ0, hCℓ⟩ := norm_ell_three_half_le_M7
  have hB := Pbound_nonneg P
  have hS := S5M7_nonneg
  refine ⟨8 + Cℓ + 162 * Pbound P * S5M7, by positivity, ?_⟩
  intro q _ hq hq3 σ T hσ0 hσ1 hT
  have hq1 : 1 ≤ q := by omega
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hL : 0 ≤ Lq q := Real.log_nonneg (by exact_mod_cast hq1)
  -- the decomposition of each R₁(χ)
  have hR := fun χ (hχ : χ ∈ nonprincipal q) =>
    R1_eq_M7 hθ hP.2 hq (mem_nonprincipal_sct hχ) hσ0 hT (θ := θ)
  have hsum : (∑ χ ∈ nonprincipal q, R1 θ P q χ σ T) =
      (∑ χ ∈ nonprincipal q, lineInt (fun s => ell (kappa χ) q s ^ 2 * wtilde σ T s) (3 / 2)) +
        (2 * Real.pi)⁻¹ * ∫ t : ℝ, ∑ χ ∈ nonprincipal q,
          EchiM7 θ P q (kappa χ) χ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
            wtilde σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
    rw [Finset.sum_congr rfl fun χ hχ => (hR χ hχ).2, Finset.sum_add_distrib, ← Finset.mul_sum,
      integral_finsetSum _ fun χ hχ => (hR χ hχ).1]
  rw [hsum, sum_lineInt_ell_sq_M7 hq hq3 hσ0 hT]
  have hE := norm_err_le_M7 (θ := θ) (P := P) hq hq3 hCℓ0
    (fun κ hκ t => hCℓ κ q hκ hq1 t) hσ0 hσ1 hT
  generalize (2 * Real.pi)⁻¹ * ∫ t : ℝ, ∑ χ ∈ nonprincipal q,
          EchiM7 θ P q (kappa χ) χ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
            wtilde σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = Err at hE ⊢
  have h0 := abs_J_sub_M7 (κ := 0) (by norm_num) hq1 hσ0 hσ1 hT
  have h1 := abs_J_sub_M7 (κ := 1) le_rfl hq1 hσ0 hσ1 hT
  have hJ0 := abs_J_le_M7 (κ := 0) (by norm_num) hq1 hσ0 hσ1 hT
  have e : (((q : ℂ) - 1) / 2 - 1) *
        (((2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf 0 q t ^ 2 * wR σ T t : ℝ) : ℂ) +
      ((q : ℂ) - 1) / 2 * (((2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf 1 q t ^ 2 * wR σ T t : ℝ) : ℂ) +
      Err - ((((q : ℝ) - 1) * mw σ T * Lq q ^ 2 : ℝ) : ℂ) =
      ((((q : ℝ) - 1) / 2 * ((2 * Real.pi)⁻¹ * (∫ t : ℝ, ellHalf 0 q t ^ 2 * wR σ T t) -
          mw σ T * Lq q ^ 2) +
        ((q : ℝ) - 1) / 2 * ((2 * Real.pi)⁻¹ * (∫ t : ℝ, ellHalf 1 q t ^ 2 * wR σ T t) -
          mw σ T * Lq q ^ 2) -
        (2 * Real.pi)⁻¹ * (∫ t : ℝ, ellHalf 0 q t ^ 2 * wR σ T t) : ℝ) : ℂ) + Err := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hπ1 : (2 * Real.pi)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; linarith [Real.pi_gt_three]
  have hD0 : 0 ≤ Real.log (T + 3) + 6 := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 3); linarith
  have hm0 := mw_nonneg_M7 hσ0 hT
  have hc := R1_collapse_M7 (qr := (q : ℝ)) (L := Lq q) (Cℓ := Cℓ) (B := Pbound P) (S := S5M7)
    (p := (q : ℝ) ^ (3 / 4 : ℝ)) (e := Real.exp (1 / σ ^ 2)) hqR hL hCℓ0 hB hS
    (tailM7_nonneg hσ0.le hT.le) hm0 hT (by positivity) hπ1 (by positivity)
    (Real.one_le_exp (by positivity)) (by positivity) h0 h1 hJ0 hE
  have e2 : (2 * Lq q + (Real.log (T + 3) + 6)) * (Real.log (T + 3) + 6) * mw σ T =
      mw σ T * ((2 * Lq q + (Real.log (T + 3) + 6)) * (Real.log (T + 3) + 6)) := by ring
  rw [e2] at hc
  calc _ ≤ _ := hc
    _ = _ := by ring

end ZetaGap.Paper1
