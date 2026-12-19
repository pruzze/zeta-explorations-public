/-
  ZetaGap/Paper1/S4KLSum.lean -- an arithmetic estimate used in the proof of Proposition
  prop:reduction of paper 1 (lines 1157-1162 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`;
  milestone M6d): the bound for 𝒟_ν(s) uses "κ(h)³(log 3h)³ ≪_ε h^ε, κ(q) ≤ 4 and
  Σ_k k^{−1/2+ε}/φ(k) < ∞". Here the double sum over squarefree k ≤ Y and l ≤ Y ≤ q of

      k^{−1/2+δ} / (l φ(k)) · τ₄(l) κ(lkq)³ (log 3lkq)³

  is bounded by C q^{8δ} (`sum_kl_le`), for 0 < δ ≤ 1/16.

  Proof: k ≤ φ(k) 2^{ω(k)} ≤ φ(k) τ(k) for every k ≥ 1 (`le_totient_mul_two_pow`,
  `two_pow_card_primeFactors_le`), so 1/φ(k) ≪ k^{δ−1}; τ₄(l) ≪ l^δ; and
  κ(n)³(log 3n)³ ≤ τ₄(n)κ(n)³(log 3n)³ ≪ n^δ with n = lkq. Each term is therefore
  ≪ k^{−3/2+3δ} l^{−1+2δ} q^δ ≤ k^{−3/2+3δ} l^{−1−δ} q^{4δ} (using l ≤ q), and both
  k- and l-series converge (3/2 − 3δ > 1, 1 + δ > 1). The total is ≪ q^{4δ} ≤ q^{8δ}.
  Squarefreeness of k is not needed for the bound (the non-squarefree terms are 0).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Kappa

namespace ZetaGap.Paper1

/-- 2^{ω(n)} ≤ τ(n) for n ≠ 0: each factor v_p(n) + 1 of τ(n) is ≥ 2. -/
theorem two_pow_card_primeFactors_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn, ← Finset.prod_const]
  refine Finset.prod_le_prod fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hv : 1 ≤ n.factorization p :=
    hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- n ≤ φ(n) 2^{ω(n)}: n/φ(n) = ∏_{p∣n} p/(p−1) and p ≤ 2(p−1). -/
theorem le_totient_mul_two_pow (n : ℕ) :
    n ≤ Nat.totient n * 2 ^ n.primeFactors.card := by
  have hP : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  refine Nat.le_of_mul_le_mul_right ?_ hP
  calc n * ∏ p ∈ n.primeFactors, p ≤ n * ∏ p ∈ n.primeFactors, (2 * (p - 1)) := by
        refine Nat.mul_le_mul_left _ (Finset.prod_le_prod fun p hp => ?_)
        have := (Nat.prime_of_mem_primeFactors hp).two_le
        omega
    _ = (n * ∏ p ∈ n.primeFactors, (p - 1)) * 2 ^ n.primeFactors.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]; ring
    _ = Nat.totient n * 2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, p := by
        rw [← Nat.totient_mul_prod_primeFactors]; ring

/-- n ≤ φ(n) τ(n) for n ≥ 1. -/
theorem le_totient_mul_card_divisors {n : ℕ} (hn : 1 ≤ n) :
    n ≤ Nat.totient n * n.divisors.card :=
  (le_totient_mul_two_pow n).trans
    (Nat.mul_le_mul_left _ (two_pow_card_primeFactors_le (by omega)))

/-- 1/φ(k) ≪_δ k^{δ−1}. -/
theorem exists_totient_inv_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ, 1 ≤ k →
      ((Nat.totient k : ℕ) : ℝ)⁻¹ ≤ B * (k : ℝ) ^ (δ - 1) := by
  obtain ⟨B, hB1, hB⟩ := exists_card_divisors_le δ hδ
  refine ⟨B, hB1, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hφ : (0 : ℝ) < (Nat.totient k : ℕ) := by exact_mod_cast Nat.totient_pos.mpr hk
  have h1 : (k : ℝ) ≤ (Nat.totient k : ℕ) * (k.divisors.card : ℕ) := by
    exact_mod_cast le_totient_mul_card_divisors hk
  have h2 : (k : ℝ) ≤ (Nat.totient k : ℕ) * (B * (k : ℝ) ^ δ) :=
    h1.trans (mul_le_mul_of_nonneg_left (hB k hk) hφ.le)
  rw [Real.rpow_sub_one hk0.ne', inv_le_iff_one_le_mul₀ hφ, ← mul_div_assoc,
    div_mul_eq_mul_div, le_div_iff₀ hk0, one_mul]
  linarith [h2]

/-- τ_j(n) ≥ 1 for n ≥ 1 and j ≥ 1 (here j = 4). -/
theorem one_le_tauJ_four {n : ℕ} (hn : 1 ≤ n) : 1 ≤ tauJ 4 n := by
  have h1 : tauJ 1 n = 1 := by rw [tauJ_one, ite_eq_right (by omega)]
  calc 1 = tauJ 1 n := h1.symm
    _ ≤ tauJ 2 n := tauJ_le_tauJ_succ 1 n
    _ ≤ tauJ 3 n := tauJ_le_tauJ_succ 2 n
    _ ≤ tauJ 4 n := tauJ_le_tauJ_succ 3 n

/-- κ(n)³ (log 3n)³ ≪_ε n^ε (line 1160), from τ₄(n) ≥ 1 and `exists_tau4_kappa_log_le`. -/
theorem exists_kappa_log_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      kappaH d ^ 3 * Real.log (3 * d) ^ 3 ≤ C * (d : ℝ) ^ ε := by
  obtain ⟨C, hC0, hC⟩ := exists_tau4_kappa_log_le hε
  refine ⟨C, hC0, fun d hd => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ : (1 : ℝ) ≤ tauJ 4 d := by exact_mod_cast one_le_tauJ_four hd
  have h0 : 0 ≤ kappaH d ^ 3 * Real.log (3 * d) ^ 3 :=
    mul_nonneg (pow_nonneg (kappaH_pos d).le 3)
      (pow_nonneg (Real.log_nonneg (by linarith)) 3)
  calc _ ≤ (tauJ 4 d : ℝ) * (kappaH d ^ 3 * Real.log (3 * d) ^ 3) :=
        le_mul_of_one_le_left h0 hτ
    _ = _ := by ring
    _ ≤ _ := hC d hd

/-- The exponent bookkeeping of the per-term bound: with x = k, y = l, z = q and y ≤ z,
    x^{−1/2+δ} · B x^{δ−1} · y^{−1} · A y^δ · T y^δ x^δ z^δ
      ≤ ABT · x^{−3/2+3δ} y^{−1−δ} z^{4δ}. -/
theorem rpow_bookkeeping {δ A B T x y z : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hx : 0 < x) (hy : 0 < y) (hyz : y ≤ z) :
    x ^ (-(1 / 2 : ℝ) + δ) * (B * x ^ (δ - 1)) * y ^ (-1 : ℝ) * (A * y ^ δ) *
        (T * (y ^ δ * x ^ δ * z ^ δ)) ≤
      A * T * B * (x ^ (-(3 / 2 : ℝ) + 3 * δ) * y ^ (-1 - δ)) * z ^ (4 * δ) := by
  have hz : 0 < z := hy.trans_le hyz
  have hx' : x ^ (-(3 / 2 : ℝ) + 3 * δ) = x ^ (-(1 / 2 : ℝ) + δ) * x ^ (δ - 1) * x ^ δ := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  have hy' : y ^ (-1 - δ) * y ^ (3 * δ) = y ^ (-1 : ℝ) * y ^ δ * y ^ δ := by
    rw [← Real.rpow_add hy, ← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
  have hz' : z ^ (4 * δ) = z ^ (3 * δ) * z ^ δ := by
    rw [← Real.rpow_add hz]; congr 1; ring
  have hyz' : y ^ (3 * δ) ≤ z ^ (3 * δ) := Real.rpow_le_rpow hy.le hyz (by positivity)
  calc _ = A * T * B * (x ^ (-(1 / 2 : ℝ) + δ) * x ^ (δ - 1) * x ^ δ) *
          (y ^ (-1 : ℝ) * y ^ δ * y ^ δ) * z ^ δ := by ring
    _ = A * T * B * x ^ (-(3 / 2 : ℝ) + 3 * δ) * (y ^ (-1 - δ) * y ^ (3 * δ)) * z ^ δ := by
        rw [hx', hy']
    _ ≤ A * T * B * x ^ (-(3 / 2 : ℝ) + 3 * δ) * (y ^ (-1 - δ) * z ^ (3 * δ)) * z ^ δ := by
        gcongr
    _ = _ := by rw [hz']; ring

/-- The double sum over k, l ≤ Y ≤ q in the proof of prop:reduction (lines 1157-1162) is
    ≪_δ q^{8δ}. -/
theorem sum_kl_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q Y : ℕ, 1 ≤ q → Y ≤ q →
      ∑ k ∈ Finset.Icc 1 Y, ∑ l ∈ Finset.Icc 1 Y,
        (if Squarefree k then
          (k : ℝ) ^ (-(1 / 2 : ℝ) + δ) / ((l : ℝ) * (Nat.totient k : ℝ)) *
            ((tauJ 4 l : ℝ) * kappaH (l * (k * q)) ^ 3 *
              Real.log (3 * ((l * (k * q) : ℕ) : ℝ)) ^ 3)
        else 0) ≤ C * (q : ℝ) ^ (8 * δ) := by
  obtain ⟨A, hA1, hA⟩ := exists_tauJ_le 4 (by norm_num) δ hδ
  obtain ⟨T, hT0, hT⟩ := exists_kappa_log_le hδ
  obtain ⟨B, hB1, hB⟩ := exists_totient_inv_le hδ
  set f : ℕ → ℝ := fun k => (k : ℝ) ^ (-(3 / 2 : ℝ) + 3 * δ) with hf
  set g : ℕ → ℝ := fun l => (l : ℝ) ^ (-1 - δ) with hg
  have hfs : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hgs : Summable g := Real.summable_nat_rpow.mpr (by linarith)
  have hf0 : ∀ k, 0 ≤ f k := fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hg0 : ∀ l, 0 ≤ g l := fun l => Real.rpow_nonneg (Nat.cast_nonneg l) _
  set S1 := ∑' k, f k
  set S2 := ∑' l, g l
  have hS1 : 0 ≤ S1 := tsum_nonneg hf0
  have hS2 : 0 ≤ S2 := tsum_nonneg hg0
  refine ⟨A * T * B * S1 * S2, by positivity, fun q Y hq hYq => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  -- the per-term bound
  have hterm : ∀ k ∈ Finset.Icc 1 Y, ∀ l ∈ Finset.Icc 1 Y,
      (if Squarefree k then
          (k : ℝ) ^ (-(1 / 2 : ℝ) + δ) / ((l : ℝ) * (Nat.totient k : ℝ)) *
            ((tauJ 4 l : ℝ) * kappaH (l * (k * q)) ^ 3 *
              Real.log (3 * ((l * (k * q) : ℕ) : ℝ)) ^ 3)
        else 0) ≤ A * T * B * (f k * g l) * (q : ℝ) ^ (4 * δ) := by
    intro k hk l hl
    rw [Finset.mem_Icc] at hk hl
    have hbound : 0 ≤ A * T * B * (f k * g l) * (q : ℝ) ^ (4 * δ) := by
      have := hf0 k; have := hg0 l; positivity
    split_ifs with hsq
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
      have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.1
      have hlq : (l : ℝ) ≤ q := by exact_mod_cast hl.2.trans hYq
      have hn : 1 ≤ l * (k * q) := by
        have := Nat.mul_pos hl.1 (Nat.mul_pos hk.1 hq); omega
      have hφ : (0 : ℝ) < (Nat.totient k : ℕ) := by exact_mod_cast Nat.totient_pos.mpr hk.1
      have hKL := hT _ hn
      have hnpow : (((l * (k * q) : ℕ) : ℝ)) ^ δ =
          (l : ℝ) ^ δ * (k : ℝ) ^ δ * (q : ℝ) ^ δ := by
        push_cast
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      rw [hnpow] at hKL
      have hKL0 : 0 ≤ kappaH (l * (k * q)) ^ 3 *
          Real.log (3 * ((l * (k * q) : ℕ) : ℝ)) ^ 3 :=
        mul_nonneg (pow_nonneg (kappaH_pos _).le 3)
          (pow_nonneg (Real.log_nonneg (by
            have : (1 : ℝ) ≤ ((l * (k * q) : ℕ) : ℝ) := by exact_mod_cast hn
            linarith)) 3)
      calc _ = (k : ℝ) ^ (-(1 / 2 : ℝ) + δ) * ((Nat.totient k : ℕ) : ℝ)⁻¹ * (l : ℝ) ^ (-1 : ℝ) *
              (tauJ 4 l : ℝ) * (kappaH (l * (k * q)) ^ 3 *
                Real.log (3 * ((l * (k * q) : ℕ) : ℝ)) ^ 3) := by
            rw [Real.rpow_neg_one]; field_simp
        _ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ) + δ) * (B * (k : ℝ) ^ (δ - 1)) * (l : ℝ) ^ (-1 : ℝ) *
              (A * (l : ℝ) ^ δ) * (T * ((l : ℝ) ^ δ * (k : ℝ) ^ δ * (q : ℝ) ^ δ)) := by
            gcongr
            · exact hB k hk.1
            · exact hA l hl.1
        _ ≤ A * T * B * ((k : ℝ) ^ (-(3 / 2 : ℝ) + 3 * δ) * (l : ℝ) ^ (-1 - δ)) *
              (q : ℝ) ^ (4 * δ) :=
            rpow_bookkeeping hδ (by linarith) (by linarith) hT0.le hk0 hl0 hlq
        _ = _ := rfl
    · exact hbound
  calc _ ≤ ∑ k ∈ Finset.Icc 1 Y, ∑ l ∈ Finset.Icc 1 Y,
          A * T * B * (f k * g l) * (q : ℝ) ^ (4 * δ) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => hterm k hk l hl
    _ = A * T * B * (q : ℝ) ^ (4 * δ) *
          ((∑ k ∈ Finset.Icc 1 Y, f k) * (∑ l ∈ Finset.Icc 1 Y, g l)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ A * T * B * (q : ℝ) ^ (4 * δ) * (S1 * S2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hfs.sum_le_tsum _ fun k _ => hf0 k)
          (hgs.sum_le_tsum _ fun l _ => hg0 l) (Finset.sum_nonneg fun l _ => hg0 l) hS1) ?_
        have := hT0.le; positivity
    _ ≤ A * T * B * (q : ℝ) ^ (8 * δ) * (S1 * S2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (by positivity))
          (mul_nonneg hS1 hS2)
    _ = A * T * B * S1 * S2 * (q : ℝ) ^ (8 * δ) := by ring

end ZetaGap.Paper1
