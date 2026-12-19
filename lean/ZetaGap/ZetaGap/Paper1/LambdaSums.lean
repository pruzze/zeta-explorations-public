/-
  ZetaGap/Paper1/LambdaSums.lean -- the two Λ-sums of the proof of
  Proposition 6.2 (lines 1917-1959) for h = 0:

    Σ_{n≥2} Λ(n) n^{-1/2} e^{-s²(log n)²/4}          ≪ e^{1/(4s²)} s^{-4},
    Σ_{n≡1 (q), n>q} Λ(n) n^{-1/2} e^{-s²(log n)²/4}  ≪ 1/q   (s² log q ≥ 9).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  The paper's bounds are e^{1/(4σ₂²)} σ₂^{-h-3} ("the second sum", lines
  1935-1946) and q^{1/2−σ₂²L/4} L (1+σ₂L)^h ("the first sum", lines
  1948-1958). Here a power of 1/s is lost in the second sum (s^{-4} in place
  of s^{-3}; the slack L^{1/2} of the corollary absorbs it, see
  Section6Proofs.lean) and the first sum is
  bounded crudely by Σ_{n>q} 2/n² ≤ 2/q, using only n ≥ q ⇒
  e^{-s²(log n)²/4} ≤ n^{-s²L/4} ≤ n^{-9/4}; both are weaker than the paper's
  bounds and suffice. The unimodality argument of the paper (lines
  1928-1936) is replaced by a count of the integers in [e^k, e^{k+1}).
-/
import ZetaGap.Paper1.ExplicitFormula

open Finset

namespace ZetaGap.Paper1

/-- g_s(n) := Λ(n) n^{-1/2} e^{-s²(log n)²/4} (the function g of line 1928 with h = 0,
    with Λ(n) in place of log n). -/
noncomputable def gTerm (s : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.exp (-(s ^ 2 * (Real.log n) ^ 2 / 4))

theorem gTerm_nonneg (s : ℝ) (n : ℕ) : 0 ≤ gTerm s n := by
  unfold gTerm
  have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  positivity

theorem gTerm_zero (s : ℝ) : gTerm s 0 = 0 := by
  unfold gTerm; simp

theorem gTerm_one (s : ℝ) : gTerm s 1 = 0 := by
  unfold gTerm; simp

/-! ## The block bound: g_s(n) ≤ (k+1) e^{-k/2 - s²k²/4} on e^k ≤ n < e^{k+1} -/

theorem sqrt_nat_eq_exp {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n = Real.exp (Real.log n / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0]
  ring_nf

/-- For n ≥ 1 and k = ⌊log n⌋₊: g_s(n) ≤ (k+1) e^{-k/2} e^{-s²k²/4}. -/
theorem gTerm_le_block (s : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gTerm s n ≤ ((⌊Real.log n⌋₊ : ℝ) + 1) *
      Real.exp (-((⌊Real.log n⌋₊ : ℝ) / 2) - s ^ 2 * (⌊Real.log n⌋₊ : ℝ) ^ 2 / 4) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  set k : ℝ := (⌊Real.log n⌋₊ : ℝ) with hk
  have hk0 : 0 ≤ k := by positivity
  have hkle : k ≤ Real.log n := Nat.floor_le hlog0
  have hklt : Real.log n < k + 1 := Nat.lt_floor_add_one _
  unfold gTerm
  rw [sqrt_nat_eq_exp hn, div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
  have h1 : ArithmeticFunction.vonMangoldt n ≤ k + 1 :=
    (ArithmeticFunction.vonMangoldt_le_log).trans hklt.le
  have h2 : Real.exp (-(Real.log n / 2) + -(s ^ 2 * Real.log n ^ 2 / 4))
      ≤ Real.exp (-(k / 2) - s ^ 2 * k ^ 2 / 4) := by
    apply Real.exp_le_exp.mpr
    have : k ^ 2 ≤ Real.log n ^ 2 := pow_le_pow_left₀ hk0 hkle 2
    nlinarith [sq_nonneg s]
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)

/-! ## The fibre count: #{n ≤ N : ⌊log n⌋₊ = k} ≤ 2 e^{k+1} -/

theorem card_fiber_le (N k : ℕ) :
    (((range (N + 1)).filter (fun n : ℕ => ⌊Real.log (n : ℝ)⌋₊ = k)).card : ℝ)
      ≤ 2 * Real.exp ((k : ℝ) + 1) := by
  have hsub : (range (N + 1)).filter (fun n : ℕ => ⌊Real.log (n : ℝ)⌋₊ = k)
      ⊆ insert 0 (Finset.Ico ⌈Real.exp k⌉₊ ⌈Real.exp ((k : ℝ) + 1)⌉₊) := by
    intro n hn
    rw [mem_filter] at hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      rw [Finset.mem_Ico]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
      have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hpos)
      have hkle : (k : ℝ) ≤ Real.log n := by rw [← hn.2]; exact Nat.floor_le hlog0
      have hklt : Real.log n < (k : ℝ) + 1 := by rw [← hn.2]; exact Nat.lt_floor_add_one _
      constructor
      · rw [Nat.ceil_le]
        calc Real.exp k ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr hkle
          _ = n := Real.exp_log hn0
      · rw [Nat.lt_ceil]
        calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hn0).symm
          _ < Real.exp ((k : ℝ) + 1) := Real.exp_lt_exp.mpr hklt
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le (0 : ℕ) (Finset.Ico ⌈Real.exp k⌉₊ ⌈Real.exp ((k : ℝ) + 1)⌉₊)
  rw [Nat.card_Ico] at h2
  have h3 : ((⌈Real.exp ((k : ℝ) + 1)⌉₊ - ⌈Real.exp k⌉₊ : ℕ) : ℝ)
      ≤ Real.exp ((k : ℝ) + 1) + 1 - Real.exp k := by
    have ha := Nat.ceil_lt_add_one (Real.exp_pos ((k : ℝ) + 1)).le
    have hb := Nat.le_ceil (Real.exp k)
    rcases le_or_gt ⌈Real.exp k⌉₊ ⌈Real.exp ((k : ℝ) + 1)⌉₊ with hle | hlt
    · rw [Nat.cast_sub hle]; linarith
    · rw [Nat.sub_eq_zero_of_le hlt.le]; push_cast
      have := Real.exp_le_exp.mpr (show (k : ℝ) ≤ k + 1 by linarith)
      linarith [Real.exp_pos (k : ℝ)]
  have h4 : (1 : ℝ) ≤ Real.exp k := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
  have h5 : (1 : ℝ) ≤ Real.exp ((k : ℝ) + 1) := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
  have h12 : (((range (N + 1)).filter (fun n : ℕ => ⌊Real.log (n : ℝ)⌋₊ = k)).card : ℝ)
      ≤ ((⌈Real.exp ((k : ℝ) + 1)⌉₊ - ⌈Real.exp k⌉₊ : ℕ) : ℝ) + 1 := by
    exact_mod_cast h1.trans h2
  linarith

/-! ## The sum over k: Σ_k (k+1) e^{-(sk/2 - 1/(2s))²} ≤ 288/s⁴ -/

theorem one_sub_exp_neg_inv_le : (1 : ℝ) / 17 ≤ 1 - Real.exp (-(1 / 16)) := by
  have h := Real.add_one_le_exp (1 / 16 : ℝ)
  have hpos : 0 < Real.exp (1 / 16 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg]
  have : (Real.exp (1 / 16 : ℝ))⁻¹ ≤ (17 / 16 : ℝ)⁻¹ := by
    apply inv_anti₀ (by norm_num); linarith
  have h2 : ((17 / 16 : ℝ))⁻¹ = 16 / 17 := by norm_num
  rw [h2] at this
  linarith

/-- (k+1) e^{-k/8} ≤ 16 e^{-k/16}. -/
theorem k_exp_le (k : ℝ) (_hk : 0 ≤ k) :
    (k + 1) * Real.exp (-(k / 8)) ≤ 16 * Real.exp (-(k / 16)) := by
  have h := Real.add_one_le_exp (k / 16)
  have h2 : Real.exp (-(k / 16)) = Real.exp (k / 16) * Real.exp (-(k / 8)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith

theorem ksum_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (K : ℕ) :
    ∑ k ∈ range K, ((k : ℝ) + 1) * Real.exp (-(s * k / 2 - 1 / (2 * s)) ^ 2) ≤ 288 / s ^ 4 := by
  set K₀ : ℕ := ⌈2 / s ^ 2⌉₊ with hK₀
  have hs2 : 0 < s ^ 2 := by positivity
  have hK₀ge : 2 / s ^ 2 ≤ K₀ := Nat.le_ceil _
  have hK₀lt : (K₀ : ℝ) < 2 / s ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  -- termwise bound
  have hterm : ∀ k : ℕ, ((k : ℝ) + 1) * Real.exp (-(s * k / 2 - 1 / (2 * s)) ^ 2)
      ≤ (if k ≤ K₀ then ((K₀ : ℝ) + 1) else 0) + 16 * Real.exp (-((k : ℝ) / 16)) := by
    intro k
    have hexp0 : 0 ≤ 16 * Real.exp (-((k : ℝ) / 16)) := by positivity
    split_ifs with hk
    · have hk' : (k : ℝ) ≤ K₀ := by exact_mod_cast hk
      have : Real.exp (-(s * k / 2 - 1 / (2 * s)) ^ 2) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s * k / 2 - 1 / (2 * s))])
      nlinarith [Real.exp_pos (-(s * k / 2 - 1 / (2 * s)) ^ 2)]
    · push Not at hk
      have hk' : (K₀ : ℝ) + 1 ≤ k := by exact_mod_cast hk
      have hk0 : 0 ≤ (k : ℝ) := by positivity
      -- 1/(2s) ≤ s k / 4
      have h1 : 1 / (2 * s) ≤ s * k / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have : 2 / s ^ 2 ≤ k := by linarith
        rw [div_le_iff₀ hs2] at this
        nlinarith
      have h2 : (k : ℝ) / 8 ≤ (s * k / 2 - 1 / (2 * s)) ^ 2 := by
        have h3 : s * k / 4 ≤ s * k / 2 - 1 / (2 * s) := by linarith
        have h4 : 0 ≤ s * k / 4 := by positivity
        have h5 : (s * k / 4) ^ 2 ≤ (s * k / 2 - 1 / (2 * s)) ^ 2 := pow_le_pow_left₀ h4 h3 2
        have h6 : 2 ≤ s ^ 2 * k := by
          have : 2 / s ^ 2 ≤ k := by linarith
          rwa [div_le_iff₀ hs2, mul_comm] at this
        nlinarith
      have h7 : Real.exp (-(s * k / 2 - 1 / (2 * s)) ^ 2) ≤ Real.exp (-((k : ℝ) / 8)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [zero_add]
      calc ((k : ℝ) + 1) * Real.exp (-(s * k / 2 - 1 / (2 * s)) ^ 2)
          ≤ ((k : ℝ) + 1) * Real.exp (-((k : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left h7 (by positivity)
        _ ≤ 16 * Real.exp (-((k : ℝ) / 16)) := k_exp_le k hk0
  calc ∑ k ∈ range K, ((k : ℝ) + 1) * Real.exp (-(s * k / 2 - 1 / (2 * s)) ^ 2)
      ≤ ∑ k ∈ range K, ((if k ≤ K₀ then ((K₀ : ℝ) + 1) else 0) + 16 * Real.exp (-((k : ℝ) / 16))) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (∑ k ∈ range K, (if k ≤ K₀ then ((K₀ : ℝ) + 1) else 0))
          + ∑ k ∈ range K, 16 * Real.exp (-((k : ℝ) / 16)) := Finset.sum_add_distrib
    _ ≤ ((K₀ : ℝ) + 1) * ((K₀ : ℝ) + 1) + 16 * 17 := by
        gcongr
        · rw [← Finset.sum_filter]
          have hsub : (range K).filter (fun k => k ≤ K₀) ⊆ range (K₀ + 1) := by
            intro k hk
            rw [mem_filter] at hk
            rw [mem_range]; omega
          calc ∑ k ∈ (range K).filter (fun k => k ≤ K₀), ((K₀ : ℝ) + 1)
              ≤ ∑ k ∈ range (K₀ + 1), ((K₀ : ℝ) + 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ = ((K₀ : ℝ) + 1) * ((K₀ : ℝ) + 1) := by
                rw [Finset.sum_const, card_range]; ring
        · have hr0 : 0 ≤ Real.exp (-(1 / 16 : ℝ)) := (Real.exp_pos _).le
          have hr1 : Real.exp (-(1 / 16 : ℝ)) < 1 := by
            rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
          have hgeom : ∀ k : ℕ, Real.exp (-((k : ℝ) / 16)) = Real.exp (-(1 / 16 : ℝ)) ^ k := by
            intro k
            rw [← Real.exp_natCast_mul]; congr 1; ring
          simp_rw [hgeom]
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          calc ∑ k ∈ range K, Real.exp (-(1 / 16 : ℝ)) ^ k
              ≤ ∑' k : ℕ, Real.exp (-(1 / 16 : ℝ)) ^ k :=
                (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun k _ => by positivity)
            _ = (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹ := tsum_geometric_of_lt_one hr0 hr1
            _ ≤ 17 := by
                have := one_sub_exp_neg_inv_le
                rw [inv_le_comm₀ (by linarith) (by norm_num)]
                linarith
    _ ≤ 288 / s ^ 4 := by
        have hs4 : 0 < s ^ 4 := by positivity
        have hs1' : s ^ 4 ≤ 1 := by
          have : s ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hs0.le hs1 4
          simpa using this
        have hK : (K₀ : ℝ) + 1 ≤ 4 / s ^ 2 := by
          have : (1 : ℝ) ≤ 1 / s ^ 2 := by
            rw [le_div_iff₀ hs2]; nlinarith
          have e2 : 2 / s ^ 2 = 2 * (1 / s ^ 2) := by ring
          have e4 : 4 / s ^ 2 = 4 * (1 / s ^ 2) := by ring
          linarith
        have hK2 : ((K₀ : ℝ) + 1) * ((K₀ : ℝ) + 1) ≤ 16 / s ^ 4 := by
          calc ((K₀ : ℝ) + 1) * ((K₀ : ℝ) + 1) ≤ (4 / s ^ 2) * (4 / s ^ 2) :=
                mul_le_mul hK hK (by positivity) (by positivity)
            _ = 16 / s ^ 4 := by field_simp; ring
        have : (272 : ℝ) ≤ 272 / s ^ 4 := by
          rw [le_div_iff₀ hs4]; nlinarith
        have h288 : (16 : ℝ) / s ^ 4 + 272 / s ^ 4 = 288 / s ^ 4 := by ring
        linarith

/-! ## The second sum: Σ_n g_s(n) ≤ 1600 e^{1/(4s²)} s^{-4} (line 1909 with h = 0, weakened) -/

theorem sum_gTerm_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (N : ℕ) :
    ∑ n ∈ range (N + 1), gTerm s n ≤ 1600 * Real.exp (1 / (4 * s ^ 2)) / s ^ 4 := by
  classical
  have hs2 : 0 < s ^ 2 := by positivity
  set K : ℕ := ⌊Real.log N⌋₊ + 1 with hK
  have hmaps : ∀ n ∈ range (N + 1), ⌊Real.log n⌋₊ ∈ range K := by
    intro n hn
    rw [mem_range] at hn ⊢
    rw [hK, Nat.lt_succ_iff]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]; simp
    · apply Nat.floor_le_floor
      apply Real.log_le_log (by exact_mod_cast hpos)
      exact_mod_cast Nat.lt_succ_iff.mp hn
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- each fibre
  have hfib : ∀ k ∈ range K,
      ∑ n ∈ (range (N + 1)).filter (fun n : ℕ => ⌊Real.log (n : ℝ)⌋₊ = k), gTerm s n
      ≤ 2 * Real.exp ((k : ℝ) + 1) *
          (((k : ℝ) + 1) * Real.exp (-((k : ℝ) / 2) - s ^ 2 * (k : ℝ) ^ 2 / 4)) := by
    intro k _
    have hM : ∀ n ∈ (range (N + 1)).filter (fun n : ℕ => ⌊Real.log (n : ℝ)⌋₊ = k),
        gTerm s n ≤ ((k : ℝ) + 1) * Real.exp (-((k : ℝ) / 2) - s ^ 2 * (k : ℝ) ^ 2 / 4) := by
      intro n hn
      rw [mem_filter] at hn
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0, gTerm_zero]; positivity
      · have := gTerm_le_block s hpos
        rwa [hn.2] at this
    have h1 := Finset.sum_le_card_nsmul _ _ _ hM
    rw [nsmul_eq_mul] at h1
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_right (card_fiber_le N k) (by positivity)
  refine (Finset.sum_le_sum hfib).trans ?_
  -- rewrite each term as 2e · e^{1/(4s²)} · (k+1) e^{-(sk/2 - 1/(2s))²}
  have hid : ∀ k : ℕ, 2 * Real.exp ((k : ℝ) + 1) *
      (((k : ℝ) + 1) * Real.exp (-((k : ℝ) / 2) - s ^ 2 * (k : ℝ) ^ 2 / 4))
      = 2 * Real.exp 1 * Real.exp (1 / (4 * s ^ 2)) *
          (((k : ℝ) + 1) * Real.exp (-(s * k / 2 - 1 / (2 * s)) ^ 2)) := by
    intro k
    have : Real.exp ((k : ℝ) + 1) * Real.exp (-((k : ℝ) / 2) - s ^ 2 * (k : ℝ) ^ 2 / 4)
        = Real.exp 1 * Real.exp (1 / (4 * s ^ 2)) * Real.exp (-(s * k / 2 - 1 / (2 * s)) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    linear_combination (2 * ((k : ℝ) + 1)) * this
  simp_rw [hid]
  rw [← Finset.mul_sum]
  have hK' := ksum_le hs0 hs1 K
  have he : Real.exp 1 ≤ 2.72 := by
    have := Real.exp_one_lt_d9; linarith
  have hpos : 0 < Real.exp (1 / (4 * s ^ 2)) := Real.exp_pos _
  calc 2 * Real.exp 1 * Real.exp (1 / (4 * s ^ 2)) *
        ∑ k ∈ range K, ((k : ℝ) + 1) * Real.exp (-(s * k / 2 - 1 / (2 * s)) ^ 2)
      ≤ 2 * 2.72 * Real.exp (1 / (4 * s ^ 2)) * (288 / s ^ 4) := by
        gcongr
    _ ≤ 1600 * Real.exp (1 / (4 * s ^ 2)) / s ^ 4 := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
        nlinarith

theorem summable_gTerm {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) : Summable (gTerm s) := by
  apply summable_of_sum_le (gTerm_nonneg s) (c := 1600 * Real.exp (1 / (4 * s ^ 2)) / s ^ 4)
  intro t
  have hsub : t ⊆ range (t.sup id + 1) := by
    intro n hn
    rw [mem_range, Nat.lt_succ_iff]
    exact Finset.le_sup (f := id) hn
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => gTerm_nonneg s n)).trans
    (sum_gTerm_le hs0 hs1 _)

theorem tsum_gTerm_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∑' n : ℕ, gTerm s n ≤ 1600 * Real.exp (1 / (4 * s ^ 2)) / s ^ 4 := by
  apply tsum_le_of_sum_le' (by positivity)
  intro t
  have hsub : t ⊆ range (t.sup id + 1) := by
    intro n hn
    rw [mem_range, Nat.lt_succ_iff]
    exact Finset.le_sup (f := id) hn
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => gTerm_nonneg s n)).trans
    (sum_gTerm_le hs0 hs1 _)

/-! ## The first sum: n ≡ 1 (mod q), n ≥ 2 -/

/-- For n > q ≥ 2 and s² log q ≥ 9: g_s(n) ≤ 2/n². -/
theorem gTerm_le_of_gt {s : ℝ} {q n : ℕ} (hq : 2 ≤ q) (hsL : 9 ≤ s ^ 2 * Real.log q)
    (hn : q < n) : gTerm s n ≤ 2 / (n : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hlogn : Real.log q ≤ Real.log n := Real.log_le_log hq0 (by exact_mod_cast hn.le)
  have hlogn0 : 0 ≤ Real.log n := hlogq.trans hlogn
  unfold gTerm
  -- Λ(n)/√n ≤ 2
  have h1 : ArithmeticFunction.vonMangoldt n / Real.sqrt n ≤ 2 := by
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
    rw [div_le_iff₀ hsq]
    have := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have hl : Real.log n = 2 * Real.log (Real.sqrt n) := by
      rw [Real.log_sqrt hn0.le]; ring
    have := Real.log_le_sub_one_of_pos hsq
    linarith
  -- e^{-s²(log n)²/4} ≤ n^{-2}
  have h2 : Real.exp (-(s ^ 2 * Real.log n ^ 2 / 4)) ≤ 1 / (n : ℝ) ^ 2 := by
    have h3 : 2 * Real.log n ≤ s ^ 2 * Real.log n ^ 2 / 4 := by
      have : 9 * Real.log n ≤ s ^ 2 * Real.log q * Real.log n := by nlinarith
      have h4 : s ^ 2 * Real.log q * Real.log n ≤ s ^ 2 * Real.log n ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg s) hlogn0) (sub_nonneg.mpr hlogn)]
      nlinarith
    calc Real.exp (-(s ^ 2 * Real.log n ^ 2 / 4)) ≤ Real.exp (-(2 * Real.log n)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (n : ℝ) ^ 2 := by
          rw [Real.exp_neg, show (2 : ℝ) * Real.log n = (2 : ℕ) * Real.log n by norm_num,
            Real.exp_natCast_mul, Real.exp_log hn0, one_div]
  have h0 : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n := by
    have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
  calc ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.exp (-(s ^ 2 * Real.log n ^ 2 / 4))
      ≤ 2 * (1 / (n : ℝ) ^ 2) := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
    _ = 2 / (n : ℝ) ^ 2 := by ring

/-- n ≡ 1 (mod q) with n ≥ 2 forces n > q. -/
theorem lt_of_natCast_eq_one {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (h : (n : ZMod q) = 1) :
    q < n := by
  have h1 : (n : ZMod q) = ((1 : ℕ) : ZMod q) := by rw [h]; push_cast; rfl
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at h1
  by_contra hlt
  push Not at hlt
  rcases Nat.lt_or_ge n q with hlt' | hge
  · rw [Nat.mod_eq_of_lt hlt'] at h1; omega
  · have : n = q := by omega
    rw [this, Nat.mod_self] at h1; omega

/-- Σ_{n ≡ 1 (q)} g_s(n) ≤ 2/q for q ≥ 2 and s² log q ≥ 9 (the paper's "first sum",
    lines 1943-1959, weakened). -/
theorem tsum_gTerm_mod_le {s : ℝ} {q : ℕ} (hq : 2 ≤ q) (hsL : 9 ≤ s ^ 2 * Real.log q) :
    ∑' n : ℕ, (if (n : ZMod q) = 1 then gTerm s n else 0) ≤ 2 / (q : ℝ) := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hterm : ∀ n : ℕ, (if (n : ZMod q) = 1 then gTerm s n else 0)
      ≤ (if q < n then 2 / (n : ℝ) ^ 2 else 0) := by
    intro n
    split_ifs with h1 h2 h2
    · exact gTerm_le_of_gt hq hsL h2
    · push Not at h2
      rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n
        · rw [gTerm_zero]
        · rw [gTerm_one]
      · exact absurd (lt_of_natCast_eq_one hq hn h1) (not_lt.mpr h2)
    · positivity
    · exact le_rfl
  have hbound : ∀ t : Finset ℕ, ∑ n ∈ t, (if q < n then 2 / (n : ℝ) ^ 2 else 0) ≤ 2 / (q : ℝ) := by
    intro t
    rw [← Finset.sum_filter]
    have hsub : t.filter (fun n => q < n) ⊆ Finset.Ioc q (t.sup id) := by
      intro n hn
      rw [mem_filter] at hn
      rw [Finset.mem_Ioc]
      exact ⟨hn.2, Finset.le_sup (f := id) hn.1⟩
    calc ∑ n ∈ t.filter (fun n => q < n), 2 / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Ioc q (t.sup id), 2 / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
      _ = 2 * ∑ n ∈ Finset.Ioc q (t.sup id), ((n : ℝ) ^ 2)⁻¹ := by
          simp only [Finset.mul_sum, div_eq_mul_inv]
      _ ≤ 2 / (q : ℝ) := by
          rcases le_or_gt q (t.sup id) with hle | hlt
          · have := sum_Ioc_inv_sq_le_sub (α := ℝ) (show q ≠ 0 by omega) hle
            have hpos : 0 ≤ ((t.sup id : ℕ) : ℝ)⁻¹ := by positivity
            rw [div_eq_mul_inv]
            nlinarith
          · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, mul_zero]
            positivity
  calc ∑' n : ℕ, (if (n : ZMod q) = 1 then gTerm s n else 0)
      ≤ ∑' n : ℕ, (if q < n then 2 / (n : ℝ) ^ 2 else 0) := by
        apply Summable.tsum_le_tsum hterm
        · apply summable_of_sum_le
            (fun n => by split_ifs <;> [exact gTerm_nonneg s n; exact le_rfl]) (c := 2 / (q : ℝ))
          intro t
          exact (Finset.sum_le_sum fun n _ => hterm n).trans (hbound t)
        · apply summable_of_sum_le (fun n => by split_ifs <;> positivity) (c := 2 / (q : ℝ))
          exact hbound
    _ ≤ 2 / (q : ℝ) := tsum_le_of_sum_le' (by positivity) hbound

end ZetaGap.Paper1
