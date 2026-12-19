/-
  ZetaGap/Paper1/S5TwistRest.lean -- the restored diagonal terms in the proof of Theorem
  thm:twisted of paper 1 (milestone M5d), lines 1690-1698: "the terms with q ∣ mn are those
  with q ∣ l, and they vanish. Restore them: ... the restored terms are ≪ q^{−1}Σ_{h,k≤y}
  (hk)^{−1/2} ≪ y/q in each of the two sums".

  Result: ‖diagRest‖ ≤ K y²/q (`diagRest_bound`), uniformly for q prime with L ≥ 8C₀,
  ‖α‖, ‖β‖ ≤ C₀/L and |t| ≤ q. This is weaker than the paper's y/q (the factor (hk)^{−1/2} is
  bounded by 1, not summed), and sufficient: after the factor (q−1)/2 it is ≪ y² ≤ y q^{1/2}
  for θ ≤ 1/2, inside the error term y q^{1/2+ε}(1+|t|)^{1/2+ε} of Theorem thm:twisted.

  Proof: a diagonal term with q ∣ m has q ∣ nk, hence q ∣ n (k ≤ y < q); with m = qm', n = qn'
  the term is ≤ P_abs² C_V e^{2C₀} 8 q^{−1} m'^{−19/8} n'^{−19/8} (the last bound of Lemma
  lem:stirling with B = 3, and (1 + q m'n'/(1+|t|))^{−3} ≤ (m'n'/2)^{−3} for |t| ≤ q).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition).
-/
import ZetaGap.Paper1.S5TwistDefs

open Complex MeasureTheory Filter Topology Set DirichletCharacter Finset

namespace ZetaGap.Paper1

/-- q^{C₀/L} = e^{C₀} for q ≥ 2 (L = log q). -/
theorem rpow_div_Lq_eq_exp {q : ℕ} (hq : 2 ≤ q) (C₀ : ℝ) :
    (q : ℝ) ^ (C₀ / Lq q) = Real.exp C₀ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hL : 0 < Lq q := Lq_pos hq
  rw [Real.rpow_def_of_pos hq0]
  congr 1
  unfold Lq at hL ⊢
  field_simp

/-- (qm)^{−(1/2+Re α)} ≤ q^{−1/2} e^{C₀} for m ≥ 1, |Re α| ≤ C₀/L ≤ 1/2. -/
theorem rpow_qm_le {q : ℕ} (hq : 2 ≤ q) {C₀ : ℝ} {a : ℝ} (ha : |a| ≤ C₀ / Lq q)
    (ha2 : a ≥ -1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    ((q : ℝ) * m) ^ (-(1 / 2 + a)) ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp C₀ := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Real.mul_rpow (by linarith) (by linarith)]
  have h1 : (m : ℝ) ^ (-(1 / 2 + a)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
  have h2 : (q : ℝ) ^ (-(1 / 2 + a)) ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp C₀ := by
    rw [show -(1 / 2 + a) = -(1 / 2 : ℝ) + -a by ring, Real.rpow_add (by linarith)]
    gcongr
    rw [← rpow_div_Lq_eq_exp hq C₀]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith [neg_abs_le a])
  calc (q : ℝ) ^ (-(1 / 2 + a)) * (m : ℝ) ^ (-(1 / 2 + a))
      ≤ ((q : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp C₀) * 1 := by
        gcongr
    _ = _ := mul_one _

/-- **One restored term** (lines 1693-1697): for q ≥ 2, ‖α‖, ‖β‖ ≤ C₀/L ≤ 1/8, |t| ≤ q,
    1 ≤ h, k and m', n' ≥ 1,
    ‖twTerm h k (qm', qn')‖ ≤ (P_abs² C_V e^{2C₀} · 8)/q · m'^{−19/8} n'^{−19/8}. -/
theorem norm_twTerm_q_mul_le {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) {q : ℕ} (hq : 2 ≤ q)
    {κ : ℕ} (hκ : κ ≤ 1) {C₀ : ℝ} {α β : ℂ} (hα : ‖α‖ ≤ C₀ / Lq q) (hβ : ‖β‖ ≤ C₀ / Lq q)
    (hα8 : ‖α‖ ≤ 1 / 8) (hβ8 : ‖β‖ ≤ 1 / 8) {t : ℝ} (ht : |t| ≤ q) {CV : ℝ} (hCV0 : 0 ≤ CV)
    (hCV : ∀ κ : ℕ, κ ≤ 1 → ∀ α β : ℂ, ‖α‖ ≤ 1 / 8 → ‖β‖ ≤ 1 / 8 → ∀ t x : ℝ, 0 < x →
      ‖VK κ x α β t‖ ≤ CV * (1 + x / (1 + |t|)) ^ (-(3 : ℝ)))
    {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ‖twTerm θ P q κ α β t h k (q * m, q * n)‖ ≤
      Pabs P ^ 2 * CV * Real.exp (2 * C₀) * 8 / q *
        (((m : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((n : ℝ) ^ (19 / 8 : ℝ))⁻¹) := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqm : 1 ≤ (q * m, q * n).1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hqn : 1 ≤ (q * m, q * n).2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb := norm_twTerm_le θ P q κ hκ hα8 hβ8 t hCV hq1 hh hk hqm hqn
  simp only at hb
  push_cast at hb
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP0 : 0 ≤ Pabs P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbh := abs_bcoef_le_Pabs hθ hq P hh
  have hbk := abs_bcoef_le_Pabs hθ hq P hk
  have hh1 : (h : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hh) (by norm_num)
  have hk1 : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (by norm_num)
  have hαr : |α.re| ≤ C₀ / Lq q := abs_re_le_of_norm_le hα
  have hβr : |β.re| ≤ C₀ / Lq q := abs_re_le_of_norm_le hβ
  have hα8r := abs_le.mp (abs_re_le_of_norm_le hα8)
  have hβ8r := abs_le.mp (abs_re_le_of_norm_le hβ8)
  have hA := rpow_qm_le hq hαr (by linarith) hm
  have hB := rpow_qm_le hq hβr (by linarith) hn
  -- the V-factor
  have hT : 1 + |t| ≤ 2 * q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    linarith
  have hmn0 : (0 : ℝ) < (m : ℝ) * n / 2 := by positivity
  have hV : (1 + (q : ℝ) * m * (q * n) / q / (1 + |t|)) ^ (-(3 : ℝ)) ≤
      8 * (((m : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((n : ℝ) ^ (19 / 8 : ℝ))⁻¹) := by
    have hbase : (m : ℝ) * n / 2 ≤ 1 + (q : ℝ) * m * (q * n) / q / (1 + |t|) := by
      have e : (q : ℝ) * m * (q * n) / q / (1 + |t|) = q * (m * n) / (1 + |t|) := by
        field_simp
      rw [e]
      have : (m : ℝ) * n / 2 ≤ q * (m * n) / (1 + |t|) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : 0 ≤ (m : ℝ) * n := by positivity
        nlinarith
      linarith
    calc (1 + (q : ℝ) * m * (q * n) / q / (1 + |t|)) ^ (-(3 : ℝ))
        ≤ ((m : ℝ) * n / 2) ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hmn0 hbase (by norm_num)
      _ = 8 * (((m : ℝ) ^ (3 : ℝ))⁻¹ * ((n : ℝ) ^ (3 : ℝ))⁻¹) := by
          rw [Real.rpow_neg hmn0.le]
          simp only [Real.rpow_ofNat]
          field_simp
          norm_num
      _ ≤ 8 * (((m : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((n : ℝ) ^ (19 / 8 : ℝ))⁻¹) := by
          have h3m : ((m : ℝ) ^ (3 : ℝ))⁻¹ ≤ ((m : ℝ) ^ (19 / 8 : ℝ))⁻¹ :=
            inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
          have h3n : ((n : ℝ) ^ (3 : ℝ))⁻¹ ≤ ((n : ℝ) ^ (19 / 8 : ℝ))⁻¹ :=
            inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
          gcongr
  have hq2 : (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) = (q : ℝ)⁻¹ := by
    rw [← Real.rpow_add hq0]; norm_num; exact Real.rpow_neg_one _
  have hexp : Real.exp C₀ * Real.exp C₀ = Real.exp (2 * C₀) := by
    rw [← Real.exp_add]; ring_nf
  have hX0 : 0 ≤ ((q : ℝ) * m) ^ (-(1 / 2 + α.re)) := by positivity
  have hY0 : 0 ≤ ((q : ℝ) * n) ^ (-(1 / 2 + β.re)) := by positivity
  have hW0 : 0 ≤ (1 + (q : ℝ) * m * (q * n) / q / (1 + |t|)) ^ (-(3 : ℝ)) := by positivity
  calc ‖twTerm θ P q κ α β t h k (q * m, q * n)‖
      ≤ |bcoef θ P q h| * |bcoef θ P q k| * (h : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) *
        (((q : ℝ) * m) ^ (-(1 / 2 + α.re)) * ((q : ℝ) * n) ^ (-(1 / 2 + β.re)) *
          (CV * (1 + (q : ℝ) * m * (q * n) / q / (1 + |t|)) ^ (-(3 : ℝ)))) := hb
    _ ≤ Pabs P * Pabs P * 1 * 1 *
        (((q : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp C₀) * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp C₀) *
          (CV * (8 * (((m : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((n : ℝ) ^ (19 / 8 : ℝ))⁻¹)))) := by
        gcongr
    _ = Pabs P ^ 2 * CV * (Real.exp C₀ * Real.exp C₀) * 8 *
        ((q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ))) *
          (((m : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((n : ℝ) ^ (19 / 8 : ℝ))⁻¹) := by ring
    _ = _ := by rw [hq2, hexp]; field_simp

/-- **The restored diagonal terms** (lines 1690-1698): for θ > 0, P and C₀ ≥ 1 there is K such
    that for q prime with L ≥ 8C₀ and ⌊y⌋ < q, κ ≤ 1, |t| ≤ q and ‖α‖, ‖β‖ ≤ C₀/L,
    ‖Σ_{h,k≤y} Σ_{mh=nk, q∣m} b(h)b(k)h^{−1/2−it}k^{−1/2+it}m^{−s₁}n^{−s₂}𝒱_κ(mn/q)‖ ≤ K y²/q. -/
theorem diagRest_bound {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ K : ℝ, ∀ q : ℕ, q.Prime → 8 * C₀ ≤ Lq q → ⌊ylen θ q⌋₊ < q → ∀ κ : ℕ, κ ≤ 1 →
      ∀ t : ℝ, |t| ≤ q → ∀ α β : ℂ, ‖α‖ ≤ C₀ / Lq q → ‖β‖ ≤ C₀ / Lq q →
        ‖diagRest θ P q κ α β t‖ ≤ K * ylen θ q ^ 2 / q := by
  obtain ⟨CV, hCV0, hCV⟩ := exists_norm_VK_le 3 (by norm_num)
  set S : ℝ := ∑' p : ℕ × ℕ, ((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹ with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun p => by positivity
  set K0 : ℝ := Pabs P ^ 2 * CV * Real.exp (2 * C₀) * 8 with hK0
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨K0 * S, fun q hq hL8 hYq κ hκ t ht α β hα hβ => ?_⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hL : 0 < Lq q := Lq_pos hq2
  have hCL : C₀ / Lq q ≤ 1 / 8 := by rw [div_le_iff₀ hL]; linarith
  have hα8 : ‖α‖ ≤ 1 / 8 := hα.trans hCL
  have hβ8 : ‖β‖ ≤ 1 / 8 := hβ.trans hCL
  set Y := ⌊ylen θ q⌋₊ with hY
  have hy0 : 0 ≤ ylen θ q := by unfold ylen; positivity
  have hYy : (Y : ℝ) ≤ ylen θ q := Nat.floor_le hy0
  -- the bound for each (h,k)
  have hterm : ∀ h ∈ Finset.Icc 1 Y, ∀ k ∈ Finset.Icc 1 Y,
      ‖∑' p : ℕ × ℕ, if p.1 * h = p.2 * k ∧ q ∣ p.1 then twTerm θ P q κ α β t h k p else 0‖
        ≤ K0 * S / q := by
    intro h hh k hk
    rw [Finset.mem_Icc] at hh hk
    have hkq : ¬ q ∣ k := fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hs := summable_twTerm θ P hq1 hκ hα8 hβ8 t hh.1 hk.1
    set g : ℕ × ℕ → ℝ := fun p => if q ∣ p.1 ∧ q ∣ p.2 then ‖twTerm θ P q κ α β t h k p‖ else 0
      with hg
    have hgs : Summable g := by
      refine Summable.of_norm_bounded hs.norm fun p => ?_
      simp only [hg]
      split_ifs <;> simp
    have hle : ∀ p : ℕ × ℕ,
        ‖(if p.1 * h = p.2 * k ∧ q ∣ p.1 then twTerm θ P q κ α β t h k p else 0)‖ ≤ g p := by
      intro p
      simp only [hg]
      by_cases hp : p.1 * h = p.2 * k ∧ q ∣ p.1
      · have h2 : q ∣ p.2 := by
          have : q ∣ p.2 * k := hp.1 ▸ Dvd.dvd.mul_right hp.2 h
          rcases (Nat.Prime.dvd_mul hq).mp this with h1 | h1
          · exact h1
          · exact absurd h1 hkq
        rw [ite_eq_left hp, ite_eq_left ⟨hp.2, h2⟩]
      · rw [ite_eq_right hp, norm_zero]
        split_ifs <;> simp
    have hs1 : Summable fun p : ℕ × ℕ =>
        (if p.1 * h = p.2 * k ∧ q ∣ p.1 then twTerm θ P q κ α β t h k p else 0) :=
      Summable.of_norm_bounded hgs hle
    -- reindex g by p = (q m', q n')
    set ι : ℕ × ℕ → ℕ × ℕ := fun p => (q * p.1, q * p.2) with hι
    have hinj : Function.Injective ι := by
      intro a b hab
      simp only [hι, Prod.mk.injEq] at hab
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) hab.1)
        (Nat.eq_of_mul_eq_mul_left (by omega) hab.2)
    have hsupp : Function.support g ⊆ Set.range ι := by
      intro p hp
      simp only [Function.mem_support, hg] at hp
      by_cases hd : q ∣ p.1 ∧ q ∣ p.2
      · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hd
        exact ⟨(a, b), Prod.ext ha.symm hb.symm⟩
      · exact absurd (ite_eq_right hd) hp
    have hreidx : ∑' p, g (ι p) = ∑' p, g p := hinj.tsum_eq hsupp
    have hgι : ∀ p : ℕ × ℕ, g (ι p) ≤ K0 / q *
        (((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹) := by
      intro p
      have hd : q ∣ (ι p).1 ∧ q ∣ (ι p).2 := ⟨dvd_mul_right q _, dvd_mul_right q _⟩
      simp only [hg]
      rw [ite_eq_left hd]
      rcases Nat.eq_zero_or_pos p.1 with h0 | h0
      · have : (ι p).1 = 0 := by simp [hι, h0]
        rw [twTerm_zero_fst θ P q κ hα8 β t h k this, norm_zero]
        positivity
      rcases Nat.eq_zero_or_pos p.2 with h0' | h0'
      · have : (ι p).2 = 0 := by simp [hι, h0']
        rw [twTerm_zero_snd θ P q κ α hβ8 t h k this, norm_zero]
        positivity
      exact norm_twTerm_q_mul_le hθ P hq2 hκ hα hβ hα8 hβ8 ht hCV0 hCV hh.1 hk.1 h0 h0'
    have hgι_s : Summable fun p => g (ι p) := hgs.comp_injective hinj
    calc ‖∑' p : ℕ × ℕ, if p.1 * h = p.2 * k ∧ q ∣ p.1 then twTerm θ P q κ α β t h k p else 0‖
        ≤ ∑' p, g p := by
          refine (norm_tsum_le_tsum_norm hs1.norm).trans ?_
          exact hs1.norm.tsum_le_tsum hle hgs
      _ = ∑' p, g (ι p) := hreidx.symm
      _ ≤ ∑' p : ℕ × ℕ, K0 / q *
          (((p.1 : ℝ) ^ (19 / 8 : ℝ))⁻¹ * ((p.2 : ℝ) ^ (19 / 8 : ℝ))⁻¹) :=
          hgι_s.tsum_le_tsum hgι (summable_maj.mul_left _)
      _ = K0 * S / q := by rw [tsum_mul_left, hS]; ring
  calc ‖diagRest θ P q κ α β t‖
      ≤ ∑ h ∈ Finset.Icc 1 Y, ∑ k ∈ Finset.Icc 1 Y, K0 * S / q := by
        unfold diagRest
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hterm h hh k hk)
    _ = (Y : ℝ) * Y * (K0 * S / q) := by
        simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
        ring
    _ ≤ ylen θ q * ylen θ q * (K0 * S / q) := by
        have : 0 ≤ K0 * S / q := by positivity
        gcongr
    _ = K0 * S * ylen θ q ^ 2 / q := by ring

end ZetaGap.Paper1
