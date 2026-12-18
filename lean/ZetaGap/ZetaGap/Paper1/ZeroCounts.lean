/-
  ZetaGap/Paper1/ZeroCounts.lean -- (7.4) and (7.5) of paper 1 in the
  o(1) forms of `Paper1Inputs.tail` and `Paper1Inputs.count_upper`, proved
  from `Section6Inputs` (milestone M2).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  The proof of Theorem 7.6 (lines 2197-2250):

    "every zero is 1/2 + iγ with γ real; then W̃(ρ) = W(γ) ≥ 0 for
    W = w, W_in, W_out."
    The zeros outside [−T,T] (lines 2214-2227): "So w ≤ W_out off [−T,T],
    and by Corollary 6.3(b) Σ_χ Σ_{|γ|>T} w(γ) ≤ (b'σ/π)(q−2)(L + log(T+3)
    + 8) + O(σ q^{1/(16ω²)} L²)."                                    (7.4)
    The denominator (lines 2229-2235): "W_in ≥ 1_{[−T,T]} ... By
    Corollary 6.3(a), Σ_χ N(T,χ) ≤ (q−2)(T/π)L(1 + O(δ_σ/T₀ + σ +
    log(T+2)/L)) + O((1+T) q^{1/(4ω²)} L²)."                        (7.5)
    Uniformity (lines 2244-2249).

  Here: the two comparison steps (`N_le_zeroSum`, `Wtail_le_zeroSum`) are
  proved for any weights with the stated pointwise properties; the two
  displayed bounds are the fields of `Section6Inputs`; and the passage to
  the o(1) forms (uniform in T on the window) is `count_upper_holds` and
  `tail_holds`, with the real arithmetic isolated in `count_arith` and
  `tail_arith`.
-/
import ZetaGap.Paper1.Section6Inputs
import ZetaGap.Paper1.Section6Asymptotics
import ZetaGap.Paper1.Section6Mass
import ZetaGap.Paper1.Section6Compare
import ZetaGap.Paper1.Statement

open DirichletCharacter Complex

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

theorem nonprincipal_ne_one {χ : DirichletCharacter ℂ q} (h : χ ∈ nonprincipal q) : χ ≠ 1 := by
  simpa [nonprincipal] using h

/-! ## The two comparison steps -/

/-- The denominator step (lines 2229-2231): N(T,χ) ≤ Σ_ρ m_ρ W(γ) for a
    weight W ≥ 0 with W ≥ 1 on [−T,T], when the zero sum converges. -/
theorem N_le_zeroSum {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {T : ℝ} {W : ℝ → ℝ}
    (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, |t| ≤ T → 1 ≤ W t)
    (hs : Summable (fun ρ : zerosStrip χ => (mult χ ρ : ℝ) * W ρ.1.im)) :
    (N χ T : ℝ) ≤ zeroSum χ W := by
  set f : ℂ → ℝ := fun ρ => (mult χ ρ : ℝ) * W ρ.im with hf
  have hind : Summable ((zerosStrip χ).indicator f) := summable_subtype_iff_indicator.mp hs
  have hfin := zerosUpTo_finite hχ T
  have hnn : ∀ ρ, 0 ≤ (zerosStrip χ).indicator f ρ := fun ρ =>
    Set.indicator_nonneg (fun ρ' _ => mul_nonneg (Nat.cast_nonneg _) (hW0 _)) ρ
  rw [N_eq_sum hχ T]
  push_cast
  unfold zeroSum
  rw [show (∑' ρ : zerosStrip χ, (mult χ ρ : ℝ) * W ρ.1.im)
      = ∑' ρ, (zerosStrip χ).indicator f ρ from tsum_subtype _ f]
  calc ∑ ρ ∈ hfin.toFinset, (mult χ ρ : ℝ)
      ≤ ∑ ρ ∈ hfin.toFinset, (zerosStrip χ).indicator f ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [Set.Finite.mem_toFinset] at hρ
        have hmem : ρ ∈ zerosStrip χ := hρ.1
        rw [Set.indicator_of_mem hmem, hf]
        have h1 := hW1 ρ.im hρ.2
        have hm : (0 : ℝ) ≤ mult χ ρ := Nat.cast_nonneg _
        nlinarith
    _ ≤ ∑' ρ, (zerosStrip χ).indicator f ρ := hind.sum_le_tsum _ fun ρ _ => hnn ρ

/-- The tail step (lines 2214-2223): if w ≤ b' W_out off [−T,T] with
    W_out ≥ 0, then Σ_{|γ|>T} w(γ) converges and is ≤ b' Σ_ρ m_ρ W_out(γ). -/
theorem Wtail_le_zeroSum {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {T b' : ℝ}
    (hσ : 0 < sigma q) (hT : 0 < T) (hb : 0 ≤ b')
    (hcmp : ∀ t, T < |t| → wR (sigma q) T t ≤ b' * Wout (sigma q) T t)
    (hs : Summable (fun ρ : zerosStrip χ => (mult χ ρ : ℝ) * Wout (sigma q) T ρ.1.im)) :
    Summable (fun ρ : tailZeros χ T => wR (sigma q) T ρ.1.im) ∧
      Wtail q χ T ≤ b' * zeroSum χ (Wout (sigma q) T) := by
  set σ := sigma q with hσdef
  set f : ℂ → ℝ := fun ρ => (mult χ ρ : ℝ) * Wout σ T ρ.im with hf
  set g : ℂ → ℝ := fun ρ => wR σ T ρ.im with hg
  have hind : Summable ((zerosStrip χ).indicator f) := summable_subtype_iff_indicator.mp hs
  have hbf : Summable (fun ρ => b' * (zerosStrip χ).indicator f ρ) := hind.mul_left b'
  have hfnn : ∀ ρ, 0 ≤ (zerosStrip χ).indicator f ρ := fun ρ =>
    Set.indicator_nonneg (fun ρ' _ => mul_nonneg (Nat.cast_nonneg _) (Wout_nonneg hσ.le _)) ρ
  have hle : ∀ ρ, (tailZeros χ T).indicator g ρ ≤ b' * (zerosStrip χ).indicator f ρ := by
    intro ρ
    by_cases hρ : ρ ∈ tailZeros χ T
    · have hmem : ρ ∈ zerosStrip χ := hρ.1
      rw [Set.indicator_of_mem hρ, Set.indicator_of_mem hmem, hf, hg]
      have h1 := hcmp ρ.im hρ.2
      have hm : (1 : ℝ) ≤ mult χ ρ := by exact_mod_cast one_le_mult_of_isZero hχ hρ.1
      have hw0 := Wout_nonneg (T := T) hσ.le ρ.im
      calc wR σ T ρ.im ≤ b' * Wout σ T ρ.im := h1
        _ ≤ b' * ((mult χ ρ : ℝ) * Wout σ T ρ.im) := by
            apply mul_le_mul_of_nonneg_left _ hb
            nlinarith
    · rw [Set.indicator_of_notMem hρ]
      exact mul_nonneg hb (hfnn ρ)
  have hnn : ∀ ρ, 0 ≤ (tailZeros χ T).indicator g ρ := fun ρ =>
    Set.indicator_nonneg (fun ρ' _ => wR_nonneg hσ hT _) ρ
  have hsum : Summable ((tailZeros χ T).indicator g) := Summable.of_nonneg_of_le hnn hle hbf
  refine ⟨summable_subtype_iff_indicator.mpr hsum, ?_⟩
  unfold Wtail zeroSum
  rw [show (∑' ρ : tailZeros χ T, wR σ T ρ.1.im)
      = ∑' ρ, (tailZeros χ T).indicator g ρ from tsum_subtype _ g,
    show (∑' ρ : zerosStrip χ, (mult χ ρ : ℝ) * Wout σ T ρ.1.im)
      = ∑' ρ, (zerosStrip χ).indicator f ρ from tsum_subtype _ f,
    ← tsum_mul_left]
  exact hsum.tsum_le_tsum hle hbf

/-! ## The real arithmetic of the two reductions -/

/-- The arithmetic of (7.5) ⇒ `count_upper` (lines 2232-2235, 2244-2249):
    from Σ N ≤ Z, |Z − K m L| ≤ C₁(K m log(T+2) + (1+T) X L²),
    m ≤ (T/π)(1+η), C₁ log(T+2) ≤ η L and C₁(1+T) X L² ≤ η K (T/π) L, with
    η ≤ 1 and 4η ≤ ε, conclude Σ N ≤ (1+ε) K (T/π) L. -/
theorem count_arith {SN Z K m L T C₁ X l2 η ε : ℝ}
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hL : 0 ≤ L) (hT : 0 < T)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηε : 4 * η ≤ ε)
    (hSN : SN ≤ Z)
    (hZ : |Z - K * m * L| ≤ C₁ * (K * m * l2 + (1 + T) * X * L ^ 2))
    (hm' : m ≤ T / Real.pi * (1 + η))
    (h2 : C₁ * l2 ≤ η * L)
    (h3 : C₁ * ((1 + T) * X * L ^ 2) ≤ η * (K * (T / Real.pi) * L)) :
    SN ≤ (1 + ε) * (K * (T / Real.pi) * L) := by
  have hpi := Real.pi_pos
  have hTπ : 0 ≤ T / Real.pi := by positivity
  have hZ' : Z ≤ K * m * L + C₁ * (K * m * l2 + (1 + T) * X * L ^ 2) := by
    have := (abs_le.mp hZ).2; linarith
  have hKm : 0 ≤ K * m := mul_nonneg hK hm
  have step1 : K * m * L + C₁ * (K * m * l2 + (1 + T) * X * L ^ 2)
      = K * m * (L + C₁ * l2) + C₁ * ((1 + T) * X * L ^ 2) := by ring
  have step2 : K * m * (L + C₁ * l2) ≤ K * m * ((1 + η) * L) := by
    apply mul_le_mul_of_nonneg_left _ hKm
    linarith
  have step3 : K * m * ((1 + η) * L) ≤ K * (T / Real.pi * (1 + η)) * ((1 + η) * L) := by
    have h1η : 0 ≤ (1 + η) * L := by positivity
    calc K * m * ((1 + η) * L) = K * ((1 + η) * L) * m := by ring
      _ ≤ K * ((1 + η) * L) * (T / Real.pi * (1 + η)) :=
          mul_le_mul_of_nonneg_left hm' (mul_nonneg hK h1η)
      _ = K * (T / Real.pi * (1 + η)) * ((1 + η) * L) := by ring
  have step4 : K * (T / Real.pi * (1 + η)) * ((1 + η) * L) + η * (K * (T / Real.pi) * L)
      = K * (T / Real.pi) * L * (1 + 3 * η + η ^ 2) := by ring
  have step5 : 1 + 3 * η + η ^ 2 ≤ 1 + ε := by nlinarith
  have hbase : 0 ≤ K * (T / Real.pi) * L := by positivity
  calc SN ≤ Z := hSN
    _ ≤ K * m * (L + C₁ * l2) + C₁ * ((1 + T) * X * L ^ 2) := by rw [← step1]; exact hZ'
    _ ≤ K * (T / Real.pi * (1 + η)) * ((1 + η) * L) + η * (K * (T / Real.pi) * L) := by
        linarith
    _ = K * (T / Real.pi) * L * (1 + 3 * η + η ^ 2) := step4
    _ ≤ K * (T / Real.pi) * L * (1 + ε) := mul_le_mul_of_nonneg_left step5 hbase
    _ = (1 + ε) * (K * (T / Real.pi) * L) := by ring

/-- The arithmetic of (7.4) ⇒ `tail` (lines 2224-2227, 2247-2249): from
    ΣW_tail ≤ b' Z, Z ≤ K (σ/π)(L + l3 + 8) + C σ Y L², l3 ≤ L, 1 ≤ L,
    b' (10/π) σ ≤ (ε/2) T and b' C σ Y L ≤ (ε/2) K T, conclude
    ΣW_tail ≤ ε K T L. -/
theorem tail_arith {SW Z K L T σ C Y l3 b' ε : ℝ}
    (hK : 0 ≤ K) (hL : 1 ≤ L) (hσ : 0 ≤ σ) (hb : 0 ≤ b')
    (hSW : SW ≤ b' * Z)
    (hZ : Z ≤ K * (σ / Real.pi) * (L + l3 + 8) + C * (σ * Y * L ^ 2))
    (hlog : l3 ≤ L)
    (h1 : b' * (10 / Real.pi) * σ ≤ ε / 2 * T)
    (h2 : b' * C * σ * Y * L ≤ ε / 2 * (K * T)) :
    SW ≤ ε * (K * T * L) := by
  have hpi := Real.pi_pos
  have hL0 : 0 ≤ L := by linarith
  have hσπ : 0 ≤ σ / Real.pi := by positivity
  have hmain : K * (σ / Real.pi) * (L + l3 + 8) ≤ K * (σ / Real.pi) * (10 * L) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK hσπ)
    linarith
  have hA : b' * (K * (σ / Real.pi) * (10 * L)) ≤ ε / 2 * (K * T * L) := by
    have : b' * (K * (σ / Real.pi) * (10 * L)) = (b' * (10 / Real.pi) * σ) * (K * L) := by ring
    rw [this]
    calc (b' * (10 / Real.pi) * σ) * (K * L) ≤ (ε / 2 * T) * (K * L) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hK hL0)
      _ = ε / 2 * (K * T * L) := by ring
  have hB : b' * (C * (σ * Y * L ^ 2)) ≤ ε / 2 * (K * T * L) := by
    have : b' * (C * (σ * Y * L ^ 2)) = (b' * C * σ * Y * L) * L := by ring
    rw [this]
    calc (b' * C * σ * Y * L) * L ≤ (ε / 2 * (K * T)) * L := mul_le_mul_of_nonneg_right h2 hL0
      _ = ε / 2 * (K * T * L) := by ring
  calc SW ≤ b' * Z := hSW
    _ ≤ b' * (K * (σ / Real.pi) * (L + l3 + 8) + C * (σ * Y * L ^ 2)) :=
        mul_le_mul_of_nonneg_left hZ hb
    _ ≤ b' * (K * (σ / Real.pi) * (10 * L)) + b' * (C * (σ * Y * L ^ 2)) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hmain hb) le_rfl
    _ ≤ ε / 2 * (K * T * L) + ε / 2 * (K * T * L) := add_le_add hA hB
    _ = ε * (K * T * L) := by ring

/-! ## The two fields -/

/-- Shorthand for a threshold `Q₀` being below `q` in a `max` tower. -/
private theorem le_of_max_le {a b c : ℕ} (h : max a b ≤ c) : a ≤ c ∧ b ≤ c :=
  ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- **(7.5) in the o(1) form of `Paper1Inputs.count_upper`** (lines
    2229-2235 and 2244-2249), from `Section6Inputs.win_sum` and `win_mass_holds`:
    for q ≥ Q₀(A,T₀,ε) with every zero on the line and T in the window,
    Σ_χ N(T,χ) ≤ (1+ε)(q−2)(T/π)L. -/
theorem count_upper_holds (H6 : Section6Inputs) :
    ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∀ ε > (0 : ℝ), ∃ Q₀ : ℕ,
    ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ZerosOnLineMod q →
      ∀ T : ℝ, InWindow A T₀ q T →
      ∑ χ ∈ nonprincipal q, (N χ T : ℝ) ≤ (1 + ε) * (((q : ℝ) - 2) * (T / Real.pi) * Lq q) := by
  intro A T₀ hA hT₀ ε hε
  have hpi := Real.pi_pos
  obtain ⟨C₁, hC₁, Q₁, hQ₁⟩ := H6.win_sum A T₀ hA hT₀
  obtain ⟨C₂, hC₂, Q₂, hQ₂⟩ := win_mass_holds A T₀ hA hT₀
  set η : ℝ := min 1 (ε / 4) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : 4 * η ≤ ε := by
    have : η ≤ ε / 4 := min_le_right _ _
    linarith
  -- (i) C₂ (δ_σ/T + σ) ≤ η on the window
  obtain ⟨Q₃, hQ₃⟩ := eventually_le_of_tendsto_zero tendsto_deltaSigma
    (η := η * T₀ / (2 * (C₂ + 1))) (by positivity)
  obtain ⟨Q₄, hQ₄⟩ := sigma_eventually_le (δ := η / (2 * (C₂ + 1))) (by positivity)
  -- (ii) C₁ log(T+2) ≤ η L on the window
  obtain ⟨Q₅, hQ₅⟩ := eventually_le_of_tendsto_zero (tendsto_log_window hA (by norm_num : (0:ℝ) ≤ 2))
    (η := η / (C₁ + 1)) (by positivity)
  -- (iii) C₁ (1+T) q^{1/(4ω²)} L² ≤ η (q−2)(T/π) L on the window
  obtain ⟨Q₆, hQ₆⟩ := eventually_le_of_tendsto_zero
    (tendsto_rpow_log_div (a := 1 / 36) (by norm_num) (by norm_num))
    (η := η / (C₁ * Real.pi * (1 + 1 / T₀) + 1)) (by positivity)
  refine ⟨max (max Q₁ Q₂) (max (max Q₃ Q₄) (max (max Q₅ Q₆) 3)), ?_⟩
  intro q _ hq hQ hZ T hT
  obtain ⟨h12, h3456⟩ := le_of_max_le hQ
  obtain ⟨hqQ₁, hqQ₂⟩ := le_of_max_le h12
  obtain ⟨h34, h563⟩ := le_of_max_le h3456
  obtain ⟨hqQ₃, hqQ₄⟩ := le_of_max_le h34
  obtain ⟨h56, hq3⟩ := le_of_max_le h563
  obtain ⟨hqQ₅, hqQ₆⟩ := le_of_max_le h56
  -- basic quantities
  have hq3' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hK : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le hT₀ hT.1
  have hL1 : 1 ≤ Lq q := one_le_Lq hq3
  have hL : 0 < Lq q := by linarith
  have hσ0 : 0 < sigma q := sigma_pos (by omega)
  have hδ0 : 0 ≤ deltaSigma (sigma q) := deltaSigma_nonneg hσ0.le
  have hδpos : 0 < deltaSigma (sigma q) := by
    -- δ_σ > 0 since 0 < σ < 1: σ ≤ η/(2(C₂+1)) ≤ 1/2
    have hσle := hQ₄ q hqQ₄
    have hσhalf : sigma q ≤ 1 / 2 := by
      have : η / (2 * (C₂ + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    unfold deltaSigma
    apply mul_pos hσ0
    apply Real.sqrt_pos.mpr
    apply Real.log_pos
    rw [lt_div_iff₀ hσ0]
    linarith
  set σ := sigma q with hσdef
  set δ := deltaSigma (sigma q) with hδdef
  set m := mWin σ T δ with hmdef
  -- the inputs at this q and T
  obtain ⟨hsum, hZbound⟩ := hQ₁ q hq hqQ₁ hZ T hT
  have hmass := hQ₂ q hq hqQ₂ T hT
  -- Σ N ≤ Σ zeroSum (denominator step)
  have hSN : ∑ χ ∈ nonprincipal q, (N χ T : ℝ) ≤ ∑ χ ∈ nonprincipal q, zeroSum χ (Win σ T δ) := by
    apply Finset.sum_le_sum
    intro χ hχ
    have hχ1 := nonprincipal_ne_one hχ
    exact N_le_zeroSum hχ1 (fun t => Win_nonneg hσ0 hT0.le hδ0 t)
      (fun t ht => one_le_Win hσ0 hδpos ht) (hsum χ hχ)
  -- m ≤ (T/π)(1+η)
  have hm' : m ≤ T / Real.pi * (1 + η) := by
    have h1 : C₂ * (δ / T + σ) ≤ η := by
      have hδle := hQ₃ q hqQ₃
      have hσle := hQ₄ q hqQ₄
      have hδT : δ / T ≤ δ / T₀ := div_le_div_of_nonneg_left hδ0 hT₀ hT.1
      have hδT' : δ / T₀ ≤ η / (2 * (C₂ + 1)) := by
        rw [div_le_iff₀ hT₀]
        calc δ ≤ η * T₀ / (2 * (C₂ + 1)) := hδle
          _ = η / (2 * (C₂ + 1)) * T₀ := by ring
      have hsum' : δ / T + σ ≤ η / (C₂ + 1) := by
        calc δ / T + σ ≤ η / (2 * (C₂ + 1)) + η / (2 * (C₂ + 1)) := by linarith
          _ = η / (C₂ + 1) := by
              have hC₂1 : C₂ + 1 ≠ 0 := by positivity
              field_simp
              ring
      calc C₂ * (δ / T + σ) ≤ C₂ * (η / (C₂ + 1)) := mul_le_mul_of_nonneg_left hsum' hC₂
        _ ≤ η := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    have h2 := (abs_le.mp hmass).2
    have h3 : C₂ * (T / Real.pi) * (δ / T + σ) ≤ T / Real.pi * η := by
      calc C₂ * (T / Real.pi) * (δ / T + σ) = T / Real.pi * (C₂ * (δ / T + σ)) := by ring
        _ ≤ T / Real.pi * η := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  -- C₁ log(T+2) ≤ η L
  have hlog2 : C₁ * Real.log (T + 2) ≤ η * Lq q := by
    have hwin := hQ₅ q hqQ₅
    have hTle : T ≤ Lq q ^ A := hT.2
    have hlogle : Real.log (T + 2) ≤ Real.log (Lq q ^ A + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlogL : Real.log (Lq q ^ A + 2) ≤ η / (C₁ + 1) * Lq q := by
      rw [div_le_iff₀ hL] at hwin
      linarith
    calc C₁ * Real.log (T + 2) ≤ C₁ * (η / (C₁ + 1) * Lq q) :=
          mul_le_mul_of_nonneg_left (hlogle.trans hlogL) hC₁
      _ = (C₁ / (C₁ + 1)) * (η * Lq q) := by ring
      _ ≤ 1 * (η * Lq q) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = η * Lq q := one_mul _
  -- C₁ (1+T) q^{1/(4ω²)} L² ≤ η (q−2)(T/π) L
  have hX : (q : ℝ) ^ (1 / (4 * omega q ^ 2)) ≤ (q : ℝ) ^ (1 / 36 : ℝ) := by
    have := rpow_inv_omega_le (q := q) (by omega) (by norm_num : (0 : ℝ) < 4)
    convert this using 2
    norm_num
  have hX0 : 0 ≤ (q : ℝ) ^ (1 / (4 * omega q ^ 2)) := Real.rpow_nonneg (by positivity) _
  have herr : C₁ * ((1 + T) * (q : ℝ) ^ (1 / (4 * omega q ^ 2)) * Lq q ^ 2)
      ≤ η * (((q : ℝ) - 2) * (T / Real.pi) * Lq q) := by
    have hq6 := hQ₆ q hqQ₆
    -- q^{1/36} L ≤ (η/(C₁π(1+1/T₀)+1)) (q−2)
    have hq6' : (q : ℝ) ^ (1 / 36 : ℝ) * Lq q
        ≤ η / (C₁ * Real.pi * (1 + 1 / T₀) + 1) * ((q : ℝ) - 2) := by
      rw [div_le_iff₀ hK] at hq6
      exact hq6
    have h1T : 1 + T ≤ (1 + 1 / T₀) * T := by
      have : 1 ≤ T / T₀ := by rw [le_div_iff₀ hT₀]; linarith [hT.1]
      have h' : (1 + 1 / T₀) * T = T + T / T₀ := by ring
      rw [h']
      linarith
    have hD : 0 < C₁ * Real.pi * (1 + 1 / T₀) + 1 := by positivity
    calc C₁ * ((1 + T) * (q : ℝ) ^ (1 / (4 * omega q ^ 2)) * Lq q ^ 2)
        ≤ C₁ * (((1 + 1 / T₀) * T) * (q : ℝ) ^ (1 / 36 : ℝ) * Lq q ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hC₁
          have hT1 : 0 ≤ 1 + T := by linarith
          gcongr
      _ = (C₁ * (1 + 1 / T₀) * T * Lq q) * ((q : ℝ) ^ (1 / 36 : ℝ) * Lq q) := by ring
      _ ≤ (C₁ * (1 + 1 / T₀) * T * Lq q) *
            (η / (C₁ * Real.pi * (1 + 1 / T₀) + 1) * ((q : ℝ) - 2)) := by
          apply mul_le_mul_of_nonneg_left hq6'
          positivity
      _ = η * (((q : ℝ) - 2) * (T / Real.pi) * Lq q) *
            (C₁ * Real.pi * (1 + 1 / T₀) / (C₁ * Real.pi * (1 + 1 / T₀) + 1)) := by
          field_simp
      _ ≤ η * (((q : ℝ) - 2) * (T / Real.pi) * Lq q) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one hD]; linarith
      _ = η * (((q : ℝ) - 2) * (T / Real.pi) * Lq q) := mul_one _
  exact count_arith hK.le (mWin_nonneg hσ0 hT0.le hδ0) hL.le hT0
    hη0.le hη1 hηε hSN hZbound hm' hlog2 herr

/-- **(7.4) in the o(1) form of `Paper1Inputs.tail`** (lines 2214-2227 and
    2247-2249), from `Section6Inputs.wout_sum`, `w_le_Wout_holds` and `wout_mass_holds`:
    for q ≥ Q₀(A,T₀,ε) with every zero on the line and T in the window,
    the tail series converge and Σ_χ Σ_{|γ|>T} w(γ) ≤ ε (q−2) T L. -/
theorem tail_holds (H6 : Section6Inputs) :
    ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∀ ε > (0 : ℝ), ∃ Q₀ : ℕ,
    ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ZerosOnLineMod q →
      ∀ T : ℝ, InWindow A T₀ q T →
      (∀ χ ∈ nonprincipal q, Summable (fun ρ : tailZeros χ T => wR (sigma q) T ρ.1.im)) ∧
      ∑ χ ∈ nonprincipal q, Wtail q χ T ≤ ε * (((q : ℝ) - 2) * T * Lq q) := by
  intro A T₀ hA hT₀ ε hε
  have hpi := Real.pi_pos
  obtain ⟨C, hC, Q₁, hQ₁⟩ := H6.wout_sum A T₀ hA hT₀
  obtain ⟨b', hb', hcmp⟩ := w_le_Wout_holds
  -- (i) σ ≤ 1 and b'(10/π) σ ≤ (ε/2) T₀
  obtain ⟨Q₂, hQ₂⟩ := sigma_eventually_le
    (δ := min 1 (ε / 2 * T₀ / (b' * (10 / Real.pi)))) (lt_min one_pos (by positivity))
  -- (ii) log(T+3) ≤ L on the window
  obtain ⟨Q₃, hQ₃⟩ := eventually_le_of_tendsto_zero (tendsto_log_window hA (by norm_num : (0:ℝ) ≤ 3))
    (η := 1) one_pos
  -- (iii) b' C q^{1/(16ω²)} L ≤ (ε/2)(q−2) T₀
  obtain ⟨Q₄, hQ₄⟩ := eventually_le_of_tendsto_zero
    (tendsto_rpow_log_div (a := 1 / 144) (by norm_num) (by norm_num))
    (η := ε / 2 * T₀ / (b' * C + 1)) (by positivity)
  refine ⟨max (max Q₁ Q₂) (max (max Q₃ Q₄) 3), ?_⟩
  intro q _ hq hQ hZ T hT
  obtain ⟨h12, h343⟩ := le_of_max_le hQ
  obtain ⟨hqQ₁, hqQ₂⟩ := le_of_max_le h12
  obtain ⟨h34, hq3⟩ := le_of_max_le h343
  obtain ⟨hqQ₃, hqQ₄⟩ := le_of_max_le h34
  have hq3' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hK : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le hT₀ hT.1
  have hL1 : 1 ≤ Lq q := one_le_Lq hq3
  have hL : 0 < Lq q := by linarith
  have hσ0 : 0 < sigma q := sigma_pos (by omega)
  have hσle := hQ₂ q hqQ₂
  have hσ1 : sigma q ≤ 1 := hσle.trans (min_le_left _ _)
  set σ := sigma q with hσdef
  obtain ⟨hsum, hZbound⟩ := hQ₁ q hq hqQ₁ hZ T hT
  have hmass := wout_mass_holds σ T hσ0 hT0
  -- per character: summability and the comparison
  have hper : ∀ χ ∈ nonprincipal q,
      Summable (fun ρ : tailZeros χ T => wR σ T ρ.1.im) ∧
        Wtail q χ T ≤ b' * zeroSum χ (Wout σ T) := fun χ hχ =>
    Wtail_le_zeroSum (nonprincipal_ne_one hχ) hσ0 hT0 hb'.le
      (fun t ht => hcmp σ T hσ0 hσ1 hT0 t ht) (hsum χ hχ)
  refine ⟨fun χ hχ => (hper χ hχ).1, ?_⟩
  have hSW : ∑ χ ∈ nonprincipal q, Wtail q χ T
      ≤ b' * ∑ χ ∈ nonprincipal q, zeroSum χ (Wout σ T) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun χ hχ => (hper χ hχ).2
  -- log(T+3) ≤ L
  have hlog3 : Real.log (T + 3) ≤ Lq q := by
    have hwin := hQ₃ q hqQ₃
    have hTle : T ≤ Lq q ^ A := hT.2
    rw [div_le_iff₀ hL, one_mul] at hwin
    exact (Real.log_le_log (by linarith) (by linarith)).trans hwin
  -- b'(10/π) σ ≤ (ε/2) T
  have h1 : b' * (10 / Real.pi) * σ ≤ ε / 2 * T := by
    have hσle' : σ ≤ ε / 2 * T₀ / (b' * (10 / Real.pi)) := hσle.trans (min_le_right _ _)
    have hpos : 0 < b' * (10 / Real.pi) := by positivity
    calc b' * (10 / Real.pi) * σ ≤ b' * (10 / Real.pi) * (ε / 2 * T₀ / (b' * (10 / Real.pi))) :=
          mul_le_mul_of_nonneg_left hσle' hpos.le
      _ = ε / 2 * T₀ := by field_simp
      _ ≤ ε / 2 * T := by nlinarith [hT.1]
  -- b' C σ q^{1/(16ω²)} L ≤ (ε/2)(q−2) T
  have hY : (q : ℝ) ^ (1 / (16 * omega q ^ 2)) ≤ (q : ℝ) ^ (1 / 144 : ℝ) := by
    have := rpow_inv_omega_le (q := q) (by omega) (by norm_num : (0 : ℝ) < 16)
    convert this using 2
    norm_num
  have hY0 : 0 ≤ (q : ℝ) ^ (1 / (16 * omega q ^ 2)) := Real.rpow_nonneg (by positivity) _
  have h2 : b' * C * σ * (q : ℝ) ^ (1 / (16 * omega q ^ 2)) * Lq q ≤ ε / 2 * (((q : ℝ) - 2) * T) := by
    have hq4 := hQ₄ q hqQ₄
    rw [div_le_iff₀ hK] at hq4
    have hbC : 0 ≤ b' * C := mul_nonneg hb'.le hC
    calc b' * C * σ * (q : ℝ) ^ (1 / (16 * omega q ^ 2)) * Lq q
        ≤ b' * C * 1 * (q : ℝ) ^ (1 / 144 : ℝ) * Lq q := by gcongr
      _ = (b' * C) * ((q : ℝ) ^ (1 / 144 : ℝ) * Lq q) := by ring
      _ ≤ (b' * C) * (ε / 2 * T₀ / (b' * C + 1) * ((q : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_left hq4 hbC
      _ = ε / 2 * (((q : ℝ) - 2) * T₀) * (b' * C / (b' * C + 1)) := by
          field_simp
      _ ≤ ε / 2 * (((q : ℝ) - 2) * T₀) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ ≤ ε / 2 * (((q : ℝ) - 2) * T) := by
          rw [mul_one]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hT.1 hK.le
  have hZ' : ∑ χ ∈ nonprincipal q, zeroSum χ (Wout σ T)
      ≤ ((q : ℝ) - 2) * (σ / Real.pi) * (Lq q + Real.log (T + 3) + 8)
        + C * (σ * (q : ℝ) ^ (1 / (16 * omega q ^ 2)) * Lq q ^ 2) := by
    rw [hmass] at hZbound
    exact hZbound
  exact tail_arith hK.le hL1 hσ0.le hb'.le hSW hZ' hlog3 h1 h2

end ZetaGap.Paper1
