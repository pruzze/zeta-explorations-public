/-
  ZetaGap/Paper1/Assembly.lean

  The assembly of Section 7 of paper 1, fully proved over `Paper1Inputs`:

    Paper1Inputs + GRH (as `DirichletLZerosOnLine`)
      ⇒ Theorem 7.6 (`PropConclusion θ P`, for every admissible θ, P)
      ⇒ Theorem 1.1 (`Theorem11Conclusion`).

  What is proved here, by paper location:
  * Lemma 7.3 (inequality) and Corollary 7.4: the two-stage Cauchy–Schwarz
    argument (CauchySchwarz.lean) applied to the simple-zero forms of
    S₁(w), S₂(w), with λ ≥ 1/12 giving S₂(w) > 0.
  * Theorem 7.6, proof (lines 2197-2250): the numerator bound (7.3)
    (lines 2204-2212), the removal of the zeros outside [−T,T] via (7.4),
    the denominator (7.5), and the assembly (lines 2237-2249).
  * Proof of Theorem 1.1 (lines 2252-2258): the choice θ → 1/2 at P = P_θ
    (Proportion.lean).
  The ε-bookkeeping of "o(1)" is explicit: `exists_delta` chooses the
  tolerance δ for the inputs from the target ε by continuity at δ = 0.
-/
import ZetaGap.Paper1.Inputs
import ZetaGap.Paper1.Statement
import ZetaGap.Paper1.CauchySchwarz
import ZetaGap.Paper1.Proportion
import ZetaGap.Paper1.Standing

open DirichletCharacter Complex Filter Topology

namespace ZetaGap.Paper1

/-! ## The tolerance δ -/

/-- For target ε > 0 there is a tolerance δ for the inputs such that the
    assembled lower bound exceeds (C_s − ε): continuity of the assembled
    expression at δ = 0, where it equals C_s = a²/λ. -/
theorem exists_delta {ε a lam c₂ : ℝ} (hε : 0 < ε) (ha : 0 < a) (hlam : 0 < lam)
    (_hc₂ : 0 ≤ c₂) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < a ∧
      (a ^ 2 / lam - ε) * (1 + δ) ≤
        ((1 - δ) * (a - δ) ^ 2 / (lam + δ) - Real.pi * δ) / (1 + c₂ * δ) := by
  set G : ℝ → ℝ := fun δ =>
    ((1 - δ) * (a - δ) ^ 2 / (lam + δ) - Real.pi * δ) / (1 + c₂ * δ) -
      (a ^ 2 / lam - ε) * (1 + δ) with hG
  have hG0 : G 0 = ε := by
    simp only [hG, sub_zero, one_mul, mul_zero, add_zero, div_one, mul_one]
    ring
  have hcont : ContinuousAt G 0 := by
    have h1 : ContinuousAt (fun δ : ℝ => (1 - δ) * (a - δ) ^ 2 / (lam + δ)) 0 := by
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · simpa using hlam.ne'
    have h2 : ContinuousAt (fun δ : ℝ => (1 - δ) * (a - δ) ^ 2 / (lam + δ) - Real.pi * δ) 0 :=
      h1.sub (by fun_prop)
    have h3 : ContinuousAt (fun δ : ℝ =>
        ((1 - δ) * (a - δ) ^ 2 / (lam + δ) - Real.pi * δ) / (1 + c₂ * δ)) 0 := by
      apply ContinuousAt.div h2
      · fun_prop
      · simp
    exact h3.sub (by fun_prop)
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < G δ :=
    hcont.eventually_const_lt (by rw [hG0]; exact hε)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set δ := min (r / 2) (min (1 / 2) (a / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have hδr : δ ≤ r / 2 := min_le_left _ _
  have hδh : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδa : δ ≤ a / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ0, by linarith, by linarith, ?_⟩
  have := hball (y := δ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; linarith)
  simp only [hG] at this
  linarith

/-! ## The numerator: Lemma 2.3(c) and the zeros outside [−T,T] (lines 2204-2212) -/

variable {q : ℕ} [NeZero q]

/-- Per character: Σ_{ρ simple} w(γ) ≤ B · N_s(T,χ) + Σ_{|γ|>T} w(γ) when
    0 ≤ w ≤ B on ℝ (the inequality (7.3) in the form "a simple zero with
    |γ| ≤ T has w(γ) ≤ 1 + c₂σ", lines 2204-2212). -/
theorem Wsimple_le_split {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (σ T B : ℝ)
    (hw0 : ∀ t : ℝ, 0 ≤ wR σ T t) (hwB : ∀ t : ℝ, wR σ T t ≤ B)
    (hs : Summable (fun ρ : simpleZeros χ => wR σ T ρ.1.im))
    (ht : Summable (fun ρ : tailZeros χ T => wR σ T ρ.1.im)) :
    ∑' ρ : simpleZeros χ, wR σ T ρ.1.im
      ≤ B * (Ns χ T : ℝ) + ∑' ρ : tailZeros χ T, wR σ T ρ.1.im := by
  classical
  set f : ℂ → ℝ := fun ρ => wR σ T ρ.im with hf
  set g : ℂ → ℝ := (simpleZeros χ).indicator f with hg
  have hB0 : 0 ≤ B := (hw0 0).trans (hwB 0)
  have hg0 : ∀ ρ, 0 ≤ g ρ := fun ρ => Set.indicator_nonneg (fun ρ _ => hw0 ρ.im) ρ
  have hgB : ∀ ρ, g ρ ≤ B := fun ρ => by
    by_cases hρ : ρ ∈ simpleZeros χ
    · rw [hg, Set.indicator_of_mem hρ]; exact hwB _
    · rw [hg, Set.indicator_of_notMem hρ]; exact hB0
  have hgs : Summable g := by
    rw [hg, ← summable_subtype_iff_indicator]
    exact hs
  -- the finite set of simple zeros with |γ| ≤ T
  set s : Set ℂ := simpleZerosUpTo χ T with hsdef
  have hsfin : s.Finite := (zerosUpTo_finite hχ T).subset fun ρ hρ => hρ.1
  have hsplit := hgs.tsum_subtype_add_tsum_subtype_compl s
  have hleft : ∑' ρ : s, g ρ ≤ B * (Ns χ T : ℝ) := by
    rw [tsum_subtype s g]
    rw [tsum_eq_sum (s := hsfin.toFinset) (fun ρ hρ => by
      rw [Set.Finite.mem_toFinset] at hρ
      exact Set.indicator_of_notMem hρ _)]
    calc ∑ ρ ∈ hsfin.toFinset, s.indicator g ρ ≤ ∑ _ρ ∈ hsfin.toFinset, B := by
          apply Finset.sum_le_sum
          intro ρ hρ
          rw [Set.Finite.mem_toFinset] at hρ
          rw [Set.indicator_of_mem hρ]
          exact hgB ρ
      _ = hsfin.toFinset.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = B * (Ns χ T : ℝ) := by
          unfold Ns
          rw [Set.ncard_eq_toFinset_card s hsfin]
          ring
  have hright : ∑' ρ : (sᶜ : Set ℂ), g ρ ≤ ∑' ρ : tailZeros χ T, wR σ T ρ.1.im := by
    have hts : Summable ((tailZeros χ T).indicator f) := by
      rw [← summable_subtype_iff_indicator]
      exact ht
    rw [tsum_subtype (sᶜ) g]
    have htail : ∑' ρ : tailZeros χ T, wR σ T ρ.1.im = ∑' ρ : ℂ, (tailZeros χ T).indicator f ρ :=
      tsum_subtype (tailZeros χ T) f
    rw [htail]
    apply Summable.tsum_le_tsum _ _ hts
    · intro ρ
      by_cases h1 : ρ ∈ (sᶜ : Set ℂ)
      · rw [Set.indicator_of_mem h1]
        by_cases h2 : ρ ∈ simpleZeros χ
        · have h3 : ρ ∈ tailZeros χ T := by
            refine ⟨h2.1, ?_⟩
            by_contra hle
            push Not at hle
            exact h1 ⟨⟨h2.1, hle⟩, h2.2⟩
          rw [hg, Set.indicator_of_mem h2, Set.indicator_of_mem h3]
        · rw [hg, Set.indicator_of_notMem h2]
          exact Set.indicator_nonneg (fun ρ _ => hw0 ρ.im) ρ
      · rw [Set.indicator_of_notMem h1]
        exact Set.indicator_nonneg (fun ρ _ => hw0 ρ.im) ρ
    · rw [← summable_subtype_iff_indicator]
      exact hgs.subtype _
  have htot : ∑' ρ : simpleZeros χ, wR σ T ρ.1.im = ∑' ρ : ℂ, g ρ := tsum_subtype _ f
  rw [htot, ← hsplit]
  linarith

/-! ## The endgame arithmetic (lines 2237-2249) -/

/-- The assembly of Theorem 7.6 as an inequality between real numbers: given
    the Cauchy–Schwarz bound ‖S₁‖² ≤ W·S₂, the moment bounds for S₁ and S₂,
    the numerator splitting W ≤ (1 + c₂σ) sumN_s + ΣW_tail, the tail and
    denominator bounds, and the bound on 𝔪(w), conclude
    (C_s − ε) sumN ≤ sumN_s, provided δ was chosen by `exists_delta`. -/
theorem endgame {ε a lam c₂ δ σ K T L m W S₂ S₁n sumN sumNs Wt : ℝ}
    (hK : 0 < K) (hT : 0 < T) (hL : 0 < L) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδa : δ < a)
    (hlam : 0 < lam) (hc₂ : 0 ≤ c₂) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ)
    (hkey : (a ^ 2 / lam - ε) * (1 + δ) ≤
      ((1 - δ) * (a - δ) ^ 2 / (lam + δ) - Real.pi * δ) / (1 + c₂ * δ))
    (hm : (1 - δ) * (T / Real.pi) ≤ m)
    (hS1 : K * m * L ^ 2 * (a - δ) ≤ S₁n)
    (hS2 : S₂ ≤ K * m * L ^ 3 * (lam + δ))
    (hW0 : 0 ≤ W)
    (hCS : S₁n ^ 2 ≤ W * S₂)
    (hW : W ≤ (1 + c₂ * σ) * sumNs + Wt) (hWt : Wt ≤ δ * (K * T * L))
    (hN : sumN ≤ (1 + δ) * (K * (T / Real.pi) * L)) (hN0 : 0 ≤ sumN) (hNs0 : 0 ≤ sumNs) :
    (a ^ 2 / lam - ε) * sumN ≤ sumNs := by
  have hpi := Real.pi_pos
  have hm0 : 0 < m := lt_of_lt_of_le (mul_pos (by linarith) (div_pos hT hpi)) hm
  have haδ : 0 < a - δ := by linarith
  have hS1pos : 0 < S₁n :=
    lt_of_lt_of_le (mul_pos (mul_pos (mul_pos hK hm0) (pow_pos hL 2)) haδ) hS1
  have hS2pos : 0 < S₂ := by
    by_contra hle
    push Not at hle
    have : W * S₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hW0 hle
    nlinarith
  set X := K * (T / Real.pi) * L with hX
  have hX0 : 0 < X := by positivity
  have hXpi : X * Real.pi = K * T * L := by rw [hX]; field_simp
  -- W ≥ K m L (a−δ)²/(lam+δ)
  have hWlow : K * m * L * (a - δ) ^ 2 / (lam + δ) ≤ W := by
    have h1 : S₁n ^ 2 / S₂ ≤ W := by rw [div_le_iff₀ hS2pos]; exact hCS
    have h2 : (K * m * L ^ 2 * (a - δ)) ^ 2 / (K * m * L ^ 3 * (lam + δ)) ≤ S₁n ^ 2 / S₂ := by
      apply div_le_div₀ (sq_nonneg _) _ hS2pos hS2
      exact pow_le_pow_left₀ (mul_pos (mul_pos (mul_pos hK hm0) (pow_pos hL 2)) haδ).le hS1 2
    have h3 : (K * m * L ^ 2 * (a - δ)) ^ 2 / (K * m * L ^ 3 * (lam + δ))
        = K * m * L * (a - δ) ^ 2 / (lam + δ) := by
      field_simp
    linarith
  -- the bracket
  set bracket := (1 - δ) * (a - δ) ^ 2 / (lam + δ) - Real.pi * δ with hbr
  have hbr_le : X * bracket ≤ (1 + c₂ * σ) * sumNs := by
    have h1 : X * ((1 - δ) * (a - δ) ^ 2 / (lam + δ)) ≤ K * m * L * (a - δ) ^ 2 / (lam + δ) := by
      have hcoef : 0 ≤ K * L * (a - δ) ^ 2 / (lam + δ) := by positivity
      calc X * ((1 - δ) * (a - δ) ^ 2 / (lam + δ))
          = ((1 - δ) * (T / Real.pi)) * (K * L * (a - δ) ^ 2 / (lam + δ)) := by
            rw [hX]; ring
        _ ≤ m * (K * L * (a - δ) ^ 2 / (lam + δ)) := by gcongr
        _ = K * m * L * (a - δ) ^ 2 / (lam + δ) := by ring
    have h2 : X * (Real.pi * δ) = δ * (K * T * L) := by rw [← hXpi]; ring
    calc X * bracket = X * ((1 - δ) * (a - δ) ^ 2 / (lam + δ)) - X * (Real.pi * δ) := by
          rw [hbr]; ring
      _ ≤ W - Wt := by linarith
      _ ≤ (1 + c₂ * σ) * sumNs := by linarith
  -- conclude
  by_cases hsign : a ^ 2 / lam - ε ≤ 0
  · calc (a ^ 2 / lam - ε) * sumN ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsign hN0
      _ ≤ sumNs := hNs0
  · push Not at hsign
    have hpos1 : 0 < 1 + c₂ * σ := by positivity
    have hpos2 : 0 < 1 + c₂ * δ := by positivity
    have hle12 : 1 + c₂ * σ ≤ 1 + c₂ * δ := by nlinarith
    -- bracket/(1+c₂δ) ≥ (Cs − ε)(1+δ) > 0, so bracket > 0
    have hbr_pos : 0 < bracket := by
      have : 0 < (a ^ 2 / lam - ε) * (1 + δ) := by positivity
      have h2 : 0 < bracket / (1 + c₂ * δ) := lt_of_lt_of_le this hkey
      exact (div_pos_iff_of_pos_right hpos2).mp h2
    have hNs_ge : X * (bracket / (1 + c₂ * δ)) ≤ sumNs := by
      have h1 : X * bracket / (1 + c₂ * σ) ≤ sumNs := by
        rw [div_le_iff₀ hpos1]; linarith
      have h2 : X * bracket / (1 + c₂ * δ) ≤ X * bracket / (1 + c₂ * σ) :=
        div_le_div_of_nonneg_left (by positivity) hpos1 hle12
      rw [mul_div_assoc] at h2
      linarith
    calc (a ^ 2 / lam - ε) * sumN ≤ (a ^ 2 / lam - ε) * ((1 + δ) * X) := by gcongr
      _ = X * ((a ^ 2 / lam - ε) * (1 + δ)) := by ring
      _ ≤ X * (bracket / (1 + c₂ * δ)) := by gcongr
      _ ≤ sumNs := hNs_ge

/-! ## Theorem 7.6 from the inputs -/

/-- Membership in `nonprincipal q` is χ ≠ 1. -/
theorem ne_one_of_mem_nonprincipal {χ : DirichletCharacter ℂ q} (h : χ ∈ nonprincipal q) :
    χ ≠ 1 := by
  simpa [nonprincipal] using h

/-- **Theorem 7.6** (lines 2187-2195) from `Paper1Inputs` and the hypothesis
    `DirichletLZerosOnLine`, for every θ ∈ (0,1/2) and admissible P.
    The proof follows lines 2197-2250; the case 1/2 + θ∫P = 0 (C_s = 0) is
    trivial and is treated first. -/
theorem propConclusion_of_inputs (H : Paper1Inputs) (hG : DirichletLZerosOnLine)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) {P : Polynomial ℝ} (hP : AdmissibleP P) :
    PropConclusion θ P := by
  intro A T₀ hA hT₀ ε hε
  have hpi := Real.pi_pos
  obtain ⟨c₂, hc₂0, hc₂⟩ := H.weight_le
  obtain ⟨C, hC0, hCmw⟩ := H.mw_asymp
  set a : ℝ := 1 / 2 + θ * intP P with ha
  have hlam := lam_pos hθ0 P
  have hCs : Cs θ P = a ^ 2 / lam θ P := rfl
  by_cases ha0 : a = 0
  · have hCs0 : Cs θ P = 0 := by rw [hCs, ha0]; simp
    refine ⟨0, fun q _ hq _ T _ =>
      ⟨fun χ hχ => zerosUpTo_finite (ne_one_of_mem_nonprincipal hχ) T, ?_⟩⟩
    rw [hCs0]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  · have habs : 0 < |a| := abs_pos.mpr ha0
    obtain ⟨δ, hδ0, hδ1, hδa, hkey⟩ := exists_delta hε habs hlam hc₂0
    obtain ⟨Q₁, hQ₁⟩ := H.moments θ hθ0 hθ1 P hP A T₀ hA hT₀ δ hδ0
    obtain ⟨Q₂, hQ₂⟩ := hCmw A T₀ hA hT₀
    obtain ⟨Q₃, hQ₃⟩ := H.tail A T₀ hA hT₀ δ hδ0
    obtain ⟨Q₄, hQ₄⟩ := H.count_upper A T₀ hA hT₀ δ hδ0
    set δσ : ℝ := min 1 (min δ (δ / (C * (1 + 1 / T₀) + 1))) with hδσ
    have hδσ0 : 0 < δσ := lt_min one_pos (lt_min hδ0 (div_pos hδ0 (by positivity)))
    obtain ⟨Q₅, hQ₅⟩ := sigma_eventually_le hδσ0
    refine ⟨max (max Q₁ Q₂) (max (max Q₃ Q₄) (max Q₅ 3)), ?_⟩
    intro q _ hq hQ T hT
    have hqQ₁ : Q₁ ≤ q := le_trans (le_max_of_le_left (le_max_left _ _)) hQ
    have hqQ₂ : Q₂ ≤ q := le_trans (le_max_of_le_left (le_max_right _ _)) hQ
    have hqQ₃ : Q₃ ≤ q := le_trans (le_max_of_le_right (le_max_of_le_left (le_max_left _ _))) hQ
    have hqQ₄ : Q₄ ≤ q := le_trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) hQ
    have hqQ₅ : Q₅ ≤ q := le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hQ
    have hq3 : 3 ≤ q := le_trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hQ
    -- positivity of the basic quantities
    have hK : (0 : ℝ) < (q : ℝ) - 2 := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq3
      linarith
    have hT0 : 0 < T := lt_of_lt_of_le hT₀ hT.1
    have hL : 0 < Lq q := Lq_pos (by omega)
    have hσ0 : 0 < sigma q := sigma_pos (by omega)
    have hσδσ : sigma q ≤ δσ := hQ₅ q hqQ₅
    have hσ1 : sigma q ≤ 1 := hσδσ.trans (min_le_left _ _)
    have hσδ : sigma q ≤ δ := hσδσ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hσC : sigma q ≤ δ / (C * (1 + 1 / T₀) + 1) :=
      hσδσ.trans ((min_le_right _ _).trans (min_le_right _ _))
    -- 𝔪(w) ≥ (1 − δ) T/π  (Lemma 2.3(d))
    have hmw := hQ₂ q hq hqQ₂ T hT
    have hm_low : (1 - δ) * (T / Real.pi) ≤ mw (sigma q) T := by
      have h1 : C * (sigma q + sigma q / T) ≤ δ := by
        have h2 : sigma q / T ≤ sigma q / T₀ := div_le_div_of_nonneg_left hσ0.le hT₀ hT.1
        have h3 : sigma q + sigma q / T ≤ sigma q * (1 + 1 / T₀) := by
          rw [mul_add, mul_one, mul_one_div]; linarith
        have h4 : (C * (1 + 1 / T₀) + 1) * sigma q ≤ δ := by
          rw [← le_div_iff₀' (by positivity)]; exact hσC
        calc C * (sigma q + sigma q / T) ≤ C * (sigma q * (1 + 1 / T₀)) := by gcongr
          _ = (C * (1 + 1 / T₀)) * sigma q := by ring
          _ ≤ (C * (1 + 1 / T₀) + 1) * sigma q := by nlinarith
          _ ≤ δ := h4
      have h5 := (abs_le.mp hmw).1
      have h6 : C * (sigma q + sigma q / T) * (T / Real.pi) ≤ δ * (T / Real.pi) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith
    -- the three forms of the hypothesis (GRHBridge.lean)
    have hZ : ZerosOnLineMod q := zerosOnLineMod_of_grh hG q
    have hNV : ∀ (K : ℕ) [NeZero K], 1 < K → (K : ℝ) ≤ (q : ℝ) ^ θ →
        NonvanishingRightOfHalfPrimitive K :=
      fun K _ hK1 _ => nonvanishingRightOfHalfPrimitive_of_grh hG K hK1
    have hRH := riemannHypothesisStrip_of_grh hG
    obtain ⟨hM1, hM2⟩ := hQ₁ q hq hqQ₁ hNV hRH T hT
    have hsf := fun χ (hχ : χ ∈ nonprincipal q) => H.simple_form q hq hZ θ P T χ hχ
    -- the weight on ℝ (Lemma 2.3(a),(c))
    have hw0 : ∀ t : ℝ, 0 ≤ wR (sigma q) T t := fun t => (H.weight_pos _ _ hσ0 hσ1 hT0 t).le
    have hwB : ∀ t : ℝ, wR (sigma q) T t ≤ 1 + c₂ * sigma q := fun t => hc₂ _ _ hσ0 hσ1 hT0 t
    -- S₁(w), S₂(w) in simple-zero form (Lemma 7.3)
    have hS1eq : ∑ χ ∈ nonprincipal q, S1 θ P q χ T
        = ∑ χ ∈ nonprincipal q, S1simple θ P q χ T :=
      Finset.sum_congr rfl fun χ hχ => (hsf χ hχ).2.2.2.1
    have hS2eq : ∑ χ ∈ nonprincipal q, S2 θ P q χ T
        = ((∑ χ ∈ nonprincipal q, S2simple θ P q χ T : ℝ) : ℂ) := by
      rw [Finset.sum_congr rfl fun χ hχ => (hsf χ hχ).2.2.2.2]
      push_cast
      rfl
    -- Cauchy–Schwarz (Lemma 7.3), per character and summed
    have hCSχ : ∀ χ ∈ nonprincipal q,
        ‖S1simple θ P q χ T‖ ^ 2 ≤ Wsimple q χ T * S2simple θ P q χ T := by
      intro χ hχ
      obtain ⟨h1, h2, h3, -, -⟩ := hsf χ hχ
      exact norm_tsum_mul_sq_le (fun ρ : simpleZeros χ => wR (sigma q) T ρ.1.im)
        (fun ρ => hw0 _) (fun ρ => LpM θ P q χ ρ) h1 h3 h2
    have hCS : ‖∑ χ ∈ nonprincipal q, S1simple θ P q χ T‖ ^ 2
        ≤ (∑ χ ∈ nonprincipal q, Wsimple q χ T) * ∑ χ ∈ nonprincipal q, S2simple θ P q χ T :=
      norm_sum_sq_le_of_sq_le _ _ _ _ (fun χ _ => tsum_nonneg fun ρ => hw0 _)
        (fun χ _ => tsum_nonneg fun ρ => mul_nonneg (hw0 _) (sq_nonneg _)) hCSχ
    -- the moment bounds (Theorem 7.2) in real form
    set K : ℝ := (q : ℝ) - 2 with hKdef
    set m : ℝ := mw (sigma q) T with hmdef
    set L : ℝ := Lq q with hLdef
    have hm0 : 0 < m := lt_of_lt_of_le (mul_pos (by linarith) (div_pos hT0 hpi)) hm_low
    rw [← ha] at hM1
    have hS1low : K * m * L ^ 2 * (|a| - δ) ≤ ‖∑ χ ∈ nonprincipal q, S1simple θ P q χ T‖ := by
      rw [← hS1eq]
      have hy : ‖((K * m * L ^ 2 * a : ℝ) : ℂ)‖ = K * m * L ^ 2 * |a| := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_pos (mul_pos hK hm0) (pow_pos hL 2)).le]
      have h1 := abs_norm_sub_norm_le (∑ χ ∈ nonprincipal q, S1 θ P q χ T)
        ((K * m * L ^ 2 * a : ℝ) : ℂ)
      rw [hy] at h1
      have h2 := (abs_le.mp h1).1
      linarith
    have hS2up : ∑ χ ∈ nonprincipal q, S2simple θ P q χ T ≤ K * m * L ^ 3 * (lam θ P + δ) := by
      have h := hM2
      rw [hS2eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
      have := (abs_le.mp h).2
      linarith
    -- the numerator splitting (7.3) and the tail (7.4)
    obtain ⟨htsum, hWt⟩ := hQ₃ q hq hqQ₃ hZ T hT
    have hWle : ∑ χ ∈ nonprincipal q, Wsimple q χ T
        ≤ (1 + c₂ * sigma q) * ∑ χ ∈ nonprincipal q, (Ns χ T : ℝ)
          + ∑ χ ∈ nonprincipal q, Wtail q χ T := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro χ hχ
      exact Wsimple_le_split (ne_one_of_mem_nonprincipal hχ) _ _ _ hw0 hwB
        (hsf χ hχ).2.2.1 (htsum χ hχ)
    -- the denominator (7.5)
    have hN := hQ₄ q hq hqQ₄ hZ T hT
    refine ⟨fun χ hχ => zerosUpTo_finite (ne_one_of_mem_nonprincipal hχ) T, ?_⟩
    rw [hCs, ← sq_abs a]
    exact endgame hK hT0 hL hδ0 hδ1 hδa hlam hc₂0 hσ0.le hσδ hkey hm_low hS1low hS2up
      (Finset.sum_nonneg fun χ _ => tsum_nonneg fun ρ => hw0 _) hCS hWle hWt hN
      (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

/-! ## Theorem 1.1 from Theorem 7.6 (lines 2252-2258) -/

/-- "C_s(θ,P_θ) is a continuous function of θ with value 19/27 at θ = 1/2
    (Lemma 7.5). Given η > 0, choose θ < 1/2 with C_s(θ,P_θ) > 19/27 − η and
    apply Theorem 7.6 for q ≥ q₀(η,A,T₀)." -/
theorem theorem11Conclusion_of_prop
    (h : ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∀ P : Polynomial ℝ, AdmissibleP P → PropConclusion θ P) :
    Theorem11Conclusion := by
  intro A T₀ hA hT₀ ε hε
  obtain ⟨θ, hθ0, hθ1, hCs⟩ := exists_theta_Cs_ge (η := ε / 2) (by linarith)
  obtain ⟨Q₀, hQ₀⟩ := h θ hθ0 hθ1 (Ptheta θ) (Ptheta_admissible θ) A T₀ hA hT₀ (ε / 2) (by linarith)
  refine ⟨Q₀, fun q _ hq hQ T hT => ?_⟩
  obtain ⟨hfin, hineq⟩ := hQ₀ q hq hQ T hT
  refine ⟨hfin, le_trans ?_ hineq⟩
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => by positivity)
  linarith

/-- **Theorem 1.1 from the inputs**: `Paper1Inputs` implies `Theorem11`
    (GRH ⇒ the conclusion of Theorem 1.1). -/
theorem theorem11_of_inputs (H : Paper1Inputs) : Theorem11 :=
  fun hG => theorem11Conclusion_of_prop fun _θ hθ0 hθ1 _P hP =>
    propConclusion_of_inputs H hG hθ0 hθ1 hP

end ZetaGap.Paper1
