/-
  ZetaGap/Paper1/Section6Proofs.lean -- the two fields of `Section6Inputs`
  as theorems (Corollary 6.3(a), (b), first clauses, lines 1969-1978, under
  `ZerosOnLineMod q`), from `ExplicitFormulaInputs` (Proposition 6.1), and
  the assembly `theorem11_of_rest6 : ExplicitFormulaInputs → Paper1InputsRest
  → Theorem11`.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  The proof follows lines 1983-2024 with the constants made explicit:
  (H), (H') for W_in and W_out (Smoothed.lean, SmoothedFourier.lean), the
  family average with its error term (FamilyAverage.lean, in place of
  Proposition 6.2), Lemma 5.2(c) (EllBound.lean), the main-term estimates
  (MainTermBounds.lean), and here the standing-assumption identities
  σ²L = ω², e^{1/(4σ²)} = q^{1/(4ω²)}, σ^{-4} ≤ L²/81 (lines 349-353) and
  the final arithmetic. The constants: C = 58 + 2/T₀ in (a), C = 3 in (b);
  q₀ is the threshold σ(q) ≤ 1/2 (a), resp. σ(q) ≤ 1/4 (b), with q ≥ 3.
-/
import ZetaGap.Paper1.FamilyAverage
import ZetaGap.Paper1.MainTermBounds
import ZetaGap.Paper1.SmoothedFourier
import ZetaGap.Paper1.Section6Inputs
import ZetaGap.Paper1.Rest

open DirichletCharacter Complex MeasureTheory Finset

namespace ZetaGap.Paper1

/-! ## Closure of the weight class under positive real multiples -/

theorem entireEvenReal_const_mul {F : ℂ → ℂ} (c : ℝ) (hF : EntireEvenReal F) :
    EntireEvenReal (fun z => (c : ℂ) * F z) := by
  obtain ⟨hd, he, hr⟩ := hF
  refine ⟨hd.const_mul _, fun z => by simp only [he], fun t => ?_⟩
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hr t]
  ring

theorem condH_const_mul {F : ℂ → ℂ} {c : ℝ} (hc : 0 < c) (hH : CondH F) :
    CondH (fun z => (c : ℂ) * F z) := by
  obtain ⟨h, cw, X, σ₁, hh, hcw, hX, hσ0, hσ1, hb⟩ := hH
  refine ⟨h, c * cw, X, σ₁, hh, by positivity, hX, hσ0, hσ1, fun x y hy => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have := hb x y hy
  calc c * ‖F (x + y * I)‖
      ≤ c * (cw * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left this hc.le
    _ = c * cw * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2) := by ring

/-! ## The standing assumptions: σ²L = ω², e^{c/σ²} = q^{c/ω²} (lines 349-353) -/

theorem sigma_sq_mul_Lq {q : ℕ} (hq : 2 ≤ q) : sigma q ^ 2 * Lq q = omega q ^ 2 := by
  unfold sigma
  have hL : 0 < Lq q := Lq_pos hq
  have h1 : (Lq q ^ (-(1 / 2 : ℝ))) ^ 2 = (Lq q)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
    exact Real.rpow_neg_one _
  rw [mul_pow, h1]
  field_simp

theorem sigma_sq_eq {q : ℕ} (hq : 2 ≤ q) : sigma q ^ 2 = omega q ^ 2 / Lq q := by
  have hL : 0 < Lq q := Lq_pos hq
  rw [← sigma_sq_mul_Lq hq]
  field_simp

/-- e^{1/(c σ²)} = q^{1/(c ω²)} (line 353). -/
theorem exp_inv_sigma_sq {q : ℕ} (hq : 2 ≤ q) {c : ℝ} (hc : c ≠ 0) :
    Real.exp (1 / (c * sigma q ^ 2)) = (q : ℝ) ^ (1 / (c * omega q ^ 2)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 0 < Lq q := Lq_pos hq
  have hω : 0 < omega q := omega_pos q
  rw [Real.rpow_def_of_pos hq0]
  congr 1
  rw [sigma_sq_eq hq]
  have hLq : Real.log q = Lq q := rfl
  rw [hLq]
  field_simp

/-- σ^{-4} ≤ L²/81 (ω ≥ 3). -/
theorem inv_sigma_pow_four_le {q : ℕ} (hq : 2 ≤ q) : 1 / sigma q ^ 4 ≤ Lq q ^ 2 / 81 := by
  have hL : 0 < Lq q := Lq_pos hq
  have hω := three_le_omega q
  have hσ : 0 < sigma q := sigma_pos hq
  have h4 : sigma q ^ 4 = (sigma q ^ 2) ^ 2 := by ring
  rw [h4, sigma_sq_eq hq, div_pow, one_div, inv_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h9 : 9 ≤ omega q ^ 2 := by nlinarith
  have h81 : (9 : ℝ) ^ 2 ≤ (omega q ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h9 2
  norm_num at h81
  nlinarith [sq_nonneg (Lq q)]

theorem one_le_rpow_q {q : ℕ} (hq : 1 ≤ q) {e : ℝ} (he : 0 ≤ e) : 1 ≤ (q : ℝ) ^ e :=
  Real.one_le_rpow (by exact_mod_cast hq) he

/-! ## 𝔪(W_in) ≥ T/π -/

theorem mWin_ge {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 0 < T) :
    T / Real.pi ≤ mWin σ T (deltaSigma σ) := by
  have hδ0 : 0 < deltaSigma σ := deltaSigma_pos hσ0 hσ1
  have hmass0 : 0 < gaussMass σ (deltaSigma σ) := gaussMass_pos hσ0 hδ0
  have hmass1 : gaussMass σ (deltaSigma σ) ≤ 1 := gaussMass_le_one hσ0 hδ0.le
  have hπ := Real.pi_pos
  rw [mWin_eq hσ0 (by linarith), div_le_div_iff₀ hπ (by positivity)]
  calc T * (Real.pi * gaussMass σ (deltaSigma σ)) ≤ T * (Real.pi * 1) := by gcongr
    _ = T * Real.pi := by ring
    _ ≤ (T + deltaSigma σ) * Real.pi := by nlinarith

/-! ## Σ_{χ≠χ₀} of a constant -/

theorem sum_nonprincipal_const {q : ℕ} [NeZero q] (hq : q.Prime) (x : ℝ) :
    ∑ _χ ∈ nonprincipal q, x = ((q : ℝ) - 2) * x := by
  rw [Finset.sum_const, card_nonprincipal hq, nsmul_eq_mul, Nat.cast_sub hq.two_le]
  push_cast; ring

/-! ## Corollary 6.3(a), first clause: the field `win_sum` -/

theorem win_sum_holds (HEF : ExplicitFormulaInputs) :
    ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∃ C : ℝ, 0 ≤ C ∧ ∃ Q₀ : ℕ,
    ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ZerosOnLineMod q →
      ∀ T : ℝ, InWindow A T₀ q T →
        (∀ χ ∈ nonprincipal q, Summable (fun ρ : zerosStrip χ =>
            (mult χ ρ : ℝ) * Win (sigma q) T (deltaSigma (sigma q)) ρ.1.im)) ∧
        |(∑ χ ∈ nonprincipal q, zeroSum χ (Win (sigma q) T (deltaSigma (sigma q))))
            - ((q : ℝ) - 2) * mWin (sigma q) T (deltaSigma (sigma q)) * Lq q|
          ≤ C * (((q : ℝ) - 2) * mWin (sigma q) T (deltaSigma (sigma q)) * Real.log (T + 2)
              + (1 + T) * (q : ℝ) ^ (1 / (4 * omega q ^ 2)) * Lq q ^ 2) := by
  intro A T₀ hA hT₀
  obtain ⟨Q₁, hQ₁⟩ := sigma_eventually_le (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨58 + 2 / T₀, by positivity, max Q₁ 3, ?_⟩
  intro q _ hq hQ hon T hT
  have hq3 : 3 ≤ q := le_of_max_le_right hQ
  have hq2 : 2 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hσ1 : sigma q ≤ 1 / 2 := hQ₁ q (le_of_max_le_left hQ)
  have hL1 : 1 ≤ Lq q := one_le_Lq hq3
  have hT0 : 0 < T := lt_of_lt_of_le hT₀ hT.1
  have hπ := Real.pi_pos
  have hπ2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
  -- abbreviations
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = sigma q := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact sigma_pos hq2
  rw [← hσ] at hσ1 ⊢
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = deltaSigma σ := ⟨_, rfl⟩
  rw [← hδ]
  have hδ0 : 0 < δ := by rw [hδ]; exact deltaSigma_pos hσ0 (by linarith)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact deltaSigma_le_one hσ0 (by linarith)
  have hmass0 : 0 < gaussMass σ δ := gaussMass_pos hσ0 hδ0
  have hmass : 1 / 2 ≤ gaussMass σ δ := by
    have h1 := one_sub_gaussMass_le hσ0 hδ0.le
    rw [hδ, exp_neg_deltaSigma_sq hσ0 (by linarith), ← hδ] at h1
    linarith
  -- the weight and its entire extension
  have hFE : EntireEvenReal
      (fun z => (((gaussMass σ δ)⁻¹ : ℝ) : ℂ) * smoothC σ (-(T + δ)) (T + δ) z) :=
    entireEvenReal_const_mul _ (entireEvenReal_smoothC_symm hσ0 (T + δ))
  have hFH : CondH (fun z => (((gaussMass σ δ)⁻¹ : ℝ) : ℂ) * smoothC σ (-(T + δ)) (T + δ) z) :=
    condH_const_mul (inv_pos.mpr hmass0) (condH_smoothC hσ0 (by linarith) (by linarith))
  have hw : ∀ t : ℝ, (((gaussMass σ δ)⁻¹ : ℝ) : ℂ) * smoothC σ (-(T + δ)) (T + δ) t
      = ((Win σ T δ t : ℝ) : ℂ) := by
    intro t
    rw [smoothC_ofReal, Win_eq_smooth, div_eq_inv_mul]
    push_cast; ring
  -- (H'): β = 2(T+1)/π, σ₂ = σ
  have hfour : ∀ u : ℝ, ‖fourierHat (fun z => (((gaussMass σ δ)⁻¹ : ℝ) : ℂ) *
      smoothC σ (-(T + δ)) (T + δ) z) u‖
        ≤ (2 * (T + 1) / Real.pi) * Real.exp (-(σ ^ 2 * u ^ 2 / 4)) := by
    intro u
    rw [fourierHat_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hmass0)]
    have h1 := norm_fourierHat_smoothC_le hσ0 (a := -(T + δ)) (b := T + δ) (by linarith) u
    have hinv : (gaussMass σ δ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hmass0 (by norm_num)]; linarith
    have hE := Real.exp_pos (-(σ ^ 2 * u ^ 2 / 4))
    calc (gaussMass σ δ)⁻¹ * ‖fourierHat (smoothC σ (-(T + δ)) (T + δ)) u‖
        ≤ 2 * ((2 * Real.pi)⁻¹ * (T + δ - -(T + δ)) * Real.exp (-(σ ^ 2 * u ^ 2 / 4))) :=
          mul_le_mul hinv h1 (norm_nonneg _) (by norm_num)
      _ = (2 * (T + δ) / Real.pi) * Real.exp (-(σ ^ 2 * u ^ 2 / 4)) := by field_simp; ring
      _ ≤ (2 * (T + 1) / Real.pi) * Real.exp (-(σ ^ 2 * u ^ 2 / 4)) := by gcongr
  have hsL : 9 ≤ σ ^ 2 * Lq q := by
    rw [hσ, sigma_sq_mul_Lq hq2]
    have := three_le_omega q
    nlinarith
  obtain ⟨hsum, hfam⟩ := family_explicit_formula HEF hq hon hFE hFH hw (β := 2 * (T + 1) / Real.pi)
    (by positivity) hσ0 (by linarith) hsL hfour
  refine ⟨hsum, ?_⟩
  -- the main term for each character
  have hWint : Integrable (Win σ T δ) := by rw [hδ]; exact integrable_Win hσ0 (by linarith) hT0
  have hlogW : Integrable (fun t => Real.log (|t| + 2) * Win σ T δ t) := by
    rw [hδ]; exact integrable_log_mul_Win hσ0 (by linarith) hT0
  have hW0 : ∀ t, 0 ≤ Win σ T δ t := Win_nonneg hσ0 hT0.le hδ0.le
  have hmain : ∀ χ ∈ nonprincipal q,
      |(2 * Real.pi)⁻¹ * (∫ t : ℝ, ellHalf (kappa χ) q t * Win σ T δ t) - Lq q * mWin σ T δ|
        ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, (Real.log (|t| + 2) + 6) * Win σ T δ t := by
    intro χ _
    exact main_term_bound (q := q) hq1 (kappa_le_one χ) hW0 hWint hlogW
  have hR : (2 * Real.pi)⁻¹ * ∫ t : ℝ, (Real.log (|t| + 2) + 6) * Win σ T δ t
      ≤ (14 + 2 / T₀) * mWin σ T δ * Real.log (T + 2) := by
    have h1 := Win_main_bound hσ0 hσ1 hT0
    rw [← hδ] at h1
    have hm : T / Real.pi ≤ mWin σ T δ := by rw [hδ]; exact mWin_ge hσ0 (by linarith) hT0
    have hlam : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    have hmdef : mWin σ T δ = (2 * Real.pi)⁻¹ * ∫ t : ℝ, Win σ T δ t := rfl
    have h2 : (2 * Real.pi)⁻¹ * ∫ t : ℝ, (Real.log (|t| + 2) + 6) * Win σ T δ t
        ≤ (2 * Real.pi)⁻¹ * (14 * Real.log (T + 2) * (∫ t, Win σ T δ t) + 4 * Real.log (T + 2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (2 * Real.pi)⁻¹ * (14 * Real.log (T + 2) * (∫ t, Win σ T δ t) + 4 * Real.log (T + 2))
        = 14 * mWin σ T δ * Real.log (T + 2) + (2 / Real.pi) * Real.log (T + 2) := by
      rw [hmdef]; field_simp; ring
    have h4 : (2 / Real.pi) * Real.log (T + 2) ≤ (2 / T₀) * mWin σ T δ * Real.log (T + 2) := by
      have : 2 / Real.pi ≤ (2 / T₀) * mWin σ T δ := by
        rw [div_le_iff₀ hπ]
        have : T₀ / Real.pi ≤ mWin σ T δ := le_trans (by gcongr; exact hT.1) hm
        rw [div_le_iff₀ hπ] at this
        calc 2 = (2 / T₀) * T₀ := by field_simp
          _ ≤ (2 / T₀) * (mWin σ T δ * Real.pi) := by gcongr
          _ = 2 / T₀ * mWin σ T δ * Real.pi := by ring
      exact mul_le_mul_of_nonneg_right this hlam
    linarith
  -- Σ_χ of the main terms
  have hmainsum : |(∑ χ ∈ nonprincipal q,
        (2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf (kappa χ) q t * Win σ T δ t)
      - ((q : ℝ) - 2) * mWin σ T δ * Lq q|
        ≤ ((q : ℝ) - 2) * ((14 + 2 / T₀) * mWin σ T δ * Real.log (T + 2)) := by
    have hc : ((q : ℝ) - 2) * mWin σ T δ * Lq q = ∑ _χ ∈ nonprincipal q, Lq q * mWin σ T δ := by
      rw [sum_nonprincipal_const hq]; ring
    rw [hc, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ χ ∈ nonprincipal q, |(2 * Real.pi)⁻¹ * (∫ t : ℝ, ellHalf (kappa χ) q t * Win σ T δ t)
          - Lq q * mWin σ T δ|
        ≤ ∑ _χ ∈ nonprincipal q, (14 + 2 / T₀) * mWin σ T δ * Real.log (T + 2) :=
          Finset.sum_le_sum fun χ hχ => (hmain χ hχ).trans hR
      _ = ((q : ℝ) - 2) * ((14 + 2 / T₀) * mWin σ T δ * Real.log (T + 2)) :=
          sum_nonprincipal_const hq _
  -- the error term in the standing assumptions
  have herr : (2 * (T + 1) / Real.pi) * (3200 * Real.exp (1 / (4 * σ ^ 2)) / σ ^ 4 + 4)
      ≤ 44 * ((1 + T) * (q : ℝ) ^ (1 / (4 * omega q ^ 2)) * Lq q ^ 2) := by
    have hE : Real.exp (1 / (4 * σ ^ 2)) = (q : ℝ) ^ (1 / (4 * omega q ^ 2)) := by
      rw [hσ]; exact exp_inv_sigma_sq hq2 (by norm_num)
    have hσ4 : 1 / σ ^ 4 ≤ Lq q ^ 2 / 81 := by rw [hσ]; exact inv_sigma_pow_four_le hq2
    have hQ1 : 1 ≤ (q : ℝ) ^ (1 / (4 * omega q ^ 2)) := one_le_rpow_q hq1 (by positivity)
    have hL2 : 1 ≤ Lq q ^ 2 := by nlinarith
    set Q := (q : ℝ) ^ (1 / (4 * omega q ^ 2)) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have h1 : 3200 * Real.exp (1 / (4 * σ ^ 2)) / σ ^ 4 = 3200 * Q * (1 / σ ^ 4) := by
      rw [hE]; ring
    have h2 : 3200 * Q * (1 / σ ^ 4) ≤ 40 * (Q * Lq q ^ 2) := by
      calc 3200 * Q * (1 / σ ^ 4) ≤ 3200 * Q * (Lq q ^ 2 / 81) :=
            mul_le_mul_of_nonneg_left hσ4 (by positivity)
        _ ≤ 40 * (Q * Lq q ^ 2) := by nlinarith
    have h3 : (4 : ℝ) ≤ 4 * (Q * Lq q ^ 2) := by nlinarith
    have h4 : 2 * (T + 1) / Real.pi ≤ 1 + T := by
      rw [div_le_iff₀ hπ]; nlinarith
    have h5 : 0 ≤ 3200 * Real.exp (1 / (4 * σ ^ 2)) / σ ^ 4 + 4 := by positivity
    calc (2 * (T + 1) / Real.pi) * (3200 * Real.exp (1 / (4 * σ ^ 2)) / σ ^ 4 + 4)
        ≤ (1 + T) * (44 * (Q * Lq q ^ 2)) := by
          apply mul_le_mul h4 _ h5 (by linarith)
          rw [h1]; linarith
      _ = 44 * ((1 + T) * Q * Lq q ^ 2) := by ring
  -- assemble
  have hX0 : 0 ≤ (1 + T) * (q : ℝ) ^ (1 / (4 * omega q ^ 2)) * Lq q ^ 2 := by positivity
  have hm0 : 0 ≤ mWin σ T δ := by rw [hδ]; exact mWin_nonneg hσ0 hT0.le (deltaSigma_nonneg hσ0.le)
  have hq2' : (0 : ℝ) ≤ (q : ℝ) - 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  have hlam : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hY0 : 0 ≤ ((q : ℝ) - 2) * mWin σ T δ * Real.log (T + 2) := by positivity
  have hT₀' : 0 ≤ 2 / T₀ := by positivity
  calc |(∑ χ ∈ nonprincipal q, zeroSum χ (Win σ T δ)) - ((q : ℝ) - 2) * mWin σ T δ * Lq q|
      ≤ |(∑ χ ∈ nonprincipal q, zeroSum χ (Win σ T δ))
          - ∑ χ ∈ nonprincipal q, (2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf (kappa χ) q t * Win σ T δ t|
        + |(∑ χ ∈ nonprincipal q, (2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf (kappa χ) q t * Win σ T δ t)
          - ((q : ℝ) - 2) * mWin σ T δ * Lq q| := abs_sub_le _ _ _
    _ ≤ (2 * (T + 1) / Real.pi) * (3200 * Real.exp (1 / (4 * σ ^ 2)) / σ ^ 4 + 4)
        + ((q : ℝ) - 2) * ((14 + 2 / T₀) * mWin σ T δ * Real.log (T + 2)) :=
          add_le_add hfam hmainsum
    _ ≤ 44 * ((1 + T) * (q : ℝ) ^ (1 / (4 * omega q ^ 2)) * Lq q ^ 2)
        + (14 + 2 / T₀) * (((q : ℝ) - 2) * mWin σ T δ * Real.log (T + 2)) := by
          apply add_le_add herr
          apply le_of_eq; ring
    _ ≤ (58 + 2 / T₀) * (((q : ℝ) - 2) * mWin σ T δ * Real.log (T + 2)
          + (1 + T) * (q : ℝ) ^ (1 / (4 * omega q ^ 2)) * Lq q ^ 2) := by nlinarith

/-! ## Corollary 6.3(b), first clause: the field `wout_sum` -/

theorem wout_sum_holds (HEF : ExplicitFormulaInputs) :
    ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∃ C : ℝ, 0 ≤ C ∧ ∃ Q₀ : ℕ,
    ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ZerosOnLineMod q →
      ∀ T : ℝ, InWindow A T₀ q T →
        (∀ χ ∈ nonprincipal q, Summable (fun ρ : zerosStrip χ =>
            (mult χ ρ : ℝ) * Wout (sigma q) T ρ.1.im)) ∧
        ∑ χ ∈ nonprincipal q, zeroSum χ (Wout (sigma q) T)
          ≤ ((q : ℝ) - 2) * mWout (sigma q) T * (Lq q + Real.log (T + 3) + 8)
            + C * (sigma q * (q : ℝ) ^ (1 / (16 * omega q ^ 2)) * Lq q ^ 2) := by
  intro A T₀ hA hT₀
  obtain ⟨Q₁, hQ₁⟩ := sigma_eventually_le (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨3, by norm_num, max Q₁ 3, ?_⟩
  intro q _ hq hQ hon T hT
  have hq3 : 3 ≤ q := le_of_max_le_right hQ
  have hq2 : 2 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hσ1 : sigma q ≤ 1 / 4 := hQ₁ q (le_of_max_le_left hQ)
  have hL1 : 1 ≤ Lq q := one_le_Lq hq3
  have hT0 : 0 < T := lt_of_lt_of_le hT₀ hT.1
  have hπ := Real.pi_pos
  have hπ3 : 3 < Real.pi := Real.pi_gt_three
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = sigma q := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact sigma_pos hq2
  rw [← hσ] at hσ1 ⊢
  have hs : 0 < 2 * σ := by positivity
  -- the weight and its entire extension
  have hFE : EntireEvenReal
      (fun z => smoothC (2 * σ) T (T + σ) z + smoothC (2 * σ) (-(T + σ)) (-T) z) :=
    entireEvenReal_smoothC_two hs T (T + σ)
  have hFH : CondH (fun z => smoothC (2 * σ) T (T + σ) z + smoothC (2 * σ) (-(T + σ)) (-T) z) :=
    condH_smoothC_add hs (by linarith) (by linarith) (by linarith)
  have hw : ∀ t : ℝ, smoothC (2 * σ) T (T + σ) t + smoothC (2 * σ) (-(T + σ)) (-T) t
      = ((Wout σ T t : ℝ) : ℂ) := by
    intro t
    rw [smoothC_ofReal, smoothC_ofReal, Wout_eq_smooth]
    push_cast; ring
  -- (H'): β = σ/π, σ₂ = 2σ
  have hfour : ∀ u : ℝ, ‖fourierHat (fun z => smoothC (2 * σ) T (T + σ) z +
      smoothC (2 * σ) (-(T + σ)) (-T) z) u‖
        ≤ (σ / Real.pi) * Real.exp (-((2 * σ) ^ 2 * u ^ 2 / 4)) := by
    intro u
    rw [fourierHat_add u (integrable_smoothC_mul_exp hs (by linarith) u)
      (integrable_smoothC_mul_exp hs (by linarith) u)]
    have h1 := norm_fourierHat_smoothC_le hs (a := T) (b := T + σ) (by linarith) u
    have h2 := norm_fourierHat_smoothC_le hs (a := -(T + σ)) (b := -T) (by linarith) u
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    field_simp; ring
  have hsL : 9 ≤ (2 * σ) ^ 2 * Lq q := by
    rw [mul_pow, mul_assoc, hσ, sigma_sq_mul_Lq hq2]
    have := three_le_omega q
    nlinarith
  obtain ⟨hsum, hfam⟩ := family_explicit_formula HEF hq hon hFE hFH hw (β := σ / Real.pi)
    (by positivity) hs (by linarith) hsL hfour
  refine ⟨hsum, ?_⟩
  -- the main term
  have hWint : Integrable (Wout σ T) := integrable_Wout hσ0
  have hlogW : Integrable (fun t => Real.log (|t| + 2) * Wout σ T t) := integrable_log_mul_Wout hσ0
  have hW0 : ∀ t, 0 ≤ Wout σ T t := Wout_nonneg hσ0.le
  have hmdef : mWout σ T = (2 * Real.pi)⁻¹ * ∫ t : ℝ, Wout σ T t := rfl
  have hm0 : 0 ≤ mWout σ T := by rw [hmdef]; exact mul_nonneg (by positivity) (integral_nonneg hW0)
  have hR : (2 * Real.pi)⁻¹ * ∫ t : ℝ, (Real.log (|t| + 2) + 6) * Wout σ T t
      ≤ mWout σ T * (Real.log (T + 3) + 8) := by
    have h1 := Wout_main_bound hσ0 hσ1 hT0
    rw [hmdef]
    calc (2 * Real.pi)⁻¹ * ∫ t : ℝ, (Real.log (|t| + 2) + 6) * Wout σ T t
        ≤ (2 * Real.pi)⁻¹ * ((Real.log (T + 3) + 8) * ∫ t, Wout σ T t) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * Real.pi)⁻¹ * (∫ t : ℝ, Wout σ T t) * (Real.log (T + 3) + 8) := by ring
  have hmain : ∀ χ ∈ nonprincipal q,
      (2 * Real.pi)⁻¹ * (∫ t : ℝ, ellHalf (kappa χ) q t * Wout σ T t)
        ≤ Lq q * mWout σ T + mWout σ T * (Real.log (T + 3) + 8) := by
    intro χ _
    have := main_term_bound (q := q) hq1 (kappa_le_one χ) hW0 hWint hlogW
    rw [← hmdef] at this
    have := (abs_le.mp this).2
    linarith
  have hmainsum : ∑ χ ∈ nonprincipal q,
        (2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf (kappa χ) q t * Wout σ T t
      ≤ ((q : ℝ) - 2) * mWout σ T * (Lq q + Real.log (T + 3) + 8) := by
    calc ∑ χ ∈ nonprincipal q, (2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf (kappa χ) q t * Wout σ T t
        ≤ ∑ _χ ∈ nonprincipal q, (Lq q * mWout σ T + mWout σ T * (Real.log (T + 3) + 8)) :=
          Finset.sum_le_sum hmain
      _ = ((q : ℝ) - 2) * mWout σ T * (Lq q + Real.log (T + 3) + 8) := by
          rw [sum_nonprincipal_const hq]; ring
  -- the error term
  have herr : (σ / Real.pi) * (3200 * Real.exp (1 / (4 * (2 * σ) ^ 2)) / (2 * σ) ^ 4 + 4)
      ≤ 3 * (σ * (q : ℝ) ^ (1 / (16 * omega q ^ 2)) * Lq q ^ 2) := by
    have hE : Real.exp (1 / (4 * (2 * σ) ^ 2)) = (q : ℝ) ^ (1 / (16 * omega q ^ 2)) := by
      rw [show 4 * (2 * σ) ^ 2 = 16 * σ ^ 2 by ring, hσ]
      exact exp_inv_sigma_sq hq2 (by norm_num)
    have hσ4 : 1 / σ ^ 4 ≤ Lq q ^ 2 / 81 := by rw [hσ]; exact inv_sigma_pow_four_le hq2
    have hQ1 : 1 ≤ (q : ℝ) ^ (1 / (16 * omega q ^ 2)) := one_le_rpow_q hq1 (by positivity)
    have hL2 : 1 ≤ Lq q ^ 2 := by nlinarith
    set Q := (q : ℝ) ^ (1 / (16 * omega q ^ 2)) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have h1 : 3200 * Real.exp (1 / (4 * (2 * σ) ^ 2)) / (2 * σ) ^ 4 = 200 * Q * (1 / σ ^ 4) := by
      rw [hE]; field_simp; ring
    have h2 : 200 * Q * (1 / σ ^ 4) ≤ 3 * (Q * Lq q ^ 2) := by
      calc 200 * Q * (1 / σ ^ 4) ≤ 200 * Q * (Lq q ^ 2 / 81) :=
            mul_le_mul_of_nonneg_left hσ4 (by positivity)
        _ ≤ 3 * (Q * Lq q ^ 2) := by nlinarith
    have h3 : (4 : ℝ) ≤ 4 * (Q * Lq q ^ 2) := by nlinarith
    have h4 : σ / Real.pi ≤ σ / 3 := by gcongr
    have h5 : 0 ≤ 3200 * Real.exp (1 / (4 * (2 * σ) ^ 2)) / (2 * σ) ^ 4 + 4 := by positivity
    calc (σ / Real.pi) * (3200 * Real.exp (1 / (4 * (2 * σ) ^ 2)) / (2 * σ) ^ 4 + 4)
        ≤ (σ / 3) * (7 * (Q * Lq q ^ 2)) := by
          apply mul_le_mul h4 _ h5 (by positivity)
          rw [h1]; linarith
      _ ≤ 3 * (σ * Q * Lq q ^ 2) := by nlinarith
  -- assemble
  have hre : (∑ χ ∈ nonprincipal q, zeroSum χ (Wout σ T))
      ≤ (∑ χ ∈ nonprincipal q, (2 * Real.pi)⁻¹ * ∫ t : ℝ, ellHalf (kappa χ) q t * Wout σ T t)
        + (σ / Real.pi) * (3200 * Real.exp (1 / (4 * (2 * σ) ^ 2)) / (2 * σ) ^ 4 + 4) := by
    have := (abs_le.mp hfam).2
    linarith
  linarith

/-! ## Assembly -/

/-- `Section6Inputs` from the explicit formula alone. -/
theorem section6Inputs_of_EF (HEF : ExplicitFormulaInputs) : Section6Inputs :=
  ⟨win_sum_holds HEF, wout_sum_holds HEF⟩

/-- **Theorem 1.1 from the explicit formula (Proposition 6.1) and the remaining
    inputs `Paper1InputsRest`.** -/
theorem theorem11_of_rest6 (HEF : ExplicitFormulaInputs) (H : Paper1InputsRest) : Theorem11 :=
  theorem11_of_rest (section6Inputs_of_EF HEF) H

end ZetaGap.Paper1
