/-
  ZetaGap/Paper1/S4Principal.lean -- Theorem thm:principal of paper 1 (Section 4.5, lines
  1421-1446 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6e), assembled from
  Proposition prop:reduction (`propReduction`, M6d), the Taylor step (`res_Whatsum_calD`, M6d),
  Ŵ(1) = 𝔪(w) (`Whatsum_one`, M4), the bound |Ŵ^{(i)}(1)|/i! ≤ C_W 𝔪(w)(log(T+e⁴))^i
  (`norm_iteratedDeriv_Whatsum_one_div_factorial_le`, M4c), Proposition prop:Q
  (`Q1_zero_admissible`, M6d) and Lemma lem:scaling.

  Lemma lem:scaling (lines 1289-1370) is NOT proved in this file: its conclusion is the
  proposition `ScalingConclusion θ P` (stated with the paper's quantities: the residue as
  `resCirc`, 𝒟_ν as M6d's `calD θ P q D1c` / `calD θ P q (D2c θ P q)`, Q_ν^{(i)} as the
  committed coefficient extractions `Q1`, `Q2` of Residues.lean), and `thmPrincipal` carries it
  as an explicit hypothesis, besides `ZetaRHBounds`. `thmPrincipal` is therefore a conditional
  theorem: thm:principal from lem:scaling.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4PrincipalTaylor
import ZetaGap.Paper1.S4PropQ
import ZetaGap.Paper1.KernelNearOne

open Complex Filter Topology

namespace ZetaGap.Paper1

/-! ## The statement of Lemma lem:scaling -/

/-- **The conclusion of Lemma lem:scaling** (lines 1289-1295), for fixed θ and P: for every
    i ≥ 0 there are constants C₁, C₂, C₃ such that for every prime q with L = log q ≥ 40 and
    2 ≤ y = q^θ < q, and every radius 0 < r < 1/2,
      Res_{s=1}[(s−1)^i q^s 𝒟_ν(s)] = q L^{ν+1−i} Q_ν^{(i)}(θ,P) + O(C₁ q L^{ν−i})
                                       + O(C₂ q y^{−1/20} L^{C₃}),  ν = 1, 2.
    The paper's first error is O_{θ,P}; its second, O(q y^{−1/20} L^C), carries no subscript,
    but by the paper's convention (lines 360-361) implied constants may depend on θ and P, and
    the paper does not say that C is absolute. Here all three may depend on θ, P and i; only
    the dependence on i is weaker than the paper. The hypotheses
    "the Riemann hypothesis" and "L ≥ 40" of the lemma: the second is the condition
    `40 ≤ Lq q`; the first is not part of this proposition (a proof of it would assume
    `ZetaRHBounds`). The standing assumptions q prime and y < q are explicit, and y ≥ 2 is
    added (as in `propReduction`). -/
def ScalingConclusion (θ : ℝ) (P : Polynomial ℝ) : Prop :=
  ∀ i : ℕ, ∃ C₁ C₂ C₃ : ℝ, ∀ q : ℕ, q.Prime → 40 ≤ Lq q → 2 ≤ ylen θ q → ylen θ q < q →
    ∀ r : ℝ, 0 < r → r < 1 / 2 →
      ‖resCirc (fun s => (s - 1) ^ i * ((q : ℂ) ^ s * calD θ P q D1c s)) 1 r -
          (((q : ℝ) * Lq q ^ ((2 : ℤ) - i) * Q1 θ P i : ℝ) : ℂ)‖ ≤
        C₁ * q * Lq q ^ ((1 : ℤ) - i) + C₂ * q * ylen θ q ^ (-(1 / 20 : ℝ)) * Lq q ^ C₃ ∧
      ‖resCirc (fun s => (s - 1) ^ i * ((q : ℂ) ^ s * calD θ P q (D2c θ P q) s)) 1 r -
          (((q : ℝ) * Lq q ^ ((3 : ℤ) - i) * Q2 θ P i : ℝ) : ℂ)‖ ≤
        C₁ * q * Lq q ^ ((2 : ℤ) - i) + C₂ * q * ylen θ q ^ (-(1 / 20 : ℝ)) * Lq q ^ C₃

/-! ## The combination of the five Taylor terms -/

/-- ℓ^i L^{n−i} ≤ ℓ L^{n−1} for 1 ≤ i, 0 < ℓ ≤ L. -/
theorem principal_pow_le {ℓ L : ℝ} (hℓ : 0 < ℓ) (hℓL : ℓ ≤ L) {n : ℤ} {i : ℕ} (hi : 1 ≤ i) :
    ℓ ^ i * L ^ (n - i) ≤ ℓ * L ^ (n - 1) := by
  have hL : 0 < L := hℓ.trans_le hℓL
  have h1 : ℓ ^ i ≤ ℓ * L ^ (i - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [pow_succ', Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ.le hℓL k) hℓ.le
  calc ℓ ^ i * L ^ (n - i) ≤ ℓ * L ^ (i - 1) * L ^ (n - i) :=
        mul_le_mul_of_nonneg_right h1 (zpow_nonneg hL.le _)
    _ = ℓ * L ^ (n - 1) := by
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hL.ne']
        congr 2
        push_cast [Nat.cast_sub hi]
        ring

/-- **The combination step of the proof of thm:principal** (lines 1438-1444), abstractly.
    W_i = Ŵ^{(i)}(1)/i!, R_i = Res_{s=1}[(s−1)^i q^s 𝒟_ν], x = q, M = 𝔪(w), ℓ = log(T+e⁴),
    n = ν + 1, Y = y^{−1/20}: if W_0 = M, |W_i| ≤ C_W M ℓ^i, R_i = x L^{n−i} Q_i + O(C₁ x L^{n−1−i})
    + O(C₂ x Y L^{C₃}), 1 ≤ ℓ ≤ L and Y L^{C₃+4} ≤ 1, then
      Σ_{i≤4} W_i R_i = M x L^n Q_0 + O(K x M L^{n−1} ℓ). -/
theorem principal_combine {n : ℤ} (hn : 1 ≤ n) {W R : ℕ → ℂ} {Q C1 C2 C3 : ℕ → ℝ}
    {M ℓ L x Y CW' : ℝ}
    (hM : 0 ≤ M) (hℓ : 1 ≤ ℓ) (hℓL : ℓ ≤ L) (hx : 0 ≤ x) (hY : 0 ≤ Y) (hCW : 0 ≤ CW')
    (hW0 : W 0 = (M : ℂ)) (hW : ∀ i, ‖W i‖ ≤ CW' * M * ℓ ^ i)
    (hC1 : ∀ i, 0 ≤ C1 i) (hC2 : ∀ i, 0 ≤ C2 i) (hYL : ∀ i, i < 5 → Y * L ^ (C3 i + 4) ≤ 1)
    (hR : ∀ i : ℕ, ‖R i - ((x * L ^ (n - i) * Q i : ℝ) : ℂ)‖ ≤
      C1 i * x * L ^ (n - 1 - i) + C2 i * x * Y * L ^ (C3 i)) :
    ‖∑ i ∈ Finset.range 5, W i * R i - ((M * x * L ^ n * Q 0 : ℝ) : ℂ)‖ ≤
      (C1 0 + C2 0 + ∑ i ∈ Finset.Ico 1 5, CW' * (|Q i| + C1 i + C2 i)) *
        (x * M * L ^ (n - 1) * ℓ) := by
  have hL1 : 1 ≤ L := hℓ.trans hℓL
  have hL : 0 < L := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  set B := x * M * L ^ (n - 1) * ℓ with hB
  have hLn : 1 ≤ L ^ (n - 1) := one_le_zpow₀ hL1 (by omega)
  have hLnℓ : 1 ≤ L ^ (n - 1) * ℓ := by nlinarith
  have hYterm : ∀ i : ℕ, i ≤ 4 → ℓ ^ i * (Y * L ^ (C3 i)) ≤ 1 := by
    intro i hi
    have h4 : ℓ ^ i ≤ L ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc ℓ ^ i ≤ L ^ i := pow_le_pow_left₀ hℓ0.le hℓL i
        _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 hi
    calc ℓ ^ i * (Y * L ^ (C3 i)) ≤ L ^ (4 : ℝ) * (Y * L ^ (C3 i)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Y * L ^ (C3 i + 4) := by rw [Real.rpow_add hL]; ring
      _ ≤ 1 := hYL i (by omega)
  have hsplit : ∑ i ∈ Finset.range 5, W i * R i - ((M * x * L ^ n * Q 0 : ℝ) : ℂ) =
      W 0 * (R 0 - ((x * L ^ (n - ((0 : ℕ) : ℤ)) * Q 0 : ℝ) : ℂ)) +
        ∑ i ∈ Finset.Ico 1 5, W i * R i := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by norm_num), hW0]
    push_cast
    simp only [sub_zero]
    ring
  rw [hsplit, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the term i = 0
    rw [norm_mul, hW0, Complex.norm_real, Real.norm_of_nonneg hM]
    have hY0 := hYterm 0 (by norm_num)
    simp only [pow_zero, one_mul] at hY0
    have e1 : C1 0 * x * L ^ (n - 1 - ((0 : ℕ) : ℤ)) ≤ C1 0 * x * (L ^ (n - 1) * ℓ) := by
      simp only [Nat.cast_zero, sub_zero]
      have := mul_le_mul_of_nonneg_left hℓ (mul_nonneg (mul_nonneg (hC1 0) hx) (zpow_nonneg hL.le _) : 0 ≤ C1 0 * x * L ^ (n - 1))
      nlinarith [hC1 0]
    have e2 : C2 0 * x * Y * L ^ (C3 0) ≤ C2 0 * x * (L ^ (n - 1) * ℓ) := by
      have := mul_le_mul_of_nonneg_left (hY0.trans hLnℓ) (mul_nonneg (hC2 0) hx : 0 ≤ C2 0 * x)
      linarith [this, show C2 0 * x * Y * L ^ (C3 0) = C2 0 * x * (Y * L ^ (C3 0)) by ring]
    calc M * ‖R 0 - ((x * L ^ (n - ((0 : ℕ) : ℤ)) * Q 0 : ℝ) : ℂ)‖
        ≤ M * (C1 0 * x * L ^ (n - 1 - ((0 : ℕ) : ℤ)) + C2 0 * x * Y * L ^ (C3 0)) :=
          mul_le_mul_of_nonneg_left (hR 0) hM
      _ ≤ M * (C1 0 * x * (L ^ (n - 1) * ℓ) + C2 0 * x * (L ^ (n - 1) * ℓ)) := by gcongr
      _ = (C1 0 + C2 0) * B := by rw [hB]; ring
  · -- the terms 1 ≤ i ≤ 4
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    obtain ⟨hi1, hi5⟩ := Finset.mem_Ico.mp hi
    have hRi : ‖R i‖ ≤ x * L ^ (n - i) * |Q i| + (C1 i * x * L ^ (n - 1 - i) +
        C2 i * x * Y * L ^ (C3 i)) := by
      calc ‖R i‖ ≤ ‖((x * L ^ (n - i) * Q i : ℝ) : ℂ)‖ +
            ‖R i - ((x * L ^ (n - i) * Q i : ℝ) : ℂ)‖ := norm_le_insert' _ _
        _ ≤ _ := by
          gcongr
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx,
              abs_of_nonneg (zpow_nonneg hL.le _)]
          · exact hR i
    have p1 : ℓ ^ i * L ^ (n - i) ≤ ℓ * L ^ (n - 1) := principal_pow_le hℓ0 hℓL hi1
    have p2 : ℓ ^ i * L ^ (n - 1 - i) ≤ ℓ * L ^ (n - 1) := by
      refine le_trans ?_ p1
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hL1 (by omega)) (by positivity)
    have p3 := hYterm i (by omega)
    have hWi := hW i
    have hQ := abs_nonneg (Q i)
    have hC1i := hC1 i
    have hC2i := hC2 i
    rw [norm_mul]
    calc ‖W i‖ * ‖R i‖ ≤ (CW' * M * ℓ ^ i) * (x * L ^ (n - i) * |Q i| + (C1 i * x *
          L ^ (n - 1 - i) + C2 i * x * Y * L ^ (C3 i))) :=
          mul_le_mul hWi hRi (norm_nonneg _) (by positivity)
      _ = CW' * M * x * (|Q i| * (ℓ ^ i * L ^ (n - i)) + C1 i * (ℓ ^ i * L ^ (n - 1 - i)) +
          C2 i * (ℓ ^ i * (Y * L ^ (C3 i)))) := by ring
      _ ≤ CW' * M * x * (|Q i| * (ℓ * L ^ (n - 1)) + C1 i * (ℓ * L ^ (n - 1)) +
          C2 i * (ℓ * L ^ (n - 1))) := by
          have p3' : ℓ ^ i * (Y * L ^ (C3 i)) ≤ ℓ * L ^ (n - 1) :=
            p3.trans (by linarith [hLnℓ, mul_comm ℓ (L ^ (n - 1))])
          have hK : 0 ≤ CW' * M * x := by positivity
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hK
          · exact mul_le_mul_of_nonneg_left p1 hQ
          · exact mul_le_mul_of_nonneg_left p2 hC1i
          · exact mul_le_mul_of_nonneg_left p3' hC2i
      _ = CW' * (|Q i| + C1 i + C2 i) * B := by rw [hB]; ring

/-! ## The conditions on q -/

/-- The conditions on q used in the proof of thm:principal hold for all large q: L ≥ 40,
    y ≥ 2, L^A + e⁴ ≤ q (so that log(T+e⁴) ≤ L for T ≤ L^A) and y^{−1/20}L^b ≤ 1. -/
theorem principal_eventually {θ : ℝ} (hθ : 0 < θ) (A b : ℝ) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      40 ≤ Lq q ∧ 2 ≤ ylen θ q ∧ Lq q ^ A + Real.exp 4 ≤ q ∧
        ylen θ q ^ (-(1 / 20 : ℝ)) * Lq q ^ b ≤ 1 := by
  have hA := (isLittleO_log_rpow_rpow_atTop A one_pos).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have hb := (isLittleO_log_rpow_rpow_atTop b (show 0 < θ / 20 by positivity)).bound one_pos
  have hev : ∀ᶠ x : ℝ in atTop, 40 ≤ Real.log x ∧ 2 ≤ x ^ θ ∧
      Real.log x ^ A + Real.exp 4 ≤ x ∧ (x ^ θ) ^ (-(1 / 20 : ℝ)) * Real.log x ^ b ≤ 1 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 40,
      (tendsto_rpow_atTop hθ).eventually_ge_atTop 2, hA, hb,
      eventually_ge_atTop (2 * Real.exp 4), eventually_gt_atTop 0,
      Real.tendsto_log_atTop.eventually_ge_atTop 0] with x h1 h2 h3 h4 h5 h6 h7
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [Real.rpow_one, Real.norm_of_nonneg h6.le] at h3
      have := (Real.le_norm_self _).trans h3
      linarith
    · rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg h7 _),
        Real.norm_of_nonneg (Real.rpow_nonneg h6.le _)] at h4
      rw [← Real.rpow_mul h6.le]
      have hpos : 0 < x ^ (θ / 20) := Real.rpow_pos_of_pos h6 _
      have e : x ^ (θ * -(1 / 20 : ℝ)) = (x ^ (θ / 20))⁻¹ := by
        rw [← Real.rpow_neg h6.le]; ring_nf
      rw [e, inv_mul_le_iff₀ hpos, mul_one]
      exact h4
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  exact ⟨q₀, fun q hq => hq₀ q hq⟩

/-! ## Theorem thm:principal -/

/-- The pieces of the proof of thm:principal for one ν, at a fixed q, σ, T: from the Taylor
    step, Ŵ(1) = 𝔪(w), the derivative bounds and the lem:scaling estimates for i ≤ 4. -/
theorem principal_nu {n : ℤ} (hn : 1 ≤ n) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (hadm : Admissible σ T) {q : ℕ} {L ℓ Y : ℝ} {Q C1 C2 C3 : ℕ → ℝ} {R : ℕ → ℂ} {Res : ℂ}
    (hRes : Res = ∑ i ∈ Finset.range 5,
      iteratedDeriv i (Whatsum σ T) 1 / (i.factorial : ℂ) * R i)
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ ≤ L) (hY : 0 ≤ Y) (hℓdef : ℓ = Real.log (T + Real.exp 4))
    (hYL : ∀ i, i < 5 → Y * L ^ (C3 i + 4) ≤ 1)
    (hR : ∀ i : ℕ, ‖R i - (((q : ℝ) * L ^ (n - i) * Q i : ℝ) : ℂ)‖ ≤
      C1 i * q * L ^ (n - 1 - i) + C2 i * q * Y * L ^ (C3 i)) :
    ‖Res - ((mw σ T * q * L ^ n * Q 0 : ℝ) : ℂ)‖ ≤
      (max (C1 0) 0 + max (C2 0) 0 + ∑ i ∈ Finset.Ico 1 5,
        CW * (|Q i| + max (C1 i) 0 + max (C2 i) 0)) * (q * mw σ T * L ^ (n - 1) * ℓ) := by
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hM : 0 ≤ mw σ T := le_trans (by positivity) (le_mw_of_admissible hσ hT hadm)
  have hL : 0 ≤ L := by linarith
  rw [hRes]
  refine principal_combine hn hM hℓ hℓL (Nat.cast_nonneg q) hY CW_pos.le ?_ ?_
    (fun i => le_max_right _ _) (fun i => le_max_right _ _) hYL ?_
  · simp [Whatsum_one hσ hσ1 hT]
  · intro i
    rw [norm_div, Complex.norm_natCast, hℓdef]
    exact norm_iteratedDeriv_Whatsum_one_div_factorial_le hσ hT hadm i
  · intro i
    refine (hR i).trans (add_le_add ?_ ?_)
    · rw [mul_assoc, mul_assoc (max (C1 i) 0)]
      exact mul_le_mul_of_nonneg_right (le_max_left (C1 i) 0)
        (mul_nonneg (Nat.cast_nonneg q) (zpow_nonneg hL _))
    · rw [mul_assoc, mul_assoc, mul_assoc (max (C2 i) 0), mul_assoc (max (C2 i) 0),
        mul_assoc (q : ℝ)]
      exact mul_le_mul_of_nonneg_right (le_max_left (C2 i) 0)
        (mul_nonneg (Nat.cast_nonneg q) (mul_nonneg hY (Real.rpow_nonneg hL _)))

/-- **Theorem thm:principal** (lines 1421-1432), conditional on Lemma lem:scaling: under
    `ZetaRHBounds` and `ScalingConclusion θ P`, for 0 < θ < 1 and admissible P, there are C₁
    (depending on θ, P) and C₂(ε) such that for every A there is q₀ (depending on θ, P, A) with:
    for 0 < ε ≤ 1/16, every prime q ≥ q₀, σ admissible for T (0 < σ, 0 < T) and T ≤ L^A,
      Main₁ = (q−1)𝔪(w)(L²/2 − L log y ∫₀¹P) + O(C₁ q𝔪(w) L log(T+e⁴)) + O(C₂(ε) 𝒦 q^{1/2+ε}),
      Main₂ = (q−1)𝔪(w) L³ Q₂^{(0)}(θ,P) + O(C₁ q𝔪(w) L² log(T+e⁴)) + O(C₂(ε) 𝒦 q^{1/2+ε}).
    Main₁ = `MainNu θ P q σ T (cplxAF a1)`, Main₂ = `MainNu θ P q σ T (cplxAF (a2 θ P q))`. The
    paper's C₂ is O_{ε,P}; here C₂ may also depend on θ (θ is fixed first). The paper's
    standing assumption θ < 1/2 is weakened to θ < 1. -/
theorem thmPrincipal (hZ : ZetaRHBounds) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {P : Polynomial ℝ} (hP : AdmissibleP P) (hS : ScalingConclusion θ P) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ → ℝ, (∀ ε, 0 ≤ C₂ ε) ∧ ∀ A : ℝ, ∃ q₀ : ℕ,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 →
      ∀ (q : ℕ) [NeZero q], q.Prime → q₀ ≤ q → ∀ σ T : ℝ, 0 < σ → 0 < T → Admissible σ T →
        T ≤ Lq q ^ A →
        ‖MainNu θ P q σ T (cplxAF a1) - ((((q : ℝ) - 1) * mw σ T *
            (Lq q ^ 2 / 2 - Lq q * Real.log (ylen θ q) * intP P) : ℝ) : ℂ)‖ ≤
          C₁ * q * mw σ T * Lq q * Real.log (T + Real.exp 4) +
            C₂ ε * Kcal σ T * (q : ℝ) ^ (1 / 2 + ε) ∧
        ‖MainNu θ P q σ T (cplxAF (a2 θ P q)) -
            ((((q : ℝ) - 1) * mw σ T * Lq q ^ 3 * Q2 θ P 0 : ℝ) : ℂ)‖ ≤
          C₁ * q * mw σ T * Lq q ^ 2 * Real.log (T + Real.exp 4) +
            C₂ ε * Kcal σ T * (q : ℝ) ^ (1 / 2 + ε) := by
  choose C1 C2 C3 hSc using hS
  set b : ℝ := ∑ i ∈ Finset.range 5, (|C3 i| + 4) with hbdef
  set K1 : ℝ := max (C1 0) 0 + max (C2 0) 0 + ∑ i ∈ Finset.Ico 1 5,
    CW * (|Q1 θ P i| + max (C1 i) 0 + max (C2 i) 0) with hK1
  set K2 : ℝ := max (C1 0) 0 + max (C2 0) 0 + ∑ i ∈ Finset.Ico 1 5,
    CW * (|Q2 θ P i| + max (C1 i) 0 + max (C2 i) 0) with hK2
  have hK1n : 0 ≤ K1 := by
    have := CW_pos.le
    have : 0 ≤ ∑ i ∈ Finset.Ico 1 5, CW * (|Q1 θ P i| + max (C1 i) 0 + max (C2 i) 0) :=
      Finset.sum_nonneg fun i _ => by positivity
    positivity
  -- prop:reduction, with its constant as a function of ε
  have hPR : ∀ ε : ℝ, ∃ C : ℝ, 0 ≤ C ∧ (0 < ε → ε ≤ 1 / 16 →
      ∀ (σ T : ℝ) (q : ℕ) [NeZero q], 0 < σ → 0 < T → Admissible σ T →
        q.Prime → 2 ≤ ylen θ q → ylen θ q < q →
        ‖MainNu θ P q σ T (cplxAF a1) - ((q : ℂ) - 1) / q *
            resCirc (fun s => Whatsum σ T s * (q : ℂ) ^ s * calD θ P q D1c s) 1 (1 / 4)‖ ≤
          C * Kcal σ T * (q : ℝ) ^ (1 / 2 + ε) ∧
        ‖MainNu θ P q σ T (cplxAF (a2 θ P q)) - ((q : ℂ) - 1) / q *
            resCirc (fun s => Whatsum σ T s * (q : ℂ) ^ s * calD θ P q (D2c θ P q) s) 1
              (1 / 4)‖ ≤
          C * Kcal σ T * (q : ℝ) ^ (1 / 2 + ε)) := by
    intro ε
    by_cases h : 0 < ε ∧ ε ≤ 1 / 16
    · obtain ⟨C, hC, hb⟩ := propReduction hZ h.1 h.2 hP.1
      exact ⟨C, hC, fun _ _ σ T q _ hσ hT hadm hq hy hyq =>
        hb σ T θ q hσ hT hadm hq hy hyq (1 / 4) (by norm_num) (by norm_num)⟩
    · exact ⟨0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose C₂ hC₂0 hC₂ using hPR
  refine ⟨max K1 K2, le_max_of_le_left hK1n, C₂, hC₂0, fun A => ?_⟩
  obtain ⟨q₀, hq₀⟩ := principal_eventually hθ0 A b
  refine ⟨q₀, fun ε hε hε1 q _ hq hqq₀ σ T hσ hT hadm hTA => ?_⟩
  obtain ⟨hL40, hy2, hqA, hYb⟩ := hq₀ q hqq₀
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hq0 : (0 : ℝ) < q := by linarith
  have hyq : ylen θ q < q := by
    unfold ylen
    calc (q : ℝ) ^ θ < (q : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq1 hθ1
      _ = q := Real.rpow_one _
  set L := Lq q with hLdef
  set ℓ := Real.log (T + Real.exp 4) with hℓdef
  set Y := ylen θ q ^ (-(1 / 20 : ℝ)) with hYdef
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hℓ1 : 1 ≤ ℓ := by
    have : Real.log (Real.exp 4) ≤ ℓ :=
      Real.log_le_log (Real.exp_pos 4) (by linarith)
    rw [Real.log_exp] at this
    linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hℓL : ℓ ≤ L := Real.log_le_log (by positivity) (by linarith)
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (Real.rpow_nonneg hq0.le _) _
  have hYL : ∀ i, i < 5 → Y * L ^ (C3 i + 4) ≤ 1 := by
    intro i hi
    have hle : C3 i + 4 ≤ b := by
      have h1 : C3 i + 4 ≤ |C3 i| + 4 := by linarith [le_abs_self (C3 i)]
      have h2 : |C3 i| + 4 ≤ b :=
        Finset.single_le_sum (f := fun i => |C3 i| + 4) (fun j _ => by positivity)
          (Finset.mem_range.mpr hi)
      linarith
    calc Y * L ^ (C3 i + 4) ≤ Y * L ^ b :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hle) hY0
      _ ≤ 1 := hYb
  obtain ⟨hT1, hT2⟩ := res_Whatsum_calD hZ hσ hσ1 hT θ P (q := q) (NeZero.ne q)
    (r := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨hPR1, hPR2⟩ := hC₂ ε hε hε1 σ T q hσ hT hadm hq hy2 hyq
  have hM : 0 ≤ mw σ T := le_trans (by positivity) (le_mw_of_admissible hσ hT hadm)
  have hfac : ‖((q : ℂ) - 1) / q‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast]
    rw [div_le_one hq0]
    have : ((q : ℂ) - 1) = (((q : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  -- the generic final step
  have hfinal : ∀ (Main Res target : ℂ) (n : ℤ) (Qv K : ℝ),
      target = ((q : ℂ) - 1) / q * ((mw σ T * q * L ^ n * Qv : ℝ) : ℂ) →
      ‖Main - ((q : ℂ) - 1) / q * Res‖ ≤ C₂ ε * Kcal σ T * (q : ℝ) ^ (1 / 2 + ε) →
      ‖Res - ((mw σ T * q * L ^ n * Qv : ℝ) : ℂ)‖ ≤ K * (q * mw σ T * L ^ (n - 1) * ℓ) →
      K ≤ max K1 K2 →
      ‖Main - target‖ ≤ max K1 K2 * q * mw σ T * L ^ (n - 1) * ℓ +
        C₂ ε * Kcal σ T * (q : ℝ) ^ (1 / 2 + ε) := by
    intro Main Res target n Qv K ht h1 h2 hK
    have hB : 0 ≤ q * mw σ T * L ^ (n - 1) * ℓ := by
      have : 0 ≤ L ^ (n - 1) := zpow_nonneg (by linarith) _
      positivity
    have hsplit : Main - target = (Main - ((q : ℂ) - 1) / q * Res) +
        ((q : ℂ) - 1) / q * (Res - ((mw σ T * q * L ^ n * Qv : ℝ) : ℂ)) := by
      rw [ht]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h3 : ‖((q : ℂ) - 1) / q‖ * ‖Res - ((mw σ T * q * L ^ n * Qv : ℝ) : ℂ)‖ ≤
        max K1 K2 * (q * mw σ T * L ^ (n - 1) * ℓ) := by
      calc _ ≤ 1 * (K * (q * mw σ T * L ^ (n - 1) * ℓ)) :=
            mul_le_mul hfac h2 (norm_nonneg _) zero_le_one
        _ ≤ max K1 K2 * (q * mw σ T * L ^ (n - 1) * ℓ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right hK hB
    linarith
  constructor
  · -- ν = 1
    have hres := principal_nu (n := 2) (by norm_num) hσ hT hadm (q := q) (L := L) (ℓ := ℓ)
      (Y := Y) (Q := Q1 θ P) (C1 := C1) (C2 := C2) (C3 := C3) hT1 hℓ1 hℓL hY0 rfl hYL
      (fun i => by
        have h := (hSc i q hq hL40 hy2 hyq (1 / 4) (by norm_num) (by norm_num)).1
        rw [show (2 : ℤ) - 1 - (i : ℤ) = 1 - i by ring]
        exact h)
    have key := hfinal _ _ ((((q : ℝ) - 1) * mw σ T *
        (L ^ 2 / 2 - L * Real.log (ylen θ q) * intP P) : ℝ) : ℂ) 2 (Q1 θ P 0) _ ?_ hPR1 hres
      (le_max_left _ _)
    · exact key.trans (le_of_eq (by norm_num))
    · rw [Q1_zero_admissible P hP hθ0.ne']
      have hlogy : Real.log (ylen θ q) = θ * L := by
        unfold ylen; rw [Real.log_rpow hq0]; rfl
      rw [hlogy]
      have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
      push_cast
      field_simp
  · -- ν = 2
    have hres := principal_nu (n := 3) (by norm_num) hσ hT hadm (q := q) (L := L) (ℓ := ℓ)
      (Y := Y) (Q := Q2 θ P) (C1 := C1) (C2 := C2) (C3 := C3) hT2 hℓ1 hℓL hY0 rfl hYL
      (fun i => by
        have h := (hSc i q hq hL40 hy2 hyq (1 / 4) (by norm_num) (by norm_num)).2
        rw [show (3 : ℤ) - 1 - (i : ℤ) = 2 - i by ring]
        exact h)
    have key := hfinal _ _ ((((q : ℝ) - 1) * mw σ T * L ^ 3 * Q2 θ P 0 : ℝ) : ℂ) 3
      (Q2 θ P 0) _ ?_ hPR2 hres (le_max_right _ _)
    · exact key
    · have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
      push_cast
      field_simp

end ZetaGap.Paper1
