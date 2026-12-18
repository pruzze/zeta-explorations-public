/-
  ZetaGap/Paper1/S5Twisted.lean -- Theorem thm:twisted of paper 1 (milestone M5d),
  lines 1649-1730, assembled:

  Φ_κ(α,β,t) = (q−1)/2 · 𝓜_κ(α,β,t) + O_{ε,C₀,P,θ}(y q^{1/2+ε}(1+|t|)^{1/2+ε} + q^{3/4+ε})

  uniformly for q prime with L ≥ 8C₀, κ ∈ {0,1}, |t| ≤ q and |α|, |β| ≤ C₀/L, where 𝓜_κ is
  taken in its holomorphic extension `MkExt` (equal to the paper's 𝓜_κ for α+β ≠ 0,
  `MkExt_eq_Mk`; its holomorphy is S5TwistHolo.lean). Under `ZetaRHBounds` (Lemma lem:zetaRH)
  through Lemma lem:Ssum(b).

  Proof: Φ_κ = Σ(α,β) + 𝒳_κΣ(−β,−α) (S5TwistExpand.lean); Σ = (q−1)/2(diagonal − restored
  terms) + off-diagonal; the diagonal is D_κ (S5TwistDiag.lean), the off-diagonal part is
  ≪ y q^{1/2+ε}(1+|t|)^{1/2+ε} (S5TwistOff.lean), the restored terms ≪ y²/q (S5TwistRest.lean);
  D_κ + 𝒳_κD*_κ = 𝓜_κ^ext + R_κ + 𝒳_κR*_κ by definition, and the remaining integrals
  R_κ, R*_κ are ≪ q^{−1/4}y^ε (S5Remaining.lean).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition).
-/
import ZetaGap.Paper1.S5TwistExpand
import ZetaGap.Paper1.S5TwistRest
import ZetaGap.Paper1.S5TwistDiag
import ZetaGap.Paper1.S5TwistOff

open Complex MeasureTheory Filter Topology Set DirichletCharacter Finset

namespace ZetaGap.Paper1

/-- **𝓜_κ^ext = 𝓜_κ off α+β = 0** (lines 1709-1716): under `ZetaRHBounds`, for θ > 0, P(0) = 0,
    q ≥ 2 with L ≥ 8C₀, κ ≤ 1, ‖α‖, ‖β‖ ≤ C₀/L and α+β ≠ 0, the holomorphic extension `MkExt`
    equals the paper's formula ζ(1+α+β)S(β,α) + 𝒳_κζ(1−α−β)S(−α,−β) (`Mk`). The hypothesis
    `ZetaRHBounds` comes from `DK_add_XK_DKstar`, used in the proof; the identity itself does
    not need RH (statement reviews of group E), and every consumer is under RH. -/
theorem MkExt_eq_Mk (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {C₀ : ℝ} {q : ℕ} (hq : 2 ≤ q) (hL8 : 8 * C₀ ≤ Lq q) {κ : ℕ}
    (hκ : κ ≤ 1) {α β : ℂ} (hα : ‖α‖ ≤ C₀ / Lq q) (hβ : ‖β‖ ≤ C₀ / Lq q) (hαβ : α + β ≠ 0)
    (t : ℝ) : MkExt θ P q κ α β t = Mk θ P q κ α β t := by
  have h := DK_add_XK_DKstar hZ hθ hP0 hq hL8 hκ hα hβ hαβ t
  unfold MkExt
  linear_combination h

/-- ⌊y⌋ < q for θ < 1 and q ≥ 2. -/
theorem floor_ylen_lt {θ : ℝ} (hθ1 : θ < 1) {q : ℕ} (hq : 2 ≤ q) : ⌊ylen θ q⌋₊ < q := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy : ylen θ q < q := by
    unfold ylen
    calc (q : ℝ) ^ θ < (q : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq1 hθ1
      _ = q := Real.rpow_one _
  have := Nat.floor_le_of_le (R := ℝ) (n := q) hy.le
  rcases this.lt_or_eq with h | h
  · exact h
  · exfalso
    have h2 : ((⌊ylen θ q⌋₊ : ℕ) : ℝ) ≤ ylen θ q := Nat.floor_le (by unfold ylen; positivity)
    rw [h] at h2
    linarith

/-- y² ≤ y q^{1/2} for θ ≤ 1/2. -/
theorem ylen_sq_le {θ : ℝ} (hθ2 : θ ≤ 1 / 2) {q : ℕ} (hq : 1 ≤ q) :
    ylen θ q ^ 2 ≤ ylen θ q * (q : ℝ) ^ (1 / 2 : ℝ) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hy0 : 0 ≤ ylen θ q := by unfold ylen; positivity
  rw [sq]
  gcongr
  unfold ylen
  exact Real.rpow_le_rpow_of_exponent_le hq1 hθ2

/-- **The first sum of Φ_κ minus (q−1)/2 D_κ** (lines 1670-1708): for 0 < θ ≤ 1/2, C₀ ≥ 1,
    ε > 0 there is K with ‖Σ(α,β) − (q−1)/2 D_κ(α,β)‖ ≤ K y q^{1/2+ε}(1+|t|)^{1/2+ε} for q prime
    with L ≥ 8C₀, κ ≤ 1, |t| ≤ q, ‖α‖, ‖β‖ ≤ C₀/L. No RH input. -/
theorem twistSum_sub_le {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (P : Polynomial ℝ) {C₀ : ℝ}
    (hC₀ : 1 ≤ C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ q : ℕ, q.Prime → 8 * C₀ ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 → ∀ t : ℝ, |t| ≤ q →
      ∀ α β : ℂ, ‖α‖ ≤ C₀ / Lq q → ‖β‖ ≤ C₀ / Lq q →
        ‖twistSum θ P q κ α β t - ((q : ℂ) - 1) / 2 * lineInt (Dker θ P q κ α β t) 1‖ ≤
          K * (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε)) := by
  obtain ⟨Ko, hKo⟩ := offSum_bound hθ hθ2 P hC₀ hε
  obtain ⟨Kr, hKr⟩ := diagRest_bound hθ P hC₀
  refine ⟨max Ko 0 + max Kr 0, fun q hq hL8 κ hκ t ht α β hα hβ => ?_⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hL : 0 < Lq q := Lq_pos hq2
  have hCL : C₀ / Lq q ≤ 1 / 8 := by rw [div_le_iff₀ hL]; linarith
  have hα8 : ‖α‖ ≤ 1 / 8 := hα.trans hCL
  have hβ8 : ‖β‖ ≤ 1 / 8 := hβ.trans hCL
  have hYq := floor_ylen_lt (by linarith : θ < 1) hq2
  rw [twistSum_eq_diag_off θ P hq hYq hκ hα8 hβ8 t, diagFull_eq_lineInt θ P (by omega : 1 ≤ q) hκ hα8 hβ8 t]
  have e : ((q : ℂ) - 1) / 2 * (lineInt (Dker θ P q κ α β t) 1 - diagRest θ P q κ α β t) +
      offSum θ P q κ α β t - ((q : ℂ) - 1) / 2 * lineInt (Dker θ P q κ α β t) 1 =
      offSum θ P q κ α β t - ((q : ℂ) - 1) / 2 * diagRest θ P q κ α β t := by ring
  rw [e]
  have hy0 : 0 ≤ ylen θ q := by unfold ylen; positivity
  set E : ℝ := ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) with hE
  have hE0 : 0 ≤ E := by positivity
  have hcn : ‖((q : ℂ) - 1) / 2‖ ≤ q / 2 := by
    rw [norm_div, show ((q : ℂ) - 1) = (((q : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    simp only [Complex.norm_ofNat]
    linarith
  have hr := hKr q hq hL8 hYq κ hκ t ht α β hα hβ
  have hy2 : ylen θ q ^ 2 ≤ E := by
    refine (ylen_sq_le hθ2 (by omega : 1 ≤ q)).trans ?_
    rw [hE, mul_assoc]
    have h1 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have h2 : (1 : ℝ) ≤ (1 + |t|) ^ (1 / 2 + ε) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by linarith)
    have h3 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) := by
      have : 0 ≤ (q : ℝ) ^ (1 / 2 + ε) := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_left h3 hy0
  calc ‖offSum θ P q κ α β t - ((q : ℂ) - 1) / 2 * diagRest θ P q κ α β t‖
      ≤ ‖offSum θ P q κ α β t‖ + ‖((q : ℂ) - 1) / 2‖ * ‖diagRest θ P q κ α β t‖ := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
    _ ≤ max Ko 0 * E + q / 2 * (max Kr 0 * ylen θ q ^ 2 / q) := by
        gcongr
        · exact (hKo q hq hL8 κ hκ t ht α β hα hβ).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0)
        · exact hr.trans (by gcongr; exact le_max_left _ _)
    _ = max Ko 0 * E + max Kr 0 / 2 * ylen θ q ^ 2 := by field_simp
    _ ≤ max Ko 0 * E + max Kr 0 * E := by
        have hKr0 : 0 ≤ max Kr 0 := le_max_right _ _
        have : max Kr 0 / 2 * ylen θ q ^ 2 ≤ max Kr 0 * E := by
          calc max Kr 0 / 2 * ylen θ q ^ 2 ≤ max Kr 0 * ylen θ q ^ 2 := by
                nlinarith [sq_nonneg (ylen θ q)]
            _ ≤ max Kr 0 * E := mul_le_mul_of_nonneg_left hy2 hKr0
        linarith
    _ = (max Ko 0 + max Kr 0) * E := by ring

/-- q · q^{−1/4} y^ε ≤ q^{3/4+ε} for q ≥ 1, 0 < θ ≤ 1, ε > 0. -/
theorem q_mul_rem_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε : 0 < ε) :
    (q : ℝ) * ((q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε) ≤ (q : ℝ) ^ (3 / 4 + ε) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hy : ylen θ q ^ ε ≤ (q : ℝ) ^ ε := by
    unfold ylen
    rw [← Real.rpow_mul hq0.le]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by nlinarith)
  have e : (q : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ)) = (q : ℝ) ^ (3 / 4 : ℝ) := by
    rw [show (3 / 4 : ℝ) = 1 + (-(1 / 4 : ℝ)) by norm_num, Real.rpow_add hq0, Real.rpow_one]
  calc (q : ℝ) * ((q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε)
      = (q : ℝ) ^ (3 / 4 : ℝ) * ylen θ q ^ ε := by rw [← e]; ring
    _ ≤ (q : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ^ ε := by gcongr
    _ = (q : ℝ) ^ (3 / 4 + ε) := (Real.rpow_add hq0 _ _).symm

/-- 3 ≤ q when L ≥ 8C₀ with C₀ ≥ 1, q ≥ 2. -/
theorem three_le_of_Lq {q : ℕ} (hq : 2 ≤ q) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hL8 : 8 * C₀ ≤ Lq q) :
    3 ≤ q := by
  by_contra h
  have : q = 2 := by omega
  subst this
  have : Lq 2 < 1 := by
    unfold Lq
    have := Real.log_two_lt_d9
    push_cast
    linarith
  linarith

/-- **Theorem thm:twisted** (lines 1649-1659): assume `ZetaRHBounds` (Lemma lem:zetaRH, the RH
    input), 0 < θ < 1/2, P(0) = 0, C₀ ≥ 1 and ε > 0. There is K = K(θ,P,C₀,ε) such that for
    every prime q with L ≥ 8C₀, κ ∈ {0,1}, real t with |t| ≤ q and ‖α‖, ‖β‖ ≤ C₀/L,
    ‖Φ_κ(α,β,t) − (q−1)/2 · 𝓜_κ(α,β,t)‖ ≤ K (y q^{1/2+ε}(1+|t|)^{1/2+ε} + q^{3/4+ε}),
    with 𝓜_κ in its extension `MkExt` (= the paper's 𝓜_κ for α+β ≠ 0, `MkExt_eq_Mk`; holomorphic
    in (α,β) on the polydisc, S5TwistHolo.lean). The bound holds on the whole polydisc directly,
    including α+β = 0, without the continuity argument of lines 1728-1730. -/
theorem thm_twisted (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) [NeZero q], q.Prime → 8 * C₀ ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 →
      ∀ t : ℝ, |t| ≤ q → ∀ α β : ℂ, ‖α‖ ≤ C₀ / Lq q → ‖β‖ ≤ C₀ / Lq q →
        ‖PhiK θ P q κ α β t - ((q : ℂ) - 1) / 2 * MkExt θ P q κ α β t‖ ≤
          K * (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
            (q : ℝ) ^ (3 / 4 + ε)) := by
  obtain ⟨K1, hK1⟩ := twistSum_sub_le hθ hθ2.le P hC₀ hε
  obtain ⟨KR, hKR⟩ := remaining_integral_bound hZ hθ hP0 C₀ hε
  obtain ⟨KX, hKX0, hKX⟩ := exists_norm_XK_le
  set A : ℝ := 1 + KX * Real.exp (4 * C₀) with hA
  have hA1 : 1 ≤ A := by have : 0 ≤ KX * Real.exp (4 * C₀) := by positivity
                         linarith
  refine ⟨max K1 0 * A + max KR 0 * A,
    fun q _ hq hL8 κ hκ t ht α β hα hβ => ?_⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hq3 : 3 ≤ q := three_le_of_Lq hq2 hC₀ hL8
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hL : 0 < Lq q := Lq_pos hq2
  have hCL : C₀ / Lq q ≤ 1 / 8 := by rw [div_le_iff₀ hL]; linarith
  have hα8 : ‖α‖ ≤ 1 / 8 := hα.trans hCL
  have hβ8 : ‖β‖ ≤ 1 / 8 := hβ.trans hCL
  have hα' : ‖-α‖ ≤ C₀ / Lq q := by rwa [norm_neg]
  have hβ' : ‖-β‖ ≤ C₀ / Lq q := by rwa [norm_neg]
  rw [PhiK_eq_twistSum θ P hq hκ hα8 hβ8 t]
  set c : ℂ := ((q : ℂ) - 1) / 2 with hc
  set X := XK κ q α β t with hX
  set D := lineInt (Dker θ P q κ α β t) 1
  set D' := lineInt (Dker θ P q κ (-β) (-α) t) 1
  set R := lineInt (Dker θ P q κ α β t) (-1 / 4)
  set R' := lineInt (Dker θ P q κ (-β) (-α) t) (-1 / 4)
  have e : twistSum θ P q κ α β t + X * twistSum θ P q κ (-β) (-α) t - c * MkExt θ P q κ α β t =
      (twistSum θ P q κ α β t - c * D) + X * (twistSum θ P q κ (-β) (-α) t - c * D') +
        (c * R + X * (c * R')) := by
    unfold MkExt; ring
  rw [e]
  set E : ℝ := ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) with hE
  set F : ℝ := (q : ℝ) ^ (3 / 4 + ε) with hF
  have hy0 : 0 ≤ ylen θ q := by unfold ylen; positivity
  have hE0 : 0 ≤ E := by positivity
  have hF0 : 0 ≤ F := by positivity
  have h1 : ‖twistSum θ P q κ α β t - c * D‖ ≤ max K1 0 * E :=
    (hK1 q hq hL8 κ hκ t ht α β hα hβ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0)
  have h2 : ‖twistSum θ P q κ (-β) (-α) t - c * D'‖ ≤ max K1 0 * E :=
    (hK1 q hq hL8 κ hκ t ht (-β) (-α) hβ' hα').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0)
  have hX : ‖X‖ ≤ KX * Real.exp (4 * C₀) := hKX C₀ q hq3 κ hκ α β hα8 hβ8 hα hβ t ht
  have hcn : ‖c‖ ≤ q := by
    rw [hc, norm_div, show ((q : ℂ) - 1) = (((q : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    simp only [Complex.norm_ofNat]
    linarith
  have hrem : ∀ R0 : ℂ, ‖R0‖ ≤ KR * (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε →
      ‖c * R0‖ ≤ max KR 0 * F := by
    intro R0 hR0
    have hQ : 0 ≤ (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε := by positivity
    rw [norm_mul]
    calc ‖c‖ * ‖R0‖ ≤ (q : ℝ) * (max KR 0 * ((q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε)) := by
          gcongr
          exact hR0.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hQ)
      _ = max KR 0 * ((q : ℝ) * ((q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε)) := by ring
      _ ≤ max KR 0 * F :=
          mul_le_mul_of_nonneg_left (q_mul_rem_le hθ (by linarith) (by omega) hε)
            (le_max_right _ _)
  have h3 : ‖c * R‖ ≤ max KR 0 * F := hrem R (hKR q hq2 hL8 κ hκ α β hα hβ t).2
  have h4 : ‖c * R'‖ ≤ max KR 0 * F := hrem R' (hKR q hq2 hL8 κ hκ (-β) (-α) hβ' hα' t).2
  have hXA : ‖X‖ ≤ A - 1 := by rw [hA]; linarith
  have hK10 : 0 ≤ max K1 0 := le_max_right _ _
  have hKR0 : 0 ≤ max KR 0 := le_max_right _ _
  calc ‖(twistSum θ P q κ α β t - c * D) + X * (twistSum θ P q κ (-β) (-α) t - c * D') +
        (c * R + X * (c * R'))‖
      ≤ ‖twistSum θ P q κ α β t - c * D‖ + ‖X‖ * ‖twistSum θ P q κ (-β) (-α) t - c * D'‖ +
          (‖c * R‖ + ‖X‖ * ‖c * R'‖) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
        · exact le_of_eq (by rw [norm_mul X])
        · exact (norm_add_le _ _).trans (le_of_eq (by rw [norm_mul X]))
    _ ≤ max K1 0 * E + (A - 1) * (max K1 0 * E) + (max KR 0 * F + (A - 1) * (max KR 0 * F)) := by
        have hA0 : 0 ≤ A - 1 := by linarith
        gcongr
    _ = (max K1 0 * A + max KR 0 * A) * (E + F) - (max K1 0 * A * F + max KR 0 * A * E) := by
        ring
    _ ≤ (max K1 0 * A + max KR 0 * A) * (E + F) := by
        have : 0 ≤ max K1 0 * A * F + max KR 0 * A * E := by positivity
        linarith

end ZetaGap.Paper1
