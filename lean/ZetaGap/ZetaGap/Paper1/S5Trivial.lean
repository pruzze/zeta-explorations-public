/-
  ZetaGap/Paper1/S5Trivial.lean -- Lemma lem:trivial of paper 1 (milestone M5d), lines
  1792-1814, in the range |t| ≤ q:

  Σ_{χ≠χ₀} |LM(1/2+it,χ)|² and Σ_{χ≠χ₀} |L'M(1/2+it,χ)|² are
  ≪ qL⁸ + (y q^{1/2+ε}(1+|t|)^{1/2+ε} + q^{3/4+ε})L²,

  under `ZetaRHBounds`, for q prime with L ≥ 24 (`lemTrivial_small_t`).

  Proof (the paper's): Theorem thm:twisted with C₀ = 3; |𝓜_κ| ≪ L⁴ where |α+β| ≥ 1/(2L)
  (S5TrivialPrep.lean), and on the whole polydisc |α|, |β| ≤ 1/L by the maximum principle in α
  on circles of radius 1/L (`norm_MkExt_le_L4`; the paper says "Cauchy's formula"); Φ_κ(0,0,t)
  and ∂_α∂_βΦ_κ(0,0,t) are the two sums over the characters of parity κ (S5TrivialPrep.lean),
  and the mixed derivative is bounded by the Cauchy estimate on the torus |α| = |β| = 1/L
  (S5TorusCauchy.lean), which costs L².

  Deviations: (1) the finitely many q with L < 24 ("bounded on |t| ≤ q by continuity") are
  excluded — the statement is for L ≥ 24, which is what the consumer (Theorem thm:cont, as
  q → ∞) uses; (2) the range |t| > q (partial summation for L(1/2+it,χ)) is not formalised.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition).
-/
import ZetaGap.Paper1.S5Twisted
import ZetaGap.Paper1.S5TwistHolo
import ZetaGap.Paper1.S5TrivialPrep
import ZetaGap.Paper1.S5TorusCauchy

open Complex MeasureTheory Filter Topology Set DirichletCharacter Finset

namespace ZetaGap.Paper1

/-- **|𝓜_κ| ≪ L⁴ on the polydisc |α|, |β| ≤ 1/L** (lines 1802-1807): under `ZetaRHBounds`,
    for θ > 0 and P(0) = 0 there is K with ‖𝓜_κ^ext(α,β,t)‖ ≤ K L⁴ for q ≥ 3 with L ≥ 24,
    κ ≤ 1, |t| ≤ q and ‖α‖, ‖β‖ ≤ 1/L. -/
theorem norm_MkExt_le_L4 (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) :
    ∃ K : ℝ, ∀ q : ℕ, 3 ≤ q → 24 ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 → ∀ t : ℝ, |t| ≤ q →
      ∀ α β : ℂ, ‖α‖ ≤ 1 / Lq q → ‖β‖ ≤ 1 / Lq q → ‖MkExt θ P q κ α β t‖ ≤ K * Lq q ^ 4 := by
  obtain ⟨K, hK⟩ := norm_Mk_le_L4 hθ P
  refine ⟨K, fun q hq hL κ hκ t ht α β hα hβ => ?_⟩
  have hq2 : 2 ≤ q := by omega
  have hL0 : 0 < Lq q := by linarith
  have hL8 : 8 * (3 : ℝ) ≤ Lq q := by linarith
  have h13 : 1 / Lq q ≤ 3 / Lq q := by gcongr; norm_num
  -- the formula holds where |α'+β| ≥ 1/(2L), |α'| ≤ 3/L
  have hfor : ∀ a : ℂ, ‖a‖ ≤ 3 / Lq q → 1 / (2 * Lq q) ≤ ‖a + β‖ →
      ‖MkExt θ P q κ a β t‖ ≤ K * Lq q ^ 4 := by
    intro a ha hab
    have hne : a + β ≠ 0 := by
      intro h; rw [h, norm_zero] at hab
      have : 0 < 1 / (2 * Lq q) := by positivity
      linarith
    rw [MkExt_eq_Mk hZ hθ hP0 hq2 hL8 hκ ha (hβ.trans h13) hne t]
    exact hK q hq hL κ hκ t ht a β ha (hβ.trans h13) hab
  by_cases hab : 1 / (2 * Lq q) ≤ ‖α + β‖
  · exact hfor α (hα.trans h13) hab
  push Not at hab
  -- maximum principle in α on the disc of radius 1/L around α
  set r : ℝ := 1 / Lq q with hr
  have hr0 : 0 < r := by positivity
  have hr8 : 2 * r < 1 / 8 := by
    have : 1 / Lq q ≤ 1 / 24 := by
      rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    rw [hr]; linarith
  have hβ8 : ‖β‖ < 1 / 8 := by linarith
  have hd := differentiableOn_MkExt_fst hθ P hq2 hκ t hβ8
  have hsub : Metric.closedBall α r ⊆ Metric.ball (0 : ℂ) (1 / 8) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖z‖ = ‖(z - α) + α‖ := by ring_nf
      _ ≤ ‖z - α‖ + ‖α‖ := norm_add_le _ _
      _ ≤ r + r := add_le_add hz hα
      _ < 1 / 8 := by linarith
  have hdc : DiffContOnCl ℂ (fun a => MkExt θ P q κ a β t) (Metric.ball α r) := by
    refine (hd.mono ?_).diffContOnCl
    rw [closure_ball α hr0.ne']
    exact hsub
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc ?_
    (subset_closure (Metric.mem_ball_self hr0))
  intro z hz
  rw [frontier_ball α hr0.ne', mem_sphere_iff_norm] at hz
  have hz3 : ‖z‖ ≤ 3 / Lq q := by
    calc ‖z‖ = ‖(z - α) + α‖ := by ring_nf
      _ ≤ ‖z - α‖ + ‖α‖ := norm_add_le _ _
      _ ≤ r + r := by rw [hz]; exact add_le_add le_rfl hα
      _ ≤ 3 / Lq q := by rw [hr]; ring_nf; gcongr; norm_num
  refine hfor z hz3 ?_
  have : r ≤ ‖z + β‖ + ‖α + β‖ := by
    rw [← hz]
    calc ‖z - α‖ = ‖(z + β) - (α + β)‖ := by ring_nf
      _ ≤ ‖z + β‖ + ‖α + β‖ := norm_sub_le _ _
  have e : 1 / (2 * Lq q) = r / 2 := by rw [hr]; field_simp
  rw [e]
  linarith

/-- The bound for Φ_κ on the polydisc |α|, |β| ≤ 1/L (Theorem thm:twisted with C₀ = 3 and
    `norm_MkExt_le_L4`). -/
theorem norm_PhiK_le_L4 (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q], q.Prime → 24 ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 →
      ∀ t : ℝ, |t| ≤ q → ∀ α β : ℂ, ‖α‖ ≤ 1 / Lq q → ‖β‖ ≤ 1 / Lq q →
        ‖PhiK θ P q κ α β t‖ ≤ K * (q * Lq q ^ 4 +
          (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
            (q : ℝ) ^ (3 / 4 + ε))) := by
  obtain ⟨K1, hK1⟩ := thm_twisted hZ hθ hθ2 hP0 (C₀ := 3) (by norm_num) hε
  obtain ⟨K2, hK2⟩ := norm_MkExt_le_L4 hZ hθ hP0
  refine ⟨max K1 0 + max K2 0, by positivity, fun q _ hq hL κ hκ t ht α β hα hβ => ?_⟩
  have hq3 : 3 ≤ q := three_le_of_Lq hq.two_le (C₀ := 3) (by norm_num) (by linarith)
  have hL0 : 0 < Lq q := by linarith
  have h13 : 1 / Lq q ≤ 3 / Lq q := by gcongr; norm_num
  have h1 := hK1 q hq (by linarith) κ hκ t ht α β (hα.trans h13) (hβ.trans h13)
  have h2 := hK2 q hq3 hL κ hκ t ht α β hα hβ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  set E : ℝ := ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)
  have hE0 : 0 ≤ E := by
    have : 0 ≤ ylen θ q := by unfold ylen; positivity
    positivity
  have hcn : ‖((q : ℂ) - 1) / 2‖ ≤ q := by
    rw [norm_div, show ((q : ℂ) - 1) = (((q : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    simp only [Complex.norm_ofNat]
    linarith
  have hL4 : 0 ≤ Lq q ^ 4 := by positivity
  calc ‖PhiK θ P q κ α β t‖
      = ‖(PhiK θ P q κ α β t - ((q : ℂ) - 1) / 2 * MkExt θ P q κ α β t) +
          ((q : ℂ) - 1) / 2 * MkExt θ P q κ α β t‖ := by congr 1; ring
    _ ≤ ‖PhiK θ P q κ α β t - ((q : ℂ) - 1) / 2 * MkExt θ P q κ α β t‖ +
        ‖((q : ℂ) - 1) / 2‖ * ‖MkExt θ P q κ α β t‖ :=
        (norm_add_le _ _).trans (le_of_eq (by rw [norm_mul]))
    _ ≤ max K1 0 * E + q * (max K2 0 * Lq q ^ 4) := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0)
        · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL4)
    _ ≤ (max K1 0 + max K2 0) * (q * Lq q ^ 4 + E) := by
        have : 0 ≤ max K1 0 := le_max_right _ _
        have : 0 ≤ max K2 0 := le_max_right _ _
        have : 0 ≤ (q : ℝ) * Lq q ^ 4 := by positivity
        nlinarith

/-- **Lemma lem:trivial, the range |t| ≤ q** (lines 1792-1807): assume `ZetaRHBounds`,
    0 < θ < 1/2, P(0) = 0, ε > 0. There is K such that for every prime q with L ≥ 24 and
    every real t with |t| ≤ q,
    Σ_{χ≠χ₀} |L(1/2+it,χ)M(1/2+it,χ)|² ≤ K (qL⁸ + (y q^{1/2+ε}(1+|t|)^{1/2+ε} + q^{3/4+ε})L²)
    and the same for Σ_{χ≠χ₀} |L'(1/2+it,χ)M(1/2+it,χ)|².
    (The proof gives qL⁴ resp. qL⁶ in place of qL⁸.) -/
theorem lemTrivial_small_t (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) [NeZero q], q.Prime → 24 ≤ Lq q → ∀ t : ℝ, |t| ≤ q →
      (∑ χ ∈ nonprincipal q, ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
        K * (q * Lq q ^ 8 + (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
          (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 2)) ∧
      (∑ χ ∈ nonprincipal q,
          ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
        K * (q * Lq q ^ 8 + (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
          (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 2)) := by
  obtain ⟨K0, hK00, hK0⟩ := norm_PhiK_le_L4 hZ hθ hθ2 hP0 hε
  refine ⟨2 * K0, fun q _ hq hL t ht => ?_⟩
  have hL0 : 0 < Lq q := by linarith
  have hL1 : 1 ≤ Lq q := by linarith
  set E : ℝ := ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)
    with hE
  have hE0 : 0 ≤ E := by
    have : 0 ≤ ylen θ q := by unfold ylen; positivity
    positivity
  set B : ℝ := K0 * (q * Lq q ^ 4 + E) with hB
  have hPhi : ∀ κ : ℕ, κ ≤ 1 → ∀ α β : ℂ, ‖α‖ ≤ 1 / Lq q → ‖β‖ ≤ 1 / Lq q →
      ‖PhiK θ P q κ α β t‖ ≤ B := fun κ hκ α β hα hβ => hK0 q hq hL κ hκ t ht α β hα hβ
  have h00 : ‖(0 : ℂ)‖ ≤ 1 / Lq q := by rw [norm_zero]; positivity
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hfin : B ≤ K0 * (q * Lq q ^ 8 + E * Lq q ^ 2) := by
    have h4 : Lq q ^ 4 ≤ Lq q ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
    have h2 : 1 ≤ Lq q ^ 2 := one_le_pow₀ hL1
    rw [hB]
    gcongr
    · nlinarith
  have hfin2 : B * Lq q ^ 2 ≤ K0 * (q * Lq q ^ 8 + E * Lq q ^ 2) := by
    have h6 : Lq q ^ 6 ≤ Lq q ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
    rw [hB]
    have : K0 * (q * Lq q ^ 4 + E) * Lq q ^ 2 = K0 * (q * Lq q ^ 6 + E * Lq q ^ 2) := by ring
    rw [this]
    gcongr
  constructor
  · have hsplit : ((∑ χ ∈ nonprincipal q,
        ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 : ℝ) : ℂ) =
        PhiK θ P q 0 0 0 t + PhiK θ P q 1 0 0 t := by
      rw [PhiK_zero_zero, PhiK_zero_zero]
      push_cast
      exact sum_nonprincipal_parity _
    have hnn : 0 ≤ ∑ χ ∈ nonprincipal q,
        ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc ∑ χ ∈ nonprincipal q, ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2
        = ‖((∑ χ ∈ nonprincipal q,
            ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ ≤ ‖PhiK θ P q 0 0 0 t‖ + ‖PhiK θ P q 1 0 0 t‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ B + B := add_le_add (hPhi 0 (by norm_num) 0 0 h00 h00) (hPhi 1 le_rfl 0 0 h00 h00)
      _ ≤ 2 * K0 * (q * Lq q ^ 8 + E * Lq q ^ 2) := by linarith
  · -- the mixed derivatives, by the Cauchy estimate on the torus |α| = |β| = 1/L
    have hD : ∀ κ : ℕ, κ ≤ 1 →
        ‖deriv (fun α => deriv (fun β => PhiK θ P q κ α β t) 0) 0‖ ≤ B * Lq q ^ 2 := by
      intro κ hκ
      have hPd := differentiable_PhiK θ P κ t (q := q)
      have hr : (0 : ℝ) < 1 / Lq q := by positivity
      have hrR : 1 / Lq q < 1 := by rw [div_lt_one hL0]; linarith
      have h := norm_deriv_deriv_le_of_torus_twc (f := fun a b => PhiK θ P q κ a b t)
        (c₁ := 0) (c₂ := 0) (M := B) hr hrR hPd.continuous.continuousOn
        (fun b _ => fun a _ => by
          have h1 : DifferentiableAt ℂ (fun x : ℂ => (x, b)) a :=
            differentiableAt_id.prodMk (differentiableAt_const b)
          exact ((hPd (a, b)).comp a h1).differentiableWithinAt)
        (fun a _ => fun b _ => by
          have h1 : DifferentiableAt ℂ (fun x : ℂ => (a, x)) b :=
            (differentiableAt_const a).prodMk differentiableAt_id
          exact ((hPd (a, b)).comp b h1).differentiableWithinAt)
        (fun a b ha hb => hPhi κ hκ a b (by rw [sub_zero] at ha; rw [ha])
          (by rw [sub_zero] at hb; rw [hb]))
      refine h.trans (le_of_eq ?_)
      field_simp
    have hsplit : ((∑ χ ∈ nonprincipal q,
        ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 : ℝ) : ℂ) =
        deriv (fun α => deriv (fun β => PhiK θ P q 0 α β t) 0) 0 +
          deriv (fun α => deriv (fun β => PhiK θ P q 1 α β t) 0) 0 := by
      rw [deriv_deriv_PhiK_zero, deriv_deriv_PhiK_zero]
      push_cast
      exact sum_nonprincipal_parity _
    have hnn : 0 ≤ ∑ χ ∈ nonprincipal q,
        ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc ∑ χ ∈ nonprincipal q,
          ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2
        = ‖((∑ χ ∈ nonprincipal q,
            ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ ≤ ‖deriv (fun α => deriv (fun β => PhiK θ P q 0 α β t) 0) 0‖ +
          ‖deriv (fun α => deriv (fun β => PhiK θ P q 1 α β t) 0) 0‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ B * Lq q ^ 2 + B * Lq q ^ 2 := add_le_add (hD 0 (by norm_num)) (hD 1 le_rfl)
      _ ≤ 2 * K0 * (q * Lq q ^ 8 + E * Lq q ^ 2) := by linarith

end ZetaGap.Paper1
