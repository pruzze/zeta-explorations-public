/-
  ZetaGap/Paper1/S5TrivialPrep.lean -- ingredients of Lemma lem:trivial of paper 1
  (milestone M5d), lines 1792-1814, that do not use Theorem thm:twisted:

  * the sum over χ ≠ χ₀ splits into the two parities (`sum_nonprincipal_parity`);
  * Φ_κ(0,0,t) = Σ_{χ of parity κ} |LM(1/2+it,χ)|² (`PhiK_zero_zero`) and
    ∂_α∂_β Φ_κ(0,0,t) = Σ_{χ of parity κ} |L'M(1/2+it,χ)|² (`deriv_deriv_PhiK_zero`)
    (the sentence after the definition of Φ_κ, lines 1640-1642);
  * |ζ(1+s)| ≤ M_Z/|s| for 0 < |s| ≤ 1 (`exists_norm_zeta_one_add_le`), from the entire
    function Z(s) = (s−1)ζ(s) of S5DShift.lean;
  * |𝓜_κ(α,β,t)| ≪ L⁴ for |α|, |β| ≤ 3/L with |α+β| ≥ 1/(2L) and |t| ≤ q (`norm_Mk_le_L4`,
    lines 1803-1805: "|ζ(1 ± (α+β))| ≪ L and |S(ξ,η)| ≪ L³ trivially, so |𝓜_κ| ≪ L⁴ there").

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition).
-/
import ZetaGap.Paper1.S5TwistDefs
import ZetaGap.Paper1.LConj

open Complex MeasureTheory Filter Topology Set DirichletCharacter Finset ComplexConjugate

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-- The non-principal characters split by parity: Σ_{χ≠χ₀} f(χ) = Σ_{χ even} f(χ) + Σ_{χ odd} f(χ),
    with "χ of parity κ" written χ(−1) = (−1)^κ. -/
theorem sum_nonprincipal_parity (f : DirichletCharacter ℂ q → ℂ) :
    ∑ χ ∈ nonprincipal q, f χ =
      ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ 0), f χ +
        ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ 1), f χ := by
  rw [← Finset.sum_filter_add_sum_filter_not (nonprincipal q) (fun χ => χ (-1) = (-1) ^ 0)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext χ
  simp only [Finset.mem_filter, pow_zero, pow_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases χ.even_or_odd with h | h
    · exact absurd h h2
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2]; norm_num

theorem conj_half_add (t : ℝ) : conj ((1 / 2 : ℂ) + t * I) = 1 / 2 - t * I := by
  apply Complex.ext <;> simp

/-- Φ_κ(0,0,t) = Σ_{χ of parity κ} |L(1/2+it,χ)M(1/2+it,χ)|² (lines 1640-1642). -/
theorem PhiK_zero_zero (θ : ℝ) (P : Polynomial ℝ) (κ : ℕ) (t : ℝ) :
    PhiK θ P q κ 0 0 t =
      ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ),
        ((‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 : ℝ) : ℂ) := by
  unfold PhiK
  refine Finset.sum_congr rfl fun χ hχ => ?_
  have hχ1 : χ ≠ 1 := by
    have := (Finset.mem_filter.mp hχ).1
    simpa [nonprincipal] using this
  simp only [add_zero]
  rw [← conj_half_add, LFunction_inv_conj hχ1, M_inv_conj,
    Complex.sq_norm, ← Complex.mul_conj, map_mul]
  ring

/-- HasDerivAt of β ↦ L(a+β, χ) for χ ≠ 1. -/
theorem hasDerivAt_LFunction_add {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a β : ℂ) :
    HasDerivAt (fun β => LFunction χ (a + β)) (deriv (LFunction χ) (a + β)) β := by
  exact ((differentiable_LFunction hχ) (a + β)).hasDerivAt.comp_const_add a β

/-- **∂_α∂_β Φ_κ(0,0,t) = Σ_{χ of parity κ} |L'(1/2+it,χ)M(1/2+it,χ)|²** (lines 1640-1642). -/
theorem deriv_deriv_PhiK_zero (θ : ℝ) (P : Polynomial ℝ) (κ : ℕ) (t : ℝ) :
    deriv (fun α => deriv (fun β => PhiK θ P q κ α β t) 0) 0 =
      ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ),
        ((‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 : ℝ) : ℂ) := by
  set F := (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ) with hF
  have hne : ∀ χ ∈ F, χ ≠ 1 := fun χ hχ => by
    have := (Finset.mem_filter.mp hχ).1
    simpa [nonprincipal] using this
  set m1 : DirichletCharacter ℂ q → ℂ := fun χ => M θ P q χ (1 / 2 + t * I)
  set m2 : DirichletCharacter ℂ q → ℂ := fun χ => M θ P q χ⁻¹ (1 / 2 - t * I)
  have hinner : ∀ α : ℂ, deriv (fun β => PhiK θ P q κ α β t) 0 =
      ∑ χ ∈ F, LFunction χ (1 / 2 + α + t * I) * deriv (LFunction χ⁻¹) (1 / 2 - t * I) *
        m1 χ * m2 χ := by
    intro α
    have hd : HasDerivAt (fun β => PhiK θ P q κ α β t)
        (∑ χ ∈ F, LFunction χ (1 / 2 + α + t * I) * deriv (LFunction χ⁻¹) (1 / 2 - t * I) *
          m1 χ * m2 χ) 0 := by
      unfold PhiK
      refine HasDerivAt.fun_sum fun χ hχ => ?_
      have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr (hne χ hχ)
      have h := hasDerivAt_LFunction_add hχ' (1 / 2 - t * I) 0
      have e : (fun β : ℂ => LFunction χ⁻¹ (1 / 2 + β - t * I)) =
          fun β => LFunction χ⁻¹ (1 / 2 - t * I + β) := by
        funext β; ring_nf
      have h' : HasDerivAt (fun β : ℂ => LFunction χ⁻¹ (1 / 2 + β - t * I))
          (deriv (LFunction χ⁻¹) (1 / 2 - t * I)) 0 := by
        rw [e]; simpa using h
      exact ((h'.const_mul (LFunction χ (1 / 2 + α + t * I))).mul_const (m1 χ)).mul_const (m2 χ)
    exact hd.deriv
  have hfun : (fun α => deriv (fun β => PhiK θ P q κ α β t) 0) =
      fun α => ∑ χ ∈ F, LFunction χ (1 / 2 + α + t * I) *
        deriv (LFunction χ⁻¹) (1 / 2 - t * I) * m1 χ * m2 χ := funext hinner
  rw [hfun]
  have hd : HasDerivAt (fun α => ∑ χ ∈ F, LFunction χ (1 / 2 + α + t * I) *
        deriv (LFunction χ⁻¹) (1 / 2 - t * I) * m1 χ * m2 χ)
      (∑ χ ∈ F, deriv (LFunction χ) (1 / 2 + t * I) *
        deriv (LFunction χ⁻¹) (1 / 2 - t * I) * m1 χ * m2 χ) 0 := by
    refine HasDerivAt.fun_sum fun χ hχ => ?_
    have h := hasDerivAt_LFunction_add (hne χ hχ) (1 / 2 + t * I) 0
    have e : (fun α : ℂ => LFunction χ (1 / 2 + α + t * I)) =
        fun α => LFunction χ (1 / 2 + t * I + α) := by
      funext α; ring_nf
    have h' : HasDerivAt (fun α : ℂ => LFunction χ (1 / 2 + α + t * I))
        (deriv (LFunction χ) (1 / 2 + t * I)) 0 := by
      rw [e]; simpa using h
    exact ((h'.mul_const _).mul_const _).mul_const _
  rw [hd.deriv]
  refine Finset.sum_congr rfl fun χ hχ => ?_
  simp only [m1, m2]
  rw [← conj_half_add, deriv_LFunction_inv_conj (hne χ hχ), M_inv_conj, Complex.sq_norm,
    ← Complex.mul_conj, map_mul]
  ring

omit [NeZero q] in
/-- |ζ(1+s)| ≤ M_Z/|s| for 0 < |s| ≤ 1 (the pole of ζ at 1 is simple). -/
theorem exists_norm_zeta_one_add_le :
    ∃ MZ : ℝ, 0 ≤ MZ ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 → ‖riemannZeta (1 + s)‖ ≤ MZ / ‖s‖ := by
  obtain ⟨MZ, hMZ⟩ := (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn
    differentiable_Zfun.continuous.continuousOn
  refine ⟨max MZ 0, le_max_right _ _, fun s hs hs1 => ?_⟩
  have hmem : (1 + s) ∈ Metric.closedBall (1 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hs1
  have hZ := hMZ _ hmem
  have hne : (1 + s) ≠ 1 := by intro h; apply hs; linear_combination h
  rw [Zfun_of_ne_one hne, add_sub_cancel_left, norm_mul] at hZ
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
  rw [le_div_iff₀ hs0, mul_comm]
  exact hZ.trans (le_max_left _ _)

omit [NeZero q] in
/-- **|𝓜_κ| ≪ L⁴ away from α+β = 0** (lines 1803-1805): for θ > 0 there is K such that for
    q ≥ 3 with L ≥ 24, κ ≤ 1, |t| ≤ q and ‖α‖, ‖β‖ ≤ 3/L with ‖α+β‖ ≥ 1/(2L),
    ‖𝓜_κ(α,β,t)‖ ≤ K L⁴. -/
theorem norm_Mk_le_L4 {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) :
    ∃ K : ℝ, ∀ q : ℕ, 3 ≤ q → 24 ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 → ∀ t : ℝ, |t| ≤ q →
      ∀ α β : ℂ, ‖α‖ ≤ 3 / Lq q → ‖β‖ ≤ 3 / Lq q → 1 / (2 * Lq q) ≤ ‖α + β‖ →
        ‖Mk θ P q κ α β t‖ ≤ K * Lq q ^ 4 := by
  obtain ⟨MZ, hMZ0, hMZ⟩ := exists_norm_zeta_one_add_le
  obtain ⟨KS, hKS⟩ := norm_Ssum_le_L3 hθ P 3
  obtain ⟨KX, hKX0, hKX⟩ := exists_norm_XK_le
  set KS' := max KS 0
  refine ⟨2 * MZ * KS' * (1 + KX * Real.exp (4 * 3)),
    fun q hq hL24 κ hκ t ht α β hα hβ hαβ => ?_⟩
  have hL : 0 < Lq q := by linarith
  have h3L : 3 / Lq q ≤ 1 / 8 := by rw [div_le_iff₀ hL]; linarith
  have hα8 : ‖α‖ ≤ 1 / 8 := hα.trans h3L
  have hβ8 : ‖β‖ ≤ 1 / 8 := hβ.trans h3L
  have hs0 : α + β ≠ 0 := by
    intro h; rw [h, norm_zero] at hαβ
    have : 0 < 1 / (2 * Lq q) := by positivity
    linarith
  have hs1 : ‖α + β‖ ≤ 1 := (norm_add_le _ _).trans (by linarith)
  have hζ : ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 → 1 / (2 * Lq q) ≤ ‖s‖ →
      ‖riemannZeta (1 + s)‖ ≤ 2 * MZ * Lq q := by
    intro s hs hs1 hs2
    refine (hMZ s hs hs1).trans ?_
    have hsp : 0 < ‖s‖ := norm_pos_iff.mpr hs
    rw [div_le_iff₀ hsp]
    have : 1 ≤ 2 * Lq q * ‖s‖ := by
      rw [div_le_iff₀ (by positivity)] at hs2; linarith
    nlinarith
  have hz1 : ‖riemannZeta (1 + α + β)‖ ≤ 2 * MZ * Lq q := by
    rw [add_assoc]; exact hζ _ hs0 hs1 hαβ
  have hz2 : ‖riemannZeta (1 - α - β)‖ ≤ 2 * MZ * Lq q := by
    rw [show (1 : ℂ) - α - β = 1 + -(α + β) by ring]
    exact hζ _ (neg_ne_zero.mpr hs0) (by rwa [norm_neg]) (by rwa [norm_neg])
  have hq2 : 2 ≤ q := by omega
  have hre : ∀ z : ℂ, ‖z‖ ≤ 3 / Lq q → |z.re| ≤ 3 / Lq q := fun z hz => abs_re_le_of_norm_le hz
  have hneg : ∀ z : ℂ, ‖z‖ ≤ 3 / Lq q → |(-z).re| ≤ 3 / Lq q := fun z hz => by
    rw [neg_re, abs_neg]; exact abs_re_le_of_norm_le hz
  have hS1 : ‖Ssum θ P q β α‖ ≤ KS' * Lq q ^ 3 :=
    (hKS q hq2 β α (hre β hβ) (hre α hα)).trans (by gcongr; exact le_max_left _ _)
  have hS2 : ‖Ssum θ P q (-α) (-β)‖ ≤ KS' * Lq q ^ 3 :=
    (hKS q hq2 (-α) (-β) (hneg α hα) (hneg β hβ)).trans (by gcongr; exact le_max_left _ _)
  have hX : ‖XK κ q α β t‖ ≤ KX * Real.exp (4 * 3) := hKX 3 q hq κ hκ α β hα8 hβ8 hα hβ t ht
  have hKS0 : 0 ≤ KS' := le_max_right _ _
  unfold Mk
  calc ‖riemannZeta (1 + α + β) * Ssum θ P q β α +
        XK κ q α β t * riemannZeta (1 - α - β) * Ssum θ P q (-α) (-β)‖
      ≤ ‖riemannZeta (1 + α + β)‖ * ‖Ssum θ P q β α‖ +
        ‖XK κ q α β t‖ * ‖riemannZeta (1 - α - β)‖ * ‖Ssum θ P q (-α) (-β)‖ := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, le_refl]
    _ ≤ (2 * MZ * Lq q) * (KS' * Lq q ^ 3) +
        (KX * Real.exp (4 * 3)) * (2 * MZ * Lq q) * (KS' * Lq q ^ 3) := by gcongr
    _ = 2 * MZ * KS' * (1 + KX * Real.exp (4 * 3)) * Lq q ^ 4 := by ring

end ZetaGap.Paper1
