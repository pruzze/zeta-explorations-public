/-
  ZetaGap/Paper1/M8Zeta.lean -- Lemma lem:zetaRH of paper 1 (lines 1082-1098 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`), proved from the Riemann hypothesis
  (milestone M8).

  Main results:
  * **`zetaRHBounds_of_RHStrip_M8 (hRH : RiemannHypothesisStrip) : ZetaRHBounds`**;
  * **`zetaRHBounds_of_GRH : DirichletLZerosOnLine → ZetaRHBounds`** (through
    `riemannHypothesisStrip_of_grh`, the character modulo 1);
  * `zetaRHBounds_of_riemannHypothesis_M8 : RiemannHypothesis → ZetaRHBounds` (Mathlib's RH,
    through `riemannHypothesisStrip_of_riemannHypothesis_M8`).

  The fields:
  * `zeta_pm` from `zeta_pm_M8`, which proves the bound for |t| ≥ 3/2 (so that the circles of
    the derivative clauses, which reach |Im z| ≥ 2 − ε, are covered): `lindelof_core_M8` on
    B(2+it, 3/2 − ε/4), which does not contain s = 1 (|t| ≥ 3/2, and |Im z| > ε/4 on it), with
    the unconditional bound ‖ζ(z)‖ ≤ 1/2 + 1/‖1−z‖ + ‖z‖/Re z (vendored
    `Zeta23.RvM.norm_riemannZeta_le_of_re_pos`) giving A = log(1/2 + 4/ε + 2(|t|+4)), and
    the Dirichlet series of ζ and 1/ζ (character mod 1) for Re s ≥ 5/4 and at the centre;
  * `deriv_bounds`, `logDeriv_bound`: Cauchy's estimate on the circle of radius ε
    (`cauchy_le_M8`, j!ε^{−j} ≤ 6ε^{−3} for j ≤ 3), with (|Im z|+3)^ε ≤ 2(|t|+3)^ε there;
  * `compact_bounds`: ζ and 1/ζ are continuous, hence bounded, on the compact set
    {1/2+ε ≤ Re z ≤ 3, |Im z| ≤ 3, ‖z−1‖ ≥ 1/8}, which contains the ε-discs about the points
    of the region; then Cauchy;
  * `inv_bounded_low`: for Re s ≥ 5/4 the series of 1/ζ; for Re s ≤ 5/4, |t| ≤ 2, s ≠ 1,
    1/ζ(s) = (s−1)/zetaReg(s) with zetaReg(s) = (s−1)ζ(s) entire (S4Dnu) and zero-free on
    Re s > 1/2 (zetaReg 1 = 1), so continuous on a compact set.
  Junk values: s = 1 is excluded from every disc and region where ζ or 1/ζ is evaluated
  (|Im| > 0, or ‖z−1‖ ≥ 1/8, or the hypothesis s ≠ 1); ζ ≠ 0 on Re s > 1/2 by RH
  (`riemannZeta_ne_zero_of_half_lt_re`), so the inverses are genuine.
-/
import ZetaGap.Paper1.M8Lindelof
import ZetaGap.Paper1.S4Dnu
import ZetaGap.Upstream.RvM.ZetaGrowth

open Complex Metric Set DirichletCharacter

namespace ZetaGap.Paper1

/-- Mathlib's `RiemannHypothesis` gives the strip form `RiemannHypothesisStrip`: a zero with
    0 < Re s < 1 is neither a trivial zero (those have Re s < 0) nor s = 1. -/
theorem riemannHypothesisStrip_of_riemannHypothesis_M8 (h : RiemannHypothesis) :
    RiemannHypothesisStrip := by
  intro s h0 h1 hz
  refine h s hz ?_ ?_
  · rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at h0
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rintro rfl; simp at h1

/-- **Cauchy's estimate, packaged**: if f is holomorphic near the closed disc of radius
    ε ≤ 1 about s and ‖f‖ ≤ M there, then ‖f^{(j)}(s)‖ ≤ 6Mε^{−3} for j ≤ 3. -/
theorem cauchy_le_M8 {f : ℂ → ℂ} {s : ℂ} {ε M : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hd : ∀ z ∈ closedBall s ε, DifferentiableAt ℂ f z)
    (hM : ∀ z ∈ closedBall s ε, ‖f z‖ ≤ M) {j : ℕ} (hj : j ≤ 3) :
    ‖iteratedDeriv j f s‖ ≤ 6 * M / ε ^ 3 := by
  have hdc : DiffContOnCl ℂ f (ball s ε) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball s hε.ne']
    exact fun z hz => (hd z hz).differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hε hdc
    (fun z hz => hM z (sphere_subset_closedBall hz))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s (mem_closedBall_self hε.le))
  refine h.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ 6 := by interval_cases j <;> decide
    exact_mod_cast this
  have hpow : ε ^ 3 ≤ ε ^ j := pow_le_pow_of_le_one hε.le hε1 hj
  have hεj : 0 < ε ^ j := by positivity
  have hε3 : 0 < ε ^ 3 := by positivity
  rw [div_le_div_iff₀ hεj hε3]
  have : (j.factorial : ℝ) * M * ε ^ 3 ≤ 6 * M * ε ^ 3 := by gcongr
  have : 6 * M * ε ^ 3 ≤ 6 * M * ε ^ j := by gcongr
  linarith

/-- (|Im z| + 3)^ε ≤ 2(|t| + 3)^ε on the closed disc of radius ε ≤ 1 about s, t = Im s. -/
theorem rpow_sphere_le_M8 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {s z : ℂ}
    (hz : z ∈ closedBall s ε) : (|z.im| + 3) ^ ε ≤ 2 * (|s.im| + 3) ^ ε := by
  have h := X_rpow_sphere_le (K := 1) hε (by linarith) (by rwa [mem_closedBall, dist_eq_norm] at hz)
  simp only [Nat.cast_one, one_mul] at h
  refine h.trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  have : (2 : ℝ) ^ ε ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hε1
    simpa using this
  have : 0 ≤ (|s.im| + 3) ^ ε := by positivity
  nlinarith

section RH

variable (hRH : RiemannHypothesisStrip)
include hRH

/-- **The basic RH bound for ζ** (Titchmarsh §14.2): under RH, for 0 < ε ≤ 1/16 there is
    C(ε) with ζ(s) ≠ 0, ‖ζ(s)‖ ≤ C(|t|+3)^ε and ‖ζ(s)⁻¹‖ ≤ C(|t|+3)^ε for Re s ≥ 1/2 + ε,
    |t| ≥ 3/2. Proof: the Dirichlet series for Re s ≥ 5/4; otherwise `lindelof_core_M8` on
    B(2+it, 3/2−ε/4), which avoids s = 1 (|t| ≥ 3/2) and is zero-free by RH, with the
    unconditional bound ‖ζ(z)‖ ≤ 1/2 + 1/‖1−z‖ + ‖z‖/Re z. -/
theorem zeta_pm_M8 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 + ε ≤ s.re → 3 / 2 ≤ |s.im| →
      riemannZeta s ≠ 0 ∧
      ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ ε ∧
      ‖(riemannZeta s)⁻¹‖ ≤ C * (|s.im| + 3) ^ ε := by
  have hS1 := one_le_dirS_M8
  set B : ℝ := Real.log dirS_M8 + 1 with hBdef
  have hB : 0 < B := by have := Real.log_nonneg hS1; linarith
  obtain ⟨C0, hC0⟩ := lindelof_core_M8 (ε := ε) (η := ε) (B := B) hε (by linarith) hε hB
  set D : ℝ := 4 / ε + 9 with hD
  have hD0 : 0 < D := by positivity
  set E : ℝ := Real.exp (ε * Real.log D + C0) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hS0 : 0 ≤ dirS_M8 := by linarith
  refine ⟨dirS_M8 + E, by positivity, ?_⟩
  intro s hs ht2
  have hζ : riemannZeta = LFunction (1 : DirichletCharacter ℂ 1) := LFunction_modOne_eq.symm
  have hY : 1 ≤ (|s.im| + 3) ^ ε :=
    Real.one_le_rpow (by have := abs_nonneg s.im; linarith) hε.le
  have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_half_lt_re hRH (by linarith)
  refine ⟨hne, ?_⟩
  rcases le_or_gt (5 / 4) s.re with h54 | h54
  · obtain ⟨-, h1, h2⟩ := LFunction_dirS_bounds_M8 (1 : DirichletCharacter ℂ 1) h54
    rw [← hζ] at h1 h2
    constructor <;> nlinarith
  · set t : ℝ := s.im with ht
    set c : ℂ := 2 + t * I with hc
    have hcre : c.re = 2 := by simp [hc]
    have hcim : c.im = t := by simp [hc]
    set A : ℝ := Real.log (1 / 2 + 4 / ε + 2 * (|t| + 4)) with hA
    have hApos : 0 < A := Real.log_pos (by
      have := abs_nonneg t; have : 0 < 4 / ε := by positivity
      linarith)
    obtain ⟨hcB, hcc⟩ := dirS_exp_bounds_M8 (1 : DirichletCharacter ℂ 1) hcre
    rw [← hζ] at hcB hcc
    have hball : ∀ z ∈ ball c (3 / 2 - ε / 4), 1 / 2 + ε / 4 < z.re ∧ ε / 4 < |z.im| := by
      intro z hz
      refine ⟨by have := re_gt_of_mem_ball_M8 hz; rw [hcre] at this; linarith, ?_⟩
      rw [mem_ball, dist_eq_norm] at hz
      have h1 := abs_im_le_norm (z - c); rw [sub_im, hcim] at h1
      have h2 := abs_sub_abs_le_abs_sub t z.im
      rw [abs_sub_comm] at h1
      linarith
    have hz1 : ∀ z ∈ ball c (3 / 2 - ε / 4), z ≠ 1 := by
      intro z hz h; have := (hball z hz).2; rw [h] at this; simp at this; linarith
    have hdiff : DifferentiableOn ℂ riemannZeta (ball c (3 / 2 - ε / 4)) :=
      fun z hz => (differentiableAt_riemannZeta (hz1 z hz)).differentiableWithinAt
    have hdA : ∀ z ∈ ball c (3 / 2 - ε / 4), ‖riemannZeta z‖ ≤ Real.exp A := by
      intro z hz
      obtain ⟨hre, him⟩ := hball z hz
      have hre0 : 0 < z.re := by linarith
      rw [hA, Real.exp_log (by have := abs_nonneg t; positivity)]
      refine (Zeta23.RvM.norm_riemannZeta_le_of_re_pos hre0 (hz1 z hz)).trans ?_
      have h1 : 1 / ‖1 - z‖ ≤ 4 / ε := by
        have : ε / 4 ≤ ‖1 - z‖ := by
          have := abs_im_le_norm (1 - z); simp only [sub_im, one_im, zero_sub, abs_neg] at this
          linarith
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have h2 : ‖z‖ / z.re ≤ 2 * (|t| + 4) := by
        have hz' : ‖z‖ ≤ |t| + 4 := by
          have := norm_le_of_mem_ball_M8 hz
          have := norm_two_add_le_M8 t
          linarith
        rw [div_le_iff₀ hre0]
        have : 0 ≤ |t| := abs_nonneg t
        nlinarith
      linarith
    have hsc : ‖s - c‖ ≤ 3 / 2 - ε := by
      have := norm_sub_center_M8 (s := s) (by linarith)
      rw [hc, ht]; linarith
    have key := hC0 riemannZeta c A hApos hdiff
      (fun z hz => riemannZeta_ne_zero_of_half_lt_re hRH (by have := (hball z hz).1; linarith))
      hdA hcB hcc s hsc
    have hAX : A ≤ Real.log D + Real.log (|t| + 3) := by
      rw [← Real.log_mul hD0.ne' (by have := abs_nonneg t; positivity), hA]
      apply Real.log_le_log (by have := abs_nonneg t; positivity)
      have : 0 ≤ |t| := abs_nonneg t
      have : 0 ≤ 4 / ε := by positivity
      rw [hD]; nlinarith
    have hbound : ε * A + C0 ≤ (ε * Real.log D + C0) + Real.log (|t| + 3) * ε := by nlinarith
    have hexp : Real.exp (ε * A + C0) ≤ E * (|t| + 3) ^ ε := by
      rw [hE, Real.rpow_def_of_pos (by have := abs_nonneg t; positivity), ← Real.exp_add]
      exact Real.exp_le_exp.mpr hbound
    obtain ⟨h1, h2⟩ := norm_and_inv_le_of_abs_log_le_M8 hne key
    have : E * (|t| + 3) ^ ε ≤ (dirS_M8 + E) * (|t| + 3) ^ ε := by nlinarith
    exact ⟨by linarith, by linarith⟩

/-- Under RH: for 0 < ε ≤ 1/16 and Re s ≥ 1/2 + 2ε, |t| ≥ 2, the closed disc of radius ε
    about s carries the bounds of `zeta_pm_M8` with the constant 2C(|t|+3)^ε, and ζ is
    holomorphic and zero-free there. -/
theorem disc_bounds_M8 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re → 2 ≤ |s.im| →
      ∀ z ∈ closedBall s ε, z ≠ 1 ∧ riemannZeta z ≠ 0 ∧
        ‖riemannZeta z‖ ≤ 2 * C * (|s.im| + 3) ^ ε ∧
        ‖(riemannZeta z)⁻¹‖ ≤ 2 * C * (|s.im| + 3) ^ ε := by
  obtain ⟨C, hC0, hC⟩ := zeta_pm_M8 hRH hε hε1
  refine ⟨C, hC0, fun s hs ht z hz => ?_⟩
  have hz' : ‖z - s‖ ≤ ε := by rwa [mem_closedBall, dist_eq_norm] at hz
  have hre : 1 / 2 + ε ≤ z.re := by have := re_sphere_ge hz'; linarith
  have him : 3 / 2 ≤ |z.im| := by
    have h1 := abs_im_le_norm (z - s); rw [sub_im] at h1
    have h2 := abs_sub_abs_le_abs_sub s.im z.im
    rw [abs_sub_comm] at h1
    linarith
  have hz1 : z ≠ 1 := by intro h; rw [h] at him; simp at him; linarith
  obtain ⟨hne, h1, h2⟩ := hC z hre him
  have hr := rpow_sphere_le_M8 hε (by linarith) hz
  refine ⟨hz1, hne, ?_, ?_⟩
  · calc ‖riemannZeta z‖ ≤ C * (|z.im| + 3) ^ ε := h1
      _ ≤ C * (2 * (|s.im| + 3) ^ ε) := by gcongr
      _ = 2 * C * (|s.im| + 3) ^ ε := by ring
  · calc ‖(riemannZeta z)⁻¹‖ ≤ C * (|z.im| + 3) ^ ε := h2
      _ ≤ C * (2 * (|s.im| + 3) ^ ε) := by gcongr
      _ = 2 * C * (|s.im| + 3) ^ ε := by ring

/-- The derivative clauses for |t| ≥ 2 (Cauchy on the circle of radius ε). -/
theorem deriv_bounds_M8 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re → 2 ≤ |s.im| → ∀ j : ℕ, j ≤ 3 →
      ‖iteratedDeriv j riemannZeta s‖ ≤ C * (|s.im| + 3) ^ ε ∧
      ‖iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s‖ ≤ C * (|s.im| + 3) ^ ε := by
  obtain ⟨C, hC0, hC⟩ := disc_bounds_M8 hRH hε hε1
  refine ⟨6 * (2 * C) / ε ^ 3, by positivity, fun s hs ht j hj => ?_⟩
  have e : 6 * (2 * C * (|s.im| + 3) ^ ε) / ε ^ 3 = 6 * (2 * C) / ε ^ 3 * (|s.im| + 3) ^ ε := by
    ring
  constructor
  · have := cauchy_le_M8 (f := riemannZeta) hε (by linarith)
      (fun z hz => differentiableAt_riemannZeta (hC s hs ht z hz).1)
      (fun z hz => (hC s hs ht z hz).2.2.1) hj
    rwa [e] at this
  · have := cauchy_le_M8 (f := fun z => (riemannZeta z)⁻¹) hε (by linarith)
      (fun z hz => (differentiableAt_riemannZeta (hC s hs ht z hz).1).inv (hC s hs ht z hz).2.1)
      (fun z hz => (hC s hs ht z hz).2.2.2) hj
    rwa [e] at this

/-- The compact set {1/2+ε ≤ Re z ≤ 3, |Im z| ≤ 3, ‖z − 1‖ ≥ 1/8}. -/
def compactRegion_M8 (ε : ℝ) : Set ℂ :=
  {z | 1 / 2 + ε ≤ z.re ∧ z.re ≤ 3 ∧ |z.im| ≤ 3 ∧ 1 / 8 ≤ ‖z - 1‖}

omit hRH in
theorem isCompact_compactRegion_M8 {ε : ℝ} (hε : 0 ≤ ε) : IsCompact (compactRegion_M8 ε) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · unfold compactRegion_M8
    simp only [Set.ofPred_and]
    apply IsClosed.inter (isClosed_le continuous_const Complex.continuous_re)
    apply IsClosed.inter (isClosed_le Complex.continuous_re continuous_const)
    apply IsClosed.inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
    exact isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 7)).subset ?_
    intro z hz
    obtain ⟨h1, h2, h3, -⟩ := hz
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    have : |z.re| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    linarith

/-- The bounded-region clause (lines 1088-1090): on {1/2+2ε ≤ σ ≤ 2, |t| ≤ 2, |s−1| ≥ 1/4},
    ζ ≠ 0 and ζ^{(j)}, (1/ζ)^{(j)} (j ≤ 3), ζ'/ζ are bounded (compactness and Cauchy). -/
theorem compact_bounds_M8 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    ∃ C : ℝ, ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 → 1 / 4 ≤ ‖s - 1‖ →
      riemannZeta s ≠ 0 ∧
      (∀ j : ℕ, j ≤ 3 →
        ‖iteratedDeriv j riemannZeta s‖ ≤ C ∧
        ‖iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s‖ ≤ C) ∧
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C := by
  have hK := isCompact_compactRegion_M8 hε.le
  have hmem1 : ∀ z ∈ compactRegion_M8 ε, z ≠ 1 := by
    intro z hz h; have := hz.2.2.2; rw [h, sub_self, norm_zero] at this; norm_num at this
  have hmem0 : ∀ z ∈ compactRegion_M8 ε, riemannZeta z ≠ 0 := fun z hz =>
    riemannZeta_ne_zero_of_half_lt_re hRH (by have := hz.1; linarith)
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (f := riemannZeta)
    (fun z hz => (differentiableAt_riemannZeta (hmem1 z hz)).continuousAt.continuousWithinAt)
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn (f := fun z => (riemannZeta z)⁻¹)
    (fun z hz => ((differentiableAt_riemannZeta (hmem1 z hz)).continuousAt.inv₀
      (hmem0 z hz)).continuousWithinAt)
  set M : ℝ := max (max M1 M2) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMM1 : M1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMM2 : M2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨6 * M / ε ^ 3 + 6 * M / ε ^ 3 * M, ?_⟩
  intro s h1 h2 h3 h4
  have hsub : closedBall s ε ⊆ compactRegion_M8 ε := by
    intro z hz
    have hz' : ‖z - s‖ ≤ ε := by rwa [mem_closedBall, dist_eq_norm] at hz
    have hre := re_sphere_ge hz'
    have hre2 : z.re ≤ s.re + ε := by
      have := abs_re_le_norm (z - s); rw [sub_re] at this
      have := le_abs_self (z.re - s.re); linarith
    have him : |z.im| ≤ |s.im| + ε := by
      have h1 := abs_im_le_norm (z - s); rw [sub_im] at h1
      have h2 := abs_sub_abs_le_abs_sub z.im s.im
      linarith
    have h1z : ‖s - 1‖ - ε ≤ ‖z - 1‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub s z 1
      rw [norm_sub_rev s z] at this
      linarith
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hs : s ∈ compactRegion_M8 ε := hsub (mem_closedBall_self hε.le)
  have hd1 : ∀ z ∈ closedBall s ε, DifferentiableAt ℂ riemannZeta z := fun z hz =>
    differentiableAt_riemannZeta (hmem1 z (hsub hz))
  have hb1 : ∀ z ∈ closedBall s ε, ‖riemannZeta z‖ ≤ M := fun z hz =>
    (hM1 z (hsub hz)).trans hMM1
  have hcd : ∀ j : ℕ, j ≤ 3 →
      ‖iteratedDeriv j riemannZeta s‖ ≤ 6 * M / ε ^ 3 ∧
      ‖iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s‖ ≤ 6 * M / ε ^ 3 := by
    intro j hj
    exact ⟨cauchy_le_M8 hε (by linarith) hd1 hb1 hj,
      cauchy_le_M8 hε (by linarith)
        (fun z hz => (hd1 z hz).inv (hmem0 z (hsub hz)))
        (fun z hz => (hM2 z (hsub hz)).trans hMM2) hj⟩
  have hA : 0 ≤ 6 * M / ε ^ 3 := by positivity
  have hB : 0 ≤ 6 * M / ε ^ 3 * M := by positivity
  refine ⟨hmem0 s hs, fun j hj => ⟨(hcd j hj).1.trans (by linarith),
    (hcd j hj).2.trans (by linarith)⟩, ?_⟩
  have hd := (hcd 1 (by norm_num)).1
  rw [iteratedDeriv_one] at hd
  rw [div_eq_mul_inv, norm_mul]
  have hi : ‖(riemannZeta s)⁻¹‖ ≤ M := (hM2 s hs).trans hMM2
  calc ‖deriv riemannZeta s‖ * ‖(riemannZeta s)⁻¹‖ ≤ 6 * M / ε ^ 3 * M :=
        mul_le_mul hd hi (norm_nonneg _) hA
    _ ≤ _ := by linarith

/-- The last clause (lines 1090-1091): ζ(s) ≠ 0 and ‖1/ζ(s)‖ ≤ C(ε) on σ ≥ 1/2+ε, |t| ≤ 2,
    s ≠ 1: the Dirichlet series for σ ≥ 5/4, and compactness of (s−1)/((s−1)ζ(s)) for
    σ ≤ 5/4 (the regularised `zetaReg` has no zero on Re s > 1/2 under RH). The compact set
    on which (s−1)/zetaReg(s) is bounded contains s = 1, where this function is 0 (the
    holomorphic 1/ζ); the bound is transferred to `(riemannZeta s)⁻¹` only for s ≠ 1, since
    Mathlib's `riemannZeta 1` is a junk value. -/
theorem inv_bounded_low_M8 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    ∃ C : ℝ, ∀ s : ℂ, 1 / 2 + ε ≤ s.re → |s.im| ≤ 2 → s ≠ 1 →
      riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ C := by
  set Kl : Set ℂ := {z | 1 / 2 + ε ≤ z.re ∧ z.re ≤ 5 / 4 ∧ |z.im| ≤ 2} with hKl
  have hK : IsCompact Kl := by
    apply Metric.isCompact_of_isClosed_isBounded
    · rw [hKl, Set.ofPred_and, Set.ofPred_and]
      apply IsClosed.inter (isClosed_le continuous_const Complex.continuous_re)
      apply IsClosed.inter (isClosed_le Complex.continuous_re continuous_const)
      exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 4)).subset ?_
      intro z hz
      obtain ⟨h1, h2, h3⟩ := hz
      rw [mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have : |z.re| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith
      linarith
  have hreg0 : ∀ z : ℂ, 1 / 2 < z.re → zetaReg z ≠ 0 := by
    intro z hz
    by_cases h1 : z = 1
    · rw [h1, zetaReg_one]; exact one_ne_zero
    · rw [zetaReg_of_ne h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_half_lt_re hRH hz)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun z => (z - 1) / zetaReg z)
    (fun z hz => ((continuousAt_id.sub continuousAt_const).div
      differentiable_zetaReg.continuous.continuousAt
      (hreg0 z (by have := hz.1; linarith))).continuousWithinAt)
  refine ⟨max M dirS_M8, ?_⟩
  intro s hs ht hs1
  have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_half_lt_re hRH (by linarith)
  refine ⟨hne, ?_⟩
  rcases le_or_gt (5 / 4) s.re with h54 | h54
  · obtain ⟨-, -, h2⟩ := LFunction_dirS_bounds_M8 (1 : DirichletCharacter ℂ 1) h54
    rw [LFunction_modOne_eq] at h2
    exact h2.trans (le_max_right _ _)
  · have h := hM s ⟨hs, h54.le, ht⟩
    have e : (s - 1) / zetaReg s = (riemannZeta s)⁻¹ := by
      rw [zetaReg_of_ne hs1]
      field_simp [sub_ne_zero.mpr hs1]
    rw [e] at h
    exact h.trans (le_max_left _ _)

/-- **Lemma lem:zetaRH, proved from the Riemann hypothesis** (strip form). -/
theorem zetaRHBounds_of_RHStrip_M8 : ZetaRHBounds where
  zeta_pm := by
    intro ε hε hε1
    obtain ⟨C, -, hC⟩ := zeta_pm_M8 hRH hε hε1
    exact ⟨C, fun s hs ht => hC s hs (by linarith)⟩
  deriv_bounds := by
    intro ε hε hε1
    obtain ⟨C, -, hC⟩ := deriv_bounds_M8 hRH hε hε1
    exact ⟨C, hC⟩
  logDeriv_bound := by
    intro ε hε hε1
    obtain ⟨C1, hC10, hC1⟩ := deriv_bounds_M8 hRH hε hε1
    obtain ⟨C2, hC20, hC2⟩ := zeta_pm_M8 hRH hε hε1
    refine ⟨C1 * C2, fun s hs ht => ?_⟩
    obtain ⟨hne, -, hinv⟩ := hC2 s (by linarith) (by linarith)
    refine ⟨hne, ?_⟩
    have hd := (hC1 s hs ht 1 (by norm_num)).1
    rw [iteratedDeriv_one] at hd
    have hY : 0 ≤ (|s.im| + 3) ^ ε := by positivity
    have e : (|s.im| + 3) ^ (2 * ε) = (|s.im| + 3) ^ ε * (|s.im| + 3) ^ ε := by
      rw [two_mul, Real.rpow_add (by positivity)]
    rw [div_eq_mul_inv, norm_mul, e]
    calc ‖deriv riemannZeta s‖ * ‖(riemannZeta s)⁻¹‖
        ≤ (C1 * (|s.im| + 3) ^ ε) * (C2 * (|s.im| + 3) ^ ε) :=
          mul_le_mul hd hinv (norm_nonneg _) (by positivity)
      _ = C1 * C2 * ((|s.im| + 3) ^ ε * (|s.im| + 3) ^ ε) := by ring
  compact_bounds := fun ε hε hε1 => compact_bounds_M8 hRH hε hε1
  inv_bounded_low := fun ε hε hε1 => inv_bounded_low_M8 hRH hε hε1

end RH

/-- **Lemma lem:zetaRH from GRH** (`DirichletLZerosOnLine`, which contains RH for ζ through
    the character modulo 1). -/
theorem zetaRHBounds_of_GRH : DirichletLZerosOnLine → ZetaRHBounds := fun h =>
  zetaRHBounds_of_RHStrip_M8 (riemannHypothesisStrip_of_grh h)

/-- **Lemma lem:zetaRH from Mathlib's `RiemannHypothesis`.** -/
theorem zetaRHBounds_of_riemannHypothesis_M8 : RiemannHypothesis → ZetaRHBounds := fun h =>
  zetaRHBounds_of_RHStrip_M8 (riemannHypothesisStrip_of_riemannHypothesis_M8 h)

end ZetaGap.Paper1
