/-
  ZetaGap/Paper1/S5TorusCauchy.lean -- Cauchy estimates in two complex variables
  (milestone M5d).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`. The proofs of
  Lemma lem:Mstar (lines 1752-1790) and Lemma lem:trivial (lines 1792-1814) take
  "the derivatives at α = β = 0, by Cauchy's formula on circles of radius 1/L" of
  functions of two complex variables (α, β). This file supplies the two-variable
  Cauchy estimates used there: if f(a, b) is bounded by M on the torus
  |a − c₁| = r, |b − c₂| = r, then

      |f(c₁, c₂)| ≤ M,   |∂_a f(c₁, c₂)| ≤ M/r,   |∂_b f(c₁, c₂)| ≤ M/r,
      |∂_a ∂_b f(c₁, c₂)| ≤ M/r².

  Osgood's lemma (separately holomorphic and continuous implies jointly
  holomorphic) is not in Mathlib, so the hypotheses are separate holomorphy in
  each variable on the polydisc of radius R > r together with joint continuity.
  The one ingredient beyond the one-variable estimates is that
  a ↦ ∂_b f(a, c₂) is holomorphic (`differentiableOn_deriv_snd_twc`): by Cauchy's
  formula ∂_b f(a, c₂) = (2πi)^{−1} ∮_{|b−c₂|=ρ} f(a, b)(b − c₂)^{−2} db, and the
  integral is differentiated under the integral sign, with the a-derivative of
  the integrand bounded by the one-variable Cauchy estimate and a bound for f on
  a compact subset of the polydisc.
-/
import Mathlib
import ZetaGap.Prelude.RealIrreducible

open Complex Metric Set Filter Topology MeasureTheory Real

namespace ZetaGap.Paper1

/-- Maximum modulus on a circle: a function holomorphic on `ball c R` and bounded by `M`
    on the circle `|z − c| = r` (`0 < r < R`) is bounded by `M` at the centre. -/
private theorem norm_center_le_twc {g : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r)
    (hrR : r < R) (hg : DifferentiableOn ℂ g (ball c R))
    (hM : ∀ z, ‖z - c‖ = r → ‖g z‖ ≤ M) : ‖g c‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.diffContOnCl_ball (closedBall_subset_ball hrR)) (fun z hz => ?_)
    (subset_closure (mem_ball_self hr))
  rw [frontier_ball c hr.ne'] at hz
  exact hM z (mem_sphere_iff_norm.1 hz)

/-- One-variable Cauchy estimate on the circle `|z − c| = r` inside `ball c R`. -/
private theorem norm_deriv_center_le_twc {g : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r)
    (hrR : r < R) (hg : DifferentiableOn ℂ g (ball c R))
    (hM : ∀ z, ‖z - c‖ = r → ‖g z‖ ≤ M) : ‖deriv g c‖ ≤ M / r :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hg.diffContOnCl_ball (closedBall_subset_ball hrR)) fun z hz =>
      hM z (mem_sphere_iff_norm.1 hz)

/-- For fixed `x` in the first disc, `b ↦ ∂_a f(x, b)` is continuous on the second disc
    (Cauchy's formula for the derivative on a small circle around `x`, and continuity of
    a parametric integral with a jointly continuous integrand). -/
private theorem continuousOn_deriv_fst_twc {f : ℂ → ℂ → ℂ} {c₁ c₂ : ℂ} {R : ℝ}
    (hcont : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2) (Metric.ball c₁ R ×ˢ Metric.ball c₂ R))
    (h₁ : ∀ b ∈ Metric.ball c₂ R, DifferentiableOn ℂ (fun a => f a b) (Metric.ball c₁ R))
    {x : ℂ} (hx : x ∈ ball c₁ R) :
    ContinuousOn (fun b => deriv (fun a => f a b) x) (ball c₂ R) := by
  obtain ⟨ε, hε, hεR⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hx)
  have hcm : ∀ θ, circleMap x ε θ ∈ ball c₁ R := fun θ =>
    hεR (sphere_subset_closedBall (circleMap_mem_sphere x hε.le θ))
  have hrep : ∀ b ∈ ball c₂ R, deriv (fun a => f a b) x =
      (2 * π * I)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, deriv (circleMap x ε) θ •
        ((1 / (circleMap x ε θ - x) ^ 2) • f (circleMap x ε θ) b) := by
    intro b hb
    have h := ((h₁ b hb).mono hεR).deriv_eq_smul_circleIntegral hε
    have h' : (∫ θ in (0 : ℝ)..2 * π, deriv (circleMap x ε) θ •
        ((1 / (circleMap x ε θ - x) ^ 2) • f (circleMap x ε θ) b)) =
        (2 * π * I) • deriv (fun a => f a b) x := h
    rw [h', smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
  refine ContinuousOn.congr ?_ hrep
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.const_smul (M := ℂ)
    (g := fun b : ball c₂ R => ∫ θ in (0 : ℝ)..2 * π, deriv (circleMap x ε) θ •
        ((1 / (circleMap x ε θ - x) ^ 2) • f (circleMap x ε θ) b)) ?_ _
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (b : ball c₂ R) θ => deriv (circleMap x ε) θ •
        ((1 / (circleMap x ε θ - x) ^ 2) • f (circleMap x ε θ) b)) ?_ _ _
  have hd : Continuous fun θ => deriv (circleMap x ε) θ := by
    simp only [deriv_circleMap]; fun_prop
  have hq : Continuous fun θ => 1 / (circleMap x ε θ - x) ^ 2 :=
    continuous_const.div (((continuous_circleMap x ε).sub continuous_const).pow 2)
      fun θ => pow_ne_zero 2 (sub_ne_zero.2 (circleMap_ne_center hε.ne'))
  have hf : Continuous fun p : ball c₂ R × ℝ => f (circleMap x ε p.2) (p.1 : ℂ) :=
    hcont.comp_continuous (f := fun p : ball c₂ R × ℝ => (circleMap x ε p.2, (p.1 : ℂ)))
      (by fun_prop) fun p => ⟨hcm p.2, p.1.2⟩
  exact (hd.comp continuous_snd).smul ((hq.comp continuous_snd).smul hf)

/-- For a function separately holomorphic and jointly continuous on the polydisc
    `ball c₁ R × ball c₂ R`, the derivative in the second variable at the centre `c₂`,
    `a ↦ ∂_b f(a, c₂)`, is holomorphic on `ball c₁ R`. -/
theorem differentiableOn_deriv_snd_twc {f : ℂ → ℂ → ℂ} {c₁ c₂ : ℂ} {R : ℝ}
    (hcont : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2) (Metric.ball c₁ R ×ˢ Metric.ball c₂ R))
    (h₁ : ∀ b ∈ Metric.ball c₂ R, DifferentiableOn ℂ (fun a => f a b) (Metric.ball c₁ R))
    (h₂ : ∀ a ∈ Metric.ball c₁ R, DifferentiableOn ℂ (fun b => f a b) (Metric.ball c₂ R)) :
    DifferentiableOn ℂ (fun a => deriv (fun b => f a b) c₂) (Metric.ball c₁ R) := by
  intro x₀ hx₀
  have hR : 0 < R := dist_nonneg.trans_lt hx₀
  set ρ := R / 2 with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ < R := half_lt_self hR
  have hsph : ∀ θ, circleMap c₂ ρ θ ∈ ball c₂ R := fun θ =>
    sphere_subset_ball hρR (circleMap_mem_sphere c₂ hρ0.le θ)
  -- The Cauchy integrand and its derivative in the parameter `a`.
  set G : ℂ → ℝ → ℂ := fun a θ => deriv (circleMap c₂ ρ) θ •
    ((1 / (circleMap c₂ ρ θ - c₂) ^ 2) • f a (circleMap c₂ ρ θ)) with hG
  set G' : ℂ → ℝ → ℂ := fun a θ => deriv (circleMap c₂ ρ) θ •
    ((1 / (circleMap c₂ ρ θ - c₂) ^ 2) • deriv (fun a => f a (circleMap c₂ ρ θ)) a) with hG'
  have hrep : ∀ a ∈ ball c₁ R,
      deriv (fun b => f a b) c₂ = (2 * π * I)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, G a θ := by
    intro a ha
    have h := ((h₂ a ha).mono (closedBall_subset_ball hρR)).deriv_eq_smul_circleIntegral hρ0
    have h' : (∫ θ in (0 : ℝ)..2 * π, G a θ) = (2 * π * I) • deriv (fun b => f a b) c₂ := h
    rw [h', smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
  -- Continuity of the fixed factors of the integrand.
  have hd : Continuous fun θ => deriv (circleMap c₂ ρ) θ := by
    simp only [deriv_circleMap]; fun_prop
  have hq : Continuous fun θ => 1 / (circleMap c₂ ρ θ - c₂) ^ 2 :=
    continuous_const.div (((continuous_circleMap c₂ ρ).sub continuous_const).pow 2)
      fun θ => pow_ne_zero 2 (sub_ne_zero.2 (circleMap_ne_center hρ0.ne'))
  have hGc : ∀ a ∈ ball c₁ R, Continuous (G a) := fun a ha =>
    hd.smul (hq.smul ((h₂ a ha).continuousOn.comp_continuous (continuous_circleMap c₂ ρ) hsph))
  have hG'c : Continuous (G' x₀) :=
    hd.smul (hq.smul ((continuousOn_deriv_fst_twc hcont h₁ hx₀).comp_continuous
      (continuous_circleMap c₂ ρ) hsph))
  -- A neighbourhood ball x₀ ε with closedBall x₀ (2ε) inside the first disc.
  obtain ⟨δ, hδ, hδR⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hx₀)
  set ε := δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hball : ∀ x ∈ ball x₀ ε, closedBall x ε ⊆ closedBall x₀ δ := fun x hx =>
    closedBall_subset_closedBall' (by rw [mem_ball] at hx; linarith)
  have hballR : ∀ x ∈ ball x₀ ε, x ∈ ball c₁ R := fun x hx =>
    hδR (hball x hx (mem_closedBall_self hε.le))
  -- A bound for f on the compact set closedBall x₀ δ × sphere c₂ ρ.
  obtain ⟨K, hK⟩ := ((isCompact_closedBall x₀ δ).prod (isCompact_sphere c₂ ρ)).exists_bound_of_continuousOn
    (hcont.mono (prod_mono hδR (sphere_subset_ball hρR)))
  -- The one-variable Cauchy estimate for the a-derivative near x₀.
  have hD : ∀ θ, ∀ x ∈ ball x₀ ε, ‖deriv (fun a => f a (circleMap c₂ ρ θ)) x‖ ≤ K / ε :=
    fun θ x hx => Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε
      ((h₁ _ (hsph θ)).diffContOnCl_ball ((hball x hx).trans hδR)) fun z hz =>
        hK (z, circleMap c₂ ρ θ)
          ⟨hball x hx (sphere_subset_closedBall hz), circleMap_mem_sphere c₂ hρ0.le θ⟩
  have hbound : ∀ θ, ∀ x ∈ ball x₀ ε, ‖G' x θ‖ ≤ ρ * (1 / ρ ^ 2) * (K / ε) := by
    intro θ x hx
    have h1 : ‖deriv (circleMap c₂ ρ) θ‖ = ρ := by
      simp [deriv_circleMap, norm_circleMap_zero, abs_of_pos hρ0]
    have h2 : ‖1 / (circleMap c₂ ρ θ - c₂) ^ 2‖ = 1 / ρ ^ 2 := by
      simp [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ0]
    simp only [hG', norm_smul, h1, h2, mul_assoc]
    gcongr
    exact hD θ x hx
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π) (F := G) (F' := G') (x₀ := x₀)
    (bound := fun _ => ρ * (1 / ρ ^ 2) * (K / ε)) (ball_mem_nhds x₀ hε)
    (eventually_of_mem (isOpen_ball.mem_nhds hx₀) fun a ha => (hGc a ha).aestronglyMeasurable)
    ((hGc x₀ hx₀).intervalIntegrable _ _) hG'c.aestronglyMeasurable
    (ae_of_all _ fun θ _ x hx => hbound θ x hx) intervalIntegrable_const
    (ae_of_all _ fun θ _ x hx =>
      ((((h₁ _ (hsph θ)).differentiableAt (isOpen_ball.mem_nhds (hballR x hx))).hasDerivAt
        ).const_smul (1 / (circleMap c₂ ρ θ - c₂) ^ 2)).const_smul (deriv (circleMap c₂ ρ) θ))
  refine (DifferentiableAt.congr_of_eventuallyEq (key.2.differentiableAt.const_smul ((2 * π * I)⁻¹ : ℂ))
    (eventually_of_mem (isOpen_ball.mem_nhds hx₀) hrep)).differentiableWithinAt

-- `hcont` is not needed for this estimate; it is kept for a uniform interface.
set_option linter.unusedVariables false in
/-- Maximum modulus on the torus: `|f(c₁, c₂)| ≤ M` when `|f| ≤ M` on
    `|a − c₁| = r, |b − c₂| = r`. -/
theorem norm_le_of_torus_twc {f : ℂ → ℂ → ℂ} {c₁ c₂ : ℂ} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2) (Metric.ball c₁ R ×ˢ Metric.ball c₂ R))
    (h₁ : ∀ b ∈ Metric.ball c₂ R, DifferentiableOn ℂ (fun a => f a b) (Metric.ball c₁ R))
    (h₂ : ∀ a ∈ Metric.ball c₁ R, DifferentiableOn ℂ (fun b => f a b) (Metric.ball c₂ R))
    (hM : ∀ a b, ‖a - c₁‖ = r → ‖b - c₂‖ = r → ‖f a b‖ ≤ M) :
    ‖f c₁ c₂‖ ≤ M := by
  refine norm_center_le_twc (g := fun a => f a c₂) hr hrR
    (h₁ c₂ (mem_ball_self (hr.trans hrR))) fun a ha => ?_
  exact norm_center_le_twc (g := fun b => f a b) hr hrR
    (h₂ a (mem_ball_iff_norm.2 (ha ▸ hrR))) fun b hb => hM a b ha hb

-- `hcont` is not needed for this estimate; it is kept for a uniform interface.
set_option linter.unusedVariables false in
/-- First-order Cauchy estimate in the first variable on the torus. -/
theorem norm_deriv_fst_le_of_torus_twc {f : ℂ → ℂ → ℂ} {c₁ c₂ : ℂ} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2) (Metric.ball c₁ R ×ˢ Metric.ball c₂ R))
    (h₁ : ∀ b ∈ Metric.ball c₂ R, DifferentiableOn ℂ (fun a => f a b) (Metric.ball c₁ R))
    (h₂ : ∀ a ∈ Metric.ball c₁ R, DifferentiableOn ℂ (fun b => f a b) (Metric.ball c₂ R))
    (hM : ∀ a b, ‖a - c₁‖ = r → ‖b - c₂‖ = r → ‖f a b‖ ≤ M) :
    ‖deriv (fun a => f a c₂) c₁‖ ≤ M / r := by
  refine norm_deriv_center_le_twc (g := fun a => f a c₂) hr hrR
    (h₁ c₂ (mem_ball_self (hr.trans hrR))) fun a ha => ?_
  exact norm_center_le_twc (g := fun b => f a b) hr hrR
    (h₂ a (mem_ball_iff_norm.2 (ha ▸ hrR))) fun b hb => hM a b ha hb

-- `hcont` is not needed for this estimate; it is kept for a uniform interface.
set_option linter.unusedVariables false in
/-- First-order Cauchy estimate in the second variable on the torus. -/
theorem norm_deriv_snd_le_of_torus_twc {f : ℂ → ℂ → ℂ} {c₁ c₂ : ℂ} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2) (Metric.ball c₁ R ×ˢ Metric.ball c₂ R))
    (h₁ : ∀ b ∈ Metric.ball c₂ R, DifferentiableOn ℂ (fun a => f a b) (Metric.ball c₁ R))
    (h₂ : ∀ a ∈ Metric.ball c₁ R, DifferentiableOn ℂ (fun b => f a b) (Metric.ball c₂ R))
    (hM : ∀ a b, ‖a - c₁‖ = r → ‖b - c₂‖ = r → ‖f a b‖ ≤ M) :
    ‖deriv (fun b => f c₁ b) c₂‖ ≤ M / r := by
  refine norm_deriv_center_le_twc (g := fun b => f c₁ b) hr hrR
    (h₂ c₁ (mem_ball_self (hr.trans hrR))) fun b hb => ?_
  exact norm_center_le_twc (g := fun a => f a b) hr hrR
    (h₁ b (mem_ball_iff_norm.2 (hb ▸ hrR))) fun a ha => hM a b ha hb

/-- Second-order mixed Cauchy estimate on the torus:
    `|∂_a ∂_b f(c₁, c₂)| ≤ M / r²` when `|f| ≤ M` on `|a − c₁| = r, |b − c₂| = r`. -/
theorem norm_deriv_deriv_le_of_torus_twc {f : ℂ → ℂ → ℂ} {c₁ c₂ : ℂ} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2) (Metric.ball c₁ R ×ˢ Metric.ball c₂ R))
    (h₁ : ∀ b ∈ Metric.ball c₂ R, DifferentiableOn ℂ (fun a => f a b) (Metric.ball c₁ R))
    (h₂ : ∀ a ∈ Metric.ball c₁ R, DifferentiableOn ℂ (fun b => f a b) (Metric.ball c₂ R))
    (hM : ∀ a b, ‖a - c₁‖ = r → ‖b - c₂‖ = r → ‖f a b‖ ≤ M) :
    ‖deriv (fun a => deriv (fun b => f a b) c₂) c₁‖ ≤ M / r ^ 2 := by
  have h := norm_deriv_center_le_twc (g := fun a => deriv (fun b => f a b) c₂) (M := M / r)
    hr hrR (differentiableOn_deriv_snd_twc hcont h₁ h₂) fun a ha =>
      norm_deriv_center_le_twc (g := fun b => f a b) hr hrR
        (h₂ a (mem_ball_iff_norm.2 (ha ▸ hrR))) fun b hb => hM a b ha hb
  rwa [div_div, ← sq] at h

end ZetaGap.Paper1
