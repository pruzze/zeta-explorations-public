/-
  ZetaGap/Paper1/S5TwistHolo.lean -- the holomorphy of 𝓜_κ in the proof of Theorem
  thm:twisted (end of the proof, lines 1724-1730 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M5d):

      They are holomorphic in (α,β), including α+β = 0; hence so is 𝓜_κ.

  Here 𝓜_κ is taken in its extension `MkExt` (S5TwistDefs.lean),
      𝓜_κ^ext = (D_κ − R_κ) + 𝒳_κ(D*_κ − R*_κ),
  the four terms being (2πi)^{−1}∫ over Re u = 1 and Re u = −1/4 of the integrand `Dker`
  (S5Remaining.lean) at (α,β) resp. (−β,−α). Results, for fixed q ≥ 2, θ > 0, κ ≤ 1 and t,
  on the polydisc ‖α‖, ‖β‖ < 1/8:
    * `differentiableOn_MkExt`: 𝓜_κ^ext is holomorphic in (α,β) jointly;
    * `continuousOn_MkExt`, `differentiableOn_MkExt_fst`, `differentiableOn_MkExt_snd`:
      continuity and holomorphy in each variable;
    * `differentiable_PhiK`: Φ_κ is entire in (α,β) (any q ≥ 1).

  Method. A parameter integral ∫ F(p,v) dv over ℝ is holomorphic on an open U ⊆ ℂ² when
  F(·,v) is holomorphic on U and |F(p,v)| ≤ g(v) on U with g integrable
  (`differentiableOn_integral_twh`): the Fréchet derivative is assembled from the two partial
  derivatives, each dominated by g(v)/(2r) through the Cauchy estimate on circles, and is
  measurable in v as a limit of difference quotients (Osgood's lemma is not needed). The
  integrand is holomorphic in (α,β,u) jointly away from the poles (`differentiableAt_Dker_twh`),
  and on Re u = c (c = 1 or −1/4) it has the uniform majorant K e^{−v²/2}
  (`exists_norm_Dker_line_le_twh`): |g_κ| by Lemma lem:stirling(a), |ζ(s)| ≤ 4|(s−1)ζ(s)|
  since |s − 1| ≥ 1/4 on both lines (no value of ζ at 1 is used), and the trivial bound for S.
-/
import ZetaGap.Paper1.S5TwistDefs

open Complex MeasureTheory Filter Topology Set DirichletCharacter

namespace ZetaGap.Paper1

/-! ## Holomorphy of parameter integrals on open subsets of ℂ² -/

/-- The Fréchet derivative on ℂ × ℂ at (1, 0) is the partial derivative in the first variable. -/
private theorem fderiv_apply_inl_twh {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hf : DifferentiableAt ℂ f p) :
    fderiv ℂ f p (1, 0) = deriv (fun z => f (z, p.2)) p.1 := by
  have h : HasDerivAt (fun z : ℂ => (z, p.2)) ((1 : ℂ), (0 : ℂ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have := hf.hasFDerivAt.comp_hasDerivAt (x := p.1) (by simpa using h)
  exact this.deriv.symm

/-- The Fréchet derivative on ℂ × ℂ at (0, 1) is the partial derivative in the second variable. -/
private theorem fderiv_apply_inr_twh {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hf : DifferentiableAt ℂ f p) :
    fderiv ℂ f p (0, 1) = deriv (fun z => f (p.1, z)) p.2 := by
  have h : HasDerivAt (fun z : ℂ => (p.1, z)) ((0 : ℂ), (1 : ℂ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have := hf.hasFDerivAt.comp_hasDerivAt (x := p.2) (by simpa using h)
  exact this.deriv.symm

/-- A linear map on ℂ × ℂ is determined by its two partial derivatives. -/
private theorem clm_eq_partials_twh (L : ℂ × ℂ →L[ℂ] ℂ) :
    L = L (1, 0) • ContinuousLinearMap.fst ℂ ℂ ℂ + L (0, 1) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
  ext <;> simp

/-- The difference-quotient limit: the partial derivative of a family of a.e.-strongly
    measurable functions is a.e.-strongly measurable. -/
private theorem aestronglyMeasurable_deriv_twh {f : ℂ → ℝ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hm : ∀ z ∈ Metric.ball z₀ r, AEStronglyMeasurable (f z) volume)
    (hd : ∀ v, DifferentiableAt ℂ (fun z => f z v) z₀) :
    AEStronglyMeasurable (fun v => deriv (fun z => f z v) z₀) volume := by
  set h : ℕ → ℂ := fun n => ((r / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) with hh
  have hpos : ∀ n : ℕ, 0 < r / 2 * (1 / ((n : ℝ) + 1)) := fun n => by positivity
  have hlt : ∀ n : ℕ, r / 2 * (1 / ((n : ℝ) + 1)) < r := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    nlinarith
  have hlim : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 2)
      rw [mul_zero] at this
      have := (Complex.continuous_ofReal.tendsto 0).comp this
      simpa [hh, Function.comp_def] using this
    · simp only [hh, mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]
      exact (hpos n).ne'
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n v => (h n)⁻¹ • (f (z₀ + h n) v -
    f z₀ v)) (fun n => ?_) (Eventually.of_forall fun v => ?_)
  · have hmem : z₀ + h n ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hh, norm_real, Real.norm_of_nonneg
        (hpos n).le]
      exact hlt n
    exact ((hm _ hmem).sub (hm _ (Metric.mem_ball_self hr))).const_smul (h n)⁻¹
  · exact (hasDerivAt_iff_tendsto_slope_zero.1 (hd v).hasDerivAt).comp hlim

/-- A Cauchy estimate for a partial derivative: if f is holomorphic on U ⊆ ℂ × ℂ, bounded by
    B on U, and the slice {(z, p.2) : |z − p.1| ≤ R} lies in U, then |∂₁f(p)| ≤ B/R. -/
private theorem norm_deriv_fst_le_twh {U : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {B R : ℝ} (hR : 0 < R) (hB : ∀ p ∈ U, ‖f p‖ ≤ B) {p : ℂ × ℂ}
    (hsub : ∀ z ∈ Metric.closedBall p.1 R, (z, p.2) ∈ U) :
    ‖deriv (fun z => f (z, p.2)) p.1‖ ≤ B / R := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR ?_ fun z hz =>
    hB _ (hsub z (Metric.sphere_subset_closedBall hz))
  refine DifferentiableOn.diffContOnCl_ball (U := {z | (z, p.2) ∈ U}) ?_ hsub
  exact hf.comp (differentiableOn_id.prodMk (differentiableOn_const _)) fun z hz => hz

/-- The Cauchy estimate for the partial derivative in the second variable. -/
private theorem norm_deriv_snd_le_twh {U : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {B R : ℝ} (hR : 0 < R) (hB : ∀ p ∈ U, ‖f p‖ ≤ B) {p : ℂ × ℂ}
    (hsub : ∀ z ∈ Metric.closedBall p.2 R, (p.1, z) ∈ U) :
    ‖deriv (fun z => f (p.1, z)) p.2‖ ≤ B / R := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR ?_ fun z hz =>
    hB _ (hsub z (Metric.sphere_subset_closedBall hz))
  refine DifferentiableOn.diffContOnCl_ball (U := {z | (p.1, z) ∈ U}) ?_ hsub
  exact hf.comp ((differentiableOn_const _).prodMk differentiableOn_id) fun z hz => hz

/-- **Holomorphy of parameter integrals** on an open set U ⊆ ℂ × ℂ: if F(·, v) is holomorphic on
    U for every v, |F(p, v)| ≤ g(v) on U with g integrable, and F(p, ·) is a.e.-strongly
    measurable for p ∈ U, then p ↦ ∫ F(p, v) dv is holomorphic on U. The derivative is
    dominated through the Cauchy estimates for the two partial derivatives. -/
theorem differentiableOn_integral_twh {U : Set (ℂ × ℂ)} (hU : IsOpen U) {F : ℂ × ℂ → ℝ → ℂ}
    {g : ℝ → ℝ} (hg : Integrable g) (hd : ∀ v, DifferentiableOn ℂ (fun p => F p v) U)
    (hb : ∀ p ∈ U, ∀ v, ‖F p v‖ ≤ g v) (hm : ∀ p ∈ U, AEStronglyMeasurable (F p) volume) :
    DifferentiableOn ℂ (fun p => ∫ v, F p v) U := by
  intro p₀ hp₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p₀ hp₀
  set r := ε / 4 with hr
  have hr0 : 0 < r := by positivity
  have hdA : ∀ p ∈ U, ∀ v, DifferentiableAt ℂ (fun p => F p v) p := fun p hp v =>
    (hd v).differentiableAt (hU.mem_nhds hp)
  set F' : ℂ × ℂ → ℝ → ℂ × ℂ →L[ℂ] ℂ := fun p v =>
    deriv (fun z => F (z, p.2) v) p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
      deriv (fun z => F (p.1, z) v) p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ with hF'
  have hfd : ∀ p ∈ U, ∀ v, HasFDerivAt (fun p => F p v) (F' p v) p := by
    intro p hp v
    have h := (hdA p hp v).hasFDerivAt
    rw [clm_eq_partials_twh (fderiv ℂ (fun p => F p v) p), fderiv_apply_inl_twh (hdA p hp v),
      fderiv_apply_inr_twh (hdA p hp v)] at h
    exact h
  -- the slices of radius 2r around a point of ball p₀ r lie in U
  have hsl : ∀ p ∈ Metric.ball p₀ r, (∀ z ∈ Metric.closedBall p.1 (2 * r), (z, p.2) ∈ U) ∧
      (∀ z ∈ Metric.closedBall p.2 (2 * r), (p.1, z) ∈ U) := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    refine ⟨fun z hz => hball ?_, fun z hz => hball ?_⟩
    · rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by linarith [dist_triangle z p.1 p₀.1], by linarith⟩
    · rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by linarith, by linarith [dist_triangle z p.2 p₀.2]⟩
  have hbound : ∀ v, ∀ p ∈ Metric.ball p₀ r, ‖F' p v‖ ≤ g v / r := by
    intro v p hp
    have h1 := norm_deriv_fst_le_twh (hd v) (by positivity : 0 < 2 * r) (fun p hp => hb p hp v)
      (hsl p hp).1
    have h2 := norm_deriv_snd_le_twh (hd v) (by positivity : 0 < 2 * r) (fun p hp => hb p hp v)
      (hsl p hp).2
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have hf1 := ContinuousLinearMap.norm_fst_le (𝕜 := ℂ) (E := ℂ) (F := ℂ)
    have hs1 := ContinuousLinearMap.norm_snd_le (𝕜 := ℂ) (E := ℂ) (F := ℂ)
    calc _ ≤ g v / (2 * r) * 1 + g v / (2 * r) * 1 := by
          gcongr
          · exact (norm_nonneg _).trans h1
          · exact (norm_nonneg _).trans h2
      _ = g v / r := by field_simp; ring
  have hF'm : AEStronglyMeasurable (F' p₀) volume := by
    have hm1 := aestronglyMeasurable_deriv_twh (f := fun z v => F (z, p₀.2) v) (z₀ := p₀.1) hε
      (fun z hz => hm _ (hball (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self]
        exact ⟨hz, hε⟩)))
      (fun v => (hdA p₀ hp₀ v).comp (f := fun z : ℂ => (z, p₀.2)) p₀.1
        (differentiableAt_id.prodMk (differentiableAt_const _)))
    have hm2 := aestronglyMeasurable_deriv_twh (f := fun z v => F (p₀.1, z) v) (z₀ := p₀.2) hε
      (fun z hz => hm _ (hball (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self]
        exact ⟨hε, hz⟩)))
      (fun v => (hdA p₀ hp₀ v).comp (f := fun z : ℂ => (p₀.1, z)) p₀.2
        ((differentiableAt_const _).prodMk differentiableAt_id))
    exact (hm1.smul_const _).add (hm2.smul_const _)
  have hint : Integrable (F p₀) := hg.mono' (hm p₀ hp₀) (ae_of_all _ (hb p₀ hp₀))
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (Metric.ball_mem_nhds p₀ hr0) (Eventually.mono (hU.mem_nhds hp₀) hm) hint hF'm
    (ae_of_all _ fun v p hp => hbound v p hp) (hg.div_const r)
    (ae_of_all _ fun v p hp => hfd p (hball (Metric.ball_subset_ball (by linarith) hp)) v)
  exact key.differentiableAt.differentiableWithinAt

/-! ## The integrand of D_κ is jointly holomorphic -/

/-- Quotients of holomorphic functions on a normed space. -/
private theorem differentiableAt_div_twh {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : E → ℂ} {x : E} (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x)
    (hx : b x ≠ 0) : DifferentiableAt ℂ (fun y => a y / b y) x := by
  simpa only [div_eq_mul_inv] using ha.fun_mul (hb.fun_inv hx)

/-- S(f, g) is holomorphic where f and g are (any normed space as domain). -/
theorem differentiableAt_Ssum_comp_twh (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    DifferentiableAt ℂ (fun y => Ssum θ P q (f y) (g y)) x := by
  unfold Ssum
  refine DifferentiableAt.fun_sum fun h hh => DifferentiableAt.fun_sum fun k hk => ?_
  have hh0' : (h : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hh).1; exact_mod_cast (show h ≠ 0 by omega)
  have hk0' : (k : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hk).1; exact_mod_cast (show k ≠ 0 by omega)
  have hg0 : ((Nat.gcd h k : ℕ) : ℂ) ≠ 0 := by
    have := Nat.gcd_pos_of_pos_left k (Finset.mem_Icc.1 hh).1
    exact_mod_cast this.ne'
  have e1 : DifferentiableAt ℂ (fun y => 1 + f y + g y) x := by fun_prop
  have e2 : DifferentiableAt ℂ (fun y => 1 + f y) x := by fun_prop
  have e3 : DifferentiableAt ℂ (fun y => 1 + g y) x := by fun_prop
  refine differentiableAt_div_twh ((e1.const_cpow (Or.inl hg0)).const_mul _)
    ((e2.const_cpow (Or.inl hh0')).fun_mul (e3.const_cpow (Or.inl hk0'))) ?_
  exact mul_ne_zero (by rw [cpow_def_of_ne_zero hh0']; exact Complex.exp_ne_zero _)
    (by rw [cpow_def_of_ne_zero hk0']; exact Complex.exp_ne_zero _)

/-- Γ ∘ h is holomorphic at x when h is and Re h(x) > 0. -/
private theorem differentiableAt_Gamma_comp_twh {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {h : E → ℂ} {x : E} (hh : DifferentiableAt ℂ h x) (hx : 0 < (h x).re) :
    DifferentiableAt ℂ (fun y => Complex.Gamma (h y)) x :=
  (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos' hx)).comp x hh

/-- **The integrand of D_κ is holomorphic in (α, β, u) jointly** at every point with
    ‖α‖, ‖β‖ ≤ 1/8, Re u > −3/8, u ≠ 0 and 1 + α + β + 2u ≠ 1. -/
theorem differentiableAt_Dker_twh (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} (hq : 1 ≤ q) (κ : ℕ)
    (t : ℝ) {α β u : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (hu : -3 / 8 < u.re)
    (hu0 : u ≠ 0) (hs : 1 + α + β + 2 * u ≠ 1) :
    DifferentiableAt ℂ (fun x : ℂ × ℂ × ℂ => Dker θ P q κ x.1 x.2.1 t x.2.2) (α, β, u) := by
  have hα' := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβ' := abs_le.mp (abs_re_le_of_norm_le hβ)
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hq0 : ((q : ℂ) / Real.pi) ≠ 0 := by
    have : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    exact div_ne_zero this (ofReal_ne_zero.2 Real.pi_ne_zero)
  have hden := gK_den_ne_zero κ hα hβ t
  set x₀ : ℂ × ℂ × ℂ := (α, β, u)
  have h1 : DifferentiableAt ℂ (fun x : ℂ × ℂ × ℂ =>
      Complex.Gamma ((s1 x.1 t + x.2.2 + κ) / 2)) x₀ := by
    refine differentiableAt_Gamma_comp_twh (by unfold s1; fun_prop) ?_
    simp only [x₀, s1]; simp; linarith
  have h2 : DifferentiableAt ℂ (fun x : ℂ × ℂ × ℂ =>
      Complex.Gamma ((s2 x.2.1 t + x.2.2 + κ) / 2)) x₀ := by
    refine differentiableAt_Gamma_comp_twh (by unfold s2; fun_prop) ?_
    simp only [x₀, s2]; simp; linarith
  have h3 : DifferentiableAt ℂ (fun x : ℂ × ℂ × ℂ => Complex.Gamma ((s1 x.1 t + κ) / 2)) x₀ := by
    refine differentiableAt_Gamma_comp_twh (by unfold s1; fun_prop) ?_
    simp only [x₀, s1]; simp; linarith
  have h4 : DifferentiableAt ℂ (fun x : ℂ × ℂ × ℂ => Complex.Gamma ((s2 x.2.1 t + κ) / 2)) x₀ := by
    refine differentiableAt_Gamma_comp_twh (by unfold s2; fun_prop) ?_
    simp only [x₀, s2]; simp; linarith
  have hG : DifferentiableAt ℂ (fun x : ℂ × ℂ × ℂ => Gfun x.2.2) x₀ := by unfold Gfun; fun_prop
  have hQ : DifferentiableAt ℂ (fun x : ℂ × ℂ × ℂ => ((q : ℂ) / Real.pi) ^ x.2.2) x₀ :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hq0)
  have hZ : DifferentiableAt ℂ (fun x : ℂ × ℂ × ℂ => riemannZeta (1 + x.1 + x.2.1 + 2 * x.2.2))
      x₀ := (differentiableAt_riemannZeta hs).comp (f := fun x : ℂ × ℂ × ℂ => 1 + x.1 + x.2.1 +
        2 * x.2.2) x₀ (by fun_prop)
  have hS : DifferentiableAt ℂ (fun x : ℂ × ℂ × ℂ => Ssum θ P q (x.2.1 + x.2.2) (x.1 + x.2.2))
      x₀ := differentiableAt_Ssum_comp_twh θ P q (by fun_prop) (by fun_prop)
  have hU : DifferentiableAt ℂ (fun x : ℂ × ℂ × ℂ => x.2.2) x₀ := by fun_prop
  exact differentiableAt_div_twh (((((differentiableAt_div_twh (h1.fun_mul h2) (h3.fun_mul h4)
    hden).fun_mul hG).fun_mul hQ).fun_mul hZ).fun_mul hS) hU hu0

/-! ## Uniform Gaussian majorants on the lines Re u = 1 and Re u = −1/4 -/

/-- On Re u = c with −1/4 ≤ c ≤ 1, |c| ≥ 1/4 and ‖α‖, ‖β‖ ≤ 1/8: the real part of
    1 + α + β + 2u − 1 has absolute value ≥ 1/4. -/
private theorem quarter_le_abs_twh {c : ℝ} (hc : 1 / 4 ≤ |c|) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8)
    (hβ : ‖β‖ ≤ 1 / 8) : 1 / 4 ≤ |α.re + β.re + 2 * c| := by
  have hα' := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβ' := abs_le.mp (abs_re_le_of_norm_le hβ)
  rcases le_abs'.1 hc with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- The side conditions of `differentiableAt_Dker_twh` on the line Re u = c. -/
private theorem line_conds_twh {c : ℝ} (hc1 : -1 / 4 ≤ c) (hc : 1 / 4 ≤ |c|) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (v : ℝ) :
    -3 / 8 < ((c : ℂ) + v * I).re ∧ (c : ℂ) + v * I ≠ 0 ∧
      1 + α + β + 2 * ((c : ℂ) + v * I) ≠ 1 := by
  have h4 := quarter_le_abs_twh hc hα hβ
  refine ⟨by simp; linarith, fun h => ?_, fun h => ?_⟩
  · have := congrArg Complex.re h
    simp at this
    rw [this, abs_zero] at hc; linarith
  · have := congrArg Complex.re h
    simp at this
    rw [show α.re + β.re + 2 * c = 0 by linarith, abs_zero] at h4; linarith

/-- **A uniform Gaussian majorant for the integrand of D_κ on Re u = c** (fixed q ≥ 2, t;
    −1/4 ≤ c ≤ 1, |c| ≥ 1/4): |Dker(c + iv)| ≤ K e^{−v²/2} for κ ≤ 1 and ‖α‖, ‖β‖ ≤ 1/8.
    Factors: |g_κ| ≤ C(1+|t|)(1+|v|)² (Lemma lem:stirling(a)), |G| = e^{c²−v²},
    |(q/π)^u| = (q/π)^c, |ζ(s)| ≤ 4|Z(s)| ≤ 16 C_Z (1+|v|)² (|s − 1| ≥ 1/4), the trivial bound
    for S, and |1/u| ≤ 4. -/
theorem exists_norm_Dker_line_le_twh {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) {q : ℕ}
    (hq : 2 ≤ q) (t : ℝ) {c : ℝ} (hc1 : -1 / 4 ≤ c) (hc2 : c ≤ 1) (hc : 1 / 4 ≤ |c|) :
    ∃ K : ℝ, ∀ κ : ℕ, κ ≤ 1 → ∀ α β : ℂ, ‖α‖ ≤ 1 / 8 → ‖β‖ ≤ 1 / 8 → ∀ v : ℝ,
      ‖Dker θ P q κ α β t ((c : ℂ) + v * I)‖ ≤ K * Real.exp (-(1 / 2) * v ^ 2) := by
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_gK_le c c (by linarith) le_rfl
  obtain ⟨CZ, hCZ0, hCZ⟩ := exists_norm_Zfun_strip_le
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set S0 : ℝ := ylen θ q ^ (2 + 2 * (3 / 8 : ℝ)) * Pabs P ^ 2 with hS0
  set Qr : ℝ := ((q : ℝ) / Real.pi) ^ c with hQr
  have hS00 : 0 ≤ S0 := by
    have := norm_Ssum_le_trivial hθ hq P (R := 3 / 8) (by norm_num) (ξ := 0) (η := 0)
      (by norm_num) (by norm_num)
    exact (norm_nonneg _).trans this
  refine ⟨Cg * (1 + |t|) * Real.exp (c ^ 2) * Qr * (16 * CZ) * S0 * 4 *
    Real.exp (((4 : ℕ) : ℝ) ^ 2 / 2), fun κ hκ α β hα hβ v => ?_⟩
  have hα' := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβ' := abs_le.mp (abs_re_le_of_norm_le hβ)
  have hαi := abs_im_le_of_norm_le hα
  have hβi := abs_im_le_of_norm_le hβ
  set u : ℂ := (c : ℂ) + v * I with hu
  have hur : u.re = c := by simp [hu]
  have hui : u.im = v := by simp [hu]
  have hv0 : 0 ≤ |v| := abs_nonneg v
  -- g_κ
  have hg : ‖gK κ α β t u‖ ≤ Cg * (1 + |t|) * (1 + |v|) ^ 2 := by
    have h := hCg κ hκ α β hα hβ t u (by rw [hur]) (by rw [hur])
    rw [hur, hui] at h
    have hB : (1 + |t| + |v|) ^ c ≤ (1 + |t|) * (1 + |v|) := by
      calc (1 + |t| + |v|) ^ c ≤ (1 + |t| + |v|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hc2
        _ ≤ (1 + |t|) * (1 + |v|) := by
            rw [Real.rpow_one]; nlinarith [abs_nonneg t]
    calc ‖gK κ α β t u‖ ≤ Cg * (1 + |t| + |v|) ^ c * (1 + |v|) := h
      _ ≤ Cg * ((1 + |t|) * (1 + |v|)) * (1 + |v|) := by gcongr
      _ = Cg * (1 + |t|) * (1 + |v|) ^ 2 := by ring
  -- G
  have hG : ‖Gfun u‖ = Real.exp (c ^ 2) * Real.exp (-v ^ 2) := by
    rw [norm_Gfun, hur, hui, ← Real.exp_add]; ring_nf
  -- (q/π)^u
  have hQ : ‖((q : ℂ) / Real.pi) ^ u‖ = Qr := by
    have : ((q : ℂ) / Real.pi) = (((q : ℝ) / Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity), hur]
  -- ζ
  have hZ : ‖riemannZeta (1 + α + β + 2 * u)‖ ≤ 16 * CZ * (1 + |v|) ^ 2 := by
    set s := 1 + α + β + 2 * u with hs
    have hsr : s.re = 1 + (α.re + β.re + 2 * c) := by simp [hs, hur]; ring
    have hsi : s.im = α.im + β.im + 2 * v := by simp [hs, hui]
    have h4 := quarter_le_abs_twh hc hα hβ
    have hs1 : 1 / 4 ≤ ‖s - 1‖ := by
      refine h4.trans (le_trans (le_of_eq ?_) (abs_re_le_norm (s - 1)))
      rw [sub_re, one_re, hsr]; ring_nf
    have hne : s ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hs1; linarith
    have hZs := hCZ s (by rw [hsr]; linarith) (by rw [hsr]; linarith)
    rw [Zfun_of_ne_one hne, norm_mul] at hZs
    have him : (1 + |s.im|) ^ 2 ≤ 4 * (1 + |v|) ^ 2 := by
      have : |s.im| ≤ 1 / 4 + 2 * |v| := by
        rw [hsi]
        calc |α.im + β.im + 2 * v| ≤ |α.im| + |β.im| + |2 * v| := abs_add_three _ _ _
          _ ≤ 1 / 8 + 1 / 8 + 2 * |v| := by rw [abs_mul, abs_two]; linarith
          _ = 1 / 4 + 2 * |v| := by ring
      nlinarith [abs_nonneg s.im]
    have hz0 := norm_nonneg (riemannZeta s)
    calc ‖riemannZeta s‖ ≤ 4 * (‖s - 1‖ * ‖riemannZeta s‖) := by nlinarith
      _ ≤ 4 * (CZ * (1 + |s.im|) ^ 2) := by gcongr
      _ ≤ 4 * (CZ * (4 * (1 + |v|) ^ 2)) := by gcongr
      _ = 16 * CZ * (1 + |v|) ^ 2 := by ring
  -- S
  have hS : ‖Ssum θ P q (β + u) (α + u)‖ ≤ S0 :=
    norm_Ssum_le_trivial hθ hq P (by norm_num) (by simp [hur]; linarith)
      (by simp [hur]; linarith)
  -- 1/u
  have hu4 : 1 / 4 ≤ ‖u‖ := hc.trans (le_of_eq_of_le (by rw [hur]) (abs_re_le_norm u))
  have hgauss : (1 + |v|) ^ 4 * Real.exp (-v ^ 2) ≤
      Real.exp (((4 : ℕ) : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2) := by
    have h := one_add_abs_rpow_mul_gauss_le (c := ((4 : ℕ) : ℝ)) (N := 4) le_rfl v
    rwa [Real.rpow_natCast] at h
  have hnum : ‖Dker θ P q κ α β t u‖ ≤ 4 * (‖gK κ α β t u‖ * ‖Gfun u‖ *
      ‖((q : ℂ) / Real.pi) ^ u‖ * ‖riemannZeta (1 + α + β + 2 * u)‖ *
      ‖Ssum θ P q (β + u) (α + u)‖) := by
    unfold Dker
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, div_le_iff₀ (by linarith)]
    have : 0 ≤ ‖gK κ α β t u‖ * ‖Gfun u‖ * ‖((q : ℂ) / Real.pi) ^ u‖ *
      ‖riemannZeta (1 + α + β + 2 * u)‖ * ‖Ssum θ P q (β + u) (α + u)‖ := by positivity
    have h2 := mul_nonneg this (by linarith : 0 ≤ 4 * ‖u‖ - 1)
    linarith
  calc ‖Dker θ P q κ α β t u‖
      ≤ 4 * (‖gK κ α β t u‖ * ‖Gfun u‖ * ‖((q : ℂ) / Real.pi) ^ u‖ *
          ‖riemannZeta (1 + α + β + 2 * u)‖ * ‖Ssum θ P q (β + u) (α + u)‖) := hnum
    _ ≤ 4 * (Cg * (1 + |t|) * (1 + |v|) ^ 2 * (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) * Qr *
          (16 * CZ * (1 + |v|) ^ 2) * S0) := by
        rw [hG, hQ]; gcongr
    _ = Cg * (1 + |t|) * Real.exp (c ^ 2) * Qr * (16 * CZ) * S0 * 4 *
          ((1 + |v|) ^ 4 * Real.exp (-v ^ 2)) := by ring
    _ ≤ Cg * (1 + |t|) * Real.exp (c ^ 2) * Qr * (16 * CZ) * S0 * 4 *
          (Real.exp (((4 : ℕ) : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2)) := by
        gcongr
    _ = _ := by ring

/-! ## The four line integrals and 𝒳_κ are holomorphic on the polydisc -/

/-- The open polydisc ‖α‖ < 1/8, ‖β‖ < 1/8. -/
private theorem isOpen_polydisc_twh : IsOpen {p : ℂ × ℂ | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8} :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- **(2πi)^{−1}∫_{(c)} Dker(α, β; u) du is holomorphic in (α, β)** on the polydisc, for
    −1/4 ≤ c ≤ 1 with |c| ≥ 1/4 (the lines c = 1 and c = −1/4 of D_κ and R_κ). The integrand
    is integrable for every (α, β) in the closed polydisc (`exists_norm_Dker_line_le_twh`). -/
theorem differentiableOn_lineInt_Dker_twh {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) {q : ℕ}
    (hq : 2 ≤ q) {κ : ℕ} (hκ : κ ≤ 1) (t : ℝ) {c : ℝ} (hc1 : -1 / 4 ≤ c) (hc2 : c ≤ 1)
    (hc : 1 / 4 ≤ |c|) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => lineInt (Dker θ P q κ p.1 p.2 t) c)
      {p | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8} := by
  obtain ⟨K, hK⟩ := exists_norm_Dker_line_le_twh hθ P hq t hc1 hc2 hc
  have hq1 : 1 ≤ q := by omega
  have hDA : ∀ p ∈ {p : ℂ × ℂ | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8}, ∀ v : ℝ,
      DifferentiableAt ℂ (fun x : ℂ × ℂ × ℂ => Dker θ P q κ x.1 x.2.1 t x.2.2)
        (p.1, p.2, (c : ℂ) + v * I) := by
    intro p hp v
    obtain ⟨h1, h2, h3⟩ := line_conds_twh hc1 hc hp.1.le hp.2.le v
    exact differentiableAt_Dker_twh θ P hq1 κ t hp.1.le hp.2.le h1 h2 h3
  unfold lineInt
  refine DifferentiableOn.const_mul ?_ _
  refine differentiableOn_integral_twh isOpen_polydisc_twh (integrable_gauss_half K)
    (fun v p hp => ?_) (fun p hp v => hK κ hκ p.1 p.2 hp.1.le hp.2.le v) (fun p hp => ?_)
  · exact ((hDA p hp v).comp (f := fun p : ℂ × ℂ => (p.1, p.2, (c : ℂ) + v * I)) p
      (by fun_prop)).differentiableWithinAt
  · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun v => ?_)
    exact (hDA p hp v).continuousAt.comp (f := fun v : ℝ => (p.1, p.2, (c : ℂ) + v * I))
      (by fun_prop : Continuous fun v : ℝ => (p.1, p.2, (c : ℂ) + v * I)).continuousAt

/-- 𝒳_κ(α, β, t) is holomorphic in (α, β) on the closed polydisc ‖α‖, ‖β‖ ≤ 1/8. -/
theorem differentiableAt_XK_twh {q : ℕ} (hq : 1 ≤ q) (κ : ℕ) (t : ℝ) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => XK κ q p.1 p.2 t) (α, β) := by
  have hα' := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβ' := abs_le.mp (abs_re_le_of_norm_le hβ)
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hq0 : ((q : ℂ) / Real.pi) ≠ 0 := by
    have : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    exact div_ne_zero this (ofReal_ne_zero.2 Real.pi_ne_zero)
  set x₀ : ℂ × ℂ := (α, β)
  have hQ : DifferentiableAt ℂ (fun p : ℂ × ℂ => ((q : ℂ) / Real.pi) ^ (-p.1 - p.2)) x₀ :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hq0)
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => Complex.Gamma ((1 - s2 p.2 t + κ) / 2)) x₀ := by
    refine differentiableAt_Gamma_comp_twh (by unfold s2; fun_prop) ?_
    simp only [x₀, s2]; simp; linarith
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => Complex.Gamma ((1 - s1 p.1 t + κ) / 2)) x₀ := by
    refine differentiableAt_Gamma_comp_twh (by unfold s1; fun_prop) ?_
    simp only [x₀, s1]; simp; linarith
  have h3 : DifferentiableAt ℂ (fun p : ℂ × ℂ => Complex.Gamma ((s1 p.1 t + κ) / 2)) x₀ := by
    refine differentiableAt_Gamma_comp_twh (by unfold s1; fun_prop) ?_
    simp only [x₀, s1]; simp; linarith
  have h4 : DifferentiableAt ℂ (fun p : ℂ × ℂ => Complex.Gamma ((s2 p.2 t + κ) / 2)) x₀ := by
    refine differentiableAt_Gamma_comp_twh (by unfold s2; fun_prop) ?_
    simp only [x₀, s2]; simp; linarith
  exact differentiableAt_div_twh (hQ.fun_mul (h1.fun_mul h2)) (h3.fun_mul h4)
    (gK_den_ne_zero κ hα hβ t)

/-! ## Main results -/

/-- **𝓜_κ^ext is holomorphic in (α, β) jointly** on the polydisc ‖α‖, ‖β‖ < 1/8, including
    α + β = 0 (lines 1724-1730). -/
theorem differentiableOn_MkExt {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) {q : ℕ} (hq : 2 ≤ q) {κ : ℕ}
    (hκ : κ ≤ 1) (t : ℝ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => MkExt θ P q κ p.1 p.2 t) {p | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8} := by
  have hA1 := differentiableOn_lineInt_Dker_twh hθ P hq hκ t (c := 1) (by norm_num) le_rfl
    (by norm_num)
  have hA2 := differentiableOn_lineInt_Dker_twh hθ P hq hκ t (c := -1 / 4) le_rfl
    (by norm_num) (by rw [abs_of_neg (by norm_num)]; norm_num)
  have hsw : MapsTo (fun p : ℂ × ℂ => (-p.2, -p.1)) {p : ℂ × ℂ | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8}
      {p : ℂ × ℂ | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8} := fun p hp => by
    simp only [mem_ofPred_eq, norm_neg]; exact ⟨hp.2, hp.1⟩
  have hswd : DifferentiableOn ℂ (fun p : ℂ × ℂ => (-p.2, -p.1))
      {p : ℂ × ℂ | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8} := by fun_prop
  have hX : DifferentiableOn ℂ (fun p : ℂ × ℂ => XK κ q p.1 p.2 t)
      {p : ℂ × ℂ | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8} := fun p hp =>
    (differentiableAt_XK_twh (by omega) κ t hp.1.le hp.2.le).differentiableWithinAt
  have hB1 := hA1.comp hswd hsw
  have hB2 := hA2.comp hswd hsw
  simp only [Function.comp_def] at hB1 hB2
  unfold MkExt
  exact (hA1.sub hA2).add (hX.mul (hB1.sub hB2))

/-- 𝓜_κ^ext is continuous in (α, β) on the polydisc. -/
theorem continuousOn_MkExt {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) {q : ℕ} (hq : 2 ≤ q) {κ : ℕ}
    (hκ : κ ≤ 1) (t : ℝ) :
    ContinuousOn (fun p : ℂ × ℂ => MkExt θ P q κ p.1 p.2 t) {p | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8} :=
  (differentiableOn_MkExt hθ P hq hκ t).continuousOn

/-- 𝓜_κ^ext is holomorphic in α for fixed β (‖α‖, ‖β‖ < 1/8). -/
theorem differentiableOn_MkExt_fst {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) {q : ℕ} (hq : 2 ≤ q)
    {κ : ℕ} (hκ : κ ≤ 1) (t : ℝ) {β : ℂ} (hβ : ‖β‖ < 1 / 8) :
    DifferentiableOn ℂ (fun α => MkExt θ P q κ α β t) (Metric.ball 0 (1 / 8)) := by
  refine (differentiableOn_MkExt hθ P hq hκ t).comp (g := fun p : ℂ × ℂ => MkExt θ P q κ p.1 p.2 t)
    (f := fun α : ℂ => (α, β)) (by fun_prop) fun α hα => ?_
  rw [Metric.mem_ball, dist_zero_right] at hα
  exact ⟨hα, hβ⟩

/-- 𝓜_κ^ext is holomorphic in β for fixed α (‖α‖, ‖β‖ < 1/8). -/
theorem differentiableOn_MkExt_snd {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) {q : ℕ} (hq : 2 ≤ q)
    {κ : ℕ} (hκ : κ ≤ 1) (t : ℝ) {α : ℂ} (hα : ‖α‖ < 1 / 8) :
    DifferentiableOn ℂ (fun β => MkExt θ P q κ α β t) (Metric.ball 0 (1 / 8)) := by
  refine (differentiableOn_MkExt hθ P hq hκ t).comp (g := fun p : ℂ × ℂ => MkExt θ P q κ p.1 p.2 t)
    (f := fun β : ℂ => (α, β)) (by fun_prop) fun β hβ => ?_
  rw [Metric.mem_ball, dist_zero_right] at hβ
  exact ⟨hα, hβ⟩

/-- **Φ_κ is entire in (α, β)**: a finite sum of products of L(·, χ), χ ≠ χ₀, which are entire
    (`DirichletCharacter.differentiable_LFunction`), and constants. -/
theorem differentiable_PhiK (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} [NeZero q] (κ : ℕ) (t : ℝ) :
    Differentiable ℂ (fun p : ℂ × ℂ => PhiK θ P q κ p.1 p.2 t) := by
  intro p
  unfold PhiK
  refine DifferentiableAt.fun_sum fun χ hχ => ?_
  have hχ1 : χ ≠ 1 := by
    have := (Finset.mem_filter.1 hχ).1
    simpa [nonprincipal] using this
  have hχ2 : χ⁻¹ ≠ 1 := inv_ne_one.2 hχ1
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => LFunction χ (1 / 2 + p.1 + t * I)) p :=
    (DirichletCharacter.differentiable_LFunction hχ1).differentiableAt.comp
      (f := fun p : ℂ × ℂ => 1 / 2 + p.1 + t * I) p (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => LFunction χ⁻¹ (1 / 2 + p.2 - t * I)) p :=
    (DirichletCharacter.differentiable_LFunction hχ2).differentiableAt.comp
      (f := fun p : ℂ × ℂ => 1 / 2 + p.2 - t * I) p (by fun_prop)
  exact ((h1.fun_mul h2).fun_mul (differentiableAt_const _)).fun_mul (differentiableAt_const _)

end ZetaGap.Paper1
