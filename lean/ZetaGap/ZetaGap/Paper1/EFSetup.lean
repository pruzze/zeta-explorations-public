/-
  ZetaGap/Paper1/EFSetup.lean -- the objects of the proof of Proposition 6.1
  (Appendix B, lines 2503-2546): the weight w̃(s) = w((s−1/2)/i) for a general
  (H)-weight, the completed L-function Ξ = Λ_sym with its logarithmic derivative
  Ξ'/Ξ = ½log(q/π) + ½ψ((s+κ)/2) + L'/L (lines 2508-2511) and the functional
  equation (Ξ'/Ξ)(s,χ) = −(Ξ'/Ξ)(1−s,χ̄) (lines 2522-2523), the digamma bound on the
  strip, and the residue theorem on the finite rectangle (lines 2515-2520) with
  the rectangle −1/2 ≤ Re s ≤ 3/2 of Proposition 2.4 in place of the paper's
  −1 ≤ Re s ≤ 2 (the two are exchanged by s ↦ 1−s; see PAPER1-M3b.md).
-/
import ZetaGap.Paper1.GoodHeights
import ZetaGap.Paper1.LineShift
import ZetaGap.Upstream.ThmE.GammaFactsChiProof

open DirichletCharacter Complex Set MeasureTheory Filter Topology

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## The weight w̃ for a general test function -/

/-- w̃(s) := F((s − 1/2)/i) (line 1870). -/
noncomputable def Ft (F : ℂ → ℂ) (s : ℂ) : ℂ := F ((s - 1 / 2) / I)

theorem Ft_apply (F : ℂ → ℂ) (x y : ℝ) : Ft F (x + y * I) = F (y + ((1 / 2 - x : ℝ) : ℂ) * I) := by
  unfold Ft; congr 1
  apply Complex.ext <;> simp

theorem Ft_half (F : ℂ → ℂ) (t : ℝ) : Ft F (1 / 2 + t * I) = F t := by
  unfold Ft; congr 1
  field_simp
  ring

theorem Ft_one_sub {F : ℂ → ℂ} (hF : ∀ z, F (-z) = F z) (s : ℂ) : Ft F (1 - s) = Ft F s := by
  unfold Ft
  rw [← hF ((s - 1 / 2) / I)]
  congr 1; ring

theorem differentiable_Ft {F : ℂ → ℂ} (hF : Differentiable ℂ F) : Differentiable ℂ (Ft F) :=
  hF.comp ((differentiable_id.sub_const _).div_const _)

theorem Ft_three_half (F : ℂ → ℂ) (y : ℝ) : Ft F (3 / 2 + y * I) = F (y + ((-1 : ℝ) : ℂ) * I) := by
  unfold Ft; congr 1
  apply Complex.ext
  · simp
  · simp; norm_num

theorem Ft_neg_half (F : ℂ → ℂ) (y : ℝ) : Ft F (-1 / 2 + y * I) = F (y + ((1 : ℝ) : ℂ) * I) := by
  unfold Ft; congr 1
  apply Complex.ext
  · simp
  · simp; norm_num

/-- The strip bound of (H) for w̃: ‖w̃(x+iy)‖ ≤ hmaj(y) for −1 ≤ x ≤ 2. -/
theorem norm_Ft_le {F : ℂ → ℂ} {h c X σ₁ : ℝ}
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 2) (y : ℝ) : ‖Ft F (x + y * I)‖ ≤ hmaj h c X σ₁ y := by
  rw [Ft_apply]
  exact hH y (1 / 2 - x) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem norm_Ft_three_half_le {F : ℂ → ℂ} {h c X σ₁ : ℝ}
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (y : ℝ) : ‖Ft F (3 / 2 + y * I)‖ ≤ hmaj h c X σ₁ y := by
  rw [Ft_three_half]
  exact hH y (-1) (by rw [abs_neg, abs_one]; norm_num)

theorem norm_Ft_neg_half_le {F : ℂ → ℂ} {h c X σ₁ : ℝ}
    (hH : ∀ x y : ℝ, |y| ≤ 3 / 2 →
      ‖F (x + y * I)‖ ≤ c * (1 + |x|) ^ h * Real.exp (-(max (|x| - X) 0) ^ 2 / σ₁ ^ 2))
    (y : ℝ) : ‖Ft F (-1 / 2 + y * I)‖ ≤ hmaj h c X σ₁ y := by
  rw [Ft_neg_half]
  exact hH y 1 (by rw [abs_one]; norm_num)

/-! ## The completed L-function Ξ = Λ_sym -/

/-- Ξ(s,χ) := Λ_sym(s,χ) = q^{s/2} Γ_ℝ(s+κ) L(s,χ) (the vendored symmetric completion). -/
noncomputable abbrev Xi (χ : DirichletCharacter ℂ q) : ℂ → ℂ := Zeta23.ThmE.completedLSym χ

theorem differentiable_Xi {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : Differentiable ℂ (Xi χ) :=
  Zeta23.ThmE.differentiable_completedLSym hχ

theorem Xi_eq_zero_iff (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (s : ℂ) :
    Xi χ s = 0 ↔ IsZero χ s :=
  Zeta23.ThmE.completedLSym_eq_zero_iff hq hprim

theorem analyticOrderNatAt_Xi (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ρ : ℂ}
    (h : 0 < ρ.re) : analyticOrderNatAt (Xi χ) ρ = mult χ ρ :=
  Zeta23.ThmE.analyticOrderNatAt_completedLSym hq hχ h

/-- The archimedean part of Ξ'/Ξ: ½ log(q/π) + ½ ψ((s+κ)/2). -/
noncomputable def archim (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (Real.log (q / Real.pi) : ℂ) / 2 + (1 / 2) * digamma ((s + kappa χ) / 2)

theorem archim_inv (χ : DirichletCharacter ℂ q) (s : ℂ) : archim χ⁻¹ s = archim χ s := by
  unfold archim; rw [kappa_inv]

/-- Ξ'/Ξ = ½log(q/π) + ½ψ((s+κ)/2) + L'/L where Γ_ℝ(s+κ) ≠ 0 and L(s,χ) ≠ 0
    (lines 2508-2511). -/
theorem logDeriv_Xi_eq (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hγ : Gammaℝ (s + kappa χ) ≠ 0) (hL : LFunction χ s ≠ 0) :
    logDeriv (Xi χ) s = archim χ s + logDeriv (LFunction χ) s := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  -- Ξ = q^{s/2} Γ_ℝ(s+κ) L near s
  have hev : Xi χ =ᶠ[nhds s] fun z => (q : ℂ) ^ (z / 2) * Gammaℝ (z + kappa χ) * LFunction χ z := by
    have hf : ContinuousAt (fun z : ℂ => z + (kappa χ : ℂ)) s :=
      (by fun_prop : Continuous fun z : ℂ => z + (kappa χ : ℂ)).continuousAt
    have hc : ContinuousAt (fun z : ℂ => Gammaℝ (z + kappa χ)) s :=
      ContinuousAt.comp (f := fun z : ℂ => z + (kappa χ : ℂ))
        (differentiableAt_Gammaℝ_of_ne_zero hγ).continuousAt hf
    filter_upwards [hc.eventually_ne hγ] with z hz
    exact completedLSym_eq hq χ hz
  have hpow : (q : ℂ) ^ (s / 2) ≠ 0 := qpow_ne_zero _
  have hdpow : DifferentiableAt ℂ (fun z : ℂ => (q : ℂ) ^ (z / 2)) s :=
    Zeta23.ThmE.differentiable_qpow s
  have hdγ : DifferentiableAt ℂ (fun z : ℂ => Gammaℝ (z + kappa χ)) s :=
    (differentiableAt_Gammaℝ_of_ne_zero hγ).comp s ((differentiableAt_id).add_const _)
  have hdL : DifferentiableAt ℂ (LFunction χ) s := differentiable_LFunction hχ s
  rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply]
  show logDeriv ((fun z : ℂ => (q : ℂ) ^ (z / 2) * Gammaℝ (z + kappa χ)) * LFunction χ) s = _
  rw [logDeriv_mul (f := fun z : ℂ => (q : ℂ) ^ (z / 2) * Gammaℝ (z + kappa χ)) (g := LFunction χ) s
      (mul_ne_zero hpow hγ) hL (hdpow.mul hdγ) hdL]
  rw [show (fun z : ℂ => (q : ℂ) ^ (z / 2) * Gammaℝ (z + kappa χ))
      = (fun z : ℂ => (q : ℂ) ^ (z / 2)) * fun z : ℂ => Gammaℝ (z + kappa χ) from rfl]
  rw [logDeriv_mul (f := fun z : ℂ => (q : ℂ) ^ (z / 2)) (g := fun z : ℂ => Gammaℝ (z + kappa χ)) s
      hpow hγ hdpow hdγ, Zeta23.ThmE.logDeriv_qpow]
  have hγ' : logDeriv (fun z : ℂ => Gammaℝ (z + kappa χ)) s = logDeriv Gammaℝ (s + kappa χ) := by
    have := logDeriv_comp (f := Gammaℝ) (g := fun z : ℂ => z + kappa χ) (x := s)
      (differentiableAt_Gammaℝ_of_ne_zero hγ) ((differentiableAt_id).add_const _)
    rw [show (Gammaℝ ∘ fun z : ℂ => z + kappa χ) = fun z => Gammaℝ (z + kappa χ) from rfl] at this
    rw [this]
    have hd : deriv (fun z : ℂ => z + (kappa χ : ℂ)) s = 1 := by
      rw [deriv_add_const, deriv_id'']
    rw [hd, mul_one]
  rw [hγ', logDeriv_Gammaℝ_of_ne_zero hγ]
  unfold archim
  rw [Real.log_div hq0.ne' Real.pi_pos.ne']
  push_cast
  ring

/-- The functional equation for Ξ'/Ξ (lines 2522-2523): (Ξ'/Ξ)(1−s,χ) = −(Ξ'/Ξ)(s,χ̄) (an identity
    of the Lean `logDeriv`, valid also at the zeros, where both sides are 0). -/
theorem logDeriv_Xi_one_sub (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    (s : ℂ) :
    logDeriv (Xi χ) (1 - s) = -logDeriv (Xi χ⁻¹) s := by
  have hχ := Zeta23.ThmE.ne_one_of_primitive hq hprim
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hε := rootNumber_ne_zero hq hprim
  have hfun : (Xi χ ∘ fun z : ℂ => 1 - z) = fun z => rootNumber χ * Xi χ⁻¹ z := by
    funext z
    exact Zeta23.ThmE.completedLSym_one_sub hprim z
  have h1 := logDeriv_comp (f := Xi χ) (g := fun z : ℂ => 1 - z) (x := s)
    (differentiable_Xi hχ _) ((differentiableAt_const _).sub differentiableAt_id)
  rw [hfun, logDeriv_const_mul s _ hε] at h1
  have hd : deriv (fun z : ℂ => (1 : ℂ) - z) s = -1 := by
    rw [deriv_const_sub, deriv_id'']
  rw [hd] at h1
  linear_combination h1

/-! ## The digamma bound on the strip 1/4 ≤ Re w ≤ 7/4 -/

/-- ψ is continuous on the right half-plane. -/
theorem continuousOn_digamma_right : ContinuousOn digamma {w : ℂ | 0 < w.re} := by
  intro w hw
  exact (Zeta23.ThmE.GammaChi.analyticAt_digamma' hw).continuousAt.continuousWithinAt

/-- |ψ(w)| ≤ M (1 + |Im w|) on 1/4 ≤ Re w ≤ 7/4, for some constant M. -/
theorem exists_digamma_strip_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 7 / 4 → ‖digamma w‖ ≤ M * (1 + |w.im|) := by
  -- the compact piece |Im w| ≤ 1/2
  set K : Set ℂ := Complex.re ⁻¹' Icc (1 / 4) (7 / 4) ∩ Complex.im ⁻¹' Icc (-(1 / 2)) (1 / 2)
    with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_Icc.preimage Complex.continuous_im)
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 3)).subset ?_
      intro z hz
      rw [mem_closedBall_zero_iff]
      obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := hz
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ 3 := by
          have : |z.re| ≤ 7 / 4 := abs_le.mpr ⟨by linarith, h1⟩
          have : |z.im| ≤ 1 / 2 := abs_le.mpr ⟨h2, h3⟩
          linarith
  have hKsub : K ⊆ {w : ℂ | 0 < w.re} := by
    intro w hw
    have : 1 / 4 ≤ w.re := hw.1.1
    show 0 < w.re
    linarith
  obtain ⟨M₀, hM₀⟩ := hKc.exists_bound_of_continuousOn (continuousOn_digamma_right.mono hKsub)
  refine ⟨max M₀ 18, le_max_of_le_right (by norm_num), fun w h1 h2 => ?_⟩
  have hM : 0 ≤ max M₀ 18 := le_max_of_le_right (by norm_num)
  rcases le_or_gt |w.im| (1 / 2) with him | him
  · have hwK : w ∈ K := ⟨⟨h1, h2⟩, abs_le.mp him⟩
    calc ‖digamma w‖ ≤ M₀ := hM₀ w hwK
      _ ≤ max M₀ 18 := le_max_left _ _
      _ ≤ max M₀ 18 * (1 + |w.im|) := by nlinarith [abs_nonneg w.im]
  · have hb := norm_digamma_le (by linarith : 0 < w.re) him.le
    have hnw : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    have hre : |w.re| ≤ 7 / 4 := abs_le.mpr ⟨by linarith, h2⟩
    have hlog : Real.log (1 + ‖w‖) ≤ ‖w‖ := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ‖w‖); linarith
    calc ‖digamma w‖ ≤ Real.log (1 + ‖w‖) + 14 := hb
      _ ≤ 18 * (1 + |w.im|) := by linarith
      _ ≤ max M₀ 18 * (1 + |w.im|) := by
          gcongr; exact le_max_right _ _

/-- The archimedean part on the strip 1/2 ≤ Re s ≤ 3/2: ‖archim χ s‖ ≤ M' (1 + |Im s|). -/
theorem exists_archim_strip_bound (hq : 1 < q) (χ : DirichletCharacter ℂ q) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖archim χ s‖ ≤ M * (1 + |s.im|) := by
  obtain ⟨M, hM0, hM⟩ := exists_digamma_strip_bound
  have hκ := kappa_le_one χ
  have hκr : (kappa χ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hκ0 : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
  have hlq := abs_log_q_div_pi_le hq.le
  refine ⟨(Real.log q + 2) / 2 + M / 2, by positivity, fun s h1 h2 => ?_⟩
  unfold archim
  set w : ℂ := (s + kappa χ) / 2 with hw
  have hwre : w.re = (s.re + kappa χ) / 2 := by simp [hw]
  have hwim : w.im = s.im / 2 := by simp [hw]
  have hb := hM w (by rw [hwre]; linarith) (by rw [hwre]; linarith)
  rw [hwim, abs_div, abs_two] at hb
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  calc ‖(Real.log (q / Real.pi) : ℂ) / 2 + (1 / 2) * digamma w‖
      ≤ ‖(Real.log (q / Real.pi) : ℂ) / 2‖ + ‖(1 / 2 : ℂ) * digamma w‖ := norm_add_le _ _
    _ = |Real.log (q / Real.pi)| / 2 + (1 / 2) * ‖digamma w‖ := by
        rw [norm_div, norm_mul, hhalf, Complex.norm_real, Real.norm_eq_abs]; norm_num
    _ ≤ (Real.log q + 2) / 2 + (1 / 2) * (M * (1 + |s.im| / 2)) := by gcongr
    _ ≤ ((Real.log q + 2) / 2 + M / 2) * (1 + |s.im|) := by
        have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.le)
        nlinarith [abs_nonneg s.im]

/-- The archimedean part on a horizontal segment at height |Im s| ≥ 1 with −1/2 ≤ Re s ≤ 3/2:
    ‖archim χ s‖ ≤ log q + log(|Im s| + 4) + 19. -/
theorem norm_archim_le (hq : 1 < q) (χ : DirichletCharacter ℂ q) {s : ℂ} (h1 : -1 / 2 ≤ s.re)
    (h2 : s.re ≤ 3 / 2) (him : 1 ≤ |s.im|) :
    ‖archim χ s‖ ≤ Real.log q + Real.log (|s.im| + 4) + 19 := by
  have hκ := kappa_le_one χ
  have hκr : (kappa χ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hκ0 : (0 : ℝ) ≤ kappa χ := Nat.cast_nonneg _
  have hlq := abs_log_q_div_pi_le hq.le
  unfold archim
  set w : ℂ := (s + kappa χ) / 2 with hw
  have hwre : w.re = (s.re + kappa χ) / 2 := by simp [hw]
  have hwim : w.im = s.im / 2 := by simp [hw]
  have hb := norm_digamma_le' (w := w) (by rw [hwre]; linarith)
    (by rw [hwim, abs_div, abs_two]; linarith)
  have hnw : ‖w‖ ≤ (3 + |s.im|) / 2 := by
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ (3 + |s.im|) / 2 := by
          rw [hwre, hwim, abs_div, abs_div, abs_two]
          have : |s.re + kappa χ| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
  have hlog : Real.log (2 + ‖w‖) ≤ Real.log (|s.im| + 4) :=
    Real.log_le_log (by positivity) (by linarith [abs_nonneg s.im])
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  calc ‖(Real.log (q / Real.pi) : ℂ) / 2 + (1 / 2) * digamma w‖
      ≤ ‖(Real.log (q / Real.pi) : ℂ) / 2‖ + ‖(1 / 2 : ℂ) * digamma w‖ := norm_add_le _ _
    _ = |Real.log (q / Real.pi)| / 2 + (1 / 2) * ‖digamma w‖ := by
        rw [norm_div, norm_mul, hhalf, Complex.norm_real, Real.norm_eq_abs]; norm_num
    _ ≤ Real.log q + Real.log (|s.im| + 4) + 19 := by
        have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.le)
        have hl0 : 0 ≤ Real.log (|s.im| + 4) := Real.log_nonneg (by linarith [abs_nonneg s.im])
        linarith

/-! ## The residue theorem on the finite rectangle (lines 2515-2520) -/

/-- Ξ(s,χ) ≠ 0 on the border of the rectangle −1/2 ≤ Re s ≤ 3/2, −U ≤ Im s ≤ U at good
    heights ±U. -/
theorem Xi_ne_zero_border (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    {U : ℝ} (hU : 0 < U) (h₁ : GoodHeight χ (-U)) (h₂ : GoodHeight χ U) {s : ℂ}
    (hs : s ∈ RectangleBorder (cornerL (-U)) (cornerR U)) : Xi χ s ≠ 0 := by
  rw [Ne, Xi_eq_zero_iff hq hprim]
  rintro ⟨h0, hre1, hre2⟩
  rcases mem_border_cases (by linarith) hs with ⟨(h | h), -⟩ | ⟨(h | h), -⟩
  · exact h₁.2 s h0 h
  · exact h₂.2 s h0 h
  · rw [h] at hre1; norm_num at hre1
  · rw [h] at hre2; norm_num at hre2

/-- **The residue theorem for Ξ'/Ξ · w̃ on the rectangle** (lines 2515-2520, before
    j → ∞): (1/2πi)∮ w̃(s) (Ξ'/Ξ)(s,χ) ds = Σ_{ρ : −U ≤ Im ρ ≤ U} m_ρ w̃(ρ), for q prime,
    χ ≠ 1, F entire, U > 0 with ±U good heights. -/
theorem rect_identity_Xi (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {U : ℝ} (hU : 0 < U) (h₁ : GoodHeight χ (-U))
    (h₂ : GoodHeight χ U) :
    RectangleIntegral' (fun s => Ft F s * logDeriv (Xi χ) s) (cornerL (-U)) (cornerR U) =
      ∑ ρ ∈ (zerosRect_finite hχ (-U) U).toFinset, (mult χ ρ : ℂ) * Ft F ρ := by
  have hprim := isPrimitive_of_prime hq hχ
  have hq1 := hq.one_lt
  have hUU : -U ≤ U := by linarith
  have hre : (cornerL (-U)).re ≤ (cornerR U).re := by simp [cornerL, cornerR]; norm_num
  have him : (cornerL (-U)).im ≤ (cornerR U).im := by simpa [cornerL, cornerR] using hUU
  have hΞ : AnalyticOnNhd ℂ (Xi χ) (Rectangle (cornerL (-U)) (cornerR U)) :=
    fun z _ => (differentiable_Xi hχ).analyticAt z
  have hg : AnalyticOnNhd ℂ (Ft F) (Rectangle (cornerL (-U)) (cornerR U)) :=
    fun z _ => (differentiable_Ft hF).analyticAt z
  have hborder : ∀ s ∈ RectangleBorder (cornerL (-U)) (cornerR U), Xi χ s ≠ 0 :=
    fun s hs => Xi_ne_zero_border hq1 hprim hU h₁ h₂ hs
  have hZ : ∀ s ∈ Rectangle (cornerL (-U)) (cornerR U),
      Xi χ s = 0 ↔ s ∈ (zerosRect_finite hχ (-U) U).toFinset := by
    intro s hs
    rw [Set.Finite.mem_toFinset, Xi_eq_zero_iff hq1 hprim]
    obtain ⟨-, -, h3, h4⟩ := (mem_rect_iff hUU s).mp hs
    exact ⟨fun h => ⟨h, h3, h4⟩, fun h => h.1⟩
  have hZsub : ((zerosRect_finite hχ (-U) U).toFinset : Set ℂ) ⊆
      Rectangle (cornerL (-U)) (cornerR U) := by
    intro ρ hρ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hρ
    obtain ⟨⟨-, hre1, hre2⟩, h3, h4⟩ := hρ
    exact (mem_rect_iff hUU ρ).mpr ⟨by linarith, by linarith, h3, h4⟩
  rw [Zeta23.Analytic.rectangleIntegral'_mul_logDeriv hre him hΞ hg hborder _ hZ hZsub]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Set.Finite.mem_toFinset] at hρ
  rw [analyticOrderNatAt_Xi hq1 hχ hρ.1.2.1]

end ZetaGap.Paper1
