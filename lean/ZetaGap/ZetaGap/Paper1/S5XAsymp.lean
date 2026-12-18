/-
  ZetaGap/Paper1/S5XAsymp.lean -- the asymptotics of 𝒳_κ used in the proof of
  Lemma lem:Mstar (lines 1752-1790; milestone M5e):
      𝒳_κ(α,β,t) = e^{−(α+β)L} + O_C((|α|+|β|)(log(|t|+2) + 1))
  uniformly for q ≥ 3 with L = log q ≥ 8C, κ ∈ {0,1}, |t| ≤ q and
  |α|,|β| ≤ C/L. With α = a/L, β = b/L this is the paper's
  𝒳_κ(a/L,b/L,t) = e^{−(a+b)}(1 + O(log(|t|+2)/L)) (line 1779).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.

  Proof (a variant of the paper's, without log Γ). With z₁ = (1/2+κ+it)/2,
  (q/π)^{−α−β} = e^{−(α+β)L} π^{α+β}, so 𝒳_κ(α,β,t) = e^{−(α+β)L} H(1), where
      H(σ) := π^{σ(α+β)} Γ(z₁−σβ/2)Γ(z̄₁−σα/2) / (Γ(z₁+σα/2)Γ(z̄₁+σβ/2))
  (`HX_sxa`, `XK_eq_HX_sxa`), H(0) = 1, and H(σ) = e^{σ(α+β)L} 𝒳_κ(σα,σβ,t),
  so |H(σ)| ≤ e^{2C}·K e^{4C} on [0,1] by Lemma lem:stirling(b)
  (`exists_norm_XK_le`). Since Γ' = Γψ, H'(σ) = H(σ)Λ(σ) with
  Λ = (α+β)log π − (β/2)ψ(z₁−σβ/2) − (α/2)ψ(z̄₁−σα/2) − (α/2)ψ(z₁+σα/2)
  − (β/2)ψ(z̄₁+σβ/2). The four arguments have real part in [3/16, 13/16] and
  imaginary part ±t/2 + O(1/16); there |ψ(w)| ≤ M + log(|t|+2) (`norm_digamma_le`
  of DigammaBound.lean for |Im w| ≥ 1/2, compactness and continuity of ψ on
  Re w > 0 for |Im w| ≤ 1/2). The mean value inequality on the segment [0,1] ⊂ ℂ
  gives |H(1) − 1| ≪ (|α|+|β|)(log(|t|+2) + 1), and |e^{−(α+β)L}| ≤ e^{2C}.
-/
import ZetaGap.Paper1.S5XBound
import ZetaGap.Paper1.DigammaBound

open Complex Set

namespace ZetaGap.Paper1

/-- A point with positive real part is not a pole of Γ. -/
theorem ne_neg_nat_of_re_pos_sxa {w : ℂ} (hw : 0 < w.re) : ∀ m : ℕ, w ≠ -m := by
  intro m h
  rw [h] at hw
  simp at hw
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- |ψ(w)| ≤ M + log(1 + |w|) on the strip 1/8 ≤ Re w ≤ 1 (compactness near the real axis,
    `norm_digamma_le` away from it). -/
theorem exists_norm_digamma_le_sxa : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 1 / 8 ≤ w.re → w.re ≤ 1 →
    ‖digamma w‖ ≤ M + Real.log (1 + ‖w‖) := by
  set S : Set ℂ := {w | 1 / 8 ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ 1 / 2} with hS
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : IsClosed {w : ℂ | 1 / 8 ≤ w.re} := isClosed_le continuous_const continuous_re
      have h2 : IsClosed {w : ℂ | w.re ≤ 1} := isClosed_le continuous_re continuous_const
      have h3 : IsClosed {w : ℂ | |w.im| ≤ 1 / 2} :=
        isClosed_le (continuous_abs.comp continuous_im) continuous_const
      exact h1.inter (h2.inter h3)
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨2, fun w hw => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hw
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hdiff : DifferentiableOn ℂ Gamma {w : ℂ | 0 < w.re} := fun w hw =>
    (Complex.differentiableAt_Gamma w (ne_neg_nat_of_re_pos_sxa hw)).differentiableWithinAt
  have hcont : ContinuousOn digamma {w : ℂ | 0 < w.re} :=
    (hdiff.deriv hU).continuousOn.div hdiff.continuousOn
      (fun w hw => Complex.Gamma_ne_zero_of_re_pos hw)
  have hSU : S ⊆ {w : ℂ | 0 < w.re} := fun w hw => by
    show 0 < w.re; linarith [hw.1]
  obtain ⟨M0, hM0⟩ := hSc.exists_bound_of_continuousOn (hcont.mono hSU)
  refine ⟨max M0 0 + 14, by positivity, fun w hw1 hw2 => ?_⟩
  have hlog : 0 ≤ Real.log (1 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
  by_cases him : |w.im| ≤ 1 / 2
  · have := hM0 w ⟨hw1, hw2, him⟩
    linarith [le_max_left M0 0]
  · have := norm_digamma_le (w := w) (by linarith) (by linarith [not_le.mp him])
    linarith [le_max_right M0 0]

/-- d/dσ Γ(A + σB) = Γ(A + σB) ψ(A + σB) B for Re(A + σB) > 0. -/
theorem hasDerivAt_Gamma_affine_sxa (A B σ : ℂ) (h : 0 < (A + σ * B).re) :
    HasDerivAt (fun σ : ℂ => Gamma (A + σ * B))
      (Gamma (A + σ * B) * digamma (A + σ * B) * B) σ := by
  have hne := ne_neg_nat_of_re_pos_sxa h
  have hG : HasDerivAt Gamma (Gamma (A + σ * B) * digamma (A + σ * B)) (A + σ * B) := by
    have e : deriv Gamma (A + σ * B) = Gamma (A + σ * B) * digamma (A + σ * B) := by
      rw [digamma_def, logDeriv_apply]
      field_simp [Complex.Gamma_ne_zero hne]
    rw [← e]
    exact (Complex.differentiableAt_Gamma _ hne).hasDerivAt
  have hl : HasDerivAt (fun σ : ℂ => A + σ * B) B σ := by
    simpa using ((hasDerivAt_id σ).mul_const B).const_add A
  exact hG.comp σ hl


/-- The point (1/2+κ+it)/2 (the paper's z₁ = 1/4 + κ/2 + it/2). -/
noncomputable def zA_sxa (κ : ℕ) (t : ℝ) : ℂ := ((1 / 2 + κ : ℂ) + t * I) / 2

/-- The conjugate point (1/2+κ−it)/2. -/
noncomputable def zB_sxa (κ : ℕ) (t : ℝ) : ℂ := ((1 / 2 + κ : ℂ) - t * I) / 2

/-- H(σ) := π^{σ(α+β)} Γ(z₁−σβ/2)Γ(z̄₁−σα/2)/(Γ(z₁+σα/2)Γ(z̄₁+σβ/2)). -/
noncomputable def HX_sxa (κ : ℕ) (t : ℝ) (α β σ : ℂ) : ℂ :=
  Complex.exp (σ * ((α + β) * (Real.log Real.pi : ℂ))) *
    (Gamma (zA_sxa κ t + σ * (-(β / 2))) * Gamma (zB_sxa κ t + σ * (-(α / 2)))) /
    (Gamma (zA_sxa κ t + σ * (α / 2)) * Gamma (zB_sxa κ t + σ * (β / 2)))

/-- (q/π)^{−w} = e^{−wL} π^{w}. -/
theorem cpow_q_div_pi_sxa {q : ℕ} (hq : 1 ≤ q) (w : ℂ) :
    ((q : ℂ) / Real.pi) ^ (-w) =
      Complex.exp (-w * (Lq q : ℂ)) * Complex.exp (w * (Real.log Real.pi : ℂ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  have h1 : ((q : ℂ) / Real.pi) = (((q : ℝ) / Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have hne : ((q : ℂ) / Real.pi) ≠ 0 := by
    rw [h1]; exact_mod_cast (div_pos hq0 hpi).ne'
  rw [cpow_def_of_ne_zero hne, ← Complex.exp_add, h1, ← Complex.ofReal_log (div_pos hq0 hpi).le,
    Real.log_div hq0.ne' hpi.ne']
  unfold Lq
  congr 1
  push_cast
  ring

/-- 𝒳_κ(α,β,t) = e^{−(α+β)L} H(1). -/
theorem XK_eq_HX_sxa (κ q : ℕ) (hq : 1 ≤ q) (α β : ℂ) (t : ℝ) :
    XK κ q α β t = Complex.exp (-(α + β) * (Lq q : ℂ)) * HX_sxa κ t α β 1 := by
  unfold XK HX_sxa zA_sxa zB_sxa
  rw [show -α - β = -(α + β) by ring, cpow_q_div_pi_sxa hq]
  have e1 : (1 - s2 β t + κ) / 2 = ((1 / 2 + κ : ℂ) + t * I) / 2 + -(β / 2) := by
    unfold s2; ring
  have e2 : (1 - s1 α t + κ) / 2 = ((1 / 2 + κ : ℂ) - t * I) / 2 + -(α / 2) := by
    unfold s1; ring
  have e3 : (s1 α t + κ) / 2 = ((1 / 2 + κ : ℂ) + t * I) / 2 + α / 2 := by
    unfold s1; ring
  have e4 : (s2 β t + κ) / 2 = ((1 / 2 + κ : ℂ) - t * I) / 2 + β / 2 := by
    unfold s2; ring
  simp only [one_mul]
  rw [e1, e2, e3, e4]
  ring

/-- H_{α,β}(σ) = H_{σα,σβ}(1). -/
theorem HX_eq_sxa (κ : ℕ) (t : ℝ) (α β σ : ℂ) :
    HX_sxa κ t α β σ = HX_sxa κ t (σ * α) (σ * β) 1 := by
  unfold HX_sxa
  simp only [one_mul]
  rw [show σ * (-(β / 2)) = -(σ * β / 2) by ring, show σ * (-(α / 2)) = -(σ * α / 2) by ring,
    show σ * (α / 2) = σ * α / 2 by ring, show σ * (β / 2) = σ * β / 2 by ring,
    show σ * ((α + β) * (Real.log Real.pi : ℂ)) = (σ * α + σ * β) * (Real.log Real.pi : ℂ) by ring]

/-- The logarithmic derivative of a quotient of four Gamma values at affine arguments, times an
    exponential. -/
theorem hasDerivAt_quot_sxa (c A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ σ : ℂ) (h₁ : 0 < (A₁ + σ * B₁).re)
    (h₂ : 0 < (A₂ + σ * B₂).re) (h₃ : 0 < (A₃ + σ * B₃).re) (h₄ : 0 < (A₄ + σ * B₄).re) :
    HasDerivAt (fun σ : ℂ => Complex.exp (σ * c) * (Gamma (A₁ + σ * B₁) * Gamma (A₂ + σ * B₂)) /
        (Gamma (A₃ + σ * B₃) * Gamma (A₄ + σ * B₄)))
      (Complex.exp (σ * c) * (Gamma (A₁ + σ * B₁) * Gamma (A₂ + σ * B₂)) /
          (Gamma (A₃ + σ * B₃) * Gamma (A₄ + σ * B₄)) *
        (c + B₁ * digamma (A₁ + σ * B₁) + B₂ * digamma (A₂ + σ * B₂) -
          B₃ * digamma (A₃ + σ * B₃) - B₄ * digamma (A₄ + σ * B₄))) σ := by
  have g1 := hasDerivAt_Gamma_affine_sxa A₁ B₁ σ h₁
  have g2 := hasDerivAt_Gamma_affine_sxa A₂ B₂ σ h₂
  have g3 := hasDerivAt_Gamma_affine_sxa A₃ B₃ σ h₃
  have g4 := hasDerivAt_Gamma_affine_sxa A₄ B₄ σ h₄
  have he : HasDerivAt (fun σ : ℂ => Complex.exp (σ * c)) (Complex.exp (σ * c) * c) σ := by
    simpa using ((hasDerivAt_id σ).mul_const c).cexp
  have n3 := Complex.Gamma_ne_zero_of_re_pos h₃
  have n4 := Complex.Gamma_ne_zero_of_re_pos h₄
  refine ((he.mul (g1.mul g2)).div (g3.mul g4) (mul_ne_zero n3 n4)).congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- Real and imaginary parts of the perturbed Gamma arguments. -/
theorem zA_arg_sxa {κ : ℕ} (hκ : κ ≤ 1) (t r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {b : ℂ}
    (hb : ‖b‖ ≤ 1 / 16) :
    3 / 16 ≤ (zA_sxa κ t + (r : ℂ) * b).re ∧ (zA_sxa κ t + (r : ℂ) * b).re ≤ 13 / 16 ∧
      |(zA_sxa κ t + (r : ℂ) * b).im| ≤ |t| / 2 + 1 / 16 := by
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hκ1 : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hre : |r * b.re| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_nonneg hr0]
    calc r * |b.re| ≤ 1 * ‖b‖ := mul_le_mul hr1 (abs_re_le_norm b) (abs_nonneg _) zero_le_one
      _ ≤ 1 / 16 := by linarith
  have him : |r * b.im| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_nonneg hr0]
    calc r * |b.im| ≤ 1 * ‖b‖ := mul_le_mul hr1 (abs_im_le_norm b) (abs_nonneg _) zero_le_one
      _ ≤ 1 / 16 := by linarith
  have e1 : (zA_sxa κ t + (r : ℂ) * b).re = (1 / 2 + κ) / 2 + r * b.re := by
    simp [zA_sxa]
  have e2 : (zA_sxa κ t + (r : ℂ) * b).im = t / 2 + r * b.im := by
    simp [zA_sxa]
  rw [e1, e2]
  obtain ⟨a1, a2⟩ := abs_le.mp hre
  refine ⟨by linarith, by linarith, ?_⟩
  calc |t / 2 + r * b.im| ≤ |t / 2| + |r * b.im| := abs_add_le _ _
    _ ≤ |t| / 2 + 1 / 16 := by rw [abs_div, abs_two]; linarith

/-- Same for the conjugate point. -/
theorem zB_arg_sxa {κ : ℕ} (hκ : κ ≤ 1) (t r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {b : ℂ}
    (hb : ‖b‖ ≤ 1 / 16) :
    3 / 16 ≤ (zB_sxa κ t + (r : ℂ) * b).re ∧ (zB_sxa κ t + (r : ℂ) * b).re ≤ 13 / 16 ∧
      |(zB_sxa κ t + (r : ℂ) * b).im| ≤ |t| / 2 + 1 / 16 := by
  have h := zA_arg_sxa hκ (-t) r hr0 hr1 hb
  have e1 : (zB_sxa κ t + (r : ℂ) * b).re = (zA_sxa κ (-t) + (r : ℂ) * b).re := by
    simp [zA_sxa, zB_sxa]
  have e2 : (zB_sxa κ t + (r : ℂ) * b).im = (zA_sxa κ (-t) + (r : ℂ) * b).im := by
    simp [zA_sxa, zB_sxa]
  rw [e1, e2]
  rwa [abs_neg] at h

/-- ψ at the perturbed arguments is O(log(|t|+2)). -/
theorem norm_digamma_arg_sxa {M : ℝ}
    (hψ : ∀ w : ℂ, 1 / 8 ≤ w.re → w.re ≤ 1 → ‖digamma w‖ ≤ M + Real.log (1 + ‖w‖))
    {t : ℝ} {w : ℂ} (h : 3 / 16 ≤ w.re ∧ w.re ≤ 13 / 16 ∧ |w.im| ≤ |t| / 2 + 1 / 16) :
    ‖digamma w‖ ≤ M + Real.log (|t| + 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine (hψ w (by linarith) (by linarith)).trans ?_
  have hw : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ w.re)] at hw
  have : Real.log (1 + ‖w‖) ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by linarith [norm_nonneg w]) (by linarith [abs_nonneg t])
  linarith


/-- **𝒳_κ near e^{−(α+β)L}** (proof of Lemma lem:Mstar, lines 1773-1780): for every C there is
    K such that for q ≥ 3 with L = log q ≥ 8C, κ ∈ {0,1}, |t| ≤ q and |α|,|β| ≤ C/L,
      |𝒳_κ(α,β,t) − e^{−(α+β)L}| ≤ K (|α|+|β|)(log(|t|+2) + 1).
    With α = a/L, β = b/L, |a|,|b| ≤ C, the right side is O(log(|t|+2)/L). Since
    |e^{−(a+b)}| ≥ e^{−2C} there, this additive form is the paper's multiplicative
    𝒳_κ = e^{−(a+b)}(1 + O(log(|t|+2)/L)). -/
theorem XK_sub_exp_le_sxa (C : ℝ) :
    ∃ K : ℝ, ∀ q : ℕ, 3 ≤ q → 8 * C ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 → ∀ t : ℝ, |t| ≤ q →
      ∀ α β : ℂ, ‖α‖ ≤ C / Lq q → ‖β‖ ≤ C / Lq q →
        ‖XK κ q α β t - Complex.exp (-(α + β) * (Lq q : ℂ))‖ ≤
          K * (‖α‖ + ‖β‖) * (Real.log (|t| + 2) + 1) := by
  obtain ⟨KX, hKX, hX⟩ := exists_norm_XK_le
  obtain ⟨M, hM, hψ⟩ := exists_norm_digamma_le_sxa
  set B : ℝ := Real.exp (2 * C) * (KX * Real.exp (4 * C)) with hB
  refine ⟨Real.exp (2 * C) * B * (3 + M), fun q hq hLC κ hκ t ht α β hα hβ => ?_⟩
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 0 < Lq q := by unfold Lq; exact Real.log_pos (by linarith)
  have hC : 0 ≤ C := by
    have h0 := (norm_nonneg α).trans hα
    by_contra h
    rw [not_le] at h
    have : C / Lq q < 0 := div_neg_of_neg_of_pos h hL
    linarith
  have hCL8 : C / Lq q ≤ 1 / 8 := by rw [div_le_iff₀ hL]; linarith
  have hα8 : ‖α‖ ≤ 1 / 8 := hα.trans hCL8
  have hβ8 : ‖β‖ ≤ 1 / 8 := hβ.trans hCL8
  have hαL : ‖α‖ * Lq q ≤ C := by rwa [le_div_iff₀ hL] at hα
  have hβL : ‖β‖ * Lq q ≤ C := by rwa [le_div_iff₀ hL] at hβ
  set ℓ := Real.log (|t| + 2) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith [abs_nonneg t])
  have hB0 : 0 ≤ B := by positivity
  -- |exp(c (α+β) L)| ≤ e^{2C} for |c| ≤ 1
  have hexp : ∀ c : ℂ, ‖c‖ ≤ 1 → ‖Complex.exp (c * (α + β) * (Lq q : ℂ))‖ ≤ Real.exp (2 * C) := by
    intro c hc
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
    have h1 := norm_add_le α β
    calc ‖c‖ * ‖α + β‖ * Lq q ≤ 1 * (‖α‖ + ‖β‖) * Lq q := by gcongr
      _ ≤ 2 * C := by linarith
  -- the segment [0,1] ⊂ ℂ
  have hseg : ∀ x ∈ segment ℝ (0 : ℂ) 1, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ x = r := by
    intro x hx
    rw [segment_eq_image] at hx
    obtain ⟨r, ⟨h0, h1⟩, rfl⟩ := hx
    exact ⟨r, h0, h1, by simp [Complex.real_smul]⟩
  -- |H(σ)| ≤ B on the segment
  have hHb : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖HX_sxa κ t α β r‖ ≤ B := by
    intro r hr0 hr1
    have hr : ‖(r : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
    have hrα : ‖(r : ℂ) * α‖ ≤ ‖α‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hr
    have hrβ : ‖(r : ℂ) * β‖ ≤ ‖β‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hr
    have hXr := hX C q hq κ hκ ((r : ℂ) * α) ((r : ℂ) * β) (hrα.trans hα8) (hrβ.trans hβ8)
      (hrα.trans hα) (hrβ.trans hβ) t ht
    have hid : HX_sxa κ t α β r =
        Complex.exp ((r : ℂ) * (α + β) * (Lq q : ℂ)) * XK κ q ((r : ℂ) * α) ((r : ℂ) * β) t := by
      rw [XK_eq_HX_sxa κ q (by omega), HX_eq_sxa, ← mul_assoc, ← Complex.exp_add,
        show (r : ℂ) * (α + β) * (Lq q : ℂ) + -((r : ℂ) * α + (r : ℂ) * β) * (Lq q : ℂ) = 0 by ring,
        Complex.exp_zero, one_mul]
    rw [hid, norm_mul, hB]
    exact mul_le_mul (hexp _ hr) hXr (norm_nonneg _) (Real.exp_pos _).le
  -- the derivative
  set Λ : ℂ → ℂ := fun σ => (α + β) * (Real.log Real.pi : ℂ) +
      -(β / 2) * digamma (zA_sxa κ t + σ * (-(β / 2))) +
      -(α / 2) * digamma (zB_sxa κ t + σ * (-(α / 2))) -
      α / 2 * digamma (zA_sxa κ t + σ * (α / 2)) - β / 2 * digamma (zB_sxa κ t + σ * (β / 2))
    with hΛ
  have hα16 : ‖α / 2‖ ≤ 1 / 16 := by rw [norm_div, Complex.norm_two]; linarith
  have hβ16 : ‖β / 2‖ ≤ 1 / 16 := by rw [norm_div, Complex.norm_two]; linarith
  have hα16' : ‖-(α / 2)‖ ≤ 1 / 16 := by rw [norm_neg]; exact hα16
  have hβ16' : ‖-(β / 2)‖ ≤ 1 / 16 := by rw [norm_neg]; exact hβ16
  have hderiv : ∀ x ∈ segment ℝ (0 : ℂ) 1,
      HasDerivWithinAt (HX_sxa κ t α β) (HX_sxa κ t α β x * Λ x) (segment ℝ (0 : ℂ) 1) x := by
    intro x hx
    obtain ⟨r, hr0, hr1, rfl⟩ := hseg x hx
    have a1 := zA_arg_sxa hκ t r hr0 hr1 hβ16'
    have a2 := zB_arg_sxa hκ t r hr0 hr1 hα16'
    have a3 := zA_arg_sxa hκ t r hr0 hr1 hα16
    have a4 := zB_arg_sxa hκ t r hr0 hr1 hβ16
    have hd := hasDerivAt_quot_sxa ((α + β) * (Real.log Real.pi : ℂ)) (zA_sxa κ t) (-(β / 2))
      (zB_sxa κ t) (-(α / 2)) (zA_sxa κ t) (α / 2) (zB_sxa κ t) (β / 2) (r : ℂ)
      (by linarith [a1.1]) (by linarith [a2.1]) (by linarith [a3.1]) (by linarith [a4.1])
    exact hd.hasDerivWithinAt
  have hbound : ∀ x ∈ segment ℝ (0 : ℂ) 1,
      ‖HX_sxa κ t α β x * Λ x‖ ≤ B * ((‖α‖ + ‖β‖) * (3 + M + ℓ)) := by
    intro x hx
    obtain ⟨r, hr0, hr1, rfl⟩ := hseg x hx
    have d1 := norm_digamma_arg_sxa hψ (zA_arg_sxa hκ t r hr0 hr1 hβ16')
    have d2 := norm_digamma_arg_sxa hψ (zB_arg_sxa hκ t r hr0 hr1 hα16')
    have d3 := norm_digamma_arg_sxa hψ (zA_arg_sxa hκ t r hr0 hr1 hα16)
    have d4 := norm_digamma_arg_sxa hψ (zB_arg_sxa hκ t r hr0 hr1 hβ16)
    rw [← hℓ] at d1 d2 d3 d4
    have hpi1 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hpi3 : Real.log Real.pi ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos Real.pi_pos, Real.pi_lt_four]
    have hc0 : ‖(α + β) * (Real.log Real.pi : ℂ)‖ ≤ (‖α‖ + ‖β‖) * 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi1]
      exact mul_le_mul (norm_add_le α β) hpi3 hpi1 (by positivity)
    have hnα : ‖α / 2‖ = ‖α‖ / 2 := by rw [norm_div, Complex.norm_two]
    have hnβ : ‖β / 2‖ = ‖β‖ / 2 := by rw [norm_div, Complex.norm_two]
    have p1 : ‖-(β / 2) * digamma (zA_sxa κ t + (r : ℂ) * (-(β / 2)))‖ ≤ ‖β‖ / 2 * (M + ℓ) := by
      rw [norm_mul, norm_neg, hnβ]; gcongr
    have p2 : ‖-(α / 2) * digamma (zB_sxa κ t + (r : ℂ) * (-(α / 2)))‖ ≤ ‖α‖ / 2 * (M + ℓ) := by
      rw [norm_mul, norm_neg, hnα]; gcongr
    have p3 : ‖α / 2 * digamma (zA_sxa κ t + (r : ℂ) * (α / 2))‖ ≤ ‖α‖ / 2 * (M + ℓ) := by
      rw [norm_mul, hnα]; gcongr
    have p4 : ‖β / 2 * digamma (zB_sxa κ t + (r : ℂ) * (β / 2))‖ ≤ ‖β‖ / 2 * (M + ℓ) := by
      rw [norm_mul, hnβ]; gcongr
    have hΛb : ‖Λ r‖ ≤ (‖α‖ + ‖β‖) * (3 + M + ℓ) := by
      have tri : ∀ a b c d e : ℂ, ‖a + b + c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
        intro a b c d e
        calc ‖a + b + c - d - e‖ ≤ ‖a + b + c - d‖ + ‖e‖ := norm_sub_le _ _
          _ ≤ ‖a + b + c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_sub_le _ _
          _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_add_le _ _
      simp only [hΛ]
      refine (tri _ _ _ _ _).trans ?_
      nlinarith
    rw [norm_mul]
    exact mul_le_mul (hHb r hr0 hr1) hΛb (norm_nonneg _) hB0
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_segment (0 : ℂ) 1) (left_mem_segment ℝ (0 : ℂ) 1) (right_mem_segment ℝ (0 : ℂ) 1)
  simp only [sub_zero, norm_one, mul_one] at hmvt
  have hH0 : HX_sxa κ t α β 0 = 1 := by
    have h0 : 0 < (zA_sxa κ t).re := by simp [zA_sxa]; positivity
    have h0' : 0 < (zB_sxa κ t).re := by simp [zB_sxa]; positivity
    unfold HX_sxa
    simp only [zero_mul, add_zero, Complex.exp_zero, one_mul]
    exact div_self (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos h0)
      (Complex.Gamma_ne_zero_of_re_pos h0'))
  rw [hH0] at hmvt
  have hE := hexp (-1) (by simp)
  rw [XK_eq_HX_sxa κ q (by omega),
    show Complex.exp (-(α + β) * (Lq q : ℂ)) * HX_sxa κ t α β 1 - Complex.exp (-(α + β) * (Lq q : ℂ))
      = Complex.exp ((-1) * (α + β) * (Lq q : ℂ)) * (HX_sxa κ t α β 1 - 1) by ring_nf, norm_mul]
  have hab : 0 ≤ ‖α‖ + ‖β‖ := by positivity
  have key : (‖α‖ + ‖β‖) * (3 + M + ℓ) ≤ (3 + M) * (‖α‖ + ‖β‖) * (ℓ + 1) := by
    nlinarith [mul_nonneg (mul_nonneg hab hℓ0) (by linarith : (0 : ℝ) ≤ 2 + M)]
  calc ‖Complex.exp ((-1) * (α + β) * (Lq q : ℂ))‖ * ‖HX_sxa κ t α β 1 - 1‖
      ≤ Real.exp (2 * C) * (B * ((‖α‖ + ‖β‖) * (3 + M + ℓ))) :=
        mul_le_mul hE hmvt (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (2 * C) * (B * ((3 + M) * (‖α‖ + ‖β‖) * (ℓ + 1))) := by gcongr
    _ = Real.exp (2 * C) * B * (3 + M) * (‖α‖ + ‖β‖) * (ℓ + 1) := by ring

end ZetaGap.Paper1
