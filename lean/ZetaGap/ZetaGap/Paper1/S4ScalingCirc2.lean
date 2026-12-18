/-
  ZetaGap/Paper1/S4ScalingCirc2.lean -- for Lemma lem:scaling of paper 1, ν = 2 (lines
  1297-1370; milestone M6f; Opus helper, statements fixed by the prover): the model
  (`H2m_eq_ccSc3`, `norm_Z0m2_le`), R₂A^{(2)} = 1 + O(ε) + O(q^{−4/5})
  (`exists_norm_R2A2_sub_one_le`), |Φ₂ − H₂| ≪ L³ on the circles
  (`exists_norm_Phi2Sc_sub_H2m_le`), holomorphy of Ψ₂ in w and in w' on the strip
  (`differentiableAt_Psi2Sc_strip_w`, `_w'`) and the strip bound `exists_norm_Psi2Sc_strip_le`.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingInt2
import ZetaGap.Paper1.S4ScalingMain1

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## The model: Cauchy integrals of Z₀^{(2)} give H₂ -/

/-- The Cauchy integrals of the model Z₀^{(2)} are H₂ (eq:H). -/
theorem H2m_eq_ccSc3 {x w w' : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρx : ρ < ‖x‖) (hw : w ≠ 0)
    (hwx : w ≠ x) (hww : w + w' ≠ 0) :
    ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => Z0m2 x w w' α β γ))) = H2m x w w' := by
  have hx : x ≠ 0 := by intro h; rw [h, norm_zero] at hρx; linarith
  set g : ℂ → ℂ := fun η => (w + η) / (x + η) with hg
  set c : ℂ := x * (x + w') / ((w - x) * w * (w + w')) with hc
  set d : ℂ := (x - w) / x ^ 2 with hd
  have hne : ∀ η : ℂ, ‖η‖ < ‖x‖ → x + η ≠ 0 := by
    intro η hη h
    rw [show η = -x by linear_combination h, norm_neg] at hη; exact lt_irrefl _ hη
  have hsph : ∀ η ∈ Metric.sphere (0 : ℂ) ρ, ‖η‖ < ‖x‖ := fun η hη => by
    rw [mem_sphere_zero_iff_norm.mp hη]; exact hρx
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 ‖x‖) := by
    intro η hη
    rw [mem_ball_zero_iff] at hη
    exact ((differentiableAt_const w).add differentiableAt_id).div
      ((differentiableAt_const x).add differentiableAt_id) (hne η hη) |>.differentiableWithinAt
  have hcg : ccSc ρ g = d := by
    rw [ccSc_eq_deriv hρ hρx hgd]; exact (hasDerivAt_scalingModel_g (w := w) hx).deriv
  have hwx' : w - x ≠ 0 := sub_ne_zero.mpr hwx
  have hfac : ∀ α β γ : ℂ, x + α ≠ 0 → x + β ≠ 0 → x + γ ≠ 0 →
      Z0m2 x w w' α β γ = c * g γ * g β * g α := by
    intro α β γ hα hβ hγ
    simp only [Z0m2, hg, hc]
    field_simp
  have h1 : ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ccSc ρ (fun α => Z0m2 x w w' α β γ) = c * g γ * g β * d := by
    intro β hβ γ hγ
    rw [ccSc_congr hρ.le (g := fun α => (c * g γ * g β) * g α)
      (fun α hα => hfac α β γ (hne α (hsph α hα)) (hne β (hsph β hβ)) (hne γ (hsph γ hγ))),
      ccSc_const_mul, hcg]
  have h2 : ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ccSc ρ (fun β => ccSc ρ (fun α => Z0m2 x w w' α β γ)) = c * g γ * d * d := by
    intro γ hγ
    rw [ccSc_congr hρ.le (g := fun β => (c * g γ * d) * g β)
      (fun β hβ => by rw [h1 β hβ γ hγ]; ring), ccSc_const_mul, hcg]
  rw [ccSc_congr hρ.le (g := fun γ => (c * d * d) * g γ) (fun γ hγ => by rw [h2 γ hγ]; ring),
    ccSc_const_mul, hcg]
  simp only [hc, hd, H2m]
  field_simp
  ring

/-! ## R₂A^{(2)} = 1 + O(ε) + O(q^{−4/5}) -/

/-- |a₁⋯a₅ − 1| ≤ 5M⁴e if |aᵢ − 1| ≤ e, |aᵢ| ≤ M (M ≥ 1). -/
theorem scC2_norm_prod5_sub_one_le {a b c d f : ℂ} {e M : ℝ} (hM : 1 ≤ M) (he : 0 ≤ e)
    (ha : ‖a - 1‖ ≤ e) (hb : ‖b - 1‖ ≤ e) (hc : ‖c - 1‖ ≤ e) (hd : ‖d - 1‖ ≤ e)
    (hf : ‖f - 1‖ ≤ e) (hbM : ‖b‖ ≤ M) (hcM : ‖c‖ ≤ M) (hdM : ‖d‖ ≤ M) (hfM : ‖f‖ ≤ M) :
    ‖a * b * c * d * f - 1‖ ≤ 5 * M ^ 4 * e := by
  have h1 := norm_prod4_sub_one_le hM he ha hb hc hd hbM hcM hdM
  refine (norm_mul_sub_one_le (a * b * c * d) f).trans ?_
  have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  have k1 := mul_le_mul h1 hfM (norm_nonneg f) (by positivity)
  have k2 : e ≤ M ^ 4 * e := le_mul_of_one_le_left he hM4
  calc ‖a * b * c * d - 1‖ * ‖f‖ + ‖f - 1‖ ≤ 4 * M ^ 3 * e * M + M ^ 4 * e := add_le_add k1 (hf.trans k2)
    _ = 5 * M ^ 4 * e := by ring

/-- |a₁⋯a₆ − 1| ≤ 6M⁵e if |aᵢ − 1| ≤ e, |aᵢ| ≤ M (M ≥ 1). -/
theorem scC2_norm_prod6_sub_one_le {a b c d f h : ℂ} {e M : ℝ} (hM : 1 ≤ M) (he : 0 ≤ e)
    (ha : ‖a - 1‖ ≤ e) (hb : ‖b - 1‖ ≤ e) (hc : ‖c - 1‖ ≤ e) (hd : ‖d - 1‖ ≤ e)
    (hf : ‖f - 1‖ ≤ e) (hh : ‖h - 1‖ ≤ e) (hbM : ‖b‖ ≤ M) (hcM : ‖c‖ ≤ M) (hdM : ‖d‖ ≤ M)
    (hfM : ‖f‖ ≤ M) (hhM : ‖h‖ ≤ M) :
    ‖a * b * c * d * f * h - 1‖ ≤ 6 * M ^ 5 * e := by
  have h1 := scC2_norm_prod5_sub_one_le hM he ha hb hc hd hf hbM hcM hdM hfM
  refine (norm_mul_sub_one_le (a * b * c * d * f) h).trans ?_
  have hM5 : 1 ≤ M ^ 5 := one_le_pow₀ hM
  have k1 := mul_le_mul h1 hhM (norm_nonneg h) (by positivity)
  have k2 : e ≤ M ^ 5 * e := le_mul_of_one_le_left he hM5
  calc ‖a * b * c * d * f - 1‖ * ‖h‖ + ‖h - 1‖ ≤ 5 * M ^ 4 * e * M + M ^ 5 * e :=
        add_le_add k1 (hh.trans k2)
    _ = 6 * M ^ 5 * e := by ring

/-- R₂ as a quotient N/D of products of regular parts. -/
private theorem scC2_R2Sc_eq (x w w' α β γ : ℂ) : R2Sc x w w' α β γ =
    (zetaReg (1 + (x + α)) * zetaReg (1 + (x + β)) * zetaReg (1 + (x + γ)) *
      zetaReg (1 + (w - x)) * zetaReg (1 + w) * zetaReg (1 + (w + w'))) /
    (zetaReg (1 + x) * zetaReg (1 + (x + w')) * zetaReg (1 + (w + α)) *
      zetaReg (1 + (w + β)) * zetaReg (1 + (w + γ))) := by
  unfold R2Sc
  simp only [add_assoc, add_sub_assoc]

private theorem scC2_ratio {N D : ℂ} {a b c : ℝ} (hc : 0 < c) (hN : ‖N - 1‖ ≤ a)
    (hD : ‖D - 1‖ ≤ b) (hDc : c ≤ ‖D‖) : ‖N / D - 1‖ ≤ (a + b) / c := by
  have hD0 : D ≠ 0 := by intro h; rw [h, norm_zero] at hDc; linarith
  rw [show N / D - 1 = (N - 1 - (D - 1)) / D by field_simp; ring, norm_div,
    div_le_div_iff₀ (by linarith) hc]
  have := norm_sub_le (N - 1) (D - 1)
  have ha : 0 ≤ a := (norm_nonneg _).trans hN
  have hb : 0 ≤ b := (norm_nonneg _).trans hD
  calc ‖N - 1 - (D - 1)‖ * c ≤ (‖N - 1‖ + ‖D - 1‖) * ‖D‖ :=
        mul_le_mul this hDc hc.le (by positivity)
    _ ≤ (a + b) * ‖D‖ := by gcongr

private theorem scC2_prod5_ge {a b c d f : ℂ} {m : ℝ} (hm : 0 ≤ m) (ha : m ≤ ‖a‖)
    (hb : m ≤ ‖b‖) (hc : m ≤ ‖c‖) (hd : m ≤ ‖d‖) (hf : m ≤ ‖f‖) :
    m ^ 5 ≤ ‖a * b * c * d * f‖ := by
  simp only [norm_mul]
  have h12 := mul_le_mul ha hb hm (norm_nonneg _)
  have h123 := mul_le_mul h12 hc hm (by positivity)
  have h1234 := mul_le_mul h123 hd hm (by positivity)
  have h12345 := mul_le_mul h1234 hf hm (by positivity)
  calc m ^ 5 = m * m * m * m * m := by ring
    _ ≤ _ := h12345

/-- R₂A^{(2)} = 1 + O(ε) + O(q^{−4/5}) for |x|, |w|, |w'|, |α|, |β|, |γ| ≤ ε ≤ 1/80. -/
theorem exists_norm_R2A2_sub_one_le (hZ : ZetaRHBounds) : ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℕ, q.Prime →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 80 → ∀ x w w' α β γ : ℂ, ‖x‖ ≤ ε → ‖w‖ ≤ ε → ‖w'‖ ≤ ε →
      ‖α‖ ≤ ε → ‖β‖ ≤ ε → ‖γ‖ ≤ ε →
      ‖R2Sc x w w' α β γ * A2Eu q (1 + x) w w' α β γ - 1‖ ≤ K * (ε + (q : ℝ) ^ (-(4 / 5 : ℝ))) := by
  obtain ⟨Cz, cz, hCz, hcz, hz⟩ := exists_zetaReg_local hZ
  obtain ⟨CA, hCA, hA⟩ := exists_norm_A2Eu_sub_one_local
  set Mz := 1 + Cz / 40 with hMz
  have hMz1 : 1 ≤ Mz := by rw [hMz]; linarith [div_nonneg hCz (by norm_num : (0 : ℝ) ≤ 40)]
  set MA := 1 + CA * (6 / 80 + 1) with hMA
  have hMA0 : 0 ≤ MA := by rw [hMA]; positivity
  set K0 := (6 * Mz ^ 5 + 5 * Mz ^ 4) * (2 * Cz) / cz ^ 5 * MA with hK0
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  refine ⟨K0 + 6 * CA + CA, by positivity, ?_⟩
  intro q hq ε hε hε1 x w w' α β γ hx hw hw' hα hβ hγ
  have hq45 : (q : ℝ) ^ (-(4 / 5 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq.one_lt.le) (by norm_num)
  have hq0 : 0 ≤ (q : ℝ) ^ (-(4 / 5 : ℝ)) := by positivity
  have loc : ∀ u : ℂ, ‖u‖ ≤ 2 * ε → ‖zetaReg (1 + u) - 1‖ ≤ 2 * Cz * ε ∧
      cz ≤ ‖zetaReg (1 + u)‖ ∧ ‖zetaReg (1 + u)‖ ≤ Mz := by
    intro u hu
    have hu' : ‖u‖ ≤ 1 / 40 := by linarith
    obtain ⟨h1, h2⟩ := hz u hu'
    refine ⟨h1.trans (by nlinarith), h2, ?_⟩
    have := norm_le_norm_add_norm_sub' (zetaReg (1 + u)) 1
    rw [norm_one] at this
    rw [hMz]
    nlinarith [norm_nonneg u]
  have n2 : ∀ a b : ℂ, ‖a‖ ≤ ε → ‖b‖ ≤ ε → ‖a + b‖ ≤ 2 * ε := fun a b ha hb =>
    (norm_add_le _ _).trans (by linarith)
  have ns : ∀ a b : ℂ, ‖a‖ ≤ ε → ‖b‖ ≤ ε → ‖a - b‖ ≤ 2 * ε := fun a b ha hb =>
    (norm_sub_le _ _).trans (by linarith)
  have hx2 : ‖x‖ ≤ 2 * ε := by linarith [norm_nonneg x]
  have hw2 : ‖w‖ ≤ 2 * ε := by linarith [norm_nonneg w]
  obtain ⟨a1, -, a1M⟩ := loc (x + α) (n2 x α hx hα)
  obtain ⟨a2, -, a2M⟩ := loc (x + β) (n2 x β hx hβ)
  obtain ⟨a3, -, a3M⟩ := loc (x + γ) (n2 x γ hx hγ)
  obtain ⟨a4, -, a4M⟩ := loc (w - x) (ns w x hw hx)
  obtain ⟨a5, -, a5M⟩ := loc w hw2
  obtain ⟨a6, -, a6M⟩ := loc (w + w') (n2 w w' hw hw')
  obtain ⟨b1, b1c, b1M⟩ := loc x hx2
  obtain ⟨b2, b2c, b2M⟩ := loc (x + w') (n2 x w' hx hw')
  obtain ⟨b3, b3c, b3M⟩ := loc (w + α) (n2 w α hw hα)
  obtain ⟨b4, b4c, b4M⟩ := loc (w + β) (n2 w β hw hβ)
  obtain ⟨b5, b5c, b5M⟩ := loc (w + γ) (n2 w γ hw hγ)
  have e0 : 0 ≤ 2 * Cz * ε := by positivity
  have hNm := scC2_norm_prod6_sub_one_le hMz1 e0 a1 a2 a3 a4 a5 a6 a2M a3M a4M a5M a6M
  have hDm := scC2_norm_prod5_sub_one_le hMz1 e0 b1 b2 b3 b4 b5 b2M b3M b4M b5M
  have hDc := scC2_prod5_ge hcz.le b1c b2c b3c b4c b5c
  have hR1 := scC2_ratio (pow_pos hcz 5) hNm hDm hDc
  rw [← scC2_R2Sc_eq] at hR1
  have hA2 := hA q hq (1 + x) w w' α β γ (by simp; linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  rw [add_sub_cancel_left] at hA2
  have hA2' : ‖A2Eu q (1 + x) w w' α β γ - 1‖ ≤ CA * (6 * ε + (q : ℝ) ^ (-(4 / 5 : ℝ))) :=
    hA2.trans (by gcongr; linarith)
  have hAM : ‖A2Eu q (1 + x) w w' α β γ‖ ≤ MA := by
    have := norm_le_norm_add_norm_sub' (A2Eu q (1 + x) w w' α β γ) 1
    rw [norm_one] at this
    rw [hMA]
    have : CA * (6 * ε + (q : ℝ) ^ (-(4 / 5 : ℝ))) ≤ CA * (6 / 80 + 1) := by
      gcongr <;> linarith
    linarith
  have hR1' : ‖R2Sc x w w' α β γ - 1‖ ≤ K0 / MA * ε := by
    refine hR1.trans (le_of_eq ?_)
    rw [hK0]
    have : MA ≠ 0 := by rw [hMA]; positivity
    field_simp
  refine (norm_mul_sub_one_le _ _).trans ?_
  have hKM : K0 / MA * MA ≤ K0 := by
    rcases eq_or_lt_of_le hMA0 with h | h
    · rw [← h]; simp [hK00]
    · rw [div_mul_cancel₀ _ h.ne']
  calc ‖R2Sc x w w' α β γ - 1‖ * ‖A2Eu q (1 + x) w w' α β γ‖ +
        ‖A2Eu q (1 + x) w w' α β γ - 1‖
      ≤ K0 / MA * ε * MA + CA * (6 * ε + (q : ℝ) ^ (-(4 / 5 : ℝ))) :=
        add_le_add (mul_le_mul hR1' hAM (norm_nonneg _) (by positivity)) hA2'
    _ = K0 / MA * MA * ε + CA * (6 * ε + (q : ℝ) ^ (-(4 / 5 : ℝ))) := by ring
    _ ≤ K0 * ε + CA * (6 * ε + (q : ℝ) ^ (-(4 / 5 : ℝ))) :=
        add_le_add_left (mul_le_mul_of_nonneg_right hKM hε) _
    _ ≤ _ := by
        rw [show (K0 + 6 * CA + CA) * (ε + (q : ℝ) ^ (-(4 / 5 : ℝ))) =
          K0 * ε + CA * (6 * ε + (q : ℝ) ^ (-(4 / 5 : ℝ))) +
            (K0 * (q : ℝ) ^ (-(4 / 5 : ℝ)) + 6 * CA * (q : ℝ) ^ (-(4 / 5 : ℝ)) + CA * ε) by ring]
        have := mul_nonneg hK00 hq0
        have := mul_nonneg hCA hq0
        have := mul_nonneg hCA hε
        linarith

/-! ## |Z₀^{(2)}| on the torus -/

/-- |Z₀^{(2)}| ≤ 125/(2ρ) on the torus. -/
theorem norm_Z0m2_le {ρ : ℝ} (hρ : 0 < ρ) {x w w' α β γ : ℂ} (hx : ‖x‖ = 2 * ρ)
    (hw : ‖w‖ = 4 * ρ) (hw' : ‖w'‖ = 2 * ρ) (hα : ‖α‖ = ρ) (hβ : ‖β‖ = ρ) (hγ : ‖γ‖ = ρ) :
    ‖Z0m2 x w w' α β γ‖ ≤ 125 / (2 * ρ) := by
  have l1 : ρ ≤ ‖x + α‖ := by
    have := norm_sub_norm_le x (-α); rw [norm_neg, sub_neg_eq_add] at this; linarith
  have l2 : ρ ≤ ‖x + β‖ := by
    have := norm_sub_norm_le x (-β); rw [norm_neg, sub_neg_eq_add] at this; linarith
  have l3 : ρ ≤ ‖x + γ‖ := by
    have := norm_sub_norm_le x (-γ); rw [norm_neg, sub_neg_eq_add] at this; linarith
  have l4 : 2 * ρ ≤ ‖w - x‖ := by have := norm_sub_norm_le w x; linarith
  have l5 : 2 * ρ ≤ ‖w + w'‖ := by
    have := norm_sub_norm_le w (-w'); rw [norm_neg, sub_neg_eq_add] at this; linarith
  have u0 : ‖x + w'‖ ≤ 4 * ρ := (norm_add_le _ _).trans (by linarith)
  have u1 : ‖w + α‖ ≤ 5 * ρ := (norm_add_le _ _).trans (by linarith)
  have u2 : ‖w + β‖ ≤ 5 * ρ := (norm_add_le _ _).trans (by linarith)
  have u3 : ‖w + γ‖ ≤ 5 * ρ := (norm_add_le _ _).trans (by linarith)
  unfold Z0m2
  simp only [norm_div, norm_mul]
  rw [hx, hw]
  have hd0 : 0 < ‖x + α‖ * ‖x + β‖ * ‖x + γ‖ * ‖w - x‖ * (4 * ρ) * ‖w + w'‖ := by
    have := hρ.trans_le l1; have := hρ.trans_le l2; have := hρ.trans_le l3
    have : 0 < ‖w - x‖ := by linarith
    have : 0 < ‖w + w'‖ := by linarith
    positivity
  rw [div_le_div_iff₀ hd0 (by positivity)]
  have h1 : 2 * ρ * ‖x + w'‖ * ‖w + α‖ * ‖w + β‖ * ‖w + γ‖ ≤
      2 * ρ * (4 * ρ) * (5 * ρ) * (5 * ρ) * (5 * ρ) := by gcongr
  have h2 : ρ * ρ * ρ * (2 * ρ) * (4 * ρ) * (2 * ρ) ≤
      ‖x + α‖ * ‖x + β‖ * ‖x + γ‖ * ‖w - x‖ * (4 * ρ) * ‖w + w'‖ := by gcongr
  have hp : 0 < ρ ^ 6 := by positivity
  nlinarith [mul_pos hρ hρ]

/-! ## Conditions on the circles and on the strip -/

/-- The conditions of `G2Sc` and of the master bound for s = 1 + x, |x| = 2ρ, α, β, γ on the
    circle of radius ρ ≤ 1/320, Re w, Re w' ≥ −1/12, w ≠ 0, w ≠ x. -/
private theorem scC2_conds {ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ 1 / 320) {x w w' α β γ : ℂ}
    (hx : ‖x‖ = 2 * ρ) (hwre : -(1 / 12) ≤ w.re) (hw're : -(1 / 12) ≤ w'.re) (hw0 : w ≠ 0)
    (hwx : w - x ≠ 0) (hα : ‖α‖ = ρ) (hβ : ‖β‖ = ρ) (hγ : ‖γ‖ = ρ) :
    G2Sc (1 + x) w w' α β γ ∧ -(1 / 10) ≤ (1 + x - 1 + α).re ∧ -(1 / 10) ≤ (1 + x - 1 + β).re ∧
      -(1 / 10) ≤ (1 + x - 1 + γ).re ∧ -(1 / 10) ≤ (w - (1 + x - 1)).re ∧
      -(1 / 10) ≤ (w + α).re ∧ -(1 / 10) ≤ (w + β).re ∧ -(1 / 10) ≤ (w + γ).re ∧
      -(1 / 10) ≤ (1 + x - 1 + w').re := by
  have hxre := abs_re_le_norm x
  have hαre := abs_re_le_norm α
  have hβre := abs_re_le_norm β
  have hγre := abs_re_le_norm γ
  rw [hx] at hxre
  rw [hα] at hαre
  rw [hβ] at hβre
  rw [hγ] at hγre
  have hx1 := abs_le.mp hxre
  have hα1 := abs_le.mp hαre
  have hβ1 := abs_le.mp hβre
  have hγ1 := abs_le.mp hγre
  have hne : ∀ u : ℂ, ‖u‖ = ρ → x + u ≠ 0 := fun u hu h => by
    have : ‖x‖ = ‖u‖ := by rw [show x = -u by linear_combination h, norm_neg]
    rw [hx, hu] at this; linarith
  simp only [add_sub_cancel_left]
  refine ⟨⟨by simp; linarith, by linarith, by linarith, by simp; linarith, by linarith,
    by linarith, by linarith, by rw [add_sub_cancel_left]; exact hne α hα,
    by rw [add_sub_cancel_left]; exact hne β hβ, by rw [add_sub_cancel_left]; exact hne γ hγ,
    by rw [add_sub_cancel_left]; exact hwx, hw0⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> simp only [add_re, sub_re] <;> linarith

private theorem scC2_mul5_le {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℝ} (h0 : 0 ≤ a1) (h1 : a1 ≤ b1)
    (g0 : 0 ≤ a2) (g1 : a2 ≤ b2) (k0 : 0 ≤ a3) (k1 : a3 ≤ b3) (l0 : 0 ≤ a4) (l1 : a4 ≤ b4)
    (m0 : 0 ≤ a5) (m1 : a5 ≤ b5) : a1 * a2 * a3 * a4 * a5 ≤ b1 * b2 * b3 * b4 * b5 := by
  have hb1 : 0 ≤ b1 := h0.trans h1
  have hb2 : 0 ≤ b2 := g0.trans g1
  have hb3 : 0 ≤ b3 := k0.trans k1
  have hb4 : 0 ≤ b4 := l0.trans l1
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 g1 g0 hb1) k1 k0
    (mul_nonneg hb1 hb2)) l1 l0 (mul_nonneg (mul_nonneg hb1 hb2) hb3)) m1 m0
    (mul_nonneg (mul_nonneg (mul_nonneg hb1 hb2) hb3) hb4)

/-- The master bound on the circles/strip: |(w+w')Z^{(2)}A^{(2)}(1+x, w, w', α, β, γ)| ≤
    C (1+ρ⁻¹)³ (1+d₃⁻¹)(1+d₄⁻¹) |zetaReg(1+w+w')| (|Im w| + |Im w'| + 4)^{13/16}. -/
private theorem scC2_key (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 320 → ∀ x w w' α β γ : ℂ, ‖x‖ = 2 * ρ → -(1 / 12) ≤ w.re →
      -(1 / 12) ≤ w'.re → ‖α‖ = ρ → ‖β‖ = ρ → ‖γ‖ = ρ → ∀ d₃ d₄ : ℝ, 0 < d₃ → 0 < d₄ →
      d₃ ≤ ‖w - x‖ → d₄ ≤ ‖w‖ →
      G2Sc (1 + x) w w' α β γ ∧
      ‖Y2tSc (1 + x - 1) w w' α β γ * A2Eu q (1 + x) w w' α β γ‖ ≤
        C * (1 + ρ⁻¹) ^ 3 * (1 + d₃⁻¹) * (1 + d₄⁻¹) * ‖zetaReg (1 + w + w')‖ *
          (|w.im| + |w'.im| + 4) ^ (13 / 16 : ℝ) := by
  obtain ⟨C, hC, hM⟩ := exists_norm_Y2A2Sc_le hZ
  refine ⟨C, hC, ?_⟩
  intro q hq ρ hρ hρs x w w' α β γ hx hwre hw're hα hβ hγ d₃ d₄ hd₃ hd₄ e3 e4
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at e4; linarith
  have hwx : w - x ≠ 0 := by intro h; rw [h, norm_zero] at e3; linarith
  obtain ⟨hG, r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
    scC2_conds hρ hρs hx hwre hw're hw0 hwx hα hβ hγ
  refine ⟨hG, ?_⟩
  have hb := hM q hq (1 + x) w w' α β γ hG r1 r2 r3 r4 r5 r6 r7 r8
  simp only [add_sub_cancel_left] at hb ⊢
  have l : ∀ u : ℂ, ‖u‖ = ρ → ρ ≤ ‖x + u‖ := fun u hu => by
    have := norm_sub_norm_le x (-u); rw [norm_neg, sub_neg_eq_add] at this; linarith
  have i1 : 1 + ‖x + α‖⁻¹ ≤ 1 + ρ⁻¹ := by gcongr; exact l α hα
  have i2 : 1 + ‖x + β‖⁻¹ ≤ 1 + ρ⁻¹ := by gcongr; exact l β hβ
  have i3 : 1 + ‖x + γ‖⁻¹ ≤ 1 + ρ⁻¹ := by gcongr; exact l γ hγ
  have i4 : 1 + ‖w - x‖⁻¹ ≤ 1 + d₃⁻¹ := by gcongr
  have i5 : 1 + ‖w‖⁻¹ ≤ 1 + d₄⁻¹ := by gcongr
  have hT : (|(1 + x).im| + |w.im| + |w'.im| + |α.im| + |β.im| + |γ.im| + 3) ^ (13 / 16 : ℝ) ≤
      (|w.im| + |w'.im| + 4) ^ (13 / 16 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    have h1 := abs_im_le_norm x
    have h2 := abs_im_le_norm α
    have h3 := abs_im_le_norm β
    have h4 := abs_im_le_norm γ
    simp only [add_im, one_im, zero_add]
    rw [hx] at h1; rw [hα] at h2; rw [hβ] at h3; rw [hγ] at h4
    linarith
  have hprod := scC2_mul5_le (by positivity) i1 (by positivity) i2 (by positivity) i3
    (by positivity) i4 (by positivity) i5
  have hq0 : 0 ≤ (1 + ‖x + α‖⁻¹) * (1 + ‖x + β‖⁻¹) * (1 + ‖x + γ‖⁻¹) *
      (1 + ‖w - x‖⁻¹) * (1 + ‖w‖⁻¹) := by positivity
  have hQ0 : 0 ≤ (1 + ρ⁻¹) * (1 + ρ⁻¹) * (1 + ρ⁻¹) * (1 + d₃⁻¹) * (1 + d₄⁻¹) := by positivity
  have hzn := norm_nonneg (zetaReg (1 + w + w'))
  calc _ ≤ C * ((1 + ‖x + α‖⁻¹) * (1 + ‖x + β‖⁻¹) * (1 + ‖x + γ‖⁻¹) *
        (1 + ‖w - x‖⁻¹) * (1 + ‖w‖⁻¹)) * ‖zetaReg (1 + w + w')‖ *
        (|(1 + x).im| + |w.im| + |w'.im| + |α.im| + |β.im| + |γ.im| + 3) ^ (13 / 16 : ℝ) := by
        refine hb.trans (le_of_eq ?_); ring
    _ ≤ C * ((1 + ρ⁻¹) * (1 + ρ⁻¹) * (1 + ρ⁻¹) * (1 + d₃⁻¹) * (1 + d₄⁻¹)) *
        ‖zetaReg (1 + w + w')‖ * (|w.im| + |w'.im| + 4) ^ (13 / 16 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hC) hzn) hT
          (by positivity) (mul_nonneg (mul_nonneg hC hQ0) hzn)
    _ = _ := by ring

/-! ## Φ₂ = H₂ + O(L³) on the circles -/

/-- Linearity of the triple Cauchy integral for separately continuous bounded integrands. -/
private theorem scC2_ccSc3_sub {ρ : ℝ} (hρ : 0 < ρ) {F G : ℂ → ℂ → ℂ → ℂ} {MF MG : ℝ}
    (hFα : ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun α => F α β γ) (Metric.sphere 0 ρ))
    (hFβ : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun β => F α β γ) (Metric.sphere 0 ρ))
    (hFγ : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun γ => F α β γ) (Metric.sphere 0 ρ))
    (hGα : ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun α => G α β γ) (Metric.sphere 0 ρ))
    (hGβ : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun β => G α β γ) (Metric.sphere 0 ρ))
    (hGγ : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun γ => G α β γ) (Metric.sphere 0 ρ))
    (hFb : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, ‖F α β γ‖ ≤ MF)
    (hGb : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, ‖G α β γ‖ ≤ MG) :
    ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => F α β γ))) -
      ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => G α β γ))) =
    ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => F α β γ - G α β γ))) := by
  have cF := continuousOn_ccSc2 (S := Metric.sphere 0 ρ) (F := fun γ α β => F α β γ) hρ
    (fun α hα β hβ => hFγ α hα β hβ) (fun γ hγ β hβ => hFα β hβ γ hγ)
    (fun γ hγ α hα => hFβ α hα γ hγ) (fun γ hγ α hα β hβ => hFb α hα β hβ γ hγ)
  have cG := continuousOn_ccSc2 (S := Metric.sphere 0 ρ) (F := fun γ α β => G α β γ) hρ
    (fun α hα β hβ => hGγ α hα β hβ) (fun γ hγ β hβ => hGα β hβ γ hγ)
    (fun γ hγ α hα => hGβ α hα γ hγ) (fun γ hγ α hα β hβ => hGb α hα β hβ γ hγ)
  rw [← ccSc_sub hρ cF cG]
  refine ccSc_congr hρ.le fun γ hγ => ?_
  rw [← ccSc_sub hρ
    (continuousOn_ccSc_inner hρ (F := fun α β => F α β γ) (fun β hβ => hFα β hβ γ hγ)
      (fun α hα => hFβ α hα γ hγ) (fun α hα β hβ => hFb α hα β hβ γ hγ))
    (continuousOn_ccSc_inner hρ (F := fun α β => G α β γ) (fun β hβ => hGα β hβ γ hγ)
      (fun α hα => hGβ α hα γ hγ) (fun α hα β hβ => hGb α hα β hβ γ hγ))]
  exact ccSc_congr hρ.le fun β hβ => (ccSc_sub hρ (hFα β hβ γ hγ) (hGα β hβ γ hγ)).symm

/-- **Z^{(2)}A^{(2)} = Z₀^{(2)}(1 + O(1/L)) after the Cauchy integrals** (lines 1347-1357):
    |Φ₂(1+x, w, w') − H₂(x, w, w')| ≤ K L³ on |x| = 2ρ, |w| = 4ρ, |w'| = 2ρ, ρ = 1/(8L). -/
theorem exists_norm_Phi2Sc_sub_H2m_le (hZ : ZetaRHBounds) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ x w w' : ℂ, ‖x‖ = 2 * (1 / (8 * Lq q)) →
      ‖w‖ = 4 * (1 / (8 * Lq q)) → ‖w'‖ = 2 * (1 / (8 * Lq q)) →
      ‖Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w' - H2m x w w'‖ ≤ K * Lq q ^ 3 := by
  obtain ⟨K, hK, hR⟩ := exists_norm_R2A2_sub_one_le hZ
  refine ⟨448000 * K, by positivity, fun q hq hL40 x w w' hx hw hw' => ?_⟩
  set L := Lq q with hLdef
  have hL : 0 < L := by linarith
  set ρ := 1 / (8 * L) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρs : ρ ≤ 1 / 320 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
  have hwx : w - x ≠ 0 := by
    intro h; rw [show w = x by linear_combination h] at hw; linarith
  have hww : w + w' ≠ 0 := by
    intro h; rw [show w = -w' by linear_combination h, norm_neg] at hw; linarith
  have hsph : ∀ η ∈ Metric.sphere (0 : ℂ) ρ, ‖η‖ = ρ := fun η hη =>
    mem_sphere_zero_iff_norm.mp hη
  have hne : ∀ η ∈ Metric.sphere (0 : ℂ) ρ, x + η ≠ 0 := by
    intro η hη h
    have : ‖x‖ = ‖η‖ := by rw [show x = -η by linear_combination h, norm_neg]
    rw [hx, hsph η hη] at this; linarith
  have hwre : -(1 / 12) ≤ w.re := by
    have := neg_abs_le w.re; have := abs_re_le_norm w; rw [hw] at this; linarith
  have hw're : -(1 / 12) ≤ w'.re := by
    have := neg_abs_le w'.re; have := abs_re_le_norm w'; rw [hw'] at this; linarith
  have hG : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, G2Sc (1 + x) w w' α β γ := fun α hα β hβ γ hγ =>
    (scC2_conds hρ hρs hx hwre hw're hw0 hwx (hsph α hα) (hsph β hβ) (hsph γ hγ)).1
  -- the integrand and its separate continuity
  set F : ℂ → ℂ → ℂ → ℂ := fun α β γ =>
    (w + w')⁻¹ * (Y2tSc (1 + x - 1) w w' α β γ * A2Eu q (1 + x) w w' α β γ) with hF
  have dF : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousAt (fun a => F a β γ) α ∧ ContinuousAt (fun b => F α b γ) β ∧
        ContinuousAt (fun c => F α β c) γ := by
    intro α hα β hβ γ hγ
    have g := hG α hα β hβ γ hγ
    refine ⟨?_, ?_, ?_⟩
    · exact ((differentiableAt_Y2A2Sc_comp hZ hq (differentiable_const (1 + x))
        (differentiable_const w) (differentiable_const w') differentiable_id
        (differentiable_const β) (differentiable_const γ) g).continuousAt).const_mul _
    · exact ((differentiableAt_Y2A2Sc_comp hZ hq (differentiable_const (1 + x))
        (differentiable_const w) (differentiable_const w') (differentiable_const α)
        differentiable_id (differentiable_const γ) g).continuousAt).const_mul _
    · exact ((differentiableAt_Y2A2Sc_comp hZ hq (differentiable_const (1 + x))
        (differentiable_const w) (differentiable_const w') (differentiable_const α)
        (differentiable_const β) differentiable_id g).continuousAt).const_mul _
  have dZ : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousAt (fun a => Z0m2 x w w' a β γ) α ∧
        ContinuousAt (fun b => Z0m2 x w w' α b γ) β ∧
        ContinuousAt (fun c => Z0m2 x w w' α β c) γ := by
    intro α hα β hβ γ hγ
    have hden : (x + α) * (x + β) * (x + γ) * (w - x) * w * (w + w') ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne α hα) (hne β hβ))
        (hne γ hγ)) hwx) hw0) hww
    unfold Z0m2
    exact ⟨ContinuousAt.div (by fun_prop) (by fun_prop) hden,
      ContinuousAt.div (by fun_prop) (by fun_prop) hden,
      ContinuousAt.div (by fun_prop) (by fun_prop) hden⟩
  -- the bounds
  have hZ0b : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ, ‖Z0m2 x w w' α β γ‖ ≤ 125 / (2 * ρ) :=
    fun α hα β hβ γ hγ => norm_Z0m2_le hρ hx hw hw' (hsph α hα) (hsph β hβ) (hsph γ hγ)
  have hq45 := rpow_neg_four_fifths_le hq.one_lt
  rw [← hLdef] at hq45
  have hRA : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ‖R2Sc x w w' α β γ * A2Eu q (1 + x) w w' α β γ - 1‖ ≤ K * (7 / 4) / L := by
    intro α hα β hβ γ hγ
    have h := hR q hq (4 * ρ) (by positivity) (by linarith) x w w' α β γ (by rw [hx]; linarith)
      (by rw [hw]) (by rw [hw']; linarith) (by rw [hsph α hα]; linarith)
      (by rw [hsph β hβ]; linarith) (by rw [hsph γ hγ]; linarith)
    refine h.trans ?_
    have e : 4 * ρ = 1 / (2 * L) := by rw [hρdef]; field_simp; ring
    rw [e]
    calc K * (1 / (2 * L) + (q : ℝ) ^ (-(4 / 5 : ℝ))) ≤ K * (1 / (2 * L) + 5 / 4 / L) := by
          gcongr
      _ = K * (7 / 4) / L := by field_simp; ring
  have hdiff : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ‖F α β γ - Z0m2 x w w' α β γ‖ ≤ 125 / (2 * ρ) * (K * (7 / 4) / L) := by
    intro α hα β hβ γ hγ
    have e : F α β γ = Z0m2 x w w' α β γ * R2Sc x w w' α β γ * A2Eu q (1 + x) w w' α β γ := by
      simp only [hF, add_sub_cancel_left]
      rw [← Y2tSc_div_eq_Z0m2_mul (hne α hα) (hne β hβ) (hne γ hγ) hwx hw0 hww]
      field_simp
    rw [e, show Z0m2 x w w' α β γ * R2Sc x w w' α β γ * A2Eu q (1 + x) w w' α β γ -
        Z0m2 x w w' α β γ =
        Z0m2 x w w' α β γ * (R2Sc x w w' α β γ * A2Eu q (1 + x) w w' α β γ - 1) by ring,
      norm_mul]
    exact mul_le_mul (hZ0b α hα β hβ γ hγ) (hRA α hα β hβ γ hγ) (norm_nonneg _)
      (by positivity)
  have hFb : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ‖F α β γ‖ ≤ 125 / (2 * ρ) + 125 / (2 * ρ) * (K * (7 / 4) / L) := by
    intro α hα β hβ γ hγ
    have := norm_le_norm_add_norm_sub' (F α β γ) (Z0m2 x w w' α β γ)
    linarith [hZ0b α hα β hβ γ hγ, hdiff α hα β hβ γ hγ]
  -- Φ₂ as the triple Cauchy integral of F
  have hPhi : Phi2Sc q ρ (1 + x) w w' =
      ccSc ρ (fun γ => ccSc ρ (fun β => ccSc ρ (fun α => F α β γ))) := by
    unfold Phi2Sc Psi2Sc
    rw [div_eq_inv_mul, ← ccSc_const_mul]
    refine ccSc_congr hρ.le fun γ _ => ?_
    rw [← ccSc_const_mul]
    exact ccSc_congr hρ.le fun β _ => by rw [← ccSc_const_mul]
  rw [hPhi, ← H2m_eq_ccSc3 hρ (by rw [hx]; linarith) hw0 (sub_ne_zero.mp hwx) hww,
    scC2_ccSc3_sub hρ
      (fun β hβ γ hγ α hα => (dF α hα β hβ γ hγ).1.continuousWithinAt)
      (fun α hα γ hγ β hβ => (dF α hα β hβ γ hγ).2.1.continuousWithinAt)
      (fun α hα β hβ γ hγ => (dF α hα β hβ γ hγ).2.2.continuousWithinAt)
      (fun β hβ γ hγ α hα => (dZ α hα β hβ γ hγ).1.continuousWithinAt)
      (fun α hα γ hγ β hβ => (dZ α hα β hβ γ hγ).2.1.continuousWithinAt)
      (fun α hα β hβ γ hγ => (dZ α hα β hβ γ hγ).2.2.continuousWithinAt) hFb hZ0b]
  refine (norm_ccSc3_le hρ (F := fun α β γ => F α β γ - Z0m2 x w w' α β γ) hdiff).trans
    (le_of_eq ?_)
  rw [hρdef]
  field_simp
  ring

/-! ## Ψ₂ on the strip -/

/-- Monotonicity of the shape of the bound of `scC2_key` in the zeta factor and the height. -/
private theorem scC2_shape_le {A z Z T T' : ℝ} (hA : 0 ≤ A) (hz : 0 ≤ z) (hzZ : z ≤ Z)
    (hT : 0 ≤ T) (hTT : T ≤ T') : A * z * T ^ (13 / 16 : ℝ) ≤ A * Z * T' ^ (13 / 16 : ℝ) :=
  mul_le_mul (mul_le_mul_of_nonneg_left hzZ hA) (Real.rpow_le_rpow hT hTT (by norm_num))
    (by positivity) (mul_nonneg hA (hz.trans hzZ))

/-- Ψ₂(1+x, w, w') is holomorphic in w on the strip Re w ≥ −1/16 outside |w| ≤ 2ρ, for
    |x| = 2ρ, Re w' ≥ −1/16, ρ ≤ 1/320. -/
theorem differentiableAt_Psi2Sc_strip_w (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {ρ : ℝ}
    (hρ : 0 < ρ) (hρs : ρ ≤ 1 / 320) {x w w' : ℂ} (hx : ‖x‖ = 2 * ρ) (hw1 : -(1 / 16) ≤ w.re)
    (hw : 2 * ρ < ‖w‖) (hw'1 : -(1 / 16) ≤ w'.re) :
    DifferentiableAt ℂ (fun w => Psi2Sc q ρ (1 + x) w w') w := by
  obtain ⟨C, hC, hK⟩ := scC2_key hZ
  set δ := min ((‖w‖ - 2 * ρ) / 4) (1 / 80) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ (‖w‖ - 2 * ρ) / 4 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 80 := min_le_right _ _
  obtain ⟨Zb, hZb⟩ := (isCompact_closedBall (1 + w + w') δ).exists_bound_of_continuousOn
    differentiable_zetaReg.continuous.continuousOn
  have hfacts : ∀ v ∈ Metric.ball w δ, -(1 / 12) ≤ v.re ∧ δ ≤ ‖v - x‖ ∧ δ ≤ ‖v‖ ∧
      ‖zetaReg (1 + v + w')‖ ≤ max Zb 0 ∧ |v.im| ≤ |w.im| + δ := by
    intro v hv
    obtain ⟨hvr, hvi⟩ := re_im_of_mem_ball hv
    have hvd : ‖v - w‖ < δ := by rw [← dist_eq_norm]; exact hv
    have hvn : ‖w‖ - δ ≤ ‖v‖ := by
      have := norm_sub_norm_le w (w - v)
      rw [show w - (w - v) = v by ring, norm_sub_rev] at this; linarith
    refine ⟨by linarith [(abs_lt.mp hvr).1], ?_, by linarith, ?_, ?_⟩
    · have := norm_sub_norm_le v x; rw [hx] at this; linarith
    · refine (hZb _ ?_).trans (le_max_left _ _)
      rw [Metric.mem_closedBall, dist_eq_norm, show 1 + v + w' - (1 + w + w') = v - w by ring]
      exact hvd.le
    · linarith [abs_sub_abs_le_abs_sub v.im w.im, (abs_lt.mp hvi).2]
  have h := differentiableOn_Psi2Sc_comp hZ hq hρ (s := fun _ => 1 + x) (w := id)
    (w' := fun _ => w') (differentiable_const _) differentiable_id (differentiable_const _)
    (U := Metric.ball w δ) Metric.isOpen_ball
    (fun v hv α hα β hβ γ hγ => by
      obtain ⟨f1, f2, f3, -, -⟩ := hfacts v hv
      exact (hK q hq ρ hρ hρs x v w' α β γ hx f1 (by linarith)
        (mem_sphere_zero_iff_norm.mp hα) (mem_sphere_zero_iff_norm.mp hβ)
        (mem_sphere_zero_iff_norm.mp hγ) δ δ hδ0 hδ0 f2 f3).1)
    (M := C * (1 + ρ⁻¹) ^ 3 * (1 + δ⁻¹) * (1 + δ⁻¹) * max Zb 0 *
      (|w.im| + δ + |w'.im| + 4) ^ (13 / 16 : ℝ))
    (fun v hv α hα β hβ γ hγ => by
      obtain ⟨f1, f2, f3, f4, f5⟩ := hfacts v hv
      refine (hK q hq ρ hρ hρs x v w' α β γ hx f1 (by linarith)
        (mem_sphere_zero_iff_norm.mp hα) (mem_sphere_zero_iff_norm.mp hβ)
        (mem_sphere_zero_iff_norm.mp hγ) δ δ hδ0 hδ0 f2 f3).2.trans ?_
      exact scC2_shape_le (by positivity) (norm_nonneg _) f4 (by positivity) (by linarith))
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0))

/-- The same in w'. -/
theorem differentiableAt_Psi2Sc_strip_w' (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {ρ : ℝ}
    (hρ : 0 < ρ) (hρs : ρ ≤ 1 / 320) {x w w' : ℂ} (hx : ‖x‖ = 2 * ρ) (hw1 : -(1 / 16) ≤ w.re)
    (hw : 2 * ρ < ‖w‖) (hw'1 : -(1 / 16) ≤ w'.re) :
    DifferentiableAt ℂ (fun w' => Psi2Sc q ρ (1 + x) w w') w' := by
  obtain ⟨C, hC, hK⟩ := scC2_key hZ
  set δ : ℝ := 1 / 80 with hδ
  have hδ0 : 0 < δ := by norm_num
  have hd3 : 0 < ‖w - x‖ := by have := norm_sub_norm_le w x; rw [hx] at this; linarith
  have hd4 : 0 < ‖w‖ := by linarith
  obtain ⟨Zb, hZb⟩ := (isCompact_closedBall (1 + w + w') δ).exists_bound_of_continuousOn
    differentiable_zetaReg.continuous.continuousOn
  have hfacts : ∀ v ∈ Metric.ball w' δ, -(1 / 12) ≤ v.re ∧
      ‖zetaReg (1 + w + v)‖ ≤ max Zb 0 ∧ |v.im| ≤ |w'.im| + δ := by
    intro v hv
    obtain ⟨hvr, hvi⟩ := re_im_of_mem_ball hv
    have hvd : ‖v - w'‖ < δ := by rw [← dist_eq_norm]; exact hv
    refine ⟨by rw [hδ] at hvr; linarith [(abs_lt.mp hvr).1], ?_, ?_⟩
    · refine (hZb _ ?_).trans (le_max_left _ _)
      rw [Metric.mem_closedBall, dist_eq_norm, show 1 + w + v - (1 + w + w') = v - w' by ring]
      exact hvd.le
    · linarith [abs_sub_abs_le_abs_sub v.im w'.im, (abs_lt.mp hvi).2]
  have h := differentiableOn_Psi2Sc_comp hZ hq hρ (s := fun _ => 1 + x) (w := fun _ => w)
    (w' := id) (differentiable_const _) (differentiable_const _) differentiable_id
    (U := Metric.ball w' δ) Metric.isOpen_ball
    (fun v hv α hα β hβ γ hγ => by
      obtain ⟨f1, -, -⟩ := hfacts v hv
      exact (hK q hq ρ hρ hρs x w v α β γ hx (by linarith) f1
        (mem_sphere_zero_iff_norm.mp hα) (mem_sphere_zero_iff_norm.mp hβ)
        (mem_sphere_zero_iff_norm.mp hγ) ‖w - x‖ ‖w‖ hd3 hd4 le_rfl le_rfl).1)
    (M := C * (1 + ρ⁻¹) ^ 3 * (1 + ‖w - x‖⁻¹) * (1 + ‖w‖⁻¹) * max Zb 0 *
      (|w.im| + (|w'.im| + δ) + 4) ^ (13 / 16 : ℝ))
    (fun v hv α hα β hβ γ hγ => by
      obtain ⟨f1, f4, f5⟩ := hfacts v hv
      refine (hK q hq ρ hρ hρs x w v α β γ hx (by linarith) f1
        (mem_sphere_zero_iff_norm.mp hα) (mem_sphere_zero_iff_norm.mp hβ)
        (mem_sphere_zero_iff_norm.mp hγ) ‖w - x‖ ‖w‖ hd3 hd4 le_rfl le_rfl).2.trans ?_
      exact scC2_shape_le (by positivity) (norm_nonneg _) f4 (by positivity) (by linarith))
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0))

/-- **The strip bound for Ψ₂**: for L ≥ 40, |x| = 2ρ, Re w, Re w' ≥ −1/16, Re(w + w') ≥ −1/10,
    d₃ ≤ |w − x|, d₄ ≤ |w|, 2ρ < d₄:
      |Ψ₂(1+x, w, w')| ≤ C L⁶ (1 + d₃⁻¹)(1 + d₄⁻¹)(1 + |w + w'|)
                         (|Im w| + 4)^{73/80} (|Im w'| + 4)^{73/80}. -/
theorem exists_norm_Psi2Sc_strip_le (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ x w w' : ℂ, ‖x‖ = 2 * (1 / (8 * Lq q)) →
      -(1 / 16) ≤ w.re → -(1 / 16) ≤ w'.re → -(1 / 10) ≤ (w + w').re → ∀ d₃ d₄ : ℝ, 0 < d₃ →
      2 * (1 / (8 * Lq q)) < d₄ → d₃ ≤ ‖w - x‖ → d₄ ≤ ‖w‖ →
      ‖Psi2Sc q (1 / (8 * Lq q)) (1 + x) w w'‖ ≤
        C * Lq q ^ 6 * (1 + d₃⁻¹) * (1 + d₄⁻¹) * (1 + ‖w + w'‖) *
          ((|w.im| + 4) ^ (73 / 80 : ℝ) * (|w'.im| + 4) ^ (73 / 80 : ℝ)) := by
  obtain ⟨C, hC, hK⟩ := scC2_key hZ
  obtain ⟨Cr, hCr, hzr⟩ := exists_norm_zetaReg_one_add_le
  refine ⟨C * Cr * 373248, by positivity, ?_⟩
  intro q hq hL40 x w w' hx hw1 hw'1 hww d₃ d₄ hd₃ hd₄ e3 e4
  set L := Lq q with hLdef
  have hL : 0 < L := by linarith
  set ρ := 1 / (8 * L) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρs : ρ ≤ 1 / 320 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hρinv : ρ⁻¹ = 8 * L := by rw [hρdef]; field_simp
  have hd₄0 : 0 < d₄ := by linarith
  set a := |w.im| with ha
  set b := |w'.im| with hb
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  set P := (a + 4) ^ (73 / 80 : ℝ) * (b + 4) ^ (73 / 80 : ℝ) with hP
  have hP0 : 0 ≤ P := by positivity
  -- the zeta factor (w+w')ζ(1+w+w')
  have hz : ‖zetaReg (1 + w + w')‖ ≤ Cr * (1 + ‖w + w'‖) * (a + b + 4) ^ (1 / 10 : ℝ) := by
    have h := hzr (w + w') hww
    rw [show (1 : ℂ) + (w + w') = 1 + w + w' by ring] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_
      (by norm_num)) (by positivity))
    have := abs_add_le w.im w'.im
    simp only [add_im]
    linarith
  have hpow : (a + b + 4) ^ (1 / 10 : ℝ) * (a + b + 4) ^ (13 / 16 : ℝ) ≤ P := by
    rw [← Real.rpow_add (by positivity), hP, ← Real.mul_rpow (by positivity) (by positivity),
      show (1 / 10 : ℝ) + 13 / 16 = 73 / 80 by norm_num]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    nlinarith [mul_nonneg ha0 hb0]
  set M := C * (1 + ρ⁻¹) ^ 3 * (1 + d₃⁻¹) * (1 + d₄⁻¹) * (Cr * (1 + ‖w + w'‖)) * P with hM
  have hint : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ γ ∈ Metric.sphere (0 : ℂ) ρ,
      ‖Y2tSc (1 + x - 1) w w' α β γ * A2Eu q (1 + x) w w' α β γ‖ ≤ M := by
    intro α hα β hβ γ hγ
    refine (hK q hq ρ hρ hρs x w w' α β γ hx (by linarith) (by linarith)
      (mem_sphere_zero_iff_norm.mp hα) (mem_sphere_zero_iff_norm.mp hβ)
      (mem_sphere_zero_iff_norm.mp hγ) d₃ d₄ hd₃ hd₄0 e3 e4).2.trans ?_
    have hA0 : 0 ≤ C * (1 + ρ⁻¹) ^ 3 * (1 + d₃⁻¹) * (1 + d₄⁻¹) := by positivity
    have hT0 : 0 ≤ (a + b + 4) ^ (13 / 16 : ℝ) := by positivity
    calc C * (1 + ρ⁻¹) ^ 3 * (1 + d₃⁻¹) * (1 + d₄⁻¹) * ‖zetaReg (1 + w + w')‖ *
          (a + b + 4) ^ (13 / 16 : ℝ)
        ≤ C * (1 + ρ⁻¹) ^ 3 * (1 + d₃⁻¹) * (1 + d₄⁻¹) *
          (Cr * (1 + ‖w + w'‖) * (a + b + 4) ^ (1 / 10 : ℝ)) * (a + b + 4) ^ (13 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hA0) hT0
      _ = C * (1 + ρ⁻¹) ^ 3 * (1 + d₃⁻¹) * (1 + d₄⁻¹) * (Cr * (1 + ‖w + w'‖)) *
          ((a + b + 4) ^ (1 / 10 : ℝ) * (a + b + 4) ^ (13 / 16 : ℝ)) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hPsi := norm_Psi2Sc_le (q := q) hρ (s := 1 + x) (w := w) (w' := w') (M := M) hint
  refine hPsi.trans ?_
  have hfac : (1 + ρ⁻¹) ^ 3 / ρ / ρ / ρ ≤ 373248 * L ^ 6 := by
    have e : (1 + ρ⁻¹) ^ 3 / ρ / ρ / ρ = (1 + ρ⁻¹) ^ 3 * (ρ⁻¹) ^ 3 := by
      field_simp
    rw [e, hρinv]
    have h1 : 1 + 8 * L ≤ 9 * L := by linarith
    calc (1 + 8 * L) ^ 3 * (8 * L) ^ 3 ≤ (9 * L) ^ 3 * (8 * L) ^ 3 := by gcongr
      _ = 373248 * L ^ 6 := by ring
  have hR0 : 0 ≤ C * Cr * (1 + d₃⁻¹) * (1 + d₄⁻¹) * (1 + ‖w + w'‖) * P := by positivity
  calc M / ρ / ρ / ρ = C * Cr * (1 + d₃⁻¹) * (1 + d₄⁻¹) * (1 + ‖w + w'‖) * P *
        ((1 + ρ⁻¹) ^ 3 / ρ / ρ / ρ) := by rw [hM]; ring
    _ ≤ C * Cr * (1 + d₃⁻¹) * (1 + d₄⁻¹) * (1 + ‖w + w'‖) * P * (373248 * L ^ 6) :=
        mul_le_mul_of_nonneg_left hfac hR0
    _ = _ := by rw [hP]; ring

end ZetaGap.Paper1
