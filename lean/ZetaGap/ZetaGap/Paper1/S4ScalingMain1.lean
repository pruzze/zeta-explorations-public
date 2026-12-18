/-
  ZetaGap/Paper1/S4ScalingMain1.lean -- Lemma lem:scaling of paper 1 for ν = 1 (lines 1289-1370;
  milestone M6f), `scaling_nu1`, under `ZetaRHBounds`.

  Radii (eq:radii): x on |x| = r₁ = 1/(4L), the Cauchy circles in α, β of radius r₄ = 1/(8L) = ρ,
  w on |w| = r₂ = 1/(2L). Steps: (eq:D1int) on |x| = r₁ (S4ScalingCont1); the shift of the
  w-line to Re w = −1/20 across the disc |w| ≤ r₁ containing w = 0, w = x
  (`lineInt_Phi1Sc_shift`, S4ScalingShift); the line Re w = −1/20 is O(y^{−1/20}L⁴)
  (`exists_norm_lineInt_Phi1Sc_le`); on the circles Z^{(1)}A^{(1)} = Z₀^{(1)}(1 + O(1/L))
  (`exists_norm_R1A1_sub_one_le`, `norm_Z0m1_le`), so |Φ₁ − H₁| ≪ L² (`H1m_eq_ccSc2`,
  `exists_norm_Phi1Sc_sub_H1m_le`); the model gives qL^{2−i}Q₁^{(i)} (`scalingRes1`, M6e).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingCont1
import ZetaGap.Paper1.S4ScalingShift

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Products close to 1 -/

theorem norm_mul_sub_one_le (a b : ℂ) : ‖a * b - 1‖ ≤ ‖a - 1‖ * ‖b‖ + ‖b - 1‖ := by
  have : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [this]
  exact (norm_add_le _ _).trans (by rw [norm_mul])

/-- If |aᵢ − 1| ≤ e and |aᵢ| ≤ M (M ≥ 1) then |a₁a₂a₃ − 1| ≤ 3M²e and |a₁a₂a₃a₄ − 1| ≤ 4M³e. -/
theorem norm_prod3_sub_one_le {a b c : ℂ} {e M : ℝ} (hM : 1 ≤ M) (he : 0 ≤ e)
    (ha : ‖a - 1‖ ≤ e) (hb : ‖b - 1‖ ≤ e) (hc : ‖c - 1‖ ≤ e) (hbM : ‖b‖ ≤ M) (hcM : ‖c‖ ≤ M) :
    ‖a * b * c - 1‖ ≤ 3 * M ^ 2 * e := by
  have h1 : ‖a * b - 1‖ ≤ 2 * M * e := by
    refine (norm_mul_sub_one_le a b).trans ?_
    nlinarith [norm_nonneg b, norm_nonneg (a - 1)]
  refine (norm_mul_sub_one_le (a * b) c).trans ?_
  nlinarith [norm_nonneg c, norm_nonneg (a * b - 1)]

theorem norm_prod4_sub_one_le {a b c d : ℂ} {e M : ℝ} (hM : 1 ≤ M) (he : 0 ≤ e)
    (ha : ‖a - 1‖ ≤ e) (hb : ‖b - 1‖ ≤ e) (hc : ‖c - 1‖ ≤ e) (hd : ‖d - 1‖ ≤ e)
    (hbM : ‖b‖ ≤ M) (hcM : ‖c‖ ≤ M) (hdM : ‖d‖ ≤ M) :
    ‖a * b * c * d - 1‖ ≤ 4 * M ^ 3 * e := by
  have h1 := norm_prod3_sub_one_le hM he ha hb hc hbM hcM
  refine (norm_mul_sub_one_le (a * b * c) d).trans ?_
  nlinarith [norm_nonneg d, norm_nonneg (a * b * c - 1), pow_le_pow_left₀ zero_le_one hM 2]

/-! ## Z^{(1)}A^{(1)} = Z₀^{(1)}(1 + O(1/L)) on the circles -/

/-- **R₁A^{(1)} = 1 + O(ε) + O(q^{−4/5})** for |x|, |w|, |α|, |β| ≤ ε ≤ 1/80 (lines 1347-1353:
    every argument z of ζ(1+z) has |z| ≤ 2ε, (s−1)ζ(s) = 1 + O(|s − 1|) near 1, and Cauchy's
    estimate for A^{(1)}). -/
theorem exists_norm_R1A1_sub_one_le (hZ : ZetaRHBounds) : ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℕ, q.Prime →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 80 → ∀ x w α β : ℂ, ‖x‖ ≤ ε → ‖w‖ ≤ ε → ‖α‖ ≤ ε → ‖β‖ ≤ ε →
      ‖R1Sc x w α β * A1Eu q (1 + x) w α β - 1‖ ≤ K * (ε + (q : ℝ) ^ (-(4 / 5 : ℝ))) := by
  obtain ⟨Cz, cz, hCz, hcz, hz⟩ := exists_zetaReg_local hZ
  obtain ⟨CA, hCA, hA⟩ := exists_norm_A1Eu_sub_one_local
  set Mz := 1 + Cz / 40 with hMz
  have hMz1 : 1 ≤ Mz := by rw [hMz]; linarith [div_nonneg hCz (by norm_num : (0 : ℝ) ≤ 40)]
  set MA := 1 + CA * (1 / 10 + 1) with hMA
  have hMA0 : 0 ≤ MA := by rw [hMA]; positivity
  refine ⟨(4 * Mz ^ 3 + 3 * Mz ^ 2) * (2 * Cz) / cz ^ 3 * MA + 4 * CA + CA, by positivity, ?_⟩
  intro q hq ε hε hε1 x w α β hx hw hα hβ
  have hq45 : (q : ℝ) ^ (-(4 / 5 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq.one_lt.le) (by norm_num)
  have hq0 : 0 ≤ (q : ℝ) ^ (-(4 / 5 : ℝ)) := by positivity
  -- the seven local factors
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
  obtain ⟨a3, -, a3M⟩ := loc (w - x) (ns w x hw hx)
  obtain ⟨a4, -, a4M⟩ := loc w hw2
  obtain ⟨b1, b1c, b1M⟩ := loc x hx2
  obtain ⟨b2, b2c, b2M⟩ := loc (w + α) (n2 w α hw hα)
  obtain ⟨b3, b3c, b3M⟩ := loc (w + β) (n2 w β hw hβ)
  have e0 : 0 ≤ 2 * Cz * ε := by positivity
  set N := zetaReg (1 + (x + α)) * zetaReg (1 + (x + β)) * zetaReg (1 + (w - x)) *
    zetaReg (1 + w) with hN
  set D := zetaReg (1 + x) * zetaReg (1 + (w + α)) * zetaReg (1 + (w + β)) with hD
  have hNm := norm_prod4_sub_one_le hMz1 e0 a1 a2 a3 a4 a2M a3M a4M
  have hDm := norm_prod3_sub_one_le hMz1 e0 b1 b2 b3 b2M b3M
  have hDc : cz ^ 3 ≤ ‖D‖ := by
    rw [hD, norm_mul, norm_mul, pow_three]
    have := mul_le_mul (mul_le_mul b1c b2c hcz.le (norm_nonneg _)) b3c hcz.le (by positivity)
    linarith
  have hD0 : D ≠ 0 := by
    intro h; rw [h, norm_zero] at hDc; linarith [pow_pos hcz 3]
  have hR : R1Sc x w α β = N / D := by
    rw [hN, hD]; unfold R1Sc; ring_nf
  have hR1 : ‖R1Sc x w α β - 1‖ ≤ (4 * Mz ^ 3 + 3 * Mz ^ 2) * (2 * Cz * ε) / cz ^ 3 := by
    rw [hR, show N / D - 1 = (N - 1 - (D - 1)) / D by field_simp; ring, norm_div]
    rw [div_le_div_iff₀ (by linarith [pow_pos hcz 3]) (pow_pos hcz 3)]
    have := norm_sub_le (N - 1) (D - 1)
    calc ‖N - 1 - (D - 1)‖ * cz ^ 3 ≤ (‖N - 1‖ + ‖D - 1‖) * ‖D‖ :=
          mul_le_mul this hDc (by positivity) (by positivity)
      _ ≤ (4 * Mz ^ 3 * (2 * Cz * ε) + 3 * Mz ^ 2 * (2 * Cz * ε)) * ‖D‖ := by gcongr
      _ = _ := by ring
  -- A^{(1)}
  have hA1 := hA q hq (1 + x) w α β (by simp; linarith) (by linarith) (by linarith)
    (by linarith)
  simp only [add_sub_cancel_left] at hA1
  have hA1' : ‖A1Eu q (1 + x) w α β - 1‖ ≤ CA * (4 * ε + (q : ℝ) ^ (-(4 / 5 : ℝ))) :=
    hA1.trans (by gcongr; linarith)
  have hAM : ‖A1Eu q (1 + x) w α β‖ ≤ MA := by
    have := norm_le_norm_add_norm_sub' (A1Eu q (1 + x) w α β) 1
    rw [norm_one] at this
    rw [hMA]
    have : CA * (4 * ε + (q : ℝ) ^ (-(4 / 5 : ℝ))) ≤ CA * (1 / 10 + 1) := by gcongr <;> linarith
    linarith
  refine (norm_mul_sub_one_le _ _).trans ?_
  calc ‖R1Sc x w α β - 1‖ * ‖A1Eu q (1 + x) w α β‖ + ‖A1Eu q (1 + x) w α β - 1‖
      ≤ (4 * Mz ^ 3 + 3 * Mz ^ 2) * (2 * Cz * ε) / cz ^ 3 * MA +
          CA * (4 * ε + (q : ℝ) ^ (-(4 / 5 : ℝ))) := by gcongr
    _ ≤ _ := by
      have h1 : (4 * Mz ^ 3 + 3 * Mz ^ 2) * (2 * Cz * ε) / cz ^ 3 * MA =
          (4 * Mz ^ 3 + 3 * Mz ^ 2) * (2 * Cz) / cz ^ 3 * MA * ε := by ring
      have hK0 : 0 ≤ (4 * Mz ^ 3 + 3 * Mz ^ 2) * (2 * Cz) / cz ^ 3 * MA := by positivity
      rw [h1]
      nlinarith

/-! ## The model: Cauchy integrals of Z₀^{(1)} give H₁ -/

/-- The Cauchy integrals of the model Z₀^{(1)} are H₁ (eq:H) for ρ < |x|, w ≠ 0, x. -/
theorem H1m_eq_ccSc2 {x w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρx : ρ < ‖x‖) (hw : w ≠ 0)
    (hwx : w ≠ x) : ccSc ρ (fun β => ccSc ρ (fun α => Z0m1 x w α β)) = H1m x w := by
  have hx : x ≠ 0 := by intro h; rw [h, norm_zero] at hρx; linarith
  set g : ℂ → ℂ := fun η => (w + η) / (x + η) with hg
  set c : ℂ := x / ((w - x) * w) with hc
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
  have hd := (hasDerivAt_scalingModel_g (w := w) hx).deriv
  have hcg : ccSc ρ g = (x - w) / x ^ 2 := by
    rw [ccSc_eq_deriv hρ hρx hgd]; exact hd
  have hfac : ∀ α β : ℂ, x + α ≠ 0 → x + β ≠ 0 → Z0m1 x w α β = c * g β * g α := by
    intro α β hα hβ
    simp only [Z0m1, hg, hc]
    have : w - x ≠ 0 := sub_ne_zero.mpr hwx
    field_simp
  have hinner : ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ccSc ρ (fun α => Z0m1 x w α β) = c * ((x - w) / x ^ 2) * g β := by
    intro β hβ
    rw [ccSc_congr hρ.le (g := fun α => (c * g β) * g α)
      (fun α hα => hfac α β (hne α (hsph α hα)) (hne β (hsph β hβ))), ccSc_const_mul, hcg]
    ring
  rw [ccSc_congr hρ.le hinner, ccSc_const_mul, hcg]
  simp only [hc, H1m]
  have : w - x ≠ 0 := sub_ne_zero.mpr hwx
  field_simp
  ring

/-- |Z₀^{(1)}| ≤ 25/(4ρ) on the torus |x| = 2ρ, |w| = 4ρ, |α| = |β| = ρ. -/
theorem norm_Z0m1_le {ρ : ℝ} (hρ : 0 < ρ) {x w α β : ℂ} (hx : ‖x‖ = 2 * ρ) (hw : ‖w‖ = 4 * ρ)
    (hα : ‖α‖ = ρ) (hβ : ‖β‖ = ρ) : ‖Z0m1 x w α β‖ ≤ 25 / (4 * ρ) := by
  have l1 : ρ ≤ ‖x + α‖ := by
    have := norm_sub_norm_le x (-α); rw [norm_neg, sub_neg_eq_add] at this; linarith
  have l2 : ρ ≤ ‖x + β‖ := by
    have := norm_sub_norm_le x (-β); rw [norm_neg, sub_neg_eq_add] at this; linarith
  have l3 : 2 * ρ ≤ ‖w - x‖ := by have := norm_sub_norm_le w x; linarith
  have u1 : ‖w + α‖ ≤ 5 * ρ := (norm_add_le _ _).trans (by linarith)
  have u2 : ‖w + β‖ ≤ 5 * ρ := (norm_add_le _ _).trans (by linarith)
  unfold Z0m1
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hx, hw]
  have hd0 : 0 < ‖x + α‖ * ‖x + β‖ * ‖w - x‖ * (4 * ρ) :=
    mul_pos (mul_pos (mul_pos (hρ.trans_le l1) (hρ.trans_le l2)) (by linarith)) (by positivity)
  rw [div_le_div_iff₀ hd0 (by positivity)]
  have h1 : 2 * ρ * ‖w + α‖ * ‖w + β‖ ≤ 2 * ρ * (5 * ρ) * (5 * ρ) := by gcongr
  have h2 : ρ * ρ * (2 * ρ) * (4 * ρ) ≤ ‖x + α‖ * ‖x + β‖ * ‖w - x‖ * (4 * ρ) := by gcongr
  nlinarith [mul_pos hρ hρ]

/-- log q ≤ (5/4) q^{4/5}, i.e. q^{−4/5} ≤ (5/4)/L. -/
theorem rpow_neg_four_fifths_le {q : ℕ} (hq : 1 < q) :
    (q : ℝ) ^ (-(4 / 5 : ℝ)) ≤ (5 / 4) / Lq q := by
  have hL : 0 < Lq q := Real.log_pos (by exact_mod_cast hq)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h := Real.log_le_rpow_div hq0.le (show (0 : ℝ) < 4 / 5 by norm_num)
  rw [Real.rpow_neg hq0.le, le_div_iff₀ hL]
  have hp : 0 < (q : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hq0 _
  unfold Lq
  rw [inv_mul_le_iff₀ hp]
  linarith

/-- Continuity of the model in α and in β where x + α, x + β ≠ 0. -/
theorem continuousAt_Z0m1_α {x w α β : ℂ} (hα : x + α ≠ 0) (hβ : x + β ≠ 0) (hwx : w - x ≠ 0)
    (hw : w ≠ 0) : ContinuousAt (fun α => Z0m1 x w α β) α := by
  unfold Z0m1
  exact ContinuousAt.div (by fun_prop) (by fun_prop)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) hwx) hw)

theorem continuousAt_Z0m1_β {x w α β : ℂ} (hα : x + α ≠ 0) (hβ : x + β ≠ 0) (hwx : w - x ≠ 0)
    (hw : w ≠ 0) : ContinuousAt (fun β => Z0m1 x w α β) β := by
  unfold Z0m1
  exact ContinuousAt.div (by fun_prop) (by fun_prop)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) hwx) hw)

/-- **Z^{(1)}A^{(1)} = Z₀^{(1)}(1 + O(1/L)) after the Cauchy integrals** (lines 1347-1357): on the
    circles |x| = r₁ = 1/(4L), |w| = r₂ = 1/(2L), with ρ = r₄ = 1/(8L),
    |Φ₁(1+x, w) − H₁(x, w)| ≤ K L². -/
theorem exists_norm_Phi1Sc_sub_H1m_le (hZ : ZetaRHBounds) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ x w : ℂ, ‖x‖ = 2 * (1 / (8 * Lq q)) →
      ‖w‖ = 4 * (1 / (8 * Lq q)) →
      ‖Phi1Sc q (1 / (8 * Lq q)) (1 + x) w - H1m x w‖ ≤ K * Lq q ^ 2 := by
  obtain ⟨K, hK, hR⟩ := exists_norm_R1A1_sub_one_le hZ
  obtain ⟨C, hC, hM⟩ := exists_norm_Z1A1Sc_le' hZ
  refine ⟨5600 * K, by positivity, fun q hq hL40 x w hx hw => ?_⟩
  set L := Lq q with hLdef
  have hL : 0 < L := by linarith
  set ρ := 1 / (8 * L) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρL : ρ * (8 * L) = 1 := by rw [hρdef]; field_simp
  have hρs : ρ ≤ 1 / 320 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
  have hwx : w - x ≠ 0 := by
    intro h; rw [show w = x by linear_combination h] at hw; linarith
  have hsph : ∀ η ∈ Metric.sphere (0 : ℂ) ρ, ‖η‖ = ρ := fun η hη => mem_sphere_zero_iff_norm.mp hη
  have hne : ∀ η ∈ Metric.sphere (0 : ℂ) ρ, x + η ≠ 0 := by
    intro η hη h
    have : ‖x‖ = ‖η‖ := by rw [show x = -η by linear_combination h, norm_neg]
    rw [hx, hsph η hη] at this; linarith
  have hxre := abs_re_le_norm x
  have hwre := abs_re_le_norm w
  rw [hx] at hxre
  rw [hw] at hwre
  have hG : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      G1Sc (1 + x) w α β := fun α hα β hβ =>
    G1Sc_of (by simp; linarith [(abs_le.mp hxre).1]) (by linarith [(abs_le.mp hwre).1])
      (by simp; linarith [(abs_le.mp hxre).2, (abs_le.mp hwre).1])
      (by rw [hsph α hα]; linarith) (by rw [hsph β hβ]; linarith)
      (by rw [hsph α hα, add_sub_cancel_left, hx]; linarith)
      (by rw [hsph β hβ, add_sub_cancel_left, hx]; linarith)
      (by rw [add_sub_cancel_left]; exact sub_ne_zero.mp hwx) hw0
  obtain ⟨-, hcα, hcβ⟩ := regular_Z1A1Sc hZ hq (ρ := ρ) (s := fun _ => 1 + x) (w := fun _ => w)
    (differentiable_const _) (differentiable_const _) (S := {0})
    (fun z _ α hα β hβ => hG α hα β hβ)
  set F : ℂ → ℂ → ℂ := fun α β => Z1tSc (1 + x - 1) w α β * A1Eu q (1 + x) w α β with hF
  have cFα : ∀ β ∈ Metric.sphere (0 : ℂ) ρ, ContinuousOn (fun α => F α β) (Metric.sphere 0 ρ) :=
    hcα 0 rfl
  have cFβ : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ContinuousOn (fun β => F α β) (Metric.sphere 0 ρ) :=
    hcβ 0 rfl
  have cZα : ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun α => Z0m1 x w α β) (Metric.sphere 0 ρ) := fun β hβ α hα =>
    (continuousAt_Z0m1_α (hne α hα) (hne β hβ) hwx hw0).continuousWithinAt
  have cZβ : ∀ α ∈ Metric.sphere (0 : ℂ) ρ,
      ContinuousOn (fun β => Z0m1 x w α β) (Metric.sphere 0 ρ) := fun α hα β hβ =>
    (continuousAt_Z0m1_β (hne α hα) (hne β hβ) hwx hw0).continuousWithinAt
  have hZ0b : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ‖Z0m1 x w α β‖ ≤ 25 / (4 * ρ) := fun α hα β hβ =>
    norm_Z0m1_le hρ hx hw (hsph α hα) (hsph β hβ)
  have hq45 := rpow_neg_four_fifths_le hq.one_lt
  rw [← hLdef] at hq45
  have hRA : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ‖R1Sc x w α β * A1Eu q (1 + x) w α β - 1‖ ≤ K * (7 / 4) / L := by
    intro α hα β hβ
    have h := hR q hq (4 * ρ) (by positivity) (by linarith) x w α β (by rw [hx]; linarith)
      (by rw [hw]) (by rw [hsph α hα]; linarith) (by rw [hsph β hβ]; linarith)
    refine h.trans ?_
    have e : 4 * ρ = 1 / (2 * L) := by rw [hρdef]; field_simp; ring
    rw [e]
    calc K * (1 / (2 * L) + (q : ℝ) ^ (-(4 / 5 : ℝ))) ≤ K * (1 / (2 * L) + 5 / 4 / L) := by
          gcongr
      _ = K * (7 / 4) / L := by field_simp; ring
  have hdiff : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ‖F α β - Z0m1 x w α β‖ ≤ 25 / (4 * ρ) * (K * (7 / 4) / L) := by
    intro α hα β hβ
    simp only [hF, add_sub_cancel_left]
    rw [Z1tSc_eq_Z0m1_mul (hne α hα) (hne β hβ) hwx hw0,
      show Z0m1 x w α β * R1Sc x w α β * A1Eu q (1 + x) w α β - Z0m1 x w α β =
        Z0m1 x w α β * (R1Sc x w α β * A1Eu q (1 + x) w α β - 1) by ring, norm_mul]
    exact mul_le_mul (hZ0b α hα β hβ) (hRA α hα β hβ) (norm_nonneg _) (by positivity)
  have hFb : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
      ‖F α β‖ ≤ 25 / (4 * ρ) + 25 / (4 * ρ) * (K * (7 / 4) / L) := by
    intro α hα β hβ
    have := norm_le_norm_add_norm_sub' (F α β) (Z0m1 x w α β)
    linarith [hZ0b α hα β hβ, hdiff α hα β hβ]
  have hPhi : Phi1Sc q ρ (1 + x) w = ccSc ρ (fun β => ccSc ρ (fun α => F α β)) := rfl
  rw [hPhi, ← H1m_eq_ccSc2 hρ (by rw [hx]; linarith) hw0 (sub_ne_zero.mp hwx),
    ← ccSc_sub hρ (continuousOn_ccSc_inner hρ cFα cFβ hFb)
      (continuousOn_ccSc_inner hρ cZα cZβ hZ0b),
    ccSc_congr hρ.le (g := fun β => ccSc ρ (fun α => F α β - Z0m1 x w α β))
      (fun β hβ => (ccSc_sub hρ (cFα β hβ) (cZα β hβ)).symm)]
  refine (norm_ccSc2_le hρ (F := fun α β => F α β - Z0m1 x w α β) hdiff).trans (le_of_eq ?_)
  rw [hρdef]
  field_simp
  ring

/-! ## The shift of the w-line to Re w = −1/20 -/

theorem kapSc_anti {θ L L₀ η : ℝ} (hθ : 0 < θ) (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hη : 0 < η)
    (P : Polynomial ℝ) : kapSc θ L P η ≤ kapSc θ L₀ P η := by
  unfold kapSc
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hη.le
  have h1 : 0 < θ * L₀ * η := by positivity
  have h2 : θ * L₀ * η ≤ θ * L * η := by gcongr
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos h1 j) (pow_le_pow_left₀ h1.le h2 j)

/-- The conditions of the master bound on the strip −1/16 ≤ Re w, |w| > 2ρ, for |x| = 2ρ and
    α, β on the circle of radius ρ ≤ 1/320. -/
theorem strip_conds1 {ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ 1 / 320) {x w α β : ℂ} (hx : ‖x‖ = 2 * ρ)
    (hwre : -(1 / 16) ≤ w.re) (hw : 2 * ρ < ‖w‖) (hα : ‖α‖ = ρ) (hβ : ‖β‖ = ρ) :
    G1Sc (1 + x) w α β ∧ -(1 / 10) ≤ (1 + x - 1 + α).re ∧ -(1 / 10) ≤ (1 + x - 1 + β).re ∧
      -(1 / 10) ≤ (w - (1 + x - 1)).re ∧ -(1 / 10) ≤ (w + α).re ∧ -(1 / 10) ≤ (w + β).re := by
  have hxre := abs_re_le_norm x
  have hαre := abs_re_le_norm α
  have hβre := abs_re_le_norm β
  rw [hx] at hxre
  rw [hα] at hαre
  simp only [add_sub_cancel_left]
  have hx1 := abs_le.mp hxre
  have hα1 := abs_le.mp hαre
  have hβ1 := abs_le.mp (hβre.trans_eq hβ)
  refine ⟨G1Sc_of (by simp; linarith) (by linarith) (by simp; linarith) (by linarith)
    (by linarith) (by rw [add_sub_cancel_left, hx]; linarith)
    (by rw [add_sub_cancel_left, hx]; linarith)
    (by rw [add_sub_cancel_left]; intro h; rw [h, hx] at hw; linarith)
    (by intro h; rw [h, norm_zero] at hw; linarith), ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [add_re, sub_re] <;> linarith

/-- **The shift of the w-line** (lines 1306-1316 for ν = 1): for |x| = r₁ = 2ρ, ρ = 1/(8L),
    (2πi)⁻¹∫_{(1)} K Φ₁(1+x,·) = (2πi)⁻¹∫_{(−1/20)} K Φ₁(1+x,·) + (2πi)⁻¹∮_{|w|=r₂} K Φ₁(1+x,·),
    r₂ = 4ρ = 1/(2L): the singularities w = 0, w = x lie in the closed disc |w| ≤ r₁. -/
theorem lineInt_Phi1Sc_shift (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : q.Prime)
    (hL40 : 40 ≤ Lq q) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {x : ℂ}
    (hx : ‖x‖ = 2 * (1 / (8 * Lq q))) :
    lineInt (fun w => perronKerS4 θ (Lq q) P w * Phi1Sc q (1 / (8 * Lq q)) (1 + x) w) 1 =
      lineInt (fun w => perronKerS4 θ (Lq q) P w * Phi1Sc q (1 / (8 * Lq q)) (1 + x) w)
        (-(1 / 20)) +
      resCirc (fun w => perronKerS4 θ (Lq q) P w * Phi1Sc q (1 / (8 * Lq q)) (1 + x) w) 0
        (4 * (1 / (8 * Lq q))) := by
  set L := Lq q with hLdef
  have hL : 0 < L := by linarith
  have hθL : 0 < θ * L := mul_pos hθ hL
  set ρ := 1 / (8 * L) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρs : ρ ≤ 1 / 320 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨C, hC, hM⟩ := exists_norm_Z1A1Sc_le' hZ
  set F : ℂ → ℂ := fun w => perronKerS4 θ L P w * Phi1Sc q ρ (1 + x) w with hFdef
  have hsρ : ρ < ‖1 + x - 1‖ := by rw [add_sub_cancel_left, hx]; linarith
  set B0 : ℝ := Real.exp (θ * L) * kapSc θ L P 1 * 2 *
    (C * (1 + ρ⁻¹) ^ 2 * (1 + (1 / 2 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) / ρ / ρ) with hB0
  have hB0n : 0 ≤ B0 := by have := kapSc_nonneg hθL one_pos P; rw [hB0]; positivity
  set B : ℝ → ℝ := fun y => B0 * ((|y| + 4) ^ (47 / 80 : ℝ) * (1 + y ^ 2)⁻¹) with hBdef
  have key := lineInt_sub_eq_resCirc_annulusSc (F := F) (a := -(1 / 20)) (b := 1) (c := 0)
    (ρ := 2 * ρ) (r := 4 * ρ) (by positivity) (by linarith) (by simp; linarith)
    (by simp; linarith) ?hF (Y := 1) (B := B) ?hB
    ((integrable_rpow_div_sqSc (by norm_num) (by norm_num) (by norm_num)).const_mul B0)
    (by simpa using ((tendsto_rpow_div_sqSc (A := 4) (a := 47 / 80) (by norm_num) (by norm_num)
      (by norm_num)).mono_left atTop_le_cocompact).const_mul B0)
    (by simpa using ((tendsto_rpow_div_sqSc (A := 4) (a := 47 / 80) (by norm_num) (by norm_num)
      (by norm_num)).mono_left atBot_le_cocompact).const_mul B0)
  · rw [← key]; ring
  case hF =>
    intro w hw1 hw2 hw
    rw [sub_zero] at hw
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
    set δ := min ((‖w‖ - 2 * ρ) / 4) (1 / 80) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ ≤ (‖w‖ - 2 * ρ) / 4 := min_le_left _ _
    have hδ2 : δ ≤ 1 / 80 := min_le_right _ _
    refine (differentiableAt_perronKerS4 _ _ P hw0).mul
      (differentiableAt_Phi1Sc_w hZ hq hρ hδ0 hsρ (fun v hv α hα β hβ => ?_) ?_ ?_)
    · obtain ⟨hvr, -⟩ := re_im_of_mem_ball hv
      have hvn : 2 * ρ < ‖v‖ := by
        have := norm_sub_norm_le w (w - v)
        rw [show w - (w - v) = v by ring] at this
        have h' : ‖w - v‖ < δ := by
          rw [← dist_eq_norm, dist_comm]; exact hv
        linarith
      exact strip_conds1 hρ hρs hx (by linarith [(abs_lt.mp hvr).1]) hvn
        (mem_sphere_zero_iff_norm.mp hα) (mem_sphere_zero_iff_norm.mp hβ)
    · rw [add_sub_cancel_left]
      have := norm_sub_norm_le w x; rw [hx] at this; linarith
    · linarith
  case hB =>
    intro u y hu1 hu2 hy
    set w : ℂ := u + y * I with hw
    have hwre : w.re = u := by simp [hw]
    have hwim : w.im = y := by simp [hw]
    have hwn : 1 ≤ ‖w‖ := hy.trans (by have := abs_im_le_norm w; rwa [hwim] at this)
    have hKb := norm_perronKerS4_le hθL hP0 one_pos hwn
    have hw2 : ‖w‖⁻¹ ^ 2 ≤ 2 * (1 + y ^ 2)⁻¹ := by
      rw [hw, norm_line_inv_sq]
      have hy2 : 1 ≤ y ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
      rw [inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
      nlinarith [sq_nonneg u]
    have hexp : Real.exp (θ * L * w.re) ≤ Real.exp (θ * L) := by
      rw [hwre]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hint : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
        ‖Z1tSc (1 + x - 1) w α β * A1Eu q (1 + x) w α β‖ ≤
          C * (1 + ρ⁻¹) ^ 2 * (1 + (1 / 2 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) *
            (|y| + 4) ^ (47 / 80 : ℝ) := by
      intro α hα β hβ
      have hα1 := mem_sphere_zero_iff_norm.mp hα
      have hβ1 := mem_sphere_zero_iff_norm.mp hβ
      obtain ⟨hG, r1, r2, r3, r5, r6⟩ := strip_conds1 hρ hρs hx
        (by rw [hwre]; linarith) (by linarith) hα1 hβ1
      have e1 : ρ ≤ ‖1 + x - 1 + α‖ := by
        rw [add_sub_cancel_left]
        have := norm_sub_norm_le x (-α); rw [norm_neg, sub_neg_eq_add] at this; linarith
      have e2 : ρ ≤ ‖1 + x - 1 + β‖ := by
        rw [add_sub_cancel_left]
        have := norm_sub_norm_le x (-β); rw [norm_neg, sub_neg_eq_add] at this; linarith
      have e3 : 1 / 2 ≤ ‖w - (1 + x - 1)‖ := by
        rw [add_sub_cancel_left]
        have h1 := abs_im_le_norm (w - x)
        have h2 := abs_im_le_norm x
        rw [hx] at h2
        simp only [sub_im, hwim] at h1
        have := abs_sub_abs_le_abs_sub y x.im
        linarith
      have hA : |(1 + x).im| + |α.im| + |β.im| + 3 ≤ 4 := by
        have h1 := abs_im_le_norm x
        have h2 := abs_im_le_norm α
        have h3 := abs_im_le_norm β
        simp only [add_im, one_im, zero_add]
        rw [hx] at h1; rw [hα1] at h2; rw [hβ1] at h3
        linarith
      have := hM q hq (1 + x) w α β hG r1 r2 r3 r5 r6 ρ (1 / 2) 1 4 hρ (by norm_num) one_pos
        e1 e2 e3 hwn hA
      rwa [hwim] at this
    have hP := norm_Phi1Sc_le hρ hint
    simp only [hFdef, hBdef]
    rw [norm_mul]
    have hkap := kapSc_nonneg hθL one_pos P
    calc ‖perronKerS4 θ L P w‖ * ‖Phi1Sc q ρ (1 + x) w‖
        ≤ (Real.exp (θ * L) * kapSc θ L P 1 * (2 * (1 + y ^ 2)⁻¹)) *
          (C * (1 + ρ⁻¹) ^ 2 * (1 + (1 / 2 : ℝ)⁻¹) * (1 + (1 : ℝ)⁻¹) *
            (|y| + 4) ^ (47 / 80 : ℝ) / ρ / ρ) := by
          refine mul_le_mul (hKb.trans ?_) hP (norm_nonneg _) (by positivity)
          gcongr
      _ = _ := by rw [hB0]; ring

/-- y^{−1/20} = e^{−θL/20}. -/
theorem ylen_rpow_neg {θ : ℝ} {q : ℕ} (hq : 0 < q) (a : ℝ) :
    ylen θ q ^ a = Real.exp (θ * Lq q * a) := by
  rw [ylen_eq_exp hq, ← Real.exp_mul]

/-- **The integral on Re w = −1/20** (lines 1316-1330): it is O(y^{−1/20} L⁴), uniformly in q,
    for |x| = 2ρ, ρ = 1/(8L), L ≥ 40. -/
theorem exists_norm_lineInt_Phi1Sc_le (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) : ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ q : ℕ, q.Prime →
      40 ≤ Lq q → ∀ x : ℂ, ‖x‖ = 2 * (1 / (8 * Lq q)) →
      ‖lineInt (fun w => perronKerS4 θ (Lq q) P w * Phi1Sc q (1 / (8 * Lq q)) (1 + x) w)
          (-(1 / 20))‖ ≤ Cl * ylen θ q ^ (-(1 / 20 : ℝ)) * Lq q ^ 4 := by
  obtain ⟨C, hC, hM⟩ := exists_norm_Z1A1Sc_le' hZ
  set I0 := ∫ t : ℝ, (|t| + 4) ^ (47 / 80 : ℝ) * (1 + t ^ 2)⁻¹ with hI0
  have hI0n : 0 ≤ I0 := integral_nonneg fun t =>
    mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg t]) _) (by positivity)
  set k40 := kapSc θ 40 P (1 / 20) with hk40
  have hk40n : 0 ≤ k40 := kapSc_nonneg (by positivity) (by norm_num) P
  set G0 := k40 * 400 * (C * 81 * 41 * 21 * 64) with hG0
  have hG0n : 0 ≤ G0 := by rw [hG0]; positivity
  refine ⟨(2 * Real.pi)⁻¹ * G0 * I0, by positivity, fun q hq hL40 x hx => ?_⟩
  set L := Lq q with hLdef
  have hL : 0 < L := by linarith
  have hθL : 0 < θ * L := mul_pos hθ hL
  set ρ := 1 / (8 * L) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρs : ρ ≤ 1 / 320 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hρinv : ρ⁻¹ = 8 * L := by rw [hρdef]; field_simp
  set Y := ylen θ q ^ (-(1 / 20 : ℝ)) with hYdef
  have hY : Y = Real.exp (θ * L * (-(1 / 20))) := by rw [hYdef, ylen_rpow_neg hq.pos]
  have hYn : 0 ≤ Y := by rw [hY]; positivity
  set g : ℝ → ℝ := fun t => Y * G0 * L ^ 4 * ((|t| + 4) ^ (47 / 80 : ℝ) * (1 + t ^ 2)⁻¹)
    with hgdef
  have hgi : Integrable g :=
    (integrable_rpow_div_sqSc (by norm_num) (by norm_num) (by norm_num)).const_mul _
  have hpt : ∀ t : ℝ, ‖perronKerS4 θ L P (((-(1 / 20) : ℝ) : ℂ) + t * I) *
      Phi1Sc q ρ (1 + x) (((-(1 / 20) : ℝ) : ℂ) + t * I)‖ ≤ g t := by
    intro t
    set w : ℂ := ((-(1 / 20) : ℝ) : ℂ) + t * I with hw
    have hwre : w.re = -(1 / 20) := by simp [hw]
    have hwim : w.im = t := by simp [hw]
    have hwn : 1 / 20 ≤ ‖w‖ := by
      have := abs_re_le_norm w; rw [hwre] at this; norm_num at this; linarith
    have hKb := norm_perronKerS4_le hθL hP0 (by norm_num : (0 : ℝ) < 1 / 20) hwn
    rw [hwre, ← hY] at hKb
    have hkL : kapSc θ L P (1 / 20) ≤ k40 := kapSc_anti hθ (by norm_num) hL40 (by norm_num) P
    have hw2 : ‖w‖⁻¹ ^ 2 ≤ 400 * (1 + t ^ 2)⁻¹ := by
      rw [hw, norm_line_inv_sq, inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
      nlinarith [sq_nonneg t]
    have hint : ∀ α ∈ Metric.sphere (0 : ℂ) ρ, ∀ β ∈ Metric.sphere (0 : ℂ) ρ,
        ‖Z1tSc (1 + x - 1) w α β * A1Eu q (1 + x) w α β‖ ≤
          C * (1 + ρ⁻¹) ^ 2 * (1 + (1 / 40 : ℝ)⁻¹) * (1 + (1 / 20 : ℝ)⁻¹) *
            (|t| + 4) ^ (47 / 80 : ℝ) := by
      intro α hα β hβ
      have hα1 := mem_sphere_zero_iff_norm.mp hα
      have hβ1 := mem_sphere_zero_iff_norm.mp hβ
      obtain ⟨hG, r1, r2, r3, r5, r6⟩ := strip_conds1 hρ hρs hx
        (by rw [hwre]; norm_num) (by linarith) hα1 hβ1
      have e1 : ρ ≤ ‖1 + x - 1 + α‖ := by
        rw [add_sub_cancel_left]
        have := norm_sub_norm_le x (-α); rw [norm_neg, sub_neg_eq_add] at this; linarith
      have e2 : ρ ≤ ‖1 + x - 1 + β‖ := by
        rw [add_sub_cancel_left]
        have := norm_sub_norm_le x (-β); rw [norm_neg, sub_neg_eq_add] at this; linarith
      have e3 : 1 / 40 ≤ ‖w - (1 + x - 1)‖ := by
        rw [add_sub_cancel_left]
        have h1 := abs_re_le_norm (w - x)
        have h2 := abs_re_le_norm x
        rw [hx] at h2
        simp only [sub_re, hwre] at h1
        have := abs_sub_abs_le_abs_sub (-(1 / 20) : ℝ) x.re
        rw [abs_of_neg (by norm_num : (-(1 / 20) : ℝ) < 0)] at this
        linarith [abs_sub_comm (-(1 / 20) : ℝ) x.re]
      have hA : |(1 + x).im| + |α.im| + |β.im| + 3 ≤ 4 := by
        have h1 := abs_im_le_norm x
        have h2 := abs_im_le_norm α
        have h3 := abs_im_le_norm β
        simp only [add_im, one_im, zero_add]
        rw [hx] at h1; rw [hα1] at h2; rw [hβ1] at h3
        linarith
      have := hM q hq (1 + x) w α β hG r1 r2 r3 r5 r6 ρ (1 / 40) (1 / 20) 4 hρ (by norm_num)
        (by norm_num) e1 e2 e3 hwn hA
      rwa [hwim] at this
    have hP := norm_Phi1Sc_le hρ hint
    rw [norm_mul]
    have hkap := kapSc_nonneg hθL (by norm_num : (0 : ℝ) < 1 / 20) P
    have h81 : (1 + ρ⁻¹) ^ 2 ≤ 81 * L ^ 2 := by
      rw [hρinv]; nlinarith
    have hρ2 : 1 / ρ / ρ = 64 * L ^ 2 := by rw [hρdef]; field_simp; ring
    calc ‖perronKerS4 θ L P w‖ * ‖Phi1Sc q ρ (1 + x) w‖
        ≤ (Y * k40 * (400 * (1 + t ^ 2)⁻¹)) *
          (C * (81 * L ^ 2) * (1 + (1 / 40 : ℝ)⁻¹) * (1 + (1 / 20 : ℝ)⁻¹) *
            (|t| + 4) ^ (47 / 80 : ℝ) / ρ / ρ) := by
          refine mul_le_mul (hKb.trans ?_) (hP.trans ?_) (norm_nonneg _) (by positivity)
          · gcongr
          · gcongr
      _ = Y * k40 * 400 * (C * 81 * 41 * 21) * (L ^ 2 * (1 / ρ / ρ)) *
            ((|t| + 4) ^ (47 / 80 : ℝ) * (1 + t ^ 2)⁻¹) := by norm_num; ring
      _ = g t := by rw [hρ2, hgdef, hG0]; ring
  have h1 : ∫ t : ℝ, ‖perronKerS4 θ L P (((-(1 / 20) : ℝ) : ℂ) + t * I) *
      Phi1Sc q ρ (1 + x) (((-(1 / 20) : ℝ) : ℂ) + t * I)‖ ≤ ∫ t, g t :=
    integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hgi
      (Eventually.of_forall hpt)
  have h2 : ∫ t, g t = Y * G0 * L ^ 4 * I0 := by rw [hgdef, integral_const_mul]
  refine (norm_lineInt_le _ _).trans ?_
  calc (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖perronKerS4 θ L P (((-(1 / 20) : ℝ) : ℂ) + t * I) *
        Phi1Sc q ρ (1 + x) (((-(1 / 20) : ℝ) : ℂ) + t * I)‖
      ≤ (2 * Real.pi)⁻¹ * (Y * G0 * L ^ 4 * I0) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-! ## Assembly of Lemma lem:scaling for ν = 1 -/

/-- Φ₁(1+x,·) is holomorphic on the strip Re w ≥ −1/20 outside |w| ≤ 2ρ, for |x| = 2ρ. -/
theorem differentiableAt_Phi1Sc_strip (hZ : ZetaRHBounds) {q : ℕ} (hq : q.Prime) {ρ : ℝ}
    (hρ : 0 < ρ) (hρs : ρ ≤ 1 / 320) {x w : ℂ} (hx : ‖x‖ = 2 * ρ) (hw1 : -(1 / 20) ≤ w.re)
    (hw : 2 * ρ < ‖w‖) : DifferentiableAt ℂ (fun w => Phi1Sc q ρ (1 + x) w) w := by
  have hsρ : ρ < ‖1 + x - 1‖ := by rw [add_sub_cancel_left, hx]; linarith
  set δ := min ((‖w‖ - 2 * ρ) / 4) (1 / 80) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ (‖w‖ - 2 * ρ) / 4 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 80 := min_le_right _ _
  refine differentiableAt_Phi1Sc_w hZ hq hρ hδ0 hsρ (fun v hv α hα β hβ => ?_) ?_ ?_
  · obtain ⟨hvr, -⟩ := re_im_of_mem_ball hv
    have hvn : 2 * ρ < ‖v‖ := by
      have := norm_sub_norm_le w (w - v)
      rw [show w - (w - v) = v by ring] at this
      have h' : ‖w - v‖ < δ := by
        rw [← dist_eq_norm, dist_comm]; exact hv
      linarith
    exact strip_conds1 hρ hρs hx (by linarith [(abs_lt.mp hvr).1]) hvn
      (mem_sphere_zero_iff_norm.mp hα) (mem_sphere_zero_iff_norm.mp hβ)
  · rw [add_sub_cancel_left]
    have := norm_sub_norm_le w x; rw [hx] at this; linarith
  · linarith

/-- q^{1+x} = q e^{Lx}. -/
theorem natCast_cpow_one_add {q : ℕ} (hq : 0 < q) (x : ℂ) :
    (q : ℂ) ^ (1 + x) = (q : ℂ) * Complex.exp ((Lq q : ℂ) * x) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.cpow_add _ _ hq0, Complex.cpow_one, Complex.cpow_def_of_ne_zero hq0]
  congr 2
  unfold Lq
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg q)]

/-- |q^{1+x}| ≤ q e^{L|x|}. -/
theorem norm_natCast_cpow_one_add_le {q : ℕ} (hq : 0 < q) (x : ℂ) :
    ‖(q : ℂ) ^ (1 + x)‖ ≤ q * Real.exp (Lq q * ‖x‖) := by
  rw [natCast_cpow_one_add hq, norm_mul, Complex.norm_natCast, Complex.norm_exp]
  gcongr
  have : ((Lq q : ℂ) * x).re = Lq q * x.re := by simp
  rw [this]
  have hL : 0 ≤ Lq q := Real.log_nonneg (by exact_mod_cast hq)
  exact mul_le_mul_of_nonneg_left (re_le_norm x) hL

/-- Radius change and translation of the residue of (s−1)^i q^s 𝒟_c(s) at s = 1. -/
theorem resCirc_calD_eq (hZ : ZetaRHBounds) {θ : ℝ} {P : Polynomial ℝ} {q : ℕ}
    {Dc : ℕ → ℕ → ℂ → ℂ}
    (hDd : ∀ l k' : ℕ, ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → DifferentiableAt ℂ (Dc l k') s)
    (i : ℕ) {r r₁ : ℝ} (hr : 0 < r) (hr2 : r < 1 / 2) (hr₁ : 0 < r₁) (hr₁2 : r₁ < 1 / 2) :
    resCirc (fun s => (s - 1) ^ i * ((q : ℂ) ^ s * calD θ P q Dc s)) 1 r =
      resCirc (fun x => x ^ i * ((q : ℂ) ^ (1 + x) * calD θ P q Dc (1 + x))) 0 r₁ := by
  have hF : ∀ z ∈ Metric.ball (1 : ℂ) (1 / 2), z ≠ 1 →
      DifferentiableAt ℂ (fun s => (s - 1) ^ i * ((q : ℂ) ^ s * calD θ P q Dc s)) z := by
    intro z hz hz1
    have hre : 1 / 2 < z.re := by
      have := (re_im_of_mem_ball hz).1; simp at this; linarith [(abs_lt.mp this).1]
    by_cases hq0 : (q : ℂ) = 0
    · simp only [hq0]
      by_cases hz0 : z = 0
      · rw [hz0] at hre; simp at hre; linarith
      · have : (fun s : ℂ => (s - 1) ^ i * ((0 : ℂ) ^ s * calD θ P q Dc s)) =ᶠ[𝓝 z]
            fun _ => 0 := by
          filter_upwards [isOpen_ne.mem_nhds hz0] with s hs
          rw [Complex.zero_cpow hs]; ring
        exact (differentiableAt_const _).congr_of_eventuallyEq this
    exact ((differentiableAt_id.sub_const 1).pow i).mul
      ((differentiableAt_id.const_cpow (Or.inl hq0)).mul
        (differentiableAt_calD_of fun l k' => hDd l k' z hre hz1))
  have h1 : resCirc (fun s => (s - 1) ^ i * ((q : ℂ) ^ s * calD θ P q Dc s)) 1 r =
      resCirc (fun s => (s - 1) ^ i * ((q : ℂ) ^ s * calD θ P q Dc s)) 1 r₁ := by
    rcases le_total r r₁ with h | h
    · exact (resCirc_eq_of_le hr h hr₁2 hF).symm
    · exact resCirc_eq_of_le hr₁ h hr2 hF
  rw [h1, resCirc_translate]
  simp only [add_sub_cancel_left]

/-- **Lemma lem:scaling, ν = 1** (lines 1289-1295 and 1297-1370), under RH (`ZetaRHBounds`),
    for θ > 0 and P(0) = 0: for every i there are C₁, C₂, C₃ (depending on θ, P, i) such that
    for every prime q with L ≥ 40 and 2 ≤ y < q and every 0 < r < 1/2,
      |Res_{s=1}[(s−1)^i q^s 𝒟₁(s)] − qL^{2−i}Q₁^{(i)}(θ,P)| ≤ C₁ q L^{1−i} + C₂ q y^{−1/20} L^{C₃}.
    (C₃ = 3.) -/
theorem scaling_nu1 (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (i : ℕ) : ∃ C₁ C₂ C₃ : ℝ, ∀ q : ℕ, q.Prime → 40 ≤ Lq q →
      2 ≤ ylen θ q → ylen θ q < q → ∀ r : ℝ, 0 < r → r < 1 / 2 →
      ‖resCirc (fun s => (s - 1) ^ i * ((q : ℂ) ^ s * calD θ P q D1c s)) 1 r -
          (((q : ℝ) * Lq q ^ ((2 : ℤ) - i) * Q1 θ P i : ℝ) : ℂ)‖ ≤
        C₁ * q * Lq q ^ ((1 : ℤ) - i) + C₂ * q * ylen θ q ^ (-(1 / 20 : ℝ)) * Lq q ^ C₃ := by
  obtain ⟨Kc, hKc, hKcb⟩ := exists_norm_Phi1Sc_sub_H1m_le hZ
  obtain ⟨Cl, hCl, hClb⟩ := exists_norm_lineInt_Phi1Sc_le hZ hθ hP0
  set kc := kcircSc θ P with hkc
  have hkc0 : 0 ≤ kc := kcircSc_nonneg hθ P
  refine ⟨Real.exp (1 / 4) * (kc * Kc / 2), Real.exp (1 / 4) * Cl, 3,
    fun q hq hL40 hy2 hyq r hr hr2 => ?_⟩
  set L := Lq q with hLdef
  have hL : 0 < L := by linarith
  have hq0 : 0 < q := hq.pos
  set ρ := 1 / (8 * L) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρs : ρ ≤ 1 / 320 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set r₁ := 2 * ρ with hr₁def
  set r₂ := 4 * ρ with hr₂def
  have hr₁ : 0 < r₁ := by positivity
  have hr₂ : 0 < r₂ := by positivity
  have hr₁L : r₁ = 1 / (4 * L) := by rw [hr₁def, hρdef]; field_simp; ring
  have hr₂L : r₂ = 1 / (2 * L) := by rw [hr₂def, hρdef]; field_simp; ring
  set K : ℂ → ℂ := perronKerS4 θ L P with hK
  set M : ℂ → ℂ := fun x => resCirc (fun w => K w * H1m x w) 0 r₂ with hMdef
  -- the residue as an integral over |x| = r₁
  rw [resCirc_calD_eq hZ (fun l k' s hs hs1 => differentiableAt_D1c hZ l k' hs hs1) i hr hr2
    hr₁ (by linarith)]
  -- the main term
  have hmain : resCirc (fun x => x ^ i * ((q : ℂ) ^ (1 + x) * M x)) 0 r₁ =
      (((q : ℝ) * L ^ ((2 : ℤ) - i) * Q1 θ P i : ℝ) : ℂ) := by
    have h := scalingRes1 hθ hL hr₁ hr₂ P i
    have e : (fun x => x ^ i * ((q : ℂ) ^ (1 + x) * M x)) =
        fun x => (q : ℂ) * (x ^ i * Complex.exp ((L : ℂ) * x) *
          resCirc (fun w => perronKerS4 θ L P w * H1m x w) 0 r₂) := by
      funext x; rw [natCast_cpow_one_add hq0]; simp only [hMdef, hK]; ring
    rw [e, resCirc_const_mul, h]
    push_cast; ring
  -- continuity on the circle |x| = r₁
  have hxsph : ∀ x ∈ Metric.sphere (0 : ℂ) r₁, ‖x‖ = r₁ := fun x hx =>
    mem_sphere_zero_iff_norm.mp hx
  have hxne : ∀ x ∈ Metric.sphere (0 : ℂ) r₁, x ≠ 0 := fun x hx h => by
    have := hxsph x hx; rw [h, norm_zero] at this; linarith
  have hcont1 : ContinuousOn (fun x => x ^ i * ((q : ℂ) ^ (1 + x) * calD θ P q D1c (1 + x)))
      (Metric.sphere 0 |r₁|) := by
    rw [abs_of_pos hr₁]
    intro x hx
    have hx1 : 1 + x ≠ 1 := by simpa using hxne x hx
    have hre : 1 / 2 < (1 + x).re := by
      have := abs_re_le_norm x; rw [hxsph x hx] at this; simp; linarith [(abs_le.mp this).1]
    have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    exact (((continuous_pow i).continuousAt).mul
      (((continuous_const.add continuous_id).const_cpow (Or.inl hq0')).continuousAt.mul
        ((differentiableAt_calD_of fun l k' => differentiableAt_D1c hZ l k' hre hx1).continuousAt.comp
          (continuous_const.add continuous_id).continuousAt))).continuousWithinAt
  have hKc' : ∀ w : ℂ, ‖w‖ = r₂ → ‖K w‖ ≤ kc * L := fun w hw =>
    norm_perronKerS4_circle_le hθ hL P (by rw [hw, hr₂L])
  have hMcont : ContinuousOn M (Metric.sphere 0 r₁) := by
    have h := continuousOn_circleIntegral_paramSc (S := Metric.sphere (0 : ℂ) r₁) (c := 0)
      (R := r₂) hr₂.le (F := fun x w => K w * H1m x w)
      (B := kc * L * (1 / r₁ ^ 3 + 1 / (r₁ ^ 2 * r₂))) ?_ ?_ ?_
    · exact (continuousOn_const.mul h)
    · intro w hw x hx
      have hw0 : w ≠ 0 := fun h => by rw [h, mem_sphere_zero_iff_norm, norm_zero] at hw; linarith
      unfold H1m
      exact (continuousAt_const.mul ((continuousAt_const.div (continuousAt_id.pow 3)
        (pow_ne_zero 3 (hxne x hx))).sub (continuousAt_const.div ((continuousAt_id.pow 2).mul
        continuousAt_const) (mul_ne_zero (pow_ne_zero 2 (hxne x hx)) hw0)))).continuousWithinAt
    · intro x hx w hw
      have hw0 : w ≠ 0 := fun h => by rw [h, mem_sphere_zero_iff_norm, norm_zero] at hw; linarith
      unfold H1m
      exact ((differentiableAt_perronKerS4 θ L P hw0).continuousAt.mul
        (continuousAt_const.sub (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_ne_zero (pow_ne_zero 2 (hxne x hx)) hw0)))).continuousWithinAt
    · intro x hx w hw
      have hw1 := mem_sphere_zero_iff_norm.mp hw
      have hx1 := hxsph x hx
      rw [norm_mul]
      refine mul_le_mul (hKc' w hw1) ?_ (norm_nonneg _) (by positivity)
      unfold H1m
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_div, norm_div, norm_one, norm_pow, norm_mul, norm_pow, hx1, hw1]
  have hcont2 : ContinuousOn (fun x => x ^ i * ((q : ℂ) ^ (1 + x) * M x))
      (Metric.sphere 0 |r₁|) := by
    rw [abs_of_pos hr₁]
    have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    exact ((continuous_pow i).continuousOn).mul
      ((((continuous_const.add continuous_id).const_cpow (Or.inl hq0')).continuousOn).mul hMcont)
  rw [← hmain, ← resCirc_sub hr₁.le (by rwa [abs_of_pos hr₁] at hcont1)
    (by rwa [abs_of_pos hr₁] at hcont2)]
  -- the pointwise bound on |x| = r₁
  set E : ℝ := Cl * ylen θ q ^ (-(1 / 20 : ℝ)) * L ^ 4 + r₂ * (kc * L * (Kc * L ^ 2)) with hE
  have hpt : ∀ x ∈ Metric.sphere (0 : ℂ) r₁,
      ‖x ^ i * ((q : ℂ) ^ (1 + x) * calD θ P q D1c (1 + x)) -
        x ^ i * ((q : ℂ) ^ (1 + x) * M x)‖ ≤ r₁ ^ i * ((q : ℝ) * Real.exp (1 / 4) * E) := by
    intro x hx
    have hx1 := hxsph x hx
    have hxρ : ‖x‖ = 2 * (1 / (8 * L)) := by rw [hx1]
    have hV : 1 + x ∈ VSc ρ := mem_VSc_of_norm hρ (by linarith) (by rw [add_sub_cancel_left, hx1])
    have hcalD := calD_D1c_eq_lineInt hZ hθ hq hyq hP0 hρ (by linarith) hV
    have hshift := lineInt_Phi1Sc_shift hZ hθ hq hL40 hP0 hxρ
    rw [hcalD, hshift]
    have hd2 : ContinuousOn (fun w => K w * Phi1Sc q ρ (1 + x) w) (Metric.sphere 0 r₂) := by
      intro w hw
      have hw1 := mem_sphere_zero_iff_norm.mp hw
      have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw1; linarith
      have hwre : -(1 / 20) ≤ w.re := by
        have := abs_re_le_norm w; rw [hw1] at this; linarith [(abs_le.mp this).1]
      exact ((differentiableAt_perronKerS4 θ L P hw0).mul
        (differentiableAt_Phi1Sc_strip hZ hq hρ hρs hxρ hwre
          (by rw [hw1]; linarith))).continuousAt.continuousWithinAt
    have hd3 : ContinuousOn (fun w => K w * H1m x w) (Metric.sphere 0 r₂) := by
      intro w hw
      have hw1 := mem_sphere_zero_iff_norm.mp hw
      have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw1; linarith
      unfold H1m
      exact ((differentiableAt_perronKerS4 θ L P hw0).continuousAt.mul
        (continuousAt_const.sub (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_ne_zero (pow_ne_zero 2 (hxne x hx)) hw0)))).continuousWithinAt
    have hsub : resCirc (fun w => K w * Phi1Sc q ρ (1 + x) w) 0 r₂ - M x =
        resCirc (fun w => K w * Phi1Sc q ρ (1 + x) w - K w * H1m x w) 0 r₂ :=
      (resCirc_sub hr₂.le hd2 hd3).symm
    have hcirc : ‖resCirc (fun w => K w * Phi1Sc q ρ (1 + x) w - K w * H1m x w) 0 r₂‖ ≤
        r₂ * (kc * L * (Kc * L ^ 2)) := by
      refine norm_resCirc_le hr₂.le fun w hw => ?_
      have hw1 := mem_sphere_zero_iff_norm.mp hw
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hKc' w hw1) (hKcb q hq hL40 x w hxρ (by rw [hw1]))
        (norm_nonneg _) (by positivity)
    have hline := hClb q hq hL40 x hxρ
    have hdiff : ‖lineInt (fun w => K w * Phi1Sc q ρ (1 + x) w) (-(1 / 20)) +
        resCirc (fun w => K w * Phi1Sc q ρ (1 + x) w) 0 r₂ - M x‖ ≤ E := by
      rw [add_sub_assoc, hsub, hE]
      exact (norm_add_le _ _).trans (add_le_add hline hcirc)
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_pow, hx1]
    have hqx := norm_natCast_cpow_one_add_le hq0 x
    rw [hx1, show L * r₁ = 1 / 4 by rw [hr₁L]; field_simp] at hqx
    gcongr
  refine (norm_resCirc_le hr₁.le hpt).trans ?_
  -- the arithmetic
  have hr₁i : r₁ * r₁ ^ i = (4 : ℝ)⁻¹ ^ (i + 1) * (L ^ (i + 1))⁻¹ := by
    rw [hr₁L, ← pow_succ', show (1 / (4 * L)) = (4 : ℝ)⁻¹ * L⁻¹ by field_simp, mul_pow, inv_pow, inv_pow]
  have hLi : (L ^ (i + 1))⁻¹ * L ^ 2 = L ^ ((1 : ℤ) - i) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hL.ne']; congr 1; push_cast; ring
  have hLi' : (L ^ (i + 1))⁻¹ * L ^ 4 ≤ L ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [inv_mul_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have h4 : (4 : ℝ)⁻¹ ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hY0 : 0 ≤ ylen θ q ^ (-(1 / 20 : ℝ)) := Real.rpow_nonneg (ylen_nonneg θ q) _
  have hq1 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr₂L2 : r₂ * (kc * L * (Kc * L ^ 2)) = kc * Kc / 2 * L ^ 2 := by
    rw [hr₂L]; field_simp
  calc r₁ * (r₁ ^ i * ((q : ℝ) * Real.exp (1 / 4) * E))
      = (4 : ℝ)⁻¹ ^ (i + 1) * ((q : ℝ) * Real.exp (1 / 4)) *
          (Cl * ylen θ q ^ (-(1 / 20 : ℝ)) * ((L ^ (i + 1))⁻¹ * L ^ 4) +
            kc * Kc / 2 * ((L ^ (i + 1))⁻¹ * L ^ 2)) := by
        rw [← mul_assoc, hr₁i, hE, hr₂L2]; ring
    _ ≤ 1 * ((q : ℝ) * Real.exp (1 / 4)) *
          (Cl * ylen θ q ^ (-(1 / 20 : ℝ)) * L ^ (3 : ℝ) +
            kc * Kc / 2 * L ^ ((1 : ℤ) - i)) := by
        rw [hLi]
        gcongr
    _ = _ := by ring

end ZetaGap.Paper1
