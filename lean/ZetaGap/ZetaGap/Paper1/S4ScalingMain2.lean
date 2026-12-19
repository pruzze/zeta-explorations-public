/-
  ZetaGap/Paper1/S4ScalingMain2.lean -- Lemma lem:scaling of paper 1 for ν = 2 (lines 1289-1370;
  milestone M6f), `scaling_nu2`, under `ZetaRHBounds`.

  Radii: x on |x| = r₁ = 1/(4L), α, β, γ on circles of radius r₄ = 1/(8L) = ρ, w on |w| = r₂ =
  1/(2L), w' on |w'| = r₃ = 1/(4L). On |x| = r₁, (eq:D2int) (S4ScalingInt2) is decomposed by the
  w'-shift (Re w = 1), the w-shift of the term with the w'-circle, Fubini and the w-shift for
  Re w' = −1/20 across the pole w = −w' (S4ScalingMain2a, S4ScalingLines2) into four line terms
  (three O(y^{−1/20}L⁸), the residue at w = −w' O(L³)) and the double circle integral, which is
  compared with the model H₂ (`exists_norm_TBcircSc_sub_le`, O(L³)); the model gives
  qL^{3−i}Q₂^{(i)} (`scalingRes2`, M6e).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingLines2

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1


/-! ## The double circle integral -/

theorem lineInt_congr_line {f g : ℂ → ℂ} {c : ℝ} (h : ∀ t : ℝ, f (c + t * I) = g (c + t * I)) :
    lineInt f c = lineInt g c := by
  unfold lineInt; congr 1; congr 1; funext t; exact h t

/-- |H₂(x,w,w')| for |x| = a, |w| = b, |w'| = c < b. -/
theorem norm_H2m_le {x w w' : ℂ} {a b c : ℝ} (hx : ‖x‖ = a) (hw : ‖w‖ = b) (hw' : ‖w'‖ = c)
    (ha : 0 < a) (hcb : c < b) :
    ‖H2m x w w'‖ ≤ (a + c) * (b + a) ^ 2 / (a ^ 5 * b * (b - c)) := by
  have hc0 : 0 ≤ c := hw' ▸ norm_nonneg _
  have hb : 0 < b := lt_of_le_of_lt hc0 hcb
  unfold H2m
  rw [norm_neg, norm_div, norm_mul, norm_pow, norm_mul, norm_mul, norm_pow, hx, hw]
  have h1 : ‖x + w'‖ ≤ a + c := (norm_add_le _ _).trans (by rw [hx, hw'])
  have h2 : ‖w - x‖ ≤ b + a := (norm_sub_le _ _).trans (by rw [hx, hw])
  have h3 : b - c ≤ ‖w + w'‖ := by
    have := norm_sub_norm_le w (-w'); rw [norm_neg, sub_neg_eq_add, hw, hw'] at this; exact this
  have hn : ‖x + w'‖ * ‖w - x‖ ^ 2 ≤ (a + c) * (b + a) ^ 2 :=
    mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by positivity) (by positivity)
  have hbc : 0 < b - c := by linarith
  exact div_le_div₀ (by positivity) hn (by positivity) (by gcongr)

theorem continuousAt_H2m_w {x w w' : ℂ} (hx : x ≠ 0) (hw : w ≠ 0) (hww : w + w' ≠ 0) :
    ContinuousAt (fun w => H2m x w w') w := by
  have h1 : ContinuousAt (fun w => (x + w') * (w - x) ^ 2) w := by fun_prop
  have h2 : ContinuousAt (fun w => x ^ 5 * w * (w + w')) w := by fun_prop
  exact (h1.div h2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 hx) hw) hww)).neg

theorem continuousAt_H2m_w' {x w w' : ℂ} (hx : x ≠ 0) (hw : w ≠ 0) (hww : w + w' ≠ 0) :
    ContinuousAt (fun w' => H2m x w w') w' := by
  have h1 : ContinuousAt (fun w' => (x + w') * (w - x) ^ 2) w' := by fun_prop
  have h2 : ContinuousAt (fun w' => x ^ 5 * w * (w + w')) w' := by fun_prop
  exact (h1.div h2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 hx) hw) hww)).neg

theorem continuousAt_H2m_x {x w w' : ℂ} (hx : x ≠ 0) (hw : w ≠ 0) (hww : w + w' ≠ 0) :
    ContinuousAt (fun x => H2m x w w') x := by
  have h1 : ContinuousAt (fun x => (x + w') * (w - x) ^ 2) x := by fun_prop
  have h2 : ContinuousAt (fun x => x ^ 5 * w * (w + w')) x := by fun_prop
  exact (h1.div h2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 hx) hw) hww)).neg

/-- **The double circle integral against the model** (lines 1347-1357, ν = 2): on |x| = 2ρ,
    |(2πi)⁻²∮_{|w|=4ρ}∮_{|w'|=2ρ} K(w)K(w')(Φ₂ − H₂)| ≤ C L³. -/
theorem exists_norm_TBcircSc_sub_le (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ)
    {P : Polynomial ℝ} : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ x : ℂ,
      ‖x‖ = 2 * (1 / (8 * Lq q)) →
      ‖resCirc (fun w => perronKerS4 θ (Lq q) P w * resCirc (fun w' => perronKerS4 θ (Lq q) P w' *
          Phi2Sc q (1 / (8 * Lq q)) (1 + x) w w') 0 (2 * (1 / (8 * Lq q)))) 0
          (4 * (1 / (8 * Lq q))) -
        resCirc (fun w => resCirc (fun w' => perronKerS4 θ (Lq q) P w *
          perronKerS4 θ (Lq q) P w' * H2m x w w') 0 (2 * (1 / (8 * Lq q)))) 0
          (4 * (1 / (8 * Lq q)))‖ ≤ C * Lq q ^ 3 := by
  obtain ⟨K2, hK2, hK2b⟩ := exists_norm_Phi2Sc_sub_H2m_le hZ
  have hk2 := kcircmSc_nonneg hθ (by norm_num : (0 : ℝ) < 2) P
  have hk4 := kcircmSc_nonneg hθ (by norm_num : (0 : ℝ) < 4) P
  refine ⟨kcircmSc θ P 2 * kcircmSc θ P 4 * K2 / 8, by positivity,
    fun q hq hL40 x hx => ?_⟩
  set L := Lq q with hLdef
  have hL : 0 < L := by linarith
  set ρ := 1 / (8 * L) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρs : ρ ≤ 1 / 320 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set K : ℂ → ℂ := perronKerS4 θ L P with hK
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
  have hKw : ∀ w : ℂ, ‖w‖ = 4 * ρ → ‖K w‖ ≤ kcircmSc θ P 2 * L := fun w hw =>
    norm_perronKerS4_circlem_le hθ hL (by norm_num) P (by rw [hw, hρdef]; field_simp; ring)
  have hKw' : ∀ w' : ℂ, ‖w'‖ = 2 * ρ → ‖K w'‖ ≤ kcircmSc θ P 4 * L := fun w hw =>
    norm_perronKerS4_circlem_le hθ hL (by norm_num) P (by rw [hw, hρdef]; field_simp; ring)
  have sph : ∀ {r : ℝ} {z : ℂ}, z ∈ Metric.sphere (0 : ℂ) r → ‖z‖ = r := fun h =>
    mem_sphere_zero_iff_norm.mp h
  have ne0 : ∀ {r : ℝ} {z : ℂ}, 0 < r → ‖z‖ = r → z ≠ 0 := fun hr h hz => by
    rw [hz, norm_zero] at h; linarith
  have hsum : ∀ w w' : ℂ, ‖w‖ = 4 * ρ → ‖w'‖ = 2 * ρ → w + w' ≠ 0 := by
    intro w w' hw hw' h
    rw [show w = -w' by linear_combination h, norm_neg, hw'] at hw; linarith
  -- inner identity and bound, for w on |w| = 4ρ
  have hinner : ∀ w : ℂ, ‖w‖ = 4 * ρ →
      ‖K w * resCirc (fun w' => K w' * Phi2Sc q ρ (1 + x) w w') 0 (2 * ρ) -
        resCirc (fun w' => K w * K w' * H2m x w w') 0 (2 * ρ)‖ ≤
        2 * ρ * (kcircmSc θ P 2 * L * (kcircmSc θ P 4 * L * (K2 * L ^ 3))) := by
    intro w hw
    have hw0 := ne0 (by positivity) hw
    have hwre : -(1 / 16) ≤ w.re := by
      have := abs_re_le_norm w; rw [hw] at this; linarith [(abs_le.mp this).1]
    have c1 : ContinuousOn (fun w' => K w * (K w' * Phi2Sc q ρ (1 + x) w w'))
        (Metric.sphere 0 (2 * ρ)) := by
      intro w' hw'
      have hn := sph hw'
      have hw'0 := ne0 (by positivity) hn
      have hw're : -(1 / 16) ≤ w'.re := by
        have := abs_re_le_norm w'; rw [hn] at this; linarith [(abs_le.mp this).1]
      exact (continuousAt_const.mul ((differentiableAt_perronKerS4 θ L P hw'0).continuousAt.mul
        ((differentiableAt_Psi2Sc_strip_w' hZ hq hρ hρs hx hwre (by rw [hw]; linarith)
          hw're).continuousAt.div (continuousAt_const.add continuousAt_id)
          (hsum w w' hw hn)))).continuousWithinAt
    have c2 : ContinuousOn (fun w' => K w * K w' * H2m x w w') (Metric.sphere 0 (2 * ρ)) := by
      intro w' hw'
      have hn := sph hw'
      exact ((continuousAt_const.mul (differentiableAt_perronKerS4 θ L P
        (ne0 (by positivity) hn)).continuousAt).mul
        (continuousAt_H2m_w' hx0 hw0 (hsum w w' hw hn))).continuousWithinAt
    rw [← resCirc_const_mul, ← resCirc_sub (by positivity) c1 c2]
    refine norm_resCirc_le (by positivity) fun w' hw' => ?_
    have hn := sph hw'
    rw [show K w * (K w' * Phi2Sc q ρ (1 + x) w w') - K w * K w' * H2m x w w' =
      K w * (K w' * (Phi2Sc q ρ (1 + x) w w' - H2m x w w')) by ring, norm_mul, norm_mul]
    exact mul_le_mul (hKw w hw) (mul_le_mul (hKw' w' hn) (hK2b q hq hL40 x w w' hx hw hn)
      (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  -- continuity in w of the two outer integrands
  have c3 : ContinuousOn (fun w => K w * resCirc (fun w' => K w' * Phi2Sc q ρ (1 + x) w w') 0
      (2 * ρ)) (Metric.sphere 0 (4 * ρ)) := by
    intro w hw
    have hn := sph hw
    have hwre : -(1 / 20) ≤ w.re := by
      have := abs_re_le_norm w; rw [hn] at this; linarith [(abs_le.mp this).1]
    exact ((differentiableAt_perronKerS4 θ L P (ne0 (by positivity) hn)).mul
      (differentiableAt_GBSc hZ hθ hq hL40 P hx hwre (by rw [hn]; linarith))).continuousAt.continuousWithinAt
  set Hb : ℝ := (2 * ρ + 2 * ρ) * (4 * ρ + 2 * ρ) ^ 2 / ((2 * ρ) ^ 5 * (4 * ρ) * (4 * ρ - 2 * ρ))
  have hH : ∀ w w' : ℂ, ‖w‖ = 4 * ρ → ‖w'‖ = 2 * ρ → ‖H2m x w w'‖ ≤ Hb := fun w w' hw hw' =>
    norm_H2m_le hx hw hw' (by positivity) (by linarith)
  have c4 : ContinuousOn (fun w => resCirc (fun w' => K w * K w' * H2m x w w') 0 (2 * ρ))
      (Metric.sphere 0 (4 * ρ)) := by
    unfold resCirc
    refine continuousOn_const.mul (continuousOn_circleIntegral_paramSc (by positivity)
      (F := fun w w' => K w * K w' * H2m x w w')
      (B := kcircmSc θ P 2 * L * (kcircmSc θ P 4 * L) * Hb) ?_ ?_ ?_)
    · intro w' hw' w hw
      exact (((differentiableAt_perronKerS4 θ L P (ne0 (by positivity) (sph hw))).continuousAt.mul
        continuousAt_const).mul (continuousAt_H2m_w hx0 (ne0 (by positivity) (sph hw))
        (hsum w w' (sph hw) (sph hw')))).continuousWithinAt
    · intro w hw w' hw'
      exact ((continuousAt_const.mul (differentiableAt_perronKerS4 θ L P
        (ne0 (by positivity) (sph hw'))).continuousAt).mul (continuousAt_H2m_w' hx0
        (ne0 (by positivity) (sph hw)) (hsum w w' (sph hw) (sph hw')))).continuousWithinAt
    · intro w hw w' hw'
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hKw w (sph hw)) (hKw' w' (sph hw')) (norm_nonneg _)
        (by positivity)) (hH w w' (sph hw) (sph hw')) (norm_nonneg _) (by positivity)
  rw [← resCirc_sub (by positivity) c3 c4]
  refine (norm_resCirc_le (by positivity) fun w hw => hinner w (sph hw)).trans (le_of_eq ?_)
  rw [hρdef]; field_simp; ring

/-! ## Assembly of Lemma lem:scaling for ν = 2 -/

theorem norm_add5_le (a b c d e : ℂ) : ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_add_le (a + b + c + d) e
  have h2 := norm_add_le (a + b + c) d
  have h3 := norm_add_le (a + b) c
  have h4 := norm_add_le a b
  linarith

/-- **Lemma lem:scaling, ν = 2** (lines 1289-1295 and 1297-1370), under RH (`ZetaRHBounds`),
    for θ > 0 and P(0) = 0: for every i there are C₁, C₂, C₃ (depending on θ, P, i) such that
    for every prime q with L ≥ 40 and 2 ≤ y < q and every 0 < r < 1/2,
      |Res_{s=1}[(s−1)^i q^s 𝒟₂(s)] − qL^{3−i}Q₂^{(i)}(θ,P)| ≤ C₁ q L^{2−i} + C₂ q y^{−1/20} L^{C₃}.
    (C₃ = 7.) -/
theorem scaling_nu2 (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (i : ℕ) : ∃ C₁ C₂ C₃ : ℝ, ∀ q : ℕ, q.Prime → 40 ≤ Lq q →
      2 ≤ ylen θ q → ylen θ q < q → ∀ r : ℝ, 0 < r → r < 1 / 2 →
      ‖resCirc (fun s => (s - 1) ^ i * ((q : ℂ) ^ s * calD θ P q (D2c θ P q) s)) 1 r -
          (((q : ℝ) * Lq q ^ ((3 : ℤ) - i) * Q2 θ P i : ℝ) : ℂ)‖ ≤
        C₁ * q * Lq q ^ ((2 : ℤ) - i) + C₂ * q * ylen θ q ^ (-(1 / 20 : ℝ)) * Lq q ^ C₃ := by
  obtain ⟨Ce, hCe, hCeb⟩ := exists_norm_TBcircSc_sub_le hZ hθ (P := P)
  obtain ⟨Cl, hCl, hClb⟩ := exists_norm_lines2Sc_le hZ hθ hP0
  have hk2 := kcircmSc_nonneg hθ (by norm_num : (0 : ℝ) < 2) P
  have hk4 := kcircmSc_nonneg hθ (by norm_num : (0 : ℝ) < 4) P
  refine ⟨Real.exp (1 / 4) * (Cl + Ce), Real.exp (1 / 4) * (3 * Cl), 7,
    fun q hq hL40 hy2 hyq r hr hr2 => ?_⟩
  set L := Lq q with hLdef
  have hL : 0 < L := by linarith
  have hq0 : 0 < q := hq.pos
  set ρ := 1 / (8 * L) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρs : ρ ≤ 1 / 320 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set r₁ := 2 * ρ with hr₁def
  have hr₁ : 0 < r₁ := by positivity
  have hr₁L : r₁ = 1 / (4 * L) := by rw [hr₁def, hρdef]; field_simp; ring
  set K : ℂ → ℂ := perronKerS4 θ L P with hK
  set Mo : ℂ → ℂ := fun x => resCirc (fun w => resCirc (fun w' => K w * K w' * H2m x w w') 0
    (2 * ρ)) 0 (4 * ρ) with hMo
  rw [resCirc_calD_eq hZ (fun l k' s hs hs1 => differentiableAt_D2c hZ θ P q l k' hs hs1) i hr
    hr2 hr₁ (by linarith)]
  have hmain : resCirc (fun x => x ^ i * ((q : ℂ) ^ (1 + x) * Mo x)) 0 r₁ =
      (((q : ℝ) * L ^ ((3 : ℤ) - i) * Q2 θ P i : ℝ) : ℂ) := by
    have h := scalingRes2 hθ hL hr₁ (by positivity : (0 : ℝ) < 2 * ρ)
      (by linarith : 2 * ρ < 4 * ρ) P i
    have e : (fun x => x ^ i * ((q : ℂ) ^ (1 + x) * Mo x)) =
        fun x => (q : ℂ) * (x ^ i * Complex.exp ((L : ℂ) * x) *
          resCirc (fun w => resCirc (fun w' =>
            perronKerS4 θ L P w * perronKerS4 θ L P w' * H2m x w w') 0 (2 * ρ)) 0 (4 * ρ)) := by
      funext x; rw [natCast_cpow_one_add hq0]; simp only [hMo, hK]; ring
    rw [e, resCirc_const_mul, h]
    push_cast; ring
  have sph : ∀ {r : ℝ} {z : ℂ}, z ∈ Metric.sphere (0 : ℂ) r → ‖z‖ = r := fun h =>
    mem_sphere_zero_iff_norm.mp h
  have ne0 : ∀ {r : ℝ} {z : ℂ}, 0 < r → ‖z‖ = r → z ≠ 0 := fun hr h hz => by
    rw [hz, norm_zero] at h; linarith
  have hsum : ∀ w w' : ℂ, ‖w‖ = 4 * ρ → ‖w'‖ = 2 * ρ → w + w' ≠ 0 := by
    intro w w' hw hw' h
    rw [show w = -w' by linear_combination h, norm_neg, hw'] at hw; linarith
  have hKw : ∀ w : ℂ, ‖w‖ = 4 * ρ → ‖K w‖ ≤ kcircmSc θ P 2 * L := fun w hw =>
    norm_perronKerS4_circlem_le hθ hL (by norm_num) P (by rw [hw, hρdef]; field_simp; ring)
  have hKw' : ∀ w' : ℂ, ‖w'‖ = 2 * ρ → ‖K w'‖ ≤ kcircmSc θ P 4 * L := fun w hw =>
    norm_perronKerS4_circlem_le hθ hL (by norm_num) P (by rw [hw, hρdef]; field_simp; ring)
  set Hb : ℝ := (2 * ρ + 2 * ρ) * (4 * ρ + 2 * ρ) ^ 2 /
    ((2 * ρ) ^ 5 * (4 * ρ) * (4 * ρ - 2 * ρ))
  set BB : ℝ := kcircmSc θ P 2 * L * (kcircmSc θ P 4 * L) * Hb
  have hbd : ∀ x w w' : ℂ, ‖x‖ = r₁ → ‖w‖ = 4 * ρ → ‖w'‖ = 2 * ρ →
      ‖K w * K w' * H2m x w w'‖ ≤ BB := by
    intro x w w' hx hw hw'
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hKw w hw) (hKw' w' hw') (norm_nonneg _) (by positivity))
      (norm_H2m_le hx hw hw' hr₁ (by linarith)) (norm_nonneg _) (by positivity)
  -- continuity of the model on the circle |x| = r₁
  have hMcont : ContinuousOn Mo (Metric.sphere 0 r₁) := by
    simp only [hMo]
    unfold resCirc
    refine continuousOn_const.mul (continuousOn_circleIntegral_paramSc (by positivity)
      (F := fun x w => (2 * ↑Real.pi * I)⁻¹ * ∮ w' in C(0, 2 * ρ), K w * K w' * H2m x w w')
      (B := ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * (2 * Real.pi * (2 * ρ) * BB)) ?_ ?_ ?_)
    · intro w hw
      refine continuousOn_const.mul (continuousOn_circleIntegral_paramSc (by positivity)
        (F := fun x w' => K w * K w' * H2m x w w') (B := BB) ?_ ?_ ?_)
      · intro w' hw' x hx
        exact (continuousAt_const.mul (continuousAt_H2m_x (ne0 hr₁ (sph hx))
          (ne0 (by positivity) (sph hw)) (hsum w w' (sph hw) (sph hw')))).continuousWithinAt
      · intro x hx w' hw'
        exact ((continuousAt_const.mul (differentiableAt_perronKerS4 θ L P
          (ne0 (by positivity) (sph hw'))).continuousAt).mul (continuousAt_H2m_w'
          (ne0 hr₁ (sph hx)) (ne0 (by positivity) (sph hw))
          (hsum w w' (sph hw) (sph hw')))).continuousWithinAt
      · intro x hx w' hw'; exact hbd x w w' (sph hx) (sph hw) (sph hw')
    · intro x hx
      refine continuousOn_const.mul (continuousOn_circleIntegral_paramSc (by positivity)
        (F := fun w w' => K w * K w' * H2m x w w') (B := BB) ?_ ?_ ?_)
      · intro w' hw' w hw
        exact (((differentiableAt_perronKerS4 θ L P (ne0 (by positivity) (sph hw))).continuousAt.mul
          continuousAt_const).mul (continuousAt_H2m_w (ne0 hr₁ (sph hx))
          (ne0 (by positivity) (sph hw)) (hsum w w' (sph hw) (sph hw')))).continuousWithinAt
      · intro w hw w' hw'
        exact ((continuousAt_const.mul (differentiableAt_perronKerS4 θ L P
          (ne0 (by positivity) (sph hw'))).continuousAt).mul (continuousAt_H2m_w'
          (ne0 hr₁ (sph hx)) (ne0 (by positivity) (sph hw))
          (hsum w w' (sph hw) (sph hw')))).continuousWithinAt
      · intro w hw w' hw'; exact hbd x w w' (sph hx) (sph hw) (sph hw')
    · intro x hx w hw
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact circleIntegral.norm_integral_le_of_norm_le_const (by positivity)
        fun w' hw' => hbd x w w' (sph hx) (sph hw) (sph hw')
  have hcont1 : ContinuousOn (fun x => x ^ i * ((q : ℂ) ^ (1 + x) *
      calD θ P q (D2c θ P q) (1 + x))) (Metric.sphere 0 r₁) := by
    intro x hx
    have hx1 : 1 + x ≠ 1 := by simpa using ne0 hr₁ (sph hx)
    have hre : 1 / 2 < (1 + x).re := by
      have := abs_re_le_norm x; rw [sph hx] at this; simp; linarith [(abs_le.mp this).1]
    have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    exact (((continuous_pow i).continuousAt).mul
      (((continuous_const.add continuous_id).const_cpow (Or.inl hq0')).continuousAt.mul
        ((differentiableAt_calD_of fun l k' => differentiableAt_D2c hZ θ P q l k' hre
          hx1).continuousAt.comp (continuous_const.add continuous_id).continuousAt))).continuousWithinAt
  have hcont2 : ContinuousOn (fun x => x ^ i * ((q : ℂ) ^ (1 + x) * Mo x))
      (Metric.sphere 0 r₁) := by
    have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    exact ((continuous_pow i).continuousOn).mul
      ((((continuous_const.add continuous_id).const_cpow (Or.inl hq0')).continuousOn).mul hMcont)
  rw [← hmain, ← resCirc_sub hr₁.le hcont1 hcont2]
  -- the pointwise bound
  set Y := ylen θ q ^ (-(1 / 20 : ℝ)) with hYdef
  set E : ℝ := 3 * (Cl * Y * L ^ 8) + Cl * L ^ 3 + Ce * L ^ 3 with hE
  have hpt : ∀ x ∈ Metric.sphere (0 : ℂ) r₁,
      ‖x ^ i * ((q : ℂ) ^ (1 + x) * calD θ P q (D2c θ P q) (1 + x)) -
        x ^ i * ((q : ℂ) ^ (1 + x) * Mo x)‖ ≤ r₁ ^ i * ((q : ℝ) * Real.exp (1 / 4) * E) := by
    intro x hx
    have hx1 := sph hx
    have hxρ : ‖x‖ = 2 * (1 / (8 * L)) := by rw [hx1]
    have hV : 1 + x ∈ VSc ρ := mem_VSc_of_norm hρ (by linarith) (by rw [add_sub_cancel_left, hx1])
    have hcalD := calD_D2c_eq_lineInt hZ hθ hq hyq hP0 hρ (by linarith) hV
    obtain ⟨b1, b2, b3, b4⟩ := hClb q hq hL40 x hxρ
    -- the decomposition of the double integral
    have h1 : lineInt (fun w => K w * lineInt (fun w' => K w' * Phi2Sc q ρ (1 + x) w w') 1) 1 =
        lineInt (fun w => K w * lineInt (fun w' => K w' * Phi2Sc q ρ (1 + x) w w') (-(1 / 20)) +
          K w * resCirc (fun w' => K w' * Phi2Sc q ρ (1 + x) w w') 0 (2 * ρ)) 1 := by
      refine lineInt_congr_line fun t => ?_
      rw [lineInt_Phi2Sc_shift_w' hZ hθ hq hL40 hP0 hxρ (by simp), mul_add]
    rw [lineInt_addSc
      (f := fun w => K w * lineInt (fun w' => K w' * Phi2Sc q ρ (1 + x) w w') (-(1 / 20)))
      (g := fun w => K w * resCirc (fun w' => K w' * Phi2Sc q ρ (1 + x) w w') 0 (2 * ρ))
      (c := 1) (integrable_TASc hZ hθ hq hL40 hP0 hxρ)
      (integrable_TBSc hZ hθ hq hL40 hP0 hxρ)] at h1
    rw [lineInt_TASc_swap hZ hθ hq hL40 hP0 hxρ, lineInt_GBSc_shift hZ hθ hq hL40 hP0 hxρ] at h1
    have h2 : lineInt (fun w' => K w' * lineInt (fun w => K w * Phi2Sc q ρ (1 + x) w w') 1)
        (-(1 / 20)) =
        lineInt (fun w' => K w' * lineInt (fun w => K w * Phi2Sc q ρ (1 + x) w w') (-(1 / 20)) +
          K w' * resCirc (fun w => K w * Phi2Sc q ρ (1 + x) w w') 0 (4 * ρ) +
          K w' * (K (-w') * Psi2Sc q ρ (1 + x) (-w') w')) (-(1 / 20)) := by
      refine lineInt_congr_line fun t => ?_
      rw [lineInt_Phi2Sc_shift_w_pole hZ hθ hq hL40 hP0 hxρ (by simp)]
      ring
    rw [lineInt_addSc
      (f := fun w' => K w' * lineInt (fun w => K w * Phi2Sc q ρ (1 + x) w w') (-(1 / 20)) +
        K w' * resCirc (fun w => K w * Phi2Sc q ρ (1 + x) w w') 0 (4 * ρ))
      (g := fun w' => K w' * (K (-w') * Psi2Sc q ρ (1 + x) (-w') w')) (c := -(1 / 20))
      ((integrable_TAaSc hZ hθ hq hL40 hP0 hxρ).add
      (integrable_TAbSc hZ hθ hq hL40 hP0 hxρ)) (integrable_TAcSc hZ hθ hq hL40 hP0 hxρ),
      lineInt_addSc
      (f := fun w' => K w' * lineInt (fun w => K w * Phi2Sc q ρ (1 + x) w w') (-(1 / 20)))
      (g := fun w' => K w' * resCirc (fun w => K w * Phi2Sc q ρ (1 + x) w w') 0 (4 * ρ))
      (c := -(1 / 20)) (integrable_TAaSc hZ hθ hq hL40 hP0 hxρ)
      (integrable_TAbSc hZ hθ hq hL40 hP0 hxρ)] at h2
    rw [hcalD, h1, h2]
    set Bc := resCirc (fun w => K w * resCirc (fun w' => K w' * Phi2Sc q ρ (1 + x) w w') 0
      (2 * ρ)) 0 (4 * ρ)
    have hBc := hCeb q hq hL40 x hxρ
    have hdiff : ‖lineInt (fun w' => K w' * lineInt (fun w => K w * Phi2Sc q ρ (1 + x) w w')
          (-(1 / 20))) (-(1 / 20)) +
        lineInt (fun w' => K w' * resCirc (fun w => K w * Phi2Sc q ρ (1 + x) w w') 0 (4 * ρ))
          (-(1 / 20)) +
        lineInt (fun w' => K w' * (K (-w') * Psi2Sc q ρ (1 + x) (-w') w')) (-(1 / 20)) +
        (lineInt (fun w => K w * resCirc (fun w' => K w' * Phi2Sc q ρ (1 + x) w w') 0 (2 * ρ))
          (-(1 / 20)) + Bc) - Mo x‖ ≤ E := by
      rw [show ∀ a b c d e f : ℂ, a + b + c + (d + e) - f = a + b + c + d + (e - f) by
        intros; ring]
      refine (norm_add5_le _ _ _ _ _).trans ?_
      rw [hE]
      linarith
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_pow, hx1]
    have hqx := norm_natCast_cpow_one_add_le hq0 x
    rw [hx1, show L * r₁ = 1 / 4 by rw [hr₁L]; field_simp] at hqx
    gcongr
  refine (norm_resCirc_le hr₁.le hpt).trans ?_
  have hr₁i : r₁ * r₁ ^ i = (4 : ℝ)⁻¹ ^ (i + 1) * (L ^ (i + 1))⁻¹ := by
    rw [hr₁L, ← pow_succ', show (1 / (4 * L)) = (4 : ℝ)⁻¹ * L⁻¹ by field_simp, mul_pow,
      inv_pow, inv_pow]
  have hLi : (L ^ (i + 1))⁻¹ * L ^ 3 = L ^ ((2 : ℤ) - i) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hL.ne']; congr 1; push_cast; ring
  have hLi' : (L ^ (i + 1))⁻¹ * L ^ 8 ≤ L ^ (7 : ℝ) := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [inv_mul_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have h4 : (4 : ℝ)⁻¹ ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (ylen_nonneg θ q) _
  calc r₁ * (r₁ ^ i * ((q : ℝ) * Real.exp (1 / 4) * E))
      = (4 : ℝ)⁻¹ ^ (i + 1) * ((q : ℝ) * Real.exp (1 / 4)) *
          (3 * Cl * Y * ((L ^ (i + 1))⁻¹ * L ^ 8) + (Cl + Ce) * ((L ^ (i + 1))⁻¹ * L ^ 3)) := by
        rw [← mul_assoc, hr₁i, hE]; ring
    _ ≤ 1 * ((q : ℝ) * Real.exp (1 / 4)) *
          (3 * Cl * Y * L ^ (7 : ℝ) + (Cl + Ce) * L ^ ((2 : ℤ) - i)) := by
        rw [hLi]
        gcongr
    _ = _ := by ring


end ZetaGap.Paper1
