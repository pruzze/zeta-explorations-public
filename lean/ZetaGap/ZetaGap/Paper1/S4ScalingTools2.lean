/-
  ZetaGap/Paper1/S4ScalingTools2.lean -- tools for the ν = 2 contour argument of Lemma
  lem:scaling of paper 1 (milestone M6f; Opus helper, statements fixed by the prover):
  joint continuity from holomorphy in one variable (`continuousAt_uncurry_of_holoSc`), Fubini
  for two line integrals (`lineInt_lineInt_swapSc`), `lineInt_addSc`, and the bound of the
  integrand at the diagonal w = −w' (`exists_norm_Y2A2Sc_diag_le`, lines 1331-1346: ≪ L²).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingInt1

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Generic tools for the ν = 2 contour argument of Lemma lem:scaling -/

/-- Joint continuity from holomorphy in the first variable with a uniform bound and continuity in
    the second variable at the centre (the Lipschitz bound in the first variable is uniform by
    Cauchy's estimate). -/
theorem continuousAt_uncurry_of_holoSc {f : ℂ → ℂ → ℂ} {a b : ℂ} {R M : ℝ} (hR : 0 < R)
    (hd : ∀ w' ∈ Metric.ball b R, DifferentiableOn ℂ (fun w => f w w') (Metric.ball a R))
    (hb : ∀ w' ∈ Metric.ball b R, ∀ w ∈ Metric.ball a R, ‖f w w'‖ ≤ M)
    (hc : ContinuousAt (fun w' => f a w') b) :
    ContinuousAt (fun p : ℂ × ℂ => f p.1 p.2) (a, b) := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (a, b),
      ‖f p.1 p.2 - f a b‖ ≤ 2 * M / R * ‖p.1 - a‖ + ‖f a p.2 - f a b‖ := by
    have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (a, b), p.1 ∈ Metric.closedBall a (R / 2) :=
      continuousAt_fst.preimage_mem_nhds (Metric.closedBall_mem_nhds a (by positivity))
    have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (a, b), p.2 ∈ Metric.ball b R :=
      continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds b hR)
    filter_upwards [h1, h2] with p hp1 hp2
    have hL := norm_sub_le_of_boundedSc hR (hd p.2 hp2) (hb p.2 hp2) (z := p.1)
      (by rwa [Metric.mem_closedBall, dist_eq_norm] at hp1)
    calc ‖f p.1 p.2 - f a b‖ = ‖(f p.1 p.2 - f a p.2) + (f a p.2 - f a b)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖f p.1 p.2 - f a p.2‖ + ‖f a p.2 - f a b‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev ?_
  have hA : Tendsto (fun p : ℂ × ℂ => 2 * M / R * ‖p.1 - a‖) (𝓝 (a, b))
      (𝓝 (2 * M / R * ‖a - a‖)) :=
    tendsto_const_nhds.mul ((continuous_fst.sub continuous_const).norm.tendsto (a, b))
  have hB : Tendsto (fun p : ℂ × ℂ => ‖f a p.2 - f a b‖) (𝓝 (a, b))
      (𝓝 ‖f a b - f a b‖) :=
    ((hc.comp (f := Prod.snd) continuousAt_snd).tendsto.sub_const _).norm
  simpa using hA.add hB

/-- Fubini for two vertical line integrals with a product majorant. -/
theorem lineInt_lineInt_swapSc {F : ℂ → ℂ → ℂ} {c c' : ℝ} {g h : ℝ → ℝ} (hg : Integrable g)
    (hh : Integrable h)
    (hcont : Continuous (fun p : ℝ × ℝ => F ((c : ℂ) + p.1 * I) ((c' : ℂ) + p.2 * I)))
    (hb : ∀ t t' : ℝ, ‖F ((c : ℂ) + t * I) ((c' : ℂ) + t' * I)‖ ≤ g t * h t') :
    lineInt (fun w => lineInt (fun w' => F w w') c') c =
      lineInt (fun w' => lineInt (fun w => F w w') c) c' := by
  unfold lineInt
  rw [integral_const_mul, integral_const_mul]
  congr 2
  have hint : Integrable (Function.uncurry
      fun t t' : ℝ => F ((c : ℂ) + t * I) ((c' : ℂ) + t' * I)) (volume.prod volume) := by
    refine Integrable.mono' (hg.mul_prod hh) hcont.aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => hb p.1 p.2
  exact integral_integral_swap hint

/-- Additivity of `lineInt` for integrable integrands. -/
theorem lineInt_addSc {f g : ℂ → ℂ} {c : ℝ} (hf : Integrable (fun t : ℝ => f (c + t * I)))
    (hg : Integrable (fun t : ℝ => g (c + t * I))) :
    lineInt (fun w => f w + g w) c = lineInt f c + lineInt g c := by
  unfold lineInt
  rw [integral_add hf hg, mul_add]

/-! ## The integrand at the diagonal w = −w' -/

/-- **The integrand at the diagonal w = −w'** (lines 1331-1346): with ρ = 1/(8L), |x| = 2ρ,
    Re w' = −1/20 and α, β, γ on the circle of radius ρ, the factors of (w+w')Z^{(2)}A^{(2)} at
    w = −w' are: ζ(1+x+α), ζ(1+x+β), ζ(1+x+γ) ≪ 1/|x+η| ≤ 8L; 1/ζ(1+x) ≪ |x| ≪ 1/L;
    ζ(1−w'−x), ζ(1−w'), 1/ζ(1−w'+η) bounded (real parts ≥ 1 + 1/40); (w+w')ζ(1+w+w') = 1;
    1/ζ(1+x+w') ≪ (|Im w'|+4)^{1/16} (lem:zetaRH); A^{(2)} bounded. Hence ≪ L². -/
theorem exists_norm_Y2A2Sc_diag_le (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ q : ℕ, q.Prime → 40 ≤ Lq q → ∀ x w' α β γ : ℂ, ‖x‖ = 2 * (1 / (8 * Lq q)) →
      w'.re = -(1 / 20) → ‖α‖ = 1 / (8 * Lq q) → ‖β‖ = 1 / (8 * Lq q) →
      ‖γ‖ = 1 / (8 * Lq q) →
      ‖Y2tSc x (-w') w' α β γ * A2Eu q (1 + x) (-w') w' α β γ‖ ≤
        C * Lq q ^ 2 * (|w'.im| + 4) ^ (1 / 16 : ℝ) := by
  obtain ⟨C1, hC1, h1⟩ := exists_norm_zeta_near_one_le
  obtain ⟨C2, hC2, h2⟩ := exists_norm_zetaInvReg_near_one_le hZ
  obtain ⟨C3, hC3, h3⟩ := exists_norm_zeta_le_of_one_add_le_re (by norm_num : (0 : ℝ) < 1 / 40)
  obtain ⟨C4, hC4, h4⟩ := exists_norm_zetaInvReg_le hZ
  obtain ⟨B, hB⟩ := exists_norm_A2Eu_le
  set B' := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  refine ⟨128 * C1 ^ 3 * C2 * C3 ^ 5 * C4 * B', by positivity, ?_⟩
  intro q hq hL x w' α β γ hx hw' hα hβ hγ
  set L := Lq q with hLdef
  set ρ := 1 / (8 * L) with hρ
  have hLpos : 0 < L := by linarith
  have hρpos : 0 < ρ := by positivity
  have hρle : ρ ≤ 1 / 320 := by
    rw [hρ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hxre : |x.re| ≤ 1 / 160 := by have := abs_re_le_norm x; linarith
  have hxim : |x.im| ≤ 1 := by have := abs_im_le_norm x; linarith
  -- the three ζ(1+x+η)
  have hζη : ∀ η : ℂ, ‖η‖ = ρ → ‖riemannZeta (1 + x + η)‖ ≤ C1 * (8 * L) := by
    intro η hη
    have hlow : ρ ≤ ‖x + η‖ := by
      have := norm_sub_le (x + η) η
      rw [add_sub_cancel_right] at this
      linarith
    have hup : ‖x + η‖ ≤ 1 / 40 := by
      have := norm_add_le x η; linarith
    have hne : x + η ≠ 0 := norm_pos_iff.1 (hρpos.trans_le hlow)
    rw [add_assoc]
    calc ‖riemannZeta (1 + (x + η))‖ ≤ C1 / ‖x + η‖ := h1 _ hne hup
      _ ≤ C1 / ρ := div_le_div_of_nonneg_left hC1 hρpos hlow
      _ = C1 * (8 * L) := by rw [hρ]; field_simp
  have ea := hζη α hα
  have eb := hζη β hβ
  have ec := hζη γ hγ
  -- 1/ζ(1+x)
  have ex : ‖zetaInvReg (1 + x)‖ ≤ C2 * (2 * ρ) := by
    rw [← hx]; exact h2 x (by linarith)
  -- ζ(1−w'−x), ζ(1−w')
  have ed : ‖riemannZeta (1 + -w' - x)‖ ≤ C3 :=
    (h3 _ (by simp only [sub_re, add_re, one_re, neg_re]; linarith [le_abs_self x.re])).1
  have ee : ‖riemannZeta (1 + -w')‖ ≤ C3 :=
    (h3 _ (by simp only [add_re, one_re, neg_re]; linarith)).1
  -- (w+w')ζ(1+w+w') = 1 at w = −w'
  have ef : zetaReg (1 + -w' + w') = 1 := by
    rw [neg_add_cancel_right, zetaReg_one]
  -- 1/ζ(1+x+w')
  have eg : ‖zetaInvReg (1 + x + w')‖ ≤ C4 * (|w'.im| + 4) ^ (1 / 16 : ℝ) := by
    refine (h4 _ (by simp only [add_re, one_re]; linarith [neg_abs_le x.re])).trans ?_
    gcongr ?_ * ?_
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    simp only [add_im, one_im, zero_add]
    linarith [abs_add_le x.im w'.im]
  -- 1/ζ(1−w'+η)
  have hinvη : ∀ η : ℂ, ‖η‖ = ρ → ‖zetaInvReg (1 + -w' + η)‖ ≤ C3 := by
    intro η hη
    have := abs_re_le_norm η
    exact (h3 _ (by simp only [add_re, one_re, neg_re]; linarith [neg_abs_le η.re])).2
  have eα := hinvη α hα
  have eβ := hinvη β hβ
  have eγ := hinvη γ hγ
  -- A^{(2)}
  have hR : InR2Eu (1 + x) (-w') w' α β γ := by
    have ha := abs_re_le_norm α
    have hb := abs_re_le_norm β
    have hc := abs_re_le_norm γ
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [add_re, one_re]; linarith [neg_abs_le x.re]
    · simp only [neg_re]; linarith
    · simp only [sub_re, add_re, one_re, neg_re]; linarith [le_abs_self x.re]
    · linarith
    · linarith
    · linarith
    · linarith
  have eA : ‖A2Eu q (1 + x) (-w') w' α β γ‖ ≤ B' := (hB q hq _ _ _ _ _ _ hR).trans (le_max_left _ _)
  -- assemble
  unfold Y2tSc
  rw [ef]
  simp only [norm_mul, mul_one]
  have hX : 0 ≤ (|w'.im| + 4) ^ (1 / 16 : ℝ) := by positivity
  calc _ ≤ C1 * (8 * L) * (C1 * (8 * L)) * (C1 * (8 * L)) * C3 * C3 *
        (C2 * (2 * ρ) * (C4 * (|w'.im| + 4) ^ (1 / 16 : ℝ)) * C3 * C3 * C3) * B' := by
        gcongr
    _ = 128 * C1 ^ 3 * C2 * C3 ^ 5 * C4 * B' * L ^ 2 * (|w'.im| + 4) ^ (1 / 16 : ℝ) := by
        rw [hρ]; field_simp; ring
    _ = _ := by rw [hLdef]

end ZetaGap.Paper1
