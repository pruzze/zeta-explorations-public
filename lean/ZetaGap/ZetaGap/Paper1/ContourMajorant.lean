/-
  ZetaGap/Paper1/ContourMajorant.lean -- the analytic scaffolding of the passage
  U → ∞ in Proposition 2.4 (milestone M4a; lines 432-448):

  * the "compact piece + Gaussian tail" majorant on a closed vertical strip
    (`exists_bound_of_continuousOn_strip`, `tailMaj`): a function continuous on the
    strip and dominated for |Im s| ≥ 1 by an integrable g tending to 0 is dominated
    on the whole strip by K e^{1−y²} + g(y), integrable and tending to 0;
  * the horizontal segments at the good heights tend to 0 for any integrand bounded by
    hmaj(V_j) e^{a|V_j|} A (j+1)² (`tendsto_HIntegral_zero_of_bound`, the pattern of
    M3b's `tendsto_HIntegral_zero`);
  * the limit of the rectangle identities (`rect_limit`, the second half of M3b's
    `zeroSum_eq_lines`): if (1/2πi)∮ G over the rectangles equals a_j → S, the
    horizontal pieces tend to 0 and the vertical integrands are integrable, then
    S = (2π)^{-1}[∫_{(3/2)} − ∫_{(−1/2)}] G;
  * the absolute convergence of S₁(χ), S₂(χ) for every σ > 0 (lines 371-376; M3c's
    `summable_S1_terms`, `summable_S2_terms` are the case σ = σ(q)).
-/
import ZetaGap.Paper1.MomentsSummable
import ZetaGap.Paper1.ExplicitFormulaProof
import ZetaGap.Paper1.ContourStatement

open DirichletCharacter Complex Set MeasureTheory Filter Topology

namespace ZetaGap.Paper1

/-! ## The compact piece of a strip -/

/-- A function continuous on the closed strip a ≤ Re s ≤ b is bounded on its part |Im s| ≤ 1. -/
theorem exists_bound_of_continuousOn_strip {F : ℂ → ℂ} {a b : ℝ}
    (hF : ContinuousOn F {s : ℂ | a ≤ s.re ∧ s.re ≤ b}) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, a ≤ x → x ≤ b → |y| ≤ 1 → ‖F (x + y * I)‖ ≤ K := by
  set Kset : Set ℂ := Complex.re ⁻¹' Icc a b ∩ Complex.im ⁻¹' Icc (-1) 1 with hK
  have hKc : IsCompact Kset := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_Icc.preimage Complex.continuous_im)
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |a| + |b| + 1)).subset ?_
      intro z hz
      rw [mem_closedBall_zero_iff]
      obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := hz
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ |a| + |b| + 1 := by
          have : |z.re| ≤ |a| + |b| := by
            rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a,
              abs_nonneg b]
          have : |z.im| ≤ 1 := abs_le.mpr ⟨h2, h3⟩
          linarith
  have hKsub : Kset ⊆ {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := fun s hs => hs.1
  obtain ⟨K₀, hK₀⟩ := hKc.exists_bound_of_continuousOn (hF.mono hKsub)
  refine ⟨max K₀ 0, le_max_right _ _, fun x y hx1 hx2 hy => ?_⟩
  have hmem : (x + y * I : ℂ) ∈ Kset := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [abs_le.mp hy, hx1, hx2]
  exact (hK₀ _ hmem).trans (le_max_left _ _)

/-- The strip majorant K e^{1−y²} + g(y). -/
noncomputable def tailMaj (K : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ := K * Real.exp (1 - y ^ 2) + g y

theorem le_tailMaj_of_le_one {K : ℝ} (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : ∀ y, 0 ≤ g y) {y : ℝ}
    (hy : |y| ≤ 1) : K ≤ tailMaj K g y := by
  unfold tailMaj
  have hy2 : y ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at this; linarith
  have h1 : 1 ≤ Real.exp (1 - y ^ 2) := Real.one_le_exp (by linarith)
  have := hg y
  nlinarith

theorem le_tailMaj_of_one_le {K : ℝ} (hK : 0 ≤ K) {g : ℝ → ℝ} (y : ℝ) : g y ≤ tailMaj K g y := by
  unfold tailMaj
  have := Real.exp_pos (1 - y ^ 2)
  nlinarith

theorem tailMaj_nonneg {K : ℝ} (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : ∀ y, 0 ≤ g y) (y : ℝ) :
    0 ≤ tailMaj K g y := by
  unfold tailMaj; have := hg y; positivity

theorem integrable_exp_one_sub_sq : Integrable (fun y : ℝ => Real.exp (1 - y ^ 2)) := by
  have := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.exp 1)
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [← Real.exp_add]; congr 1; ring

theorem integrable_tailMaj (K : ℝ) {g : ℝ → ℝ} (hg : Integrable g) : Integrable (tailMaj K g) := by
  unfold tailMaj
  exact (integrable_exp_one_sub_sq.const_mul K).add hg

theorem tendsto_exp_one_sub_sq_atTop :
    Tendsto (fun y : ℝ => Real.exp (1 - y ^ 2)) atTop (𝓝 0) := by
  have := (tendsto_gauss4_atTop (σ := 1 / 2) (by norm_num)).const_mul (Real.exp 1)
  rw [mul_zero] at this
  refine this.congr fun y => ?_
  rw [← Real.exp_add]; congr 1; ring

theorem tendsto_exp_one_sub_sq_atBot :
    Tendsto (fun y : ℝ => Real.exp (1 - y ^ 2)) atBot (𝓝 0) := by
  have := (tendsto_gauss4_atBot (σ := 1 / 2) (by norm_num)).const_mul (Real.exp 1)
  rw [mul_zero] at this
  refine this.congr fun y => ?_
  rw [← Real.exp_add]; congr 1; ring

theorem tendsto_tailMaj_atTop (K : ℝ) {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (tailMaj K g) atTop (𝓝 0) := by
  unfold tailMaj
  have := (tendsto_exp_one_sub_sq_atTop.const_mul K).add hg
  simpa using this

theorem tendsto_tailMaj_atBot (K : ℝ) {g : ℝ → ℝ} (hg : Tendsto g atBot (𝓝 0)) :
    Tendsto (tailMaj K g) atBot (𝓝 0) := by
  unfold tailMaj
  have := (tendsto_exp_one_sub_sq_atBot.const_mul K).add hg
  simpa using this

/-- **The strip majorant**: F continuous on the closed strip a ≤ Re s ≤ b and dominated by
    g ≥ 0 for |Im s| ≥ 1 is dominated by `tailMaj K g` on the whole strip, for some K ≥ 0. -/
theorem exists_tailMaj_bound {F : ℂ → ℂ} {a b : ℝ}
    (hF : ContinuousOn F {s : ℂ | a ≤ s.re ∧ s.re ≤ b}) {g : ℝ → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hg : ∀ x y : ℝ, a ≤ x → x ≤ b → 1 ≤ |y| → ‖F (x + y * I)‖ ≤ g y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, a ≤ x → x ≤ b → ‖F (x + y * I)‖ ≤ tailMaj K g y := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_of_continuousOn_strip hF
  refine ⟨K, hK0, fun x y hx1 hx2 => ?_⟩
  rcases le_or_gt |y| 1 with hy | hy
  · exact (hK x y hx1 hx2 hy).trans (le_tailMaj_of_le_one hK0 hg0 hy)
  · exact (hg x y hx1 hx2 hy.le).trans (le_tailMaj_of_one_le hK0 y)

/-- The real-line version: f continuous on ℝ and |f| ≤ g for |y| ≥ 1 is dominated by
    `tailMaj K g` everywhere. -/
theorem exists_tailMaj_bound_real {f : ℝ → ℝ} (hf : Continuous f) {g : ℝ → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hg : ∀ y : ℝ, 1 ≤ |y| → |f y| ≤ g y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, |f y| ≤ tailMaj K g y := by
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (-1 : ℝ) 1))
  refine ⟨max K₀ 0, le_max_right _ _, fun y => ?_⟩
  rcases le_or_gt |y| 1 with hy | hy
  · have := hK₀ y (abs_le.mp hy)
    rw [Real.norm_eq_abs] at this
    exact (this.trans (le_max_left _ _)).trans (le_tailMaj_of_le_one (le_max_right _ _) hg0 hy)
  · exact (hg y hy.le).trans (le_tailMaj_of_one_le (le_max_right _ _) y)

/-- Integrability of a continuous real function from a tail bound by an integrable g ≥ 0. -/
theorem integrable_of_tail_real {f : ℝ → ℝ} (hf : Continuous f) {g : ℝ → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hgint : Integrable g) (hg : ∀ y : ℝ, 1 ≤ |y| → |f y| ≤ g y) : Integrable f := by
  obtain ⟨K, -, hK⟩ := exists_tailMaj_bound_real hf hg0 hg
  refine (integrable_tailMaj K hgint).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]; exact hK y

/-- The Gaussian tail g(y) = K e^{−y²/(4σ₁²)} as a tail function. -/
theorem gaussTail_props {K σ₁ : ℝ} (hK : 0 ≤ K) (hσ : 0 < σ₁) :
    (∀ y : ℝ, 0 ≤ K * Real.exp (-y ^ 2 / (4 * σ₁ ^ 2))) ∧
    Integrable (fun y : ℝ => K * Real.exp (-y ^ 2 / (4 * σ₁ ^ 2))) ∧
    Tendsto (fun y : ℝ => K * Real.exp (-y ^ 2 / (4 * σ₁ ^ 2))) atTop (𝓝 0) ∧
    Tendsto (fun y : ℝ => K * Real.exp (-y ^ 2 / (4 * σ₁ ^ 2))) atBot (𝓝 0) := by
  refine ⟨fun y => by positivity, (integrable_gauss4 hσ).const_mul K, ?_, ?_⟩
  · have := (tendsto_gauss4_atTop hσ).const_mul K; simpa using this
  · have := (tendsto_gauss4_atBot hσ).const_mul K; simpa using this

/-- Integrability of a vertical line integrand from a strip majorant. -/
theorem integrable_line_of_le {F : ℂ → ℂ} {x : ℝ} (hF : Continuous fun y : ℝ => F (x + y * I))
    {B : ℝ → ℝ} (hB : Integrable B) (h : ∀ y : ℝ, ‖F (x + y * I)‖ ≤ B y) :
    Integrable fun y : ℝ => F (x + y * I) :=
  hB.mono' hF.aestronglyMeasurable (Eventually.of_forall h)

/-! ## The horizontal segments -/

/-- **The horizontal segments tend to zero** along heights V_j with |V_j| ≥ j + 2, for any
    integrand bounded on the segment −1/2 ≤ x ≤ 3/2 by hmaj(V_j) e^{a|V_j|} A (j+1)². -/
theorem tendsto_HIntegral_zero_of_bound {G : ℂ → ℂ} {h c X σ₁ a A : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hX : 0 ≤ X) (hσ : 0 < σ₁) (ha : 0 ≤ a) (hA : 0 ≤ A)
    {V : ℕ → ℝ} (hV1 : ∀ j : ℕ, (j : ℝ) + 2 ≤ |V j|)
    (hG : ∀ j : ℕ, ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 3 / 2 →
      ‖G (x + V j * I)‖ ≤
        hmaj h c X σ₁ (V j) * Real.exp (a * |V j|) * (A * ((j : ℝ) + 1) ^ 2)) :
    Tendsto (fun j : ℕ => HIntegral G (-1 / 2) (3 / 2) (V j)) atTop (𝓝 0) := by
  set K : ℝ := c * Real.exp ((h + a + 2 * X / σ₁ ^ 2) ^ 2 * σ₁ ^ 2) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set r : ℝ := Real.exp (-(1 / (4 * σ₁ ^ 2))) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    have : Real.exp (-(1 / (4 * σ₁ ^ 2))) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by linarith [show (0 : ℝ) < 1 / (4 * σ₁ ^ 2) by positivity])
    rwa [Real.exp_zero] at this
  set Kfin : ℝ := 2 * K * A * r with hKfin
  have hpt : ∀ j : ℕ, ∀ x ∈ Set.uIoc (-1 / 2 : ℝ) (3 / 2),
      ‖G (x + V j * I)‖ ≤ Kfin / 2 * (((j : ℝ) + 1) ^ 2 * r ^ (j + 1)) := by
    intro j x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hb := hG j x hx.1.le hx.2
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    -- hmaj(V j) e^{a|V j|} ≤ K r^{j+2}
    have hmajV : hmaj h c X σ₁ (V j) * Real.exp (a * |V j|) ≤ K * r ^ (j + 2) := by
      refine (hmaj_mul_exp_le hh hc hX hσ ha (V j)).trans ?_
      rw [← hK]
      apply mul_le_mul_of_nonneg_left _ hK0
      rw [hr, ← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      have hV := hV1 j
      have hsq : ((j : ℝ) + 2) ^ 2 ≤ (V j) ^ 2 := by
        rw [← sq_abs (V j)]; gcongr
      have hlin : ((j : ℝ) + 2) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith
      have e : ((j + 2 : ℕ) : ℝ) * -(1 / (4 * σ₁ ^ 2)) = -((j : ℝ) + 2) / (4 * σ₁ ^ 2) := by
        push_cast; ring
      rw [e]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    calc ‖G (x + V j * I)‖
        ≤ hmaj h c X σ₁ (V j) * Real.exp (a * |V j|) * (A * ((j : ℝ) + 1) ^ 2) := hb
      _ ≤ K * r ^ (j + 2) * (A * ((j : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hmajV (by positivity)
      _ = Kfin / 2 * (((j : ℝ) + 1) ^ 2 * r ^ (j + 1)) := by rw [hKfin]; ring
  have hbound : ∀ j : ℕ, ‖HIntegral G (-1 / 2) (3 / 2) (V j)‖ ≤
      Kfin * (((j : ℝ) + 1) ^ 2 * r ^ (j + 1)) := by
    intro j
    unfold HIntegral
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (hpt j)).trans (le_of_eq ?_)
    rw [show |(3 / 2 : ℝ) - -1 / 2| = 2 by norm_num]
    ring
  have hlim : Tendsto (fun j : ℕ => Kfin * (((j : ℝ) + 1) ^ 2 * r ^ (j + 1))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := r)
      (by rw [abs_of_pos hr0]; exact hr1)).comp (tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul Kfin
    rw [mul_zero] at h2
    refine h2.congr fun j => ?_
    simp only [Function.comp]
    push_cast
    ring
  exact squeeze_zero_norm hbound hlim

/-! ## The limit of the rectangle identities -/

/-- **The limit of the rectangle identities**: if (1/2πi)∮_{R_j} G = a_j → S over the
    rectangles −1/2 ≤ Re s ≤ 3/2, −U_j ≤ Im s ≤ U_j with U_j ≥ j, the horizontal pieces tend
    to 0 and the two vertical integrands are integrable, then
      S = (2π)^{-1} [∫_ℝ G(3/2 + iy) dy − ∫_ℝ G(−1/2 + iy) dy]. -/
theorem rect_limit {G : ℂ → ℂ} {S : ℂ} {U : ℕ → ℝ} (hUj : ∀ j : ℕ, (j : ℝ) ≤ U j)
    {a : ℕ → ℂ} (hrect : ∀ j : ℕ, RectangleIntegral' G (cornerL (-U j)) (cornerR (U j)) = a j)
    (hlimR : Tendsto a atTop (𝓝 S))
    (hHtop : Tendsto (fun j : ℕ => HIntegral G (-1 / 2) (3 / 2) (U j)) atTop (𝓝 0))
    (hHbot : Tendsto (fun j : ℕ => HIntegral G (-1 / 2) (3 / 2) (-U j)) atTop (𝓝 0))
    (hIA : Integrable fun y : ℝ => G (3 / 2 + y * I))
    (hIB : Integrable fun y : ℝ => G (-1 / 2 + y * I)) :
    S = (2 * Real.pi)⁻¹ * ((∫ y : ℝ, G (3 / 2 + y * I)) - ∫ y : ℝ, G (-1 / 2 + y * I)) := by
  have hlimR' : Tendsto (fun j : ℕ => RectangleIntegral' G (cornerL (-U j)) (cornerR (U j)))
      atTop (𝓝 S) := hlimR.congr fun j => (hrect j).symm
  have hunfold : ∀ j : ℕ, RectangleIntegral' G (cornerL (-U j)) (cornerR (U j)) =
      (1 / (2 * Real.pi * I)) * (HIntegral G (-1 / 2) (3 / 2) (-U j) -
        HIntegral G (-1 / 2) (3 / 2) (U j) + VIntegral G (3 / 2) (-U j) (U j) -
        VIntegral G (-1 / 2) (-U j) (U j)) := by
    intro j
    simp only [RectangleIntegral', RectangleIntegral, cornerL, cornerR, smul_eq_mul]
  have h32 : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; ring
  have hm12 : ((-1 / 2 : ℝ) : ℂ) = -1 / 2 := by push_cast; ring
  have hIA' : Integrable (fun y : ℝ => G (((3 / 2 : ℝ) : ℂ) + y * I)) := by rw [h32]; exact hIA
  have hIB' : Integrable (fun y : ℝ => G (((-1 / 2 : ℝ) : ℂ) + y * I)) := by rw [hm12]; exact hIB
  have hUtop : Tendsto U atTop atTop := tendsto_atTop_mono hUj tendsto_natCast_atTop_atTop
  have hUbot : Tendsto (fun j => -U j) atTop atBot := tendsto_neg_atTop_atBot.comp hUtop
  have hVA : Tendsto (fun j : ℕ => VIntegral G (3 / 2) (-U j) (U j)) atTop
      (𝓝 (I * ∫ y : ℝ, G (((3 / 2 : ℝ) : ℂ) + y * I))) := by
    have := (intervalIntegral_tendsto_integral hIA' hUbot hUtop).const_mul I
    refine this.congr fun j => ?_
    simp only [VIntegral, smul_eq_mul]
  have hVB : Tendsto (fun j : ℕ => VIntegral G (-1 / 2) (-U j) (U j)) atTop
      (𝓝 (I * ∫ y : ℝ, G (((-1 / 2 : ℝ) : ℂ) + y * I))) := by
    have := (intervalIntegral_tendsto_integral hIB' hUbot hUtop).const_mul I
    refine this.congr fun j => ?_
    simp only [VIntegral, smul_eq_mul]
  have hlimL : Tendsto (fun j : ℕ => RectangleIntegral' G (cornerL (-U j)) (cornerR (U j)))
      atTop (𝓝 ((1 / (2 * Real.pi * I)) * (0 - 0 + I * (∫ y : ℝ, G (((3 / 2 : ℝ) : ℂ) + y * I)) -
        I * ∫ y : ℝ, G (((-1 / 2 : ℝ) : ℂ) + y * I)))) := by
    have := (((hHbot.sub hHtop).add hVA).sub hVB).const_mul (1 / (2 * Real.pi * I))
    exact this.congr fun j => (hunfold j).symm
  have heq := tendsto_nhds_unique hlimR' hlimL
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have key : ∀ A B : ℂ, (1 / (2 * Real.pi * I)) * (0 - 0 + I * A - I * B) =
      ((2 * Real.pi)⁻¹ : ℝ) * (A - B) := by
    intro A B; push_cast; field_simp; ring
  rw [heq, key, h32, hm12]

/-! ## The absolute convergence of S₁(χ), S₂(χ) for every σ > 0 (lines 371-376) -/

variable {q : ℕ} [NeZero q]

/-- S₁(χ) converges absolutely for every σ > 0, θ, P, T (M3c's `summable_S1_terms` with
    σ(q) replaced by any σ > 0). -/
theorem summable_S1w_terms (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (θ : ℝ) (P : Polynomial ℝ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    Summable (fun ρ : zerosStrip χ => (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ) := by
  have hprim := isPrimitive_of_prime hq hχ
  obtain ⟨C, hC0, hC⟩ := exists_norm_LpM_le hq.one_lt hprim θ P
  have hc := wC_nonneg hσ T
  have hX := abs_nonneg T
  refine summable_zeros_of_gauss hq.one_lt hprim
    (K := 5 * C * (wC σ T * Real.exp ((4 + 1 + 2 + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2)))
    (by positivity) hσ (Set.Subset.refl _)
    (f := fun ρ => (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ) fun ρ hρ => ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hw := norm_wtilde_le hσ T (ρ := ρ) (by linarith [hρ.2.1]) (by linarith [hρ.2.2])
  have hL := hC ρ hρ.2.1.le hρ.2.2.le
  have hpoly : C * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|) ≤
      (1 + |ρ.im|) ^ (1 : ℝ) * Real.exp (2 * |ρ.im|) * (5 * C) := by
    rw [Real.rpow_one]
    have h5 : |ρ.im| + 5 ≤ 5 * (1 + |ρ.im|) := by linarith [abs_nonneg ρ.im]
    calc C * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|)
        ≤ C * (5 * (1 + |ρ.im|)) * Real.exp (2 * |ρ.im|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hC0) (Real.exp_pos _).le
      _ = _ := by ring
  calc ‖wtilde σ T ρ‖ * ‖LpM θ P q χ ρ‖
      ≤ hmaj 4 (wC σ T) |T| σ ρ.im *
          ((1 + |ρ.im|) ^ (1 : ℝ) * Real.exp (2 * |ρ.im|) * (5 * C)) :=
        mul_le_mul hw (hL.trans hpoly) (norm_nonneg _) (hmaj_nonneg hc _)
    _ = hmaj 4 (wC σ T) |T| σ ρ.im *
          ((1 + |ρ.im|) ^ (1 : ℝ) * Real.exp (2 * |ρ.im|)) * (5 * C) := by ring
    _ ≤ wC σ T * Real.exp ((4 + 1 + 2 + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2) *
          Real.exp (-ρ.im ^ 2 / (4 * σ ^ 2)) * (5 * C) :=
        mul_le_mul_of_nonneg_right
          (hmaj_mul_poly_exp_le (by norm_num) hc hX hσ (by norm_num) (by norm_num) ρ.im)
          (by positivity)
    _ = _ := by ring

/-- S₂(χ) converges absolutely for every σ > 0, θ, P, T. -/
theorem summable_S2w_terms (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (θ : ℝ) (P : Polynomial ℝ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    Summable (fun ρ : zerosStrip χ =>
      (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ * LpM θ P q χ⁻¹ (1 - ρ)) := by
  have hprim := isPrimitive_of_prime hq hχ
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hprim' := isPrimitive_of_prime hq hχ'
  obtain ⟨C, hC0, hC⟩ := exists_norm_LpM_le hq.one_lt hprim θ P
  obtain ⟨C', hC0', hC'⟩ := exists_norm_LpM_le hq.one_lt hprim' θ P
  have hc := wC_nonneg hσ T
  have hX := abs_nonneg T
  refine summable_zeros_of_gauss hq.one_lt hprim
    (K := 25 * C * C' * (wC σ T * Real.exp ((4 + 2 + 4 + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2)))
    (by positivity) hσ (Set.Subset.refl _)
    (f := fun ρ => (mult χ ρ : ℂ) * wtilde σ T ρ * LpM θ P q χ ρ *
      LpM θ P q χ⁻¹ (1 - ρ)) fun ρ hρ => ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hw := norm_wtilde_le hσ T (ρ := ρ) (by linarith [hρ.2.1]) (by linarith [hρ.2.2])
  have hL := hC ρ hρ.2.1.le hρ.2.2.le
  have hL' := hC' (1 - ρ) (by rw [Complex.sub_re, Complex.one_re]; linarith [hρ.2.2])
    (by rw [Complex.sub_re, Complex.one_re]; linarith [hρ.2.1])
  rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hL'
  have he : Real.exp (2 * |ρ.im|) * Real.exp (2 * |ρ.im|) = Real.exp (4 * |ρ.im|) := by
    rw [← Real.exp_add]; ring_nf
  have hpoly : (C * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|)) *
      (C' * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|)) ≤
      (1 + |ρ.im|) ^ (2 : ℝ) * Real.exp (4 * |ρ.im|) * (25 * C * C') := by
    have h5 : |ρ.im| + 5 ≤ 5 * (1 + |ρ.im|) := by linarith [abs_nonneg ρ.im]
    calc (C * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|)) *
          (C' * (|ρ.im| + 5) * Real.exp (2 * |ρ.im|))
        = (C * C') * (|ρ.im| + 5) ^ 2 * (Real.exp (2 * |ρ.im|) * Real.exp (2 * |ρ.im|)) := by
          ring
      _ ≤ (C * C') * (5 * (1 + |ρ.im|)) ^ 2 *
            (Real.exp (2 * |ρ.im|) * Real.exp (2 * |ρ.im|)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h5 2) (by positivity))
            (by positivity)
      _ = (1 + |ρ.im|) ^ (2 : ℝ) * Real.exp (4 * |ρ.im|) * (25 * C * C') := by
          rw [Real.rpow_two, he]; ring
  calc ‖wtilde σ T ρ‖ * (‖LpM θ P q χ ρ‖ * ‖LpM θ P q χ⁻¹ (1 - ρ)‖)
      ≤ hmaj 4 (wC σ T) |T| σ ρ.im *
          ((1 + |ρ.im|) ^ (2 : ℝ) * Real.exp (4 * |ρ.im|) * (25 * C * C')) := by
        apply mul_le_mul hw _ (by positivity) (hmaj_nonneg hc _)
        exact (mul_le_mul hL hL' (norm_nonneg _) (by positivity)).trans hpoly
    _ = hmaj 4 (wC σ T) |T| σ ρ.im *
          ((1 + |ρ.im|) ^ (2 : ℝ) * Real.exp (4 * |ρ.im|)) * (25 * C * C') := by ring
    _ ≤ wC σ T * Real.exp ((4 + 2 + 4 + 2 * |T| / σ ^ 2) ^ 2 * σ ^ 2) *
          Real.exp (-ρ.im ^ 2 / (4 * σ ^ 2)) * (25 * C * C') :=
        mul_le_mul_of_nonneg_right
          (hmaj_mul_poly_exp_le (by norm_num) hc hX hσ (by norm_num) (by norm_num) ρ.im)
          (by positivity)
    _ = _ := by ring

end ZetaGap.Paper1
