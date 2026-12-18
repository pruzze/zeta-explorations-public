/-
  ZetaGap/Paper1/S4ScalingLocal.lean -- local estimates in the proof of Lemma lem:scaling of
  paper 1 (lines 1347-1353: "Z^{(2)} = Z_0^{(2)}(1 + O(1/L))", "by Cauchy's estimate on a
  polydisc of radius 1/10, A^{(2)} = 1 + O(1/L) + O(q^{−4/5})") and the bounds for ζ and 1/ζ
  used there (milestone M6f; Opus helper, statements fixed by the prover).

  * `norm_sub_le_of_boundedSc` (Cauchy/Schwarz estimate on a disc);
  * `exists_norm_A1Eu_sub_one_local`, `exists_norm_A2Eu_sub_one_local`: A^{(ν)} − 1 is
    O(|s−1| + |w| + ... ) + O(q^{−4/5}) near the point, one variable at a time;
  * `exists_zetaReg_local` (under RH for the lower bound), `exists_norm_zeta_near_one_le`,
    `exists_norm_zetaInvReg_near_one_le` (RH), `exists_norm_zeta_le_of_one_add_le_re`
    (unconditional, Re ≥ 1 + δ), `exists_norm_zetaInvReg_le` (RH, Re ≥ 9/10, from
    `ZetaRHBounds`), `differentiableAt_zetaInvReg` (RH), `exists_norm_zetaReg_le`.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingDefs

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Cauchy's estimate in Lipschitz form -/

/-- Lipschitz bound from a bound on a disc (Cauchy's estimate). -/
theorem norm_sub_le_of_boundedSc {f : ℂ → ℂ} {c : ℂ} {R B : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R)) (hB : ∀ z ∈ Metric.ball c R, ‖f z‖ ≤ B)
    {z : ℂ} (hz : ‖z - c‖ ≤ R / 2) : ‖f z - f c‖ ≤ 2 * B / R * ‖z - c‖ := by
  have hc : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hzb : z ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hmaps : Set.MapsTo f (Metric.ball c R) (Metric.closedBall (f c) (2 * B)) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖f y - f c‖ ≤ ‖f y‖ + ‖f c‖ := norm_sub_le _ _
      _ ≤ 2 * B := by linarith [hB y hy, hB c hc]
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hmaps hzb
  rwa [dist_eq_norm, dist_eq_norm] at this

/-- The one-variable step with R = 1/10: ‖g z − g c‖ ≤ 20 B ‖z − c‖ for ‖z − c‖ ≤ 1/40. -/
private lemma scLoc_step {g : ℂ → ℂ} {c : ℂ} {B : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball c (1 / 10)))
    (hB : ∀ z ∈ Metric.ball c (1 / 10), ‖g z‖ ≤ B)
    {z : ℂ} (hz : ‖z - c‖ ≤ 1 / 40) : ‖g z - g c‖ ≤ 20 * B * ‖z - c‖ := by
  have := norm_sub_le_of_boundedSc (by norm_num : (0 : ℝ) < 1 / 10) hg hB
    (by linarith : ‖z - c‖ ≤ (1 / 10) / 2)
  calc _ ≤ _ := this
    _ = _ := by ring

/-! ## The local estimates for A^{(ν)} -/

private lemma scLoc_inR1 {s w α β : ℂ} (hs : ‖s - 1‖ ≤ 1 / 10) (hw : ‖w‖ ≤ 1 / 10)
    (hα : ‖α‖ ≤ 1 / 10) (hβ : ‖β‖ ≤ 1 / 10) : InR1Eu s w α β := by
  have h1 := abs_re_le_norm (s - 1)
  have h2 := abs_re_le_norm w
  have h3 := abs_re_le_norm α
  have h4 := abs_re_le_norm β
  rw [sub_re, one_re] at h1
  refine ⟨?_, ?_, ?_, h3.trans hα, h4.trans hβ⟩
  · linarith [neg_abs_le (s.re - 1)]
  · linarith [neg_abs_le w.re]
  · rw [sub_re, sub_re, one_re]
    linarith [le_abs_self (s.re - 1), neg_abs_le w.re]

private lemma scLoc_inR2 {s w w' α β γ : ℂ} (hs : ‖s - 1‖ ≤ 1 / 10) (hw : ‖w‖ ≤ 1 / 10)
    (hw' : ‖w'‖ ≤ 1 / 10) (hα : ‖α‖ ≤ 1 / 10) (hβ : ‖β‖ ≤ 1 / 10) (hγ : ‖γ‖ ≤ 1 / 10) :
    InR2Eu s w w' α β γ := by
  refine ⟨scLoc_inR1 hs hw hα hβ, ?_, (abs_re_le_norm γ).trans hγ⟩
  linarith [neg_abs_le w'.re, abs_re_le_norm w']

private lemma scLoc_ball0 {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 10)) : ‖z‖ ≤ 1 / 10 :=
  (mem_ball_zero_iff.mp hz).le

private lemma scLoc_ball1 {z : ℂ} (hz : z ∈ Metric.ball (1 : ℂ) (1 / 10)) : ‖z - 1‖ ≤ 1 / 10 := by
  rw [Metric.mem_ball, dist_eq_norm] at hz; exact hz.le

private lemma scLoc_le {x : ℝ} (hx : x ≤ 1 / 40) : x ≤ 1 / 10 := by linarith

/-- A^{(1)} = 1 + O(|x| + |w| + |α| + |β|) + O(q^{−4/5}) near the point (lines 1352-1353). -/
theorem exists_norm_A1Eu_sub_one_local : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime →
    ∀ s w α β : ℂ, ‖s - 1‖ ≤ 1 / 40 → ‖w‖ ≤ 1 / 40 → ‖α‖ ≤ 1 / 40 → ‖β‖ ≤ 1 / 40 →
      ‖A1Eu q s w α β - 1‖ ≤
        C * (‖s - 1‖ + ‖w‖ + ‖α‖ + ‖β‖ + (q : ℝ) ^ (-(4 / 5 : ℝ))) := by
  obtain ⟨B, hB⟩ := exists_norm_A1Eu_le
  obtain ⟨C0, hC0, hP⟩ := exists_norm_A1Eu_point_sub_one_le
  set B' := max B 0 with hB'def
  have hB'0 : 0 ≤ B' := le_max_right _ _
  refine ⟨max (20 * B') C0, le_trans hC0 (le_max_right _ _), ?_⟩
  intro q hq s w α β hs hw hα hβ
  have hBq : ∀ s w α β, InR1Eu s w α β → ‖A1Eu q s w α β‖ ≤ B' := fun s w α β h =>
    (hB q hq s w α β h).trans (le_max_left _ _)
  have h0 : ‖(0 : ℂ)‖ ≤ 1 / 10 := by norm_num
  have h1' : ‖(1 : ℂ) - 1‖ ≤ 1 / 10 := by norm_num
  have dc : ∀ a : ℂ, DifferentiableOn ℂ (fun _ : ℂ => a) (Metric.ball (0 : ℂ) (1 / 10)) :=
    fun a => differentiableOn_const a
  -- step β
  have e1 : ‖A1Eu q s w α β - A1Eu q s w α 0‖ ≤ 20 * B' * ‖β‖ := by
    have := scLoc_step (g := fun z => A1Eu q s w α z) (c := 0) (B := B')
      (differentiableOn_A1Eu hq Metric.isOpen_ball (s := fun _ => s) (w := fun _ => w)
        (α := fun _ => α) (β := fun z => z) (dc s) (dc w) (dc α) differentiableOn_id
        (fun z hz => scLoc_inR1 (scLoc_le hs) (scLoc_le hw) (scLoc_le hα) (scLoc_ball0 hz)))
      (fun z hz => hBq _ _ _ _
        (scLoc_inR1 (scLoc_le hs) (scLoc_le hw) (scLoc_le hα) (scLoc_ball0 hz)))
      (z := β) (by simpa using hβ)
    simpa using this
  -- step α
  have e2 : ‖A1Eu q s w α 0 - A1Eu q s w 0 0‖ ≤ 20 * B' * ‖α‖ := by
    have := scLoc_step (g := fun z => A1Eu q s w z 0) (c := 0) (B := B')
      (differentiableOn_A1Eu hq Metric.isOpen_ball (s := fun _ => s) (w := fun _ => w)
        (α := fun z => z) (β := fun _ => 0) (dc s) (dc w) differentiableOn_id (dc 0)
        (fun z hz => scLoc_inR1 (scLoc_le hs) (scLoc_le hw) (scLoc_ball0 hz) h0))
      (fun z hz => hBq _ _ _ _
        (scLoc_inR1 (scLoc_le hs) (scLoc_le hw) (scLoc_ball0 hz) h0))
      (z := α) (by simpa using hα)
    simpa using this
  -- step w
  have e3 : ‖A1Eu q s w 0 0 - A1Eu q s 0 0 0‖ ≤ 20 * B' * ‖w‖ := by
    have := scLoc_step (g := fun z => A1Eu q s z 0 0) (c := 0) (B := B')
      (differentiableOn_A1Eu hq Metric.isOpen_ball (s := fun _ => s) (w := fun z => z)
        (α := fun _ => 0) (β := fun _ => 0) (dc s) differentiableOn_id (dc 0) (dc 0)
        (fun z hz => scLoc_inR1 (scLoc_le hs) (scLoc_ball0 hz) h0 h0))
      (fun z hz => hBq _ _ _ _ (scLoc_inR1 (scLoc_le hs) (scLoc_ball0 hz) h0 h0))
      (z := w) (by simpa using hw)
    simpa using this
  -- step s
  have e4 : ‖A1Eu q s 0 0 0 - A1Eu q 1 0 0 0‖ ≤ 20 * B' * ‖s - 1‖ := by
    have dc1 : ∀ a : ℂ, DifferentiableOn ℂ (fun _ : ℂ => a) (Metric.ball (1 : ℂ) (1 / 10)) :=
      fun a => differentiableOn_const a
    exact scLoc_step (g := fun z => A1Eu q z 0 0 0) (c := 1) (B := B')
      (differentiableOn_A1Eu hq Metric.isOpen_ball (s := fun z => z) (w := fun _ => 0)
        (α := fun _ => 0) (β := fun _ => 0) differentiableOn_id (dc1 0) (dc1 0) (dc1 0)
        (fun z hz => scLoc_inR1 (scLoc_ball1 hz) h0 h0 h0))
      (fun z hz => hBq _ _ _ _ (scLoc_inR1 (scLoc_ball1 hz) h0 h0 h0)) hs
  have e5 := hP q hq
  have hqpos : 0 ≤ (q : ℝ) ^ (-(4 / 5 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have htel : A1Eu q s w α β - 1 = (A1Eu q s w α β - A1Eu q s w α 0) +
      (A1Eu q s w α 0 - A1Eu q s w 0 0) + (A1Eu q s w 0 0 - A1Eu q s 0 0 0) +
      (A1Eu q s 0 0 0 - A1Eu q 1 0 0 0) + (A1Eu q 1 0 0 0 - 1) := by ring
  have hM1 : 20 * B' ≤ max (20 * B') C0 := le_max_left _ _
  have hM2 : C0 ≤ max (20 * B') C0 := le_max_right _ _
  have hn1 := norm_nonneg (s - 1)
  have hn2 := norm_nonneg w
  have hn3 := norm_nonneg α
  have hn4 := norm_nonneg β
  calc ‖A1Eu q s w α β - 1‖
      ≤ ‖A1Eu q s w α β - A1Eu q s w α 0‖ + ‖A1Eu q s w α 0 - A1Eu q s w 0 0‖ +
        ‖A1Eu q s w 0 0 - A1Eu q s 0 0 0‖ + ‖A1Eu q s 0 0 0 - A1Eu q 1 0 0 0‖ +
        ‖A1Eu q 1 0 0 0 - 1‖ := by
        rw [htel]
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ 20 * B' * (‖s - 1‖ + ‖w‖ + ‖α‖ + ‖β‖) + C0 * (q : ℝ) ^ (-(4 / 5 : ℝ)) := by
        linarith
    _ ≤ max (20 * B') C0 * (‖s - 1‖ + ‖w‖ + ‖α‖ + ‖β‖) +
          max (20 * B') C0 * (q : ℝ) ^ (-(4 / 5 : ℝ)) := by
        gcongr
    _ = _ := by ring

/-- A^{(2)} = 1 + O(|x| + |w| + |w'| + |α| + |β| + |γ|) + O(q^{−4/5}) near the point. -/
theorem exists_norm_A2Eu_sub_one_local : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime →
    ∀ s w w' α β γ : ℂ, ‖s - 1‖ ≤ 1 / 40 → ‖w‖ ≤ 1 / 40 → ‖w'‖ ≤ 1 / 40 → ‖α‖ ≤ 1 / 40 →
      ‖β‖ ≤ 1 / 40 → ‖γ‖ ≤ 1 / 40 →
      ‖A2Eu q s w w' α β γ - 1‖ ≤
        C * (‖s - 1‖ + ‖w‖ + ‖w'‖ + ‖α‖ + ‖β‖ + ‖γ‖ + (q : ℝ) ^ (-(4 / 5 : ℝ))) := by
  obtain ⟨B, hB⟩ := exists_norm_A2Eu_le
  obtain ⟨C0, hC0, hP⟩ := exists_norm_A2Eu_point_sub_one_le
  set B' := max B 0 with hB'def
  have hB'0 : 0 ≤ B' := le_max_right _ _
  refine ⟨max (20 * B') C0, le_trans hC0 (le_max_right _ _), ?_⟩
  intro q hq s w w' α β γ hs hw hw' hα hβ hγ
  have hBq : ∀ s w w' α β γ, InR2Eu s w w' α β γ → ‖A2Eu q s w w' α β γ‖ ≤ B' :=
    fun s w w' α β γ h => (hB q hq s w w' α β γ h).trans (le_max_left _ _)
  have h0 : ‖(0 : ℂ)‖ ≤ 1 / 10 := by norm_num
  have dc : ∀ a : ℂ, DifferentiableOn ℂ (fun _ : ℂ => a) (Metric.ball (0 : ℂ) (1 / 10)) :=
    fun a => differentiableOn_const a
  -- step γ
  have e1 : ‖A2Eu q s w w' α β γ - A2Eu q s w w' α β 0‖ ≤ 20 * B' * ‖γ‖ := by
    have := scLoc_step (g := fun z => A2Eu q s w w' α β z) (c := 0) (B := B')
      (differentiableOn_A2Eu hq Metric.isOpen_ball (s := fun _ => s) (w := fun _ => w)
        (w' := fun _ => w') (α := fun _ => α) (β := fun _ => β) (γ := fun z => z)
        (dc s) (dc w) (dc w') (dc α) (dc β) differentiableOn_id
        (fun z hz => scLoc_inR2 (scLoc_le hs) (scLoc_le hw) (scLoc_le hw') (scLoc_le hα)
          (scLoc_le hβ) (scLoc_ball0 hz)))
      (fun z hz => hBq _ _ _ _ _ _ (scLoc_inR2 (scLoc_le hs) (scLoc_le hw) (scLoc_le hw')
          (scLoc_le hα) (scLoc_le hβ) (scLoc_ball0 hz)))
      (z := γ) (by simpa using hγ)
    simpa using this
  -- step β
  have e2 : ‖A2Eu q s w w' α β 0 - A2Eu q s w w' α 0 0‖ ≤ 20 * B' * ‖β‖ := by
    have := scLoc_step (g := fun z => A2Eu q s w w' α z 0) (c := 0) (B := B')
      (differentiableOn_A2Eu hq Metric.isOpen_ball (s := fun _ => s) (w := fun _ => w)
        (w' := fun _ => w') (α := fun _ => α) (β := fun z => z) (γ := fun _ => 0)
        (dc s) (dc w) (dc w') (dc α) differentiableOn_id (dc 0)
        (fun z hz => scLoc_inR2 (scLoc_le hs) (scLoc_le hw) (scLoc_le hw') (scLoc_le hα)
          (scLoc_ball0 hz) h0))
      (fun z hz => hBq _ _ _ _ _ _ (scLoc_inR2 (scLoc_le hs) (scLoc_le hw) (scLoc_le hw')
          (scLoc_le hα) (scLoc_ball0 hz) h0))
      (z := β) (by simpa using hβ)
    simpa using this
  -- step α
  have e3 : ‖A2Eu q s w w' α 0 0 - A2Eu q s w w' 0 0 0‖ ≤ 20 * B' * ‖α‖ := by
    have := scLoc_step (g := fun z => A2Eu q s w w' z 0 0) (c := 0) (B := B')
      (differentiableOn_A2Eu hq Metric.isOpen_ball (s := fun _ => s) (w := fun _ => w)
        (w' := fun _ => w') (α := fun z => z) (β := fun _ => 0) (γ := fun _ => 0)
        (dc s) (dc w) (dc w') differentiableOn_id (dc 0) (dc 0)
        (fun z hz => scLoc_inR2 (scLoc_le hs) (scLoc_le hw) (scLoc_le hw')
          (scLoc_ball0 hz) h0 h0))
      (fun z hz => hBq _ _ _ _ _ _ (scLoc_inR2 (scLoc_le hs) (scLoc_le hw) (scLoc_le hw')
          (scLoc_ball0 hz) h0 h0))
      (z := α) (by simpa using hα)
    simpa using this
  -- step w'
  have e4 : ‖A2Eu q s w w' 0 0 0 - A2Eu q s w 0 0 0 0‖ ≤ 20 * B' * ‖w'‖ := by
    have := scLoc_step (g := fun z => A2Eu q s w z 0 0 0) (c := 0) (B := B')
      (differentiableOn_A2Eu hq Metric.isOpen_ball (s := fun _ => s) (w := fun _ => w)
        (w' := fun z => z) (α := fun _ => 0) (β := fun _ => 0) (γ := fun _ => 0)
        (dc s) (dc w) differentiableOn_id (dc 0) (dc 0) (dc 0)
        (fun z hz => scLoc_inR2 (scLoc_le hs) (scLoc_le hw) (scLoc_ball0 hz) h0 h0 h0))
      (fun z hz => hBq _ _ _ _ _ _ (scLoc_inR2 (scLoc_le hs) (scLoc_le hw)
          (scLoc_ball0 hz) h0 h0 h0))
      (z := w') (by simpa using hw')
    simpa using this
  -- step w
  have e5 : ‖A2Eu q s w 0 0 0 0 - A2Eu q s 0 0 0 0 0‖ ≤ 20 * B' * ‖w‖ := by
    have := scLoc_step (g := fun z => A2Eu q s z 0 0 0 0) (c := 0) (B := B')
      (differentiableOn_A2Eu hq Metric.isOpen_ball (s := fun _ => s) (w := fun z => z)
        (w' := fun _ => 0) (α := fun _ => 0) (β := fun _ => 0) (γ := fun _ => 0)
        (dc s) differentiableOn_id (dc 0) (dc 0) (dc 0) (dc 0)
        (fun z hz => scLoc_inR2 (scLoc_le hs) (scLoc_ball0 hz) h0 h0 h0 h0))
      (fun z hz => hBq _ _ _ _ _ _ (scLoc_inR2 (scLoc_le hs) (scLoc_ball0 hz) h0 h0 h0 h0))
      (z := w) (by simpa using hw)
    simpa using this
  -- step s
  have e6 : ‖A2Eu q s 0 0 0 0 0 - A2Eu q 1 0 0 0 0 0‖ ≤ 20 * B' * ‖s - 1‖ := by
    have dc1 : ∀ a : ℂ, DifferentiableOn ℂ (fun _ : ℂ => a) (Metric.ball (1 : ℂ) (1 / 10)) :=
      fun a => differentiableOn_const a
    exact scLoc_step (g := fun z => A2Eu q z 0 0 0 0 0) (c := 1) (B := B')
      (differentiableOn_A2Eu hq Metric.isOpen_ball (s := fun z => z) (w := fun _ => 0)
        (w' := fun _ => 0) (α := fun _ => 0) (β := fun _ => 0) (γ := fun _ => 0)
        differentiableOn_id (dc1 0) (dc1 0) (dc1 0) (dc1 0) (dc1 0)
        (fun z hz => scLoc_inR2 (scLoc_ball1 hz) h0 h0 h0 h0 h0))
      (fun z hz => hBq _ _ _ _ _ _ (scLoc_inR2 (scLoc_ball1 hz) h0 h0 h0 h0 h0)) hs
  have e7 := hP q hq
  have hqpos : 0 ≤ (q : ℝ) ^ (-(4 / 5 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have htel : A2Eu q s w w' α β γ - 1 = (A2Eu q s w w' α β γ - A2Eu q s w w' α β 0) +
      (A2Eu q s w w' α β 0 - A2Eu q s w w' α 0 0) + (A2Eu q s w w' α 0 0 - A2Eu q s w w' 0 0 0) +
      (A2Eu q s w w' 0 0 0 - A2Eu q s w 0 0 0 0) + (A2Eu q s w 0 0 0 0 - A2Eu q s 0 0 0 0 0) +
      (A2Eu q s 0 0 0 0 0 - A2Eu q 1 0 0 0 0 0) + (A2Eu q 1 0 0 0 0 0 - 1) := by ring
  have hM1 : 20 * B' ≤ max (20 * B') C0 := le_max_left _ _
  have hM2 : C0 ≤ max (20 * B') C0 := le_max_right _ _
  have hn1 := norm_nonneg (s - 1)
  have hn2 := norm_nonneg w
  have hn2' := norm_nonneg w'
  have hn3 := norm_nonneg α
  have hn4 := norm_nonneg β
  have hn5 := norm_nonneg γ
  calc ‖A2Eu q s w w' α β γ - 1‖
      ≤ ‖A2Eu q s w w' α β γ - A2Eu q s w w' α β 0‖ +
        ‖A2Eu q s w w' α β 0 - A2Eu q s w w' α 0 0‖ +
        ‖A2Eu q s w w' α 0 0 - A2Eu q s w w' 0 0 0‖ +
        ‖A2Eu q s w w' 0 0 0 - A2Eu q s w 0 0 0 0‖ +
        ‖A2Eu q s w 0 0 0 0 - A2Eu q s 0 0 0 0 0‖ +
        ‖A2Eu q s 0 0 0 0 0 - A2Eu q 1 0 0 0 0 0‖ + ‖A2Eu q 1 0 0 0 0 0 - 1‖ := by
        rw [htel]
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ 20 * B' * (‖s - 1‖ + ‖w‖ + ‖w'‖ + ‖α‖ + ‖β‖ + ‖γ‖) +
          C0 * (q : ℝ) ^ (-(4 / 5 : ℝ)) := by
        linarith
    _ ≤ max (20 * B') C0 * (‖s - 1‖ + ‖w‖ + ‖w'‖ + ‖α‖ + ‖β‖ + ‖γ‖) +
          max (20 * B') C0 * (q : ℝ) ^ (-(4 / 5 : ℝ)) := by
        gcongr
    _ = _ := by ring

/-! ## (s − 1)ζ(s), ζ and 1/ζ near s = 1 -/

/-- `zetaReg` is bounded on the closed disc of radius 1/10 about 1. -/
private lemma scLoc_zetaReg_bdd : ∃ M : ℝ, 0 ≤ M ∧
    ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 10), ‖zetaReg z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (1 : ℂ) (1 / 10)).exists_bound_of_continuousOn
    differentiable_zetaReg.continuous.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩

private lemma scLoc_zetaReg_lip : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : ℂ, ‖u‖ ≤ 1 / 40 → ‖zetaReg (1 + u) - 1‖ ≤ C * ‖u‖ := by
  obtain ⟨M, hM0, hM⟩ := scLoc_zetaReg_bdd
  refine ⟨20 * M, by positivity, fun u hu => ?_⟩
  have := scLoc_step (g := zetaReg) (c := 1) (B := M) differentiable_zetaReg.differentiableOn
    (fun z hz => hM z (Metric.ball_subset_closedBall hz)) (z := 1 + u) (by simpa using hu)
  rwa [zetaReg_one, add_sub_cancel_left] at this

/-- (s−1)ζ(s) = 1 + O(|s−1|) and |(s−1)ζ(s)| ≥ c > 0 for |s − 1| ≤ 1/40 (under RH for the
    lower bound). -/
theorem exists_zetaReg_local (hZ : ZetaRHBounds) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    ∀ u : ℂ, ‖u‖ ≤ 1 / 40 → ‖zetaReg (1 + u) - 1‖ ≤ C * ‖u‖ ∧ c ≤ ‖zetaReg (1 + u)‖ := by
  obtain ⟨C, hC0, hC⟩ := scLoc_zetaReg_lip
  obtain ⟨z0, hz0, hmin⟩ := (isCompact_closedBall (1 : ℂ) (1 / 40)).exists_isMinOn
    (Metric.nonempty_closedBall.2 (by norm_num))
    differentiable_zetaReg.continuous.norm.continuousOn
  have hre : 1 / 2 < z0.re := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz0
    have h := abs_re_le_norm (z0 - 1)
    rw [sub_re, one_re] at h
    linarith [neg_abs_le (z0.re - 1)]
  refine ⟨C, ‖zetaReg z0‖, hC0, norm_pos_iff.2 (zetaReg_ne_zero hZ hre), fun u hu =>
    ⟨hC u hu, ?_⟩⟩
  have hmem : 1 + u ∈ Metric.closedBall (1 : ℂ) (1 / 40) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hu
  exact isMinOn_iff.mp hmin _ hmem

/-- |ζ(1+u)| ≤ C/|u| for 0 < |u| ≤ 1/40. -/
theorem exists_norm_zeta_near_one_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ 1 / 40 → ‖riemannZeta (1 + u)‖ ≤ C / ‖u‖ := by
  obtain ⟨M, hM0, hM⟩ := scLoc_zetaReg_bdd
  refine ⟨M, hM0, fun u hu0 hu => ?_⟩
  have hne : 1 + u ≠ 1 := by simpa using hu0
  have hmem : 1 + u ∈ Metric.closedBall (1 : ℂ) (1 / 10) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith
  have h := hM _ hmem
  rw [zetaReg_of_ne hne, add_sub_cancel_left, norm_mul] at h
  have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  rw [le_div_iff₀ hpos]
  linarith

/-- |1/ζ(1+u)| ≤ C|u| for |u| ≤ 1/40 (under RH), with `zetaInvReg`. -/
theorem exists_norm_zetaInvReg_near_one_le (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : ℂ, ‖u‖ ≤ 1 / 40 → ‖zetaInvReg (1 + u)‖ ≤ C * ‖u‖ := by
  obtain ⟨C, c, hC0, hc, h⟩ := exists_zetaReg_local hZ
  refine ⟨1 / c, by positivity, fun u hu => ?_⟩
  have hl := (h u hu).2
  unfold zetaInvReg
  rw [add_sub_cancel_left, norm_div, div_le_iff₀ (hc.trans_le hl)]
  calc ‖u‖ = 1 / c * ‖u‖ * c := by field_simp
    _ ≤ 1 / c * ‖u‖ * ‖zetaReg (1 + u)‖ := by gcongr

/-! ## ζ and 1/ζ on Re z ≥ 1 + δ -/

/-- |ζ(z)| and |1/ζ(z)| are bounded on Re z ≥ 1 + δ (unconditional). -/
theorem exists_norm_zeta_le_of_one_add_le_re {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, 1 + δ ≤ z.re → ‖riemannZeta z‖ ≤ C ∧ ‖zetaInvReg z‖ ≤ C := by
  set x : ℂ := ((1 + δ : ℝ) : ℂ) with hx
  have hxre : x.re = 1 + δ := by rw [hx, ofReal_re]
  have hsx : Summable (fun n => ‖LSeries.term (1 : ℕ → ℂ) x n‖) :=
    (LSeriesSummable_one_iff.mpr (by rw [hxre]; linarith)).norm
  refine ⟨∑' n, ‖LSeries.term (1 : ℕ → ℂ) x n‖, tsum_nonneg fun n => norm_nonneg _,
    fun z hz => ?_⟩
  have hz1 : 1 < z.re := by linarith
  have hle1 : ∀ n, ‖LSeries.term (1 : ℕ → ℂ) z n‖ ≤ ‖LSeries.term (1 : ℕ → ℂ) x n‖ :=
    fun n => LSeries.norm_term_le_of_re_le_re _ (by rw [hxre]; exact hz) n
  have hle2 : ∀ n, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) z n‖ ≤
      ‖LSeries.term (1 : ℕ → ℂ) x n‖ := by
    intro n
    refine (LSeries.norm_term_le z ?_).trans (hle1 n)
    simp only [Pi.one_apply, norm_one]
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hs1 : Summable (fun n => ‖LSeries.term (1 : ℕ → ℂ) z n‖) :=
    hsx.of_nonneg_of_le (fun _ => norm_nonneg _) hle1
  have hs2 : Summable
      (fun n => ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) z n‖) :=
    hsx.of_nonneg_of_le (fun _ => norm_nonneg _) hle2
  have hne : z ≠ 1 := by rintro rfl; simp at hz1
  constructor
  · rw [← LSeries_one_eq_riemannZeta hz1]
    exact (norm_tsum_le_tsum_norm hs1).trans (Summable.tsum_le_tsum hle1 hs1 hsx)
  · have hprod := LSeries_one_mul_Lseries_moebius hz1
    rw [LSeries_one_eq_riemannZeta hz1] at hprod
    have hinv : (riemannZeta z)⁻¹ =
        LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) z :=
      inv_eq_of_mul_eq_one_right hprod
    rw [zetaInv_of_ne hne, hinv]
    exact (norm_tsum_le_tsum_norm hs2).trans (Summable.tsum_le_tsum hle2 hs2 hsx)

/-! ## Bounds for 1/ζ and (z − 1)ζ(z) on Re z ≥ 9/10 -/

/-- |1/ζ(z)| ≤ C (|Im z| + 3)^{1/16} on Re z ≥ 9/10 (under RH; `zetaInvReg`, which is 0 at 1). -/
theorem exists_norm_zetaInvReg_le (hZ : ZetaRHBounds) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, 9 / 10 ≤ z.re → ‖zetaInvReg z‖ ≤ C * (|z.im| + 3) ^ (1 / 16 : ℝ) := by
  obtain ⟨C4, hC4⟩ := hZ.zeta_pm (1 / 16) (by norm_num) le_rfl
  obtain ⟨C5, hC5⟩ := hZ.inv_bounded_low (1 / 16) (by norm_num) le_rfl
  set CH := max (max C4 C5) 0
  have hCH0 : 0 ≤ CH := le_max_right _ _
  refine ⟨CH, hCH0, fun u hu' => ?_⟩
  have hu : 1 / 2 + 1 / 16 ≤ u.re := by linarith
  have hX1 : 1 ≤ (|u.im| + 3) ^ (1 / 16 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg u.im]) (by norm_num)
  by_cases hu1 : u = 1
  · rw [hu1]; unfold zetaInvReg; simp only [sub_self, zero_div, norm_zero]; positivity
  rw [zetaInv_of_ne hu1]
  rcases le_or_gt 2 |u.im| with ht | ht
  · exact (hC4 u hu ht).2.2.trans (by gcongr; exact le_max_of_le_left (le_max_left _ _))
  · calc _ ≤ C5 := (hC5 u hu ht.le hu1).2
      _ ≤ CH * 1 := by rw [mul_one]; exact le_max_of_le_left (le_max_right _ _)
      _ ≤ _ := by gcongr

/-- `zetaInvReg` is holomorphic on Re z > 1/2 under RH. -/
theorem differentiableAt_zetaInvReg (hZ : ZetaRHBounds) {z : ℂ} (hz : 1 / 2 < z.re) :
    DifferentiableAt ℂ zetaInvReg z :=
  (differentiableAt_id.sub_const 1).div (differentiable_zetaReg z) (zetaReg_ne_zero hZ hz)

/-- |(z − 1)ζ(z)| ≤ C|z − 1| (|Im z| + 3)^{1/10} on Re z ≥ 9/10, |z − 1| ≥ 1/80. -/
theorem exists_norm_zetaReg_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, 9 / 10 ≤ z.re → 1 / 80 ≤ ‖z - 1‖ →
      ‖zetaReg z‖ ≤ C * ‖z - 1‖ * (|z.im| + 3) ^ (1 / 10 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := zetaStrip_bound (σ₀ := 9 / 10) (δ := 1 / 80) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C, hC0, fun z hz hz1 => ?_⟩
  have hne : z ≠ 1 := by rintro rfl; simp at hz1; norm_num at hz1
  have h := hC z hz hz1
  have he : (1 : ℝ) - 9 / 10 = 1 / 10 := by norm_num
  rw [he] at h
  rw [zetaReg_of_ne hne, norm_mul]
  calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ ‖z - 1‖ * (C * (|z.im| + 3) ^ (1 / 10 : ℝ)) := by
        gcongr
    _ = _ := by ring

end ZetaGap.Paper1
