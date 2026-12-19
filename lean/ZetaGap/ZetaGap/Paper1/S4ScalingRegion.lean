/-
  ZetaGap/Paper1/S4ScalingRegion.lean -- the region of the analytic continuation in s of
  (eq:D1int), (eq:D2int) (paper 1, lines 1256-1259: "followed by analytic continuation in s with
  Re w = Re w' = 1 fixed, for 0 < |s − 1| ≤ 1/20"; milestone M6f).

  `VSc ρ` is the strip 19/20 < Re s < 3/2 minus the closed square |Re s − 1| ≤ ρ, |Im s| ≤ ρ
  (which contains the closed disc |s − 1| ≤ ρ). It is open and preconnected for 0 < ρ < 1/20
  (`isPreconnected_VSc`: a chain of four convex pieces), contains the circle |s − 1| = 2ρ
  (`mem_VSc_of_norm`) and the strip 6/5 < Re s < 3/2. Two functions holomorphic on `VSc ρ`
  that agree on 6/5 < Re s < 3/2 agree on `VSc ρ` (`eqOn_VSc`, the identity theorem).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingDefs

open Complex Filter Topology Set

namespace ZetaGap.Paper1

/-- The strip 19/20 < Re s < 3/2 minus the closed square of half-side ρ about 1. -/
def VSc (ρ : ℝ) : Set ℂ :=
  {s | 19 / 20 < s.re ∧ s.re < 3 / 2 ∧ (ρ < |s.re - 1| ∨ ρ < |s.im|)}

theorem isOpen_VSc (ρ : ℝ) : IsOpen (VSc ρ) := by
  have h1 : IsOpen {s : ℂ | 19 / 20 < s.re} := isOpen_lt continuous_const continuous_re
  have h2 : IsOpen {s : ℂ | s.re < 3 / 2} := isOpen_lt continuous_re continuous_const
  have h3 : IsOpen {s : ℂ | ρ < |s.re - 1|} :=
    isOpen_lt continuous_const ((continuous_re.sub continuous_const).abs)
  have h4 : IsOpen {s : ℂ | ρ < |s.im|} := isOpen_lt continuous_const continuous_im.abs
  exact h1.inter (h2.inter (h3.union h4))

/-- A strip piece cut by a real-linear inequality is convex. -/
private theorem convex_piece (f : ℂ → ℝ) (hf : IsLinearMap ℝ f) (c : ℝ) :
    Convex ℝ {s : ℂ | 19 / 20 < s.re ∧ s.re < 3 / 2 ∧ c < f s} := by
  have hre : IsLinearMap ℝ (fun s : ℂ => s.re) := ⟨fun a b => by simp, fun a b => by simp⟩
  have e : {s : ℂ | 19 / 20 < s.re ∧ s.re < 3 / 2 ∧ c < f s} =
      {s : ℂ | 19 / 20 < s.re} ∩ ({s : ℂ | s.re < 3 / 2} ∩ {s : ℂ | c < f s}) := by
    ext s; simp
  rw [e]
  exact (convex_halfSpace_gt hre _).inter ((convex_halfSpace_lt hre _).inter
    (convex_halfSpace_gt hf _))

theorem isPreconnected_VSc {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1 / 20) :
    IsPreconnected (VSc ρ) := by
  have hre : IsLinearMap ℝ (fun s : ℂ => s.re) := ⟨fun a b => by simp, fun a b => by simp⟩
  have him : IsLinearMap ℝ (fun s : ℂ => s.im) := ⟨fun a b => by simp, fun a b => by simp⟩
  have hnre : IsLinearMap ℝ (fun s : ℂ => -s.re) :=
    ⟨fun a b => by simp; ring, fun a b => by simp⟩
  have hnim : IsLinearMap ℝ (fun s : ℂ => -s.im) :=
    ⟨fun a b => by simp; ring, fun a b => by simp⟩
  set Ri := {s : ℂ | 19 / 20 < s.re ∧ s.re < 3 / 2 ∧ 1 + ρ < s.re}
  set Le := {s : ℂ | 19 / 20 < s.re ∧ s.re < 3 / 2 ∧ -(1 - ρ) < -s.re}
  set To := {s : ℂ | 19 / 20 < s.re ∧ s.re < 3 / 2 ∧ ρ < s.im}
  set Bo := {s : ℂ | 19 / 20 < s.re ∧ s.re < 3 / 2 ∧ ρ < -s.im}
  have cRi : IsPreconnected Ri := (convex_piece _ hre _).isPreconnected
  have cLe : IsPreconnected Le := (convex_piece _ hnre _).isPreconnected
  have cTo : IsPreconnected To := (convex_piece _ him _).isPreconnected
  have cBo : IsPreconnected Bo := (convex_piece _ hnim _).isPreconnected
  have eV : VSc ρ = ((Le ∪ To) ∪ Ri) ∪ Bo := by
    ext s
    simp only [VSc, Ri, Le, To, Bo, mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨h1, h2, h3 | h3⟩
      · rcases lt_abs.mp h3 with h | h
        · exact Or.inl (Or.inr ⟨h1, h2, by linarith⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨h1, h2, by linarith⟩))
      · rcases lt_abs.mp h3 with h | h
        · exact Or.inl (Or.inl (Or.inr ⟨h1, h2, h⟩))
        · exact Or.inr ⟨h1, h2, h⟩
    · rintro (((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, Or.inl (lt_abs.mpr (Or.inr (by linarith)))⟩
      · exact ⟨h1, h2, Or.inr (lt_abs.mpr (Or.inl h3))⟩
      · exact ⟨h1, h2, Or.inl (lt_abs.mpr (Or.inl (by linarith)))⟩
      · exact ⟨h1, h2, Or.inr (lt_abs.mpr (Or.inr h3))⟩
  rw [eV]
  -- the four pieces form a chain: Le ∩ To, To ∩ Ri, Le ∩ Bo
  have p1 : (⟨1 - ρ - (1 / 20 - ρ) / 2, 1⟩ : ℂ) ∈ Le ∧ (⟨1 - ρ - (1 / 20 - ρ) / 2, 1⟩ : ℂ) ∈ To := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp <;> linarith
  have p2 : (⟨5 / 4, 1⟩ : ℂ) ∈ Le ∪ To ∧ (⟨5 / 4, 1⟩ : ℂ) ∈ Ri := by
    refine ⟨Or.inr ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp <;> norm_num <;> linarith
  have p3 : (⟨1 - ρ - (1 / 20 - ρ) / 2, -1⟩ : ℂ) ∈ (Le ∪ To) ∪ Ri ∧
      (⟨1 - ρ - (1 / 20 - ρ) / 2, -1⟩ : ℂ) ∈ Bo := by
    refine ⟨Or.inl (Or.inl ⟨?_, ?_, ?_⟩), ⟨?_, ?_, ?_⟩⟩ <;> simp <;> linarith
  exact (((cLe.union _ p1.1 p1.2 cTo).union _ p2.1 p2.2 cRi).union _ p3.1 p3.2 cBo)

/-- The circle |s − 1| = 2ρ lies in `VSc ρ` (0 < ρ < 1/40). -/
theorem mem_VSc_of_norm {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1 / 40) {s : ℂ}
    (hs : ‖s - 1‖ = 2 * ρ) : s ∈ VSc ρ := by
  have hre : |(s - 1).re| ≤ ‖s - 1‖ := abs_re_le_norm _
  have hsq : ‖s - 1‖ ^ 2 = (s - 1).re ^ 2 + (s - 1).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [sub_re, one_re] at hre
  refine ⟨?_, ?_, ?_⟩
  · have := neg_abs_le (s.re - 1); rw [hs] at hre; linarith
  · have := le_abs_self (s.re - 1); rw [hs] at hre; linarith
  · by_contra hcon
    push Not at hcon
    have h1 : (s.re - 1) ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcon.1 2
    have h2 : s.im ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcon.2 2
    rw [hs] at hsq
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hsq
    nlinarith

/-- `VSc ρ` contains the strip 6/5 < Re s < 3/2. -/
theorem mem_VSc_of_re {ρ : ℝ} (hρ1 : ρ < 1 / 5) {s : ℂ} (h1 : 6 / 5 < s.re) (h2 : s.re < 3 / 2) :
    s ∈ VSc ρ :=
  ⟨by linarith, h2, Or.inl (by rw [abs_of_pos (by linarith)]; linarith)⟩

/-- Points of `VSc ρ` are at distance > ρ from 1. -/
theorem norm_sub_one_gt_of_mem_VSc {ρ : ℝ} {s : ℂ} (hs : s ∈ VSc ρ) : ρ < ‖s - 1‖ := by
  rcases hs.2.2 with h | h
  · have := abs_re_le_norm (s - 1); simp only [sub_re, one_re] at this; linarith
  · have := abs_im_le_norm (s - 1); simp only [sub_im, one_im, sub_zero] at this; linarith

/-- **The identity theorem on `VSc ρ`**: two functions holomorphic on `VSc ρ` that agree on
    6/5 < Re s < 3/2 agree on `VSc ρ`. -/
theorem eqOn_VSc {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1 / 20) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (VSc ρ)) (hg : DifferentiableOn ℂ g (VSc ρ))
    (hfg : ∀ s : ℂ, 6 / 5 < s.re → s.re < 3 / 2 → f s = g s) : Set.EqOn f g (VSc ρ) := by
  have h0 : ((13 / 10 : ℝ) : ℂ) ∈ VSc ρ := mem_VSc_of_re (by linarith) (by simp; norm_num)
    (by simp; norm_num)
  refine (hf.analyticOnNhd (isOpen_VSc ρ)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (isOpen_VSc ρ)) (isPreconnected_VSc hρ hρ1) h0 ?_
  have hU : IsOpen {s : ℂ | 6 / 5 < s.re ∧ s.re < 3 / 2} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  filter_upwards [hU.mem_nhds (by simp; norm_num : ((13 / 10 : ℝ) : ℂ) ∈
    {s : ℂ | 6 / 5 < s.re ∧ s.re < 3 / 2})] with s hs
  exact hfg s hs.1 hs.2

end ZetaGap.Paper1
