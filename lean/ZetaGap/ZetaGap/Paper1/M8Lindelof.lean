/-
  ZetaGap/Paper1/M8Lindelof.lean -- the literature part of Lemma lem:lindelof of paper 1
  (lines 932-953 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`), proved (milestone M8).

  **`lindelofBounds_holds : LindelofBounds`**, unconditionally: the structure carries the
  nonvanishing of L(s,ψ) on Re s > 1/2 inside each clause, and that is all the proof uses.
  The paper's proof (lines 944-952): Titchmarsh §14.2, Theorem 14.2, applied to L(s,ψ)
  uniformly in K, using the analyticity of log L on σ > 1/2, a polynomial bound for L, and a
  bound for log L on σ ≥ 1 + η. Here: for Re s ≥ 5/4 the Dirichlet series of L and 1/L
  (`LFunction_dirS_bounds_M8`); for 1/2 + ε ≤ Re s < 5/4, `lindelof_core_M8` (M8Core) with
  c = 2 + it, A = log(1 + 4K(|t|+4)) (from `norm_LFunction_le_poly_M8`, since
  ‖z‖ ≤ |t| + 4 and Re z ≥ 1/2 on B(c, 3/2 − ε/4)), B = log S + 1, and η = ε; then
  A ≤ log 6 + log X gives ‖L(s,ψ)‖^{±1} ≤ e^{ε log 6 + C₀} X^ε, X = K(|t|+3).
  Imprimitive ψ need no reduction to the primitive character: the hypothesis is the
  nonvanishing of L(s,ψ) itself, and the polynomial and Dirichlet-series bounds hold for
  every character.
  Junk values: L(s,ψ) is entire for ψ ≠ 1; its logarithm is the holomorphic one of M8Core on
  a disc inside Re s > 1/2, never `Complex.log ∘ L`.
-/
import ZetaGap.Paper1.M8Core
import ZetaGap.Paper1.M8Dirichlet
import ZetaGap.Paper1.S4Lindelof

open Complex Metric Set DirichletCharacter

namespace ZetaGap.Paper1

/-- Points of the ball B(c, r) with c = 2 + it have real part > 2 − r. -/
theorem re_gt_of_mem_ball_M8 {c z : ℂ} {r : ℝ} (hz : z ∈ ball c r) : c.re - r < z.re := by
  rw [mem_ball, dist_eq_norm] at hz
  have := abs_re_le_norm (z - c); rw [sub_re] at this
  have := neg_abs_le (z.re - c.re); linarith

/-- The norm of a point of B(c, r) is at most ‖c‖ + r. -/
theorem norm_le_of_mem_ball_M8 {c z : ℂ} {r : ℝ} (hz : z ∈ ball c r) : ‖z‖ ≤ ‖c‖ + r := by
  rw [mem_ball, dist_eq_norm] at hz
  have := norm_le_norm_add_norm_sub' z c
  have h2 : ‖z - c‖ = ‖z - c‖ := rfl
  linarith [norm_sub_rev z c]

/-- ‖2 + it‖ ≤ 2 + |t|. -/
theorem norm_two_add_le_M8 (t : ℝ) : ‖(2 : ℂ) + t * I‖ ≤ 2 + |t| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp

/-- ‖s − (2 + i Im s)‖ = 2 − Re s for Re s ≤ 2. -/
theorem norm_sub_center_M8 {s : ℂ} (hs : s.re ≤ 2) : ‖s - (2 + s.im * I)‖ ≤ 2 - s.re := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, sub_im, add_im, im_ofNat, mul_im, zero_add, abs_zero]
  rw [abs_of_nonpos (by linarith)]; linarith

/-- The upper bound on the centre-disc and the lower bound at the centre, for any character:
    with S = Σ n^{−5/4} and B = log S + 1, ‖L(z,χ)‖ ≤ e^B on B(c, 3/4) when Re c = 2, and
    ‖L(c,χ)‖ ≥ e^{−B}. -/
theorem dirS_exp_bounds_M8 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {c : ℂ}
    (hc : c.re = 2) :
    (∀ z ∈ ball c (3 / 4), ‖LFunction χ z‖ ≤ Real.exp (Real.log dirS_M8 + 1)) ∧
    Real.exp (-(Real.log dirS_M8 + 1)) ≤ ‖LFunction χ c‖ := by
  have hS1 := one_le_dirS_M8
  have hS0 : 0 < dirS_M8 := by linarith
  have hSexp : dirS_M8 ≤ Real.exp (Real.log dirS_M8 + 1) := by
    rw [Real.exp_add, Real.exp_log hS0]
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  constructor
  · intro z hz
    have hre : 5 / 4 ≤ z.re := by have := re_gt_of_mem_ball_M8 hz; linarith
    exact (LFunction_dirS_bounds_M8 χ hre).2.1.trans hSexp
  · obtain ⟨hne, -, hinv⟩ := LFunction_dirS_bounds_M8 χ (s := c) (by rw [hc]; norm_num)
    rw [norm_inv] at hinv
    have hpos : 0 < ‖LFunction χ c‖ := norm_pos_iff.mpr hne
    have h1 : dirS_M8⁻¹ ≤ ‖LFunction χ c‖ := by
      rw [inv_le_comm₀ hS0 hpos]; exact hinv
    refine le_trans ?_ h1
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hS0]
    apply inv_anti₀ hS0
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith

/-- From |log ‖w‖| ≤ a (w ≠ 0): ‖w‖ ≤ e^a and ‖w⁻¹‖ ≤ e^a. -/
theorem norm_and_inv_le_of_abs_log_le_M8 {w : ℂ} (hw : w ≠ 0) {a : ℝ}
    (h : |Real.log ‖w‖| ≤ a) : ‖w‖ ≤ Real.exp a ∧ ‖w⁻¹‖ ≤ Real.exp a := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [abs_le] at h
  constructor
  · rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr h.2
  · rw [norm_inv, ← Real.exp_log hpos, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)

/-- **The literature input of Lemma lem:lindelof, proved** (Titchmarsh §14.2 for L(s,ψ)):
    `LindelofBounds` holds. For each 0 < ε ≤ 1/16 there is C(ε) such that for every
    non-principal ψ modulo K ≥ 2 with L(s,ψ) ≠ 0 on Re s > 1/2 and every s with
    Re s ≥ 1/2 + ε, ‖L(s,ψ)‖ ≤ C(K(|t|+3))^ε and ‖L(s,ψ)⁻¹‖ ≤ C(K(|t|+3))^ε.
    Proof: for Re s ≥ 5/4 the Dirichlet series of L and of 1/L = Σ μψ n^{−s}; for
    Re s < 5/4 `lindelof_core_M8` (Borel–Carathéodory and three circles for the holomorphic
    logarithm of L on B(2+it, 3/2−ε/4), which is zero-free by the hypothesis) with
    A = log(1 + 4K(|t|+4)) from the polynomial bound `norm_LFunction_le_poly_M8`. -/
theorem lindelofBounds_holds : LindelofBounds := by
  refine ⟨fun ε hε hε1 => ?_⟩
  have hS1 := one_le_dirS_M8
  set B : ℝ := Real.log dirS_M8 + 1 with hBdef
  have hB : 0 < B := by have := Real.log_nonneg hS1; linarith
  obtain ⟨C0, hC0⟩ := lindelof_core_M8 (ε := ε) (η := ε) (B := B) hε (by linarith) hε hB
  set E : ℝ := Real.exp (ε * Real.log 6 + C0) with hE
  refine ⟨dirS_M8 + E, ?_⟩
  intro K _ ψ hK hψ hnz s hs
  set X : ℝ := (K : ℝ) * (|s.im| + 3) with hX
  have hK1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hX6 : 6 ≤ X := by
    have : 0 ≤ |s.im| := abs_nonneg _
    rw [hX]; nlinarith
  have hXε : 1 ≤ X ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hE0 : 0 < E := Real.exp_pos _
  rcases le_or_gt (5 / 4) s.re with h54 | h54
  · obtain ⟨-, h1, h2⟩ := LFunction_dirS_bounds_M8 ψ h54
    have hS0 : 0 ≤ dirS_M8 := by linarith
    constructor <;> nlinarith
  · set t : ℝ := s.im with ht
    set c : ℂ := 2 + t * I with hc
    have hcre : c.re = 2 := by simp [hc]
    set A : ℝ := Real.log (1 + 4 * K * (|t| + 4)) with hA
    have hpoly0 : 0 < 4 * (K : ℝ) * (|t| + 4) := by positivity
    have hApos : 0 < A := Real.log_pos (by linarith)
    obtain ⟨hcB, hcc⟩ := dirS_exp_bounds_M8 ψ hcre
    have hball : ∀ z ∈ ball c (3 / 2 - ε / 4), 1 / 2 + ε / 4 < z.re := by
      intro z hz; have := re_gt_of_mem_ball_M8 hz; rw [hcre] at this; linarith
    have hdA : ∀ z ∈ ball c (3 / 2 - ε / 4), ‖LFunction ψ z‖ ≤ Real.exp A := by
      intro z hz
      have hre := hball z hz
      have hre0 : 0 < z.re := by linarith
      rw [hA, Real.exp_log (by linarith)]
      refine (norm_LFunction_le_poly_M8 hψ hre0).trans ?_
      have hz1 : ‖z‖ ≤ |t| + 4 := by
        have := norm_le_of_mem_ball_M8 hz
        have := norm_two_add_le_M8 t
        linarith
      have hz2 : 2 * (K : ℝ) / z.re ≤ 4 * K := by
        rw [div_le_iff₀ hre0]; nlinarith
      have : ‖z‖ * (2 * K / z.re) ≤ (|t| + 4) * (4 * K) :=
        mul_le_mul hz1 hz2 (by positivity) (by positivity)
      linarith
    have hsc : ‖s - c‖ ≤ 3 / 2 - ε := by
      have := norm_sub_center_M8 (s := s) (by linarith)
      rw [hc, ht]; linarith
    have key := hC0 (LFunction ψ) c A hApos (differentiable_LFunction hψ).differentiableOn
      (fun z hz => hnz z (by have := hball z hz; linarith)) hdA hcB hcc s hsc
    have hne : LFunction ψ s ≠ 0 := hnz s (by linarith)
    -- A ≤ log 6 + log X
    have hAX : A ≤ Real.log 6 + Real.log X := by
      rw [← Real.log_mul (by norm_num) (by linarith), hA]
      apply Real.log_le_log (by linarith)
      have : 0 ≤ |t| := abs_nonneg _
      rw [hX]; nlinarith
    have hbound : ε * A + C0 ≤ (ε * Real.log 6 + C0) + Real.log X * ε := by nlinarith
    have hexp : Real.exp (ε * A + C0) ≤ E * X ^ ε := by
      rw [hE, Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
      exact Real.exp_le_exp.mpr hbound
    obtain ⟨h1, h2⟩ := norm_and_inv_le_of_abs_log_le_M8 hne key
    have hS0 : 0 ≤ dirS_M8 := by linarith
    have : E * X ^ ε ≤ (dirS_M8 + E) * X ^ ε := by nlinarith
    exact ⟨by linarith, by linarith⟩

end ZetaGap.Paper1
