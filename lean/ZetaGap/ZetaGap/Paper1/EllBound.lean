/-
  ZetaGap/Paper1/EllBound.lean -- Lemma 5.2(c), first inequality:
  |ℓ_κ(1/2+it) − L| ≤ log(|t|+2) + 6 (Lemma 5.2, lines 1492-1507, the
  inequality at line 1503; proof in Appendix A, lines 2487-2501), from the
  vendored digamma facts of zeta-23
  (`Zeta23.StirlingVert.re_digamma_stirling`, `Zeta23.MuFields.re_digamma_vertical`,
  `Zeta23.MuFields.re_digamma_mono`, `Zeta23.digamma_conj`).

  The paper's proof: for |t| ≥ 2 Stirling (Lemma 3.1(a)) with constant 1;
  for |t| ≤ 2 the series and the monotonicity of Re ψ(x+iy) in |y|, with
  |ψ(1/4)| < 4.23. Here the split is at |t| = 4 (the vendored Stirling
  bound is 4/t² at the half-height t/2) and the lower bound Re ψ(a) ≥ −γ − 1/a
  ≥ −2/3 − 4 is used in place of the numerical value of ψ(1/4); the
  constant 6 of the paper is kept.
-/
import ZetaGap.Paper1.ExplicitFormula
import ZetaGap.Upstream.ThmE.GammaFactsChiProof

open Complex

namespace ZetaGap.Paper1

/-- Re ψ(a + iy) is even in y (from ψ(z̄) = ψ(z)̄). -/
theorem re_digamma_neg (a y : ℝ) :
    (Complex.digamma ((a : ℂ) + I * (-y : ℝ))).re = (Complex.digamma ((a : ℂ) + I * y)).re := by
  have h := Zeta23.digamma_conj ((a : ℂ) + I * y)
  have hc : (starRingEnd ℂ) ((a : ℂ) + I * y) = (a : ℂ) + I * (-y : ℝ) := by
    apply Complex.ext <;> simp
  rw [hc] at h
  rw [h, Complex.conj_re]

/-- Re ψ(a) ≥ −γ − 1/a for 0 < a < 1 (the series has non-negative terms). -/
theorem re_digamma_zero_ge {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    -Real.eulerMascheroniConstant - 1 / a ≤ (Complex.digamma ((a : ℂ) + I * (0 : ℝ))).re := by
  rw [Zeta23.MuFields.re_digamma_vertical ha0 ha1 0]
  have hS : 0 ≤ ∑' n : ℕ,
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + (0 : ℝ) ^ 2)) := by
    apply tsum_nonneg
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hna : (0 : ℝ) < (n : ℝ) + 1 + a := by positivity
    have hpos : (0 : ℝ) < ((n : ℝ) + 1 + a) ^ 2 + (0 : ℝ) ^ 2 := by positivity
    rw [sub_nonneg, div_le_div_iff₀ hpos hn]
    nlinarith
  have h2 : a / (a ^ 2 + (0 : ℝ) ^ 2) = 1 / a := by
    field_simp; ring
  rw [h2]
  linarith

/-- Re ψ(a + 2i) ≤ 2 for 0 < a ≤ 1 (Stirling at height 2: ≤ (1/2)log(a²+4) + 1). -/
theorem re_digamma_two_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (Complex.digamma ((a : ℂ) + I * ((2 : ℝ) : ℂ))).re ≤ 2 := by
  have hst := Zeta23.StirlingVert.re_digamma_stirling ha0 ha1 (t := 2) (by rw [abs_two]; norm_num)
  have hlog : Real.log (a ^ 2 + 2 ^ 2) ≤ 2 := by
    have h5 : a ^ 2 + 2 ^ 2 ≤ 5 := by nlinarith
    have he : (5 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith
    calc Real.log (a ^ 2 + 2 ^ 2) ≤ Real.log (Real.exp 2) :=
          Real.log_le_log (by positivity) (h5.trans he)
      _ = 2 := Real.log_exp 2
  have habs := (abs_le.mp hst).2
  have h4 : (4 : ℝ) / 2 ^ 2 = 1 := by norm_num
  rw [h4] at habs
  generalize hL : Real.log (a ^ 2 + 2 ^ 2) = Lg at habs hlog
  linarith

/-- For 1/4 ≤ a < 1 and |y| ≤ 2: −14/3 ≤ Re ψ(a + iy) ≤ 2. -/
theorem re_digamma_bounds {a : ℝ} (ha4 : 1 / 4 ≤ a) (ha1 : a < 1) {y : ℝ} (hy : |y| ≤ 2) :
    -14 / 3 ≤ (Complex.digamma ((a : ℂ) + I * y)).re ∧
      (Complex.digamma ((a : ℂ) + I * y)).re ≤ 2 := by
  have ha0 : 0 < a := by linarith
  have hmono := Zeta23.MuFields.re_digamma_mono ha0 ha1
  -- reduce to y ≥ 0 by evenness
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 2 →
      -14 / 3 ≤ (Complex.digamma ((a : ℂ) + I * y)).re ∧
        (Complex.digamma ((a : ℂ) + I * y)).re ≤ 2 := by
    intro y hy0 hy2
    constructor
    · have h1 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy0) hy0
      simp only at h1
      have h2 := re_digamma_zero_ge ha0 ha1
      have hγ := Real.eulerMascheroniConstant_lt_two_thirds
      have h3 : 1 / a ≤ 4 := by
        rw [div_le_iff₀ ha0]; linarith
      exact le_trans (by linarith) (le_trans h2 h1)
    · have h1 := hmono (Set.mem_Ici.mpr hy0) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2)) hy2
      simp only at h1
      exact h1.trans (re_digamma_two_le ha0 ha1.le)
  rcases le_or_gt 0 y with hy0 | hy0
  · exact key y hy0 (by rwa [abs_of_nonneg hy0] at hy)
  · have := key (-y) (by linarith) (by rw [abs_of_neg hy0] at hy; linarith)
    rw [re_digamma_neg a y] at this
    exact this

/-- log π ≤ 4/3 (π < 3.15 < 1 + 4/3 + (4/3)²/2 ≤ e^{4/3}). -/
theorem log_pi_le : Real.log Real.pi ≤ 4 / 3 := by
  have hπ := Real.pi_pos
  have h1 : Real.pi ≤ Real.exp (4 / 3) := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)
    have := Real.pi_lt_d2
    linarith
  calc Real.log Real.pi ≤ Real.log (Real.exp (4 / 3)) := Real.log_le_log hπ h1
    _ = 4 / 3 := Real.log_exp _

/-- The digamma argument of `ellHalf` in the vendored form a + i(t/2), a = 1/4 + κ/2. -/
theorem ellHalf_eq (κ q : ℕ) (t : ℝ) :
    ellHalf κ q t = Real.log (q / Real.pi) +
      (Complex.digamma (((1 / 4 + (κ : ℝ) / 2 : ℝ) : ℂ) + I * ((t / 2 : ℝ) : ℂ))).re := by
  unfold ellHalf
  congr 3
  push_cast
  ring

/-- **Lemma 5.2(c), first inequality** (line 1503): for κ ∈ {0,1},
    q ≥ 1 and real t, |ℓ_κ(1/2+it) − L| ≤ log(|t|+2) + 6. -/
theorem ellHalf_sub_Lq_le {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) (t : ℝ) :
    |ellHalf κ q t - Lq q| ≤ Real.log (|t| + 2) + 6 := by
  have hπ := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlogπ := log_pi_le
  have hlogπ0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlt2 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  set a : ℝ := 1 / 4 + (κ : ℝ) / 2 with ha
  have ha4 : 1 / 4 ≤ a := by
    have : (0 : ℝ) ≤ (κ : ℝ) / 2 := by positivity
    rw [ha]; linarith
  have ha1 : a < 1 := by
    rw [ha]
    have : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    linarith
  have ha0 : 0 < a := by linarith
  rw [ellHalf_eq, Lq, Real.log_div hq0.ne' hπ.ne']
  have hgoal : ∀ D : ℝ, Real.log q - Real.log Real.pi + D - Real.log q = D - Real.log Real.pi := by
    intro D; ring
  rw [hgoal]
  rcases le_or_gt |t| 4 with ht | ht
  · -- |t| ≤ 4: monotonicity and the series
    have hy : |t / 2| ≤ 2 := by rw [abs_div, abs_two]; linarith
    have hb := re_digamma_bounds ha4 ha1 hy
    set R := (Complex.digamma ((a : ℂ) + I * ((t / 2 : ℝ) : ℂ))).re
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  · -- |t| ≥ 4: Stirling at height t/2
    have hy : 1 / 2 ≤ |t / 2| := by rw [abs_div, abs_two]; linarith
    have hst := Zeta23.StirlingVert.re_digamma_stirling ha0 ha1.le hy
    have ht2 : (t / 2) ^ 2 = t ^ 2 / 4 := by ring
    have ht4 : 16 ≤ t ^ 2 := by
      have h4 : (4 : ℝ) ≤ |t| := ht.le
      have : (4 : ℝ) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
      rw [sq_abs] at this
      linarith
    have hbd : 4 / (t / 2) ^ 2 ≤ 1 := by
      rw [ht2, div_le_one (by positivity)]; linarith
    have habs := abs_le.mp (hst.trans hbd)
    -- 1 ≤ a² + (t/2)² ≤ (|t|+2)²
    have hlo : 0 ≤ Real.log (a ^ 2 + (t / 2) ^ 2) := by
      apply Real.log_nonneg; rw [ht2]; nlinarith
    have hhi : Real.log (a ^ 2 + (t / 2) ^ 2) ≤ 2 * Real.log (|t| + 2) := by
      have h2 : 2 * Real.log (|t| + 2) = Real.log ((|t| + 2) ^ 2) := by
        rw [Real.log_pow]; norm_num
      rw [h2]
      apply Real.log_le_log (by positivity)
      rw [ht2]
      have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      nlinarith [abs_nonneg t]
    set R := (Complex.digamma ((a : ℂ) + I * ((t / 2 : ℝ) : ℂ))).re
    set Lg := Real.log (a ^ 2 + (t / 2) ^ 2)
    rw [abs_le]
    constructor <;> linarith [habs.1, habs.2]

end ZetaGap.Paper1
