/-
  ZetaGap/Paper1/S4RedShift.lean -- the line shift in the proof of Proposition prop:reduction
  of paper 1 (Section 4.5, lines 1155-1162 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`;
  milestone M6d): "Move the line to Re s = 1/2+2ε. The only pole in between is s = 1."

  `reduction_general`: for any family D_c(s;l,k') that equals D(s;l,k') = Σ_{(m,k')=1}a(ml)m^{−s}
  on Re s > 1 (squarefree l prime to k'), is holomorphic on {Re s > 1/2} ∖ {1}, has a pole of
  order at most 5 at s = 1, and obeys the bound of Lemma lem:Dnu with constant C_D, and for Ŵ
  with |Ŵ(s)| ≤ C_W 𝒦(1+|t|)^{−2} on 1/2 ≤ σ ≤ 3/2 (Theorem 3.5(ii)):
    |Main_ν − ((q−1)/q) Res_{s=1}[Ŵ(s)q^s𝒟_c(s)]| ≤ (2π)^{−1} C_W 𝒦 q^{1/2+2ε} P̄ C_D S J,
  where S = Σ_{kl≤y} k^{−1/2+2ε}/(lφ(k)) τ₄(l)κ(lkq)³(log 3lkq)³ (`Sred`), P̄ bounds |b|
  (`Pbound`) and J = 3∫(1+|t|)^{−(2−5ε)} dt. The residue is `resCirc` (S4Residue.lean), the
  circle integral (2πi)^{−1}∮_{|s−1|=r}, for any 0 < r < 1/2.

  Junk values: all line integrals have integrable integrands (the majorant of the horizontal
  segments also gives integrability on the two lines, `lineInt_sub_eq_resCirc_of_bound`); the
  residue is a circle integral of a function holomorphic on the punctured disc, with the pole
  of finite order supplied as a hypothesis (no use of junk values of ζ at 1).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4RedMellin
import ZetaGap.Paper1.S4DnuBound
import ZetaGap.Paper1.S4Residue
import ZetaGap.Paper1.KernelLargeT

open DirichletCharacter Complex MeasureTheory Filter Topology

namespace ZetaGap.Paper1

/-- S(x) := Σ_{kl≤y} k^{x−1}/(lφ(k)) τ₄(l)κ(lkq)³(log 3lkq)³ over coprime squarefree k, l. -/
noncomputable def Sred (θ : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, ∑ l ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
    (if k * l ≤ ⌊ylen θ q⌋₊ ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l then
      (k : ℝ) ^ (x - 1) / ((l : ℝ) * (Nat.totient k : ℝ)) *
        ((tauJ 4 l : ℝ) * kappaH (l * (k * q)) ^ 3 *
          Real.log (3 * ((l * (k * q) : ℕ) : ℝ)) ^ 3)
    else 0)

theorem Sred_term_nonneg (k l q : ℕ) (x : ℝ) :
    0 ≤ (k : ℝ) ^ (x - 1) / ((l : ℝ) * (Nat.totient k : ℝ)) *
        ((tauJ 4 l : ℝ) * kappaH (l * (k * q)) ^ 3 *
          Real.log (3 * ((l * (k * q) : ℕ) : ℝ)) ^ 3) := by
  have hκ := kappaH_pos (l * (k * q))
  rcases Nat.eq_zero_or_pos (l * (k * q)) with h0 | h0
  · rw [h0]; simp
  · have := one_le_log_three_mul h0
    positivity

theorem Sred_mono (θ : ℝ) (q : ℕ) {x x' : ℝ} (hx : x ≤ x') :
    Sred θ q x ≤ Sred θ q x' := by
  unfold Sred
  refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => ?_
  split_ifs
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hl0 : 0 < l := (Finset.mem_Icc.mp hl).1
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have h0 : 0 ≤ (tauJ 4 l : ℝ) * kappaH (l * (k * q)) ^ 3 *
        Real.log (3 * ((l * (k * q) : ℕ) : ℝ)) ^ 3 := by
      rcases Nat.eq_zero_or_pos (l * (k * q)) with h0 | h0
      · rw [h0]; simp
      · have := one_le_log_three_mul h0
        have := kappaH_pos (l * (k * q))
        positivity
    have hr : (k : ℝ) ^ (x - 1) ≤ (k : ℝ) ^ (x' - 1) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    have hden : 0 ≤ (l : ℝ) * (Nat.totient k : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr hden) h0
  · exact le_rfl

/-- ‖𝒟_c(s)‖ ≤ P̄ C_D S(σ) (|t|+3)^{5ε} on the region of Lemma lem:Dnu. -/
theorem norm_calD_le (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (hq : 1 ≤ q) {Dc : ℕ → ℕ → ℂ → ℂ}
    {ε CD : ℝ} {s : ℂ}
    (hDb : ∀ l k' : ℕ, 1 ≤ l → 1 ≤ k' →
      ‖Dc l k' s‖ ≤ CD * ((tauJ 4 l : ℝ) * kappaH (l * k') ^ 3 *
        Real.log (3 * ((l * k' : ℕ) : ℝ)) ^ 3) * (|s.im| + 3) ^ (5 * ε)) :
    ‖calD θ P q Dc s‖ ≤ Pbound P * CD * Sred θ q s.re * (|s.im| + 3) ^ (5 * ε) := by
  unfold calD Sred
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
  have hl0 : 0 < l := (Finset.mem_Icc.mp hl).1
  split_ifs with hc
  · have hX : 0 ≤ (|s.im| + 3) ^ (5 * ε) := by positivity
    have hb := abs_bcoef_le θ P q (k * l)
    have hμ : ‖((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hcp : ‖(k : ℂ) ^ (s - 1)‖ = (k : ℝ) ^ (s.re - 1) := by
      rw [Complex.norm_natCast_cpow_of_pos hk0]; simp
    have hφ : (0 : ℝ) < (Nat.totient k : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk0
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl0
    have hden : ‖(l : ℂ) * ((Nat.totient k : ℕ) : ℂ)‖ = (l : ℝ) * (Nat.totient k : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hD := hDb l (k * q) hl0 (Nat.mul_pos hk0 hq)
    have hT0 : 0 ≤ (tauJ 4 l : ℝ) * kappaH (l * (k * q)) ^ 3 *
        Real.log (3 * ((l * (k * q) : ℕ) : ℝ)) ^ 3 := by
      have := one_le_log_three_mul (Nat.mul_pos hl0 (Nat.mul_pos hk0 hq))
      have := kappaH_pos (l * (k * q))
      positivity
    rw [norm_mul, norm_div, norm_mul, norm_mul, hcp, hden, Complex.norm_real, Real.norm_eq_abs]
    have hP := Pbound_nonneg P
    calc |bcoef θ P q (k * l)| * ‖((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ *
          (k : ℝ) ^ (s.re - 1) / ((l : ℝ) * (Nat.totient k : ℝ)) * ‖Dc l (k * q) s‖
        ≤ Pbound P * 1 * (k : ℝ) ^ (s.re - 1) / ((l : ℝ) * (Nat.totient k : ℝ)) *
          (CD * ((tauJ 4 l : ℝ) * kappaH (l * (k * q)) ^ 3 *
            Real.log (3 * ((l * (k * q) : ℕ) : ℝ)) ^ 3) * (|s.im| + 3) ^ (5 * ε)) := by
          gcongr
      _ = _ := by ring
  · simp

/-- (1+|y|)^{−r} → 0 at ±∞ for r > 0. -/
theorem tendsto_one_add_abs_rpow_neg {r : ℝ} (hr : 0 < r) :
    Tendsto (fun y : ℝ => (1 + |y|) ^ (-r)) atTop (𝓝 0) ∧
    Tendsto (fun y : ℝ => (1 + |y|) ^ (-r)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => 1 + |y|) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_abs_atTop_atTop)
  have h2 : Tendsto (fun y : ℝ => 1 + |y|) atBot atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_abs_atBot_atTop)
  exact ⟨(tendsto_rpow_neg_atTop hr).comp h1, (tendsto_rpow_neg_atTop hr).comp h2⟩

/-- (|y|+3)^{5ε}/(1+|y|)² ≤ 3(1+|y|)^{−(2−5ε)} for 0 ≤ 5ε ≤ 1. -/
theorem rpow_div_sq_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : 5 * ε ≤ 1) (y : ℝ) :
    (|y| + 3) ^ (5 * ε) / (1 + |y|) ^ 2 ≤ 3 * (1 + |y|) ^ (-(2 - 5 * ε)) := by
  have hy : 0 ≤ |y| := abs_nonneg y
  have h1 : (|y| + 3) ^ (5 * ε) ≤ (3 * (1 + |y|)) ^ (5 * ε) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have h3 : (3 : ℝ) ^ (5 * ε) ≤ 3 := by
    calc (3 : ℝ) ^ (5 * ε) ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
      _ = 3 := Real.rpow_one 3
  have hpos : (0 : ℝ) < 1 + |y| := by positivity
  rw [Real.mul_rpow (by norm_num) hpos.le] at h1
  have heq : (1 + |y|) ^ (5 * ε) / (1 + |y|) ^ 2 = (1 + |y|) ^ (-(2 - 5 * ε)) := by
    rw [show -(2 - 5 * ε) = 5 * ε - (2 : ℕ) by push_cast; ring, Real.rpow_sub_natCast hpos.ne']
  calc (|y| + 3) ^ (5 * ε) / (1 + |y|) ^ 2 ≤ (3 : ℝ) ^ (5 * ε) * (1 + |y|) ^ (5 * ε) /
        (1 + |y|) ^ 2 := by gcongr
    _ ≤ 3 * (1 + |y|) ^ (5 * ε) / (1 + |y|) ^ 2 := by gcongr
    _ = 3 * ((1 + |y|) ^ (5 * ε) / (1 + |y|) ^ 2) := by ring
    _ = _ := by rw [heq]

theorem integrable_one_add_abs_rpow_of_lt {r : ℝ} (hr : 1 < r) :
    Integrable (fun y : ℝ => (1 + |y|) ^ (-r)) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using this

/-- **The line shift of prop:reduction** (lines 1155-1162), for an abstract continuation D_c. -/
theorem reduction_general {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} [NeZero q] (hq : q.Prime) (hyq : ylen θ q < q)
    {a : ℕ → ℂ} (ha : SummableCoef a) {Dc : ℕ → ℕ → ℂ → ℂ}
    (hDeq : ∀ l k' : ℕ, 1 ≤ l → 1 ≤ k' → Squarefree l → Nat.Coprime l k' →
      ∀ s : ℂ, 1 < s.re → Dser a l k' s = Dc l k' s)
    (hDd : ∀ l k' : ℕ, ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → DifferentiableAt ℂ (Dc l k') s)
    (hDp : ∀ l k' : ℕ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → (s - 1) ^ 5 * Dc l k' s = h s)
    {ε CD : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) (hCD : 0 ≤ CD)
    (hDb : ∀ l k' : ℕ, 1 ≤ l → 1 ≤ k' → ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re → s.re ≤ 3 / 2 →
      (2 ≤ |s.im| ∨ 1 / 4 ≤ ‖s - 1‖) →
      ‖Dc l k' s‖ ≤ CD * ((tauJ 4 l : ℝ) * kappaH (l * k') ^ 3 *
        Real.log (3 * ((l * k' : ℕ) : ℝ)) ^ 3) * (|s.im| + 3) ^ (5 * ε))
    {CW : ℝ} (hCW : 0 ≤ CW)
    (hW : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖Whatsum σ T z‖ ≤ CW * Kcal σ T / (1 + |z.im|) ^ 2)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1 / 2) :
    ‖MainNu θ P q σ T a - ((q : ℂ) - 1) / q *
        resCirc (fun s => Whatsum σ T s * (q : ℂ) ^ s * calD θ P q Dc s) 1 r‖ ≤
      (2 * Real.pi)⁻¹ * CW * Kcal σ T * (q : ℝ) ^ (1 / 2 + 2 * ε) * Pbound P * CD *
        Sred θ q (1 / 2 + 2 * ε) *
        (3 * ∫ y : ℝ, (1 + |y|) ^ (-(2 - 5 * ε))) := by
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  set a0 : ℝ := 1 / 2 + 2 * ε with ha0
  set F : ℂ → ℂ := fun s => Whatsum σ T s * (q : ℂ) ^ s * calD θ P q Dc s with hF
  set Y := ⌊ylen θ q⌋₊
  -- 1. the line Re s = 3/2: calD of the series = calD of the continuation
  obtain ⟨hMain, -⟩ := MainNu_eq_lineInt hσ0 hT hadm θ P hq hyq ha
  have hline : lineInt (fun s => Whatsum σ T s * (q : ℂ) ^ s * calD θ P q (Dser a) s) (3 / 2) =
      lineInt F (3 / 2) := by
    unfold lineInt
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hF]
    congr 1
    unfold calD
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
    split_ifs with hc
    · have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
      have hl0 : 0 < l := (Finset.mem_Icc.mp hl).1
      have hlY : l ≤ Y := (Finset.mem_Icc.mp hl).2
      have hlq : l < q := by
        have h1 : (l : ℝ) ≤ ylen θ q :=
          (Nat.cast_le.mpr hlY).trans (Nat.floor_le (ylen_nonneg θ q))
        exact_mod_cast h1.trans_lt hyq
      have hcop : Nat.Coprime l (k * q) :=
        Nat.Coprime.mul_right hc.2.2.2.symm (Nat.coprime_of_lt_prime hl0.ne' hlq hq).symm
      rw [hDeq l (k * q) hl0 (Nat.mul_pos hk0 hq.pos) hc.2.2.1 hcop _ (by simp; norm_num)]
    · rfl
  -- 2. holomorphy of F off s = 1
  have hWd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (Whatsum σ T) s := fun s hs =>
    (differentiableAt_What hσ0 hσ1 hT (ε := 1) (by simp) hs).add
      (differentiableAt_What hσ0 hσ1 hT (ε := -1) (by simp) hs)
  have hqd : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ s) :=
    fun s => (differentiableAt_id.const_cpow (Or.inl hq0))
  have hkd : ∀ k ∈ Finset.Icc 1 Y, Differentiable ℂ (fun s : ℂ => (k : ℂ) ^ (s - 1)) := by
    intro k hk s
    have hk0 : (k : ℂ) ≠ 0 := by
      exact_mod_cast (show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega)
    exact (differentiableAt_id.sub_const 1).const_cpow (Or.inl hk0)
  have hcalD : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → DifferentiableAt ℂ (calD θ P q Dc) s := by
    intro s hs hs1
    unfold calD
    refine DifferentiableAt.fun_sum fun k hk => DifferentiableAt.fun_sum fun l _ => ?_
    split_ifs
    · exact ((((differentiableAt_const _).mul (hkd k hk s)).div_const _)).mul
        (hDd l (k * q) s hs hs1)
    · exact differentiableAt_const _
  have hFd : ∀ s : ℂ, a0 ≤ s.re → s.re ≤ 3 / 2 → s ≠ 1 → DifferentiableAt ℂ F s := by
    intro s hs _ hs1
    exact ((hWd s (by linarith)).mul (hqd s)).mul (hcalD s (by linarith) hs1)
  -- 3. the pole of order ≤ 5
  choose hfun hhol heq using hDp
  set H : ℂ → ℂ := fun s => Whatsum σ T s * (q : ℂ) ^ s *
    ∑ k ∈ Finset.Icc 1 Y, ∑ l ∈ Finset.Icc 1 Y,
      (if k * l ≤ Y ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l then
        (bcoef θ P q (k * l) : ℂ) * ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
          (k : ℂ) ^ (s - 1) / ((l : ℂ) * ((Nat.totient k : ℕ) : ℂ)) * hfun l (k * q) s
      else 0) with hH
  have hball : ∀ s ∈ Metric.ball (1 : ℂ) (1 / 2), 1 / 2 < s.re := by
    intro s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    have := abs_le.mp (this.trans hs.le)
    linarith [neg_abs_le (s.re - 1), le_abs_self (s.re - 1), abs_sub_lt_iff.mp
      ((Complex.abs_re_le_norm (s - 1)).trans_lt hs)]
  have hHd : DifferentiableOn ℂ H (Metric.ball 1 (1 / 2)) := by
    intro s hs
    have hs' := hball s hs
    refine (((hWd s (by linarith)).mul (hqd s)).differentiableWithinAt).mul ?_
    refine DifferentiableWithinAt.fun_sum fun k hk => DifferentiableWithinAt.fun_sum fun l _ => ?_
    split_ifs
    · exact (((((differentiableAt_const _).mul (hkd k hk s)).div_const _)).differentiableWithinAt).mul
        ((hhol l (k * q) s hs').mono (fun z hz => hball z hz))
    · exact differentiableWithinAt_const _
  have hFH : ∀ s ∈ Metric.ball (1 : ℂ) (1 / 2), s ≠ 1 → (s - 1) ^ 5 * F s = H s := by
    intro s hs hs1
    have hs' := hball s hs
    simp only [hF, hH]
    rw [show (s - 1) ^ 5 * (Whatsum σ T s * (q : ℂ) ^ s * calD θ P q Dc s) =
      Whatsum σ T s * (q : ℂ) ^ s * ((s - 1) ^ 5 * calD θ P q Dc s) by ring]
    congr 1
    unfold calD
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [← heq l (k * q) s hs' hs1]; ring
    · ring
  -- 4. the majorant on the strip, |t| ≥ 2
  set M0 : ℝ := CW * Kcal σ T * (q : ℝ) ^ (3 / 2 : ℝ) * (Pbound P * CD * Sred θ q (3 / 2))
    with hM0
  have hKcal : 0 ≤ Kcal σ T := by unfold Kcal; positivity
  have hS0 : ∀ x : ℝ, 0 ≤ Sred θ q x := by
    intro x; unfold Sred
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
    split_ifs
    · exact Sred_term_nonneg k l q x
    · exact le_rfl
  have hM00 : 0 ≤ M0 := by
    have := Pbound_nonneg P; have := hS0 (3 / 2); positivity
  have hε5 : 5 * ε ≤ 1 := by linarith
  have hFb : ∀ s : ℂ, a0 ≤ s.re → s.re ≤ 3 / 2 → (2 ≤ |s.im| ∨ 1 / 4 ≤ ‖s - 1‖) →
      ‖F s‖ ≤ CW * Kcal σ T * (q : ℝ) ^ s.re * (Pbound P * CD * Sred θ q s.re) *
        ((|s.im| + 3) ^ (5 * ε) / (1 + |s.im|) ^ 2) := by
    intro s hs1 hs2 hreg
    have hWs := hW s (by linarith) hs2
    have hcD := norm_calD_le θ P q hq1 (s := s) (fun l k' hl hk' => hDb l k' hl hk' s hs1 hs2 hreg)
    have hqs : ‖(q : ℂ) ^ s‖ = (q : ℝ) ^ s.re := Complex.norm_natCast_cpow_of_pos hq.pos s
    simp only [hF]
    rw [norm_mul, norm_mul, hqs]
    have h1p : (0 : ℝ) < (1 + |s.im|) ^ 2 := by positivity
    calc ‖Whatsum σ T s‖ * (q : ℝ) ^ s.re * ‖calD θ P q Dc s‖
        ≤ (CW * Kcal σ T / (1 + |s.im|) ^ 2) * (q : ℝ) ^ s.re *
          (Pbound P * CD * Sred θ q s.re * (|s.im| + 3) ^ (5 * ε)) := by gcongr
      _ = _ := by field_simp
  set B : ℝ → ℝ := fun y => M0 * (3 * (1 + |y|) ^ (-(2 - 5 * ε))) with hB
  have hBb : ∀ x y : ℝ, a0 ≤ x → x ≤ 3 / 2 → 2 ≤ |y| → ‖F (x + y * I)‖ ≤ B y := by
    intro x y hx1 hx2 hy
    have hre : ((x : ℂ) + y * I).re = x := by simp
    have him : ((x : ℂ) + y * I).im = y := by simp
    have h := hFb (x + y * I) (by rw [hre]; exact hx1) (by rw [hre]; exact hx2)
      (Or.inl (by rw [him]; exact hy))
    rw [hre, him] at h
    refine h.trans ?_
    have hqx : (q : ℝ) ^ x ≤ (q : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hqR hx2
    have hSx : Sred θ q x ≤ Sred θ q (3 / 2) := Sred_mono θ q hx2
    have hr := rpow_div_sq_le hε.le hε5 y
    have hP := Pbound_nonneg P
    have hS := hS0 x
    simp only [hB, hM0]
    have h0 : 0 ≤ (|y| + 3) ^ (5 * ε) / (1 + |y|) ^ 2 := by positivity
    calc CW * Kcal σ T * (q : ℝ) ^ x * (Pbound P * CD * Sred θ q x) *
          ((|y| + 3) ^ (5 * ε) / (1 + |y|) ^ 2)
        ≤ CW * Kcal σ T * (q : ℝ) ^ (3 / 2 : ℝ) * (Pbound P * CD * Sred θ q (3 / 2)) *
          (3 * (1 + |y|) ^ (-(2 - 5 * ε))) := by gcongr
      _ = _ := by ring
  have hr2 : 1 < 2 - 5 * ε := by linarith
  have hBint : Integrable B := ((integrable_one_add_abs_rpow_of_lt hr2).const_mul 3).const_mul M0
  obtain ⟨hlt, hlb⟩ := tendsto_one_add_abs_rpow_neg (r := 2 - 5 * ε) (by linarith)
  have hBtop : Tendsto B atTop (𝓝 0) := by
    have := (hlt.const_mul 3).const_mul M0; simpa [hB] using this
  have hBbot : Tendsto B atBot (𝓝 0) := by
    have := (hlb.const_mul 3).const_mul M0; simpa [hB] using this
  -- 5. the shift, with radius r' = min r (1/8)
  set r' := min r (1 / 8) with hr'
  have hr'0 : 0 < r' := lt_min hr (by norm_num)
  have hshift := lineInt_sub_eq_resCirc_of_bound (F := F) (a := a0) (b := 3 / 2) (c := 1)
    (by simp [ha0]; linarith) (by simp; norm_num) (by simpa using hFd) (N := 5) (r₀ := 1 / 2)
    hHd hFH hBb hBint hBtop hBbot hr'0 (by rw [hr']; linarith [min_le_right r (1 / 8)])
    (by simp [ha0]; rw [hr']; linarith [min_le_right r (1 / 8)])
    (by simp; rw [hr']; linarith [min_le_right r (1 / 8)])
  have hres : resCirc F 1 r = resCirc F 1 r' := by
    refine resCirc_eq_of_le hr'0 (min_le_left r (1 / 8)) hr1 fun z hz hz1 => ?_
    exact ((hWd z (by linarith [hball z hz])).mul (hqd z)).mul (hcalD z (hball z hz) hz1)
  -- 6. the line Re s = 1/2+2ε
  have hlineb : ‖lineInt F a0‖ ≤ (2 * Real.pi)⁻¹ * (CW * Kcal σ T * (q : ℝ) ^ a0 *
      (Pbound P * CD * Sred θ q a0)) * (3 * ∫ y : ℝ, (1 + |y|) ^ (-(2 - 5 * ε))) := by
    set K0 : ℝ := CW * Kcal σ T * (q : ℝ) ^ a0 * (Pbound P * CD * Sred θ q a0) with hK0
    have hK00 : 0 ≤ K0 := by have := Pbound_nonneg P; have := hS0 a0; positivity
    have hI : ‖∫ t : ℝ, F (a0 + t * I)‖ ≤ ∫ t : ℝ, K0 * (3 * (1 + |t|) ^ (-(2 - 5 * ε))) := by
      refine norm_integral_le_of_norm_le
        (((integrable_one_add_abs_rpow_of_lt hr2).const_mul 3).const_mul _)
        (Eventually.of_forall fun t => ?_)
      have hre : ((a0 : ℂ) + t * I).re = a0 := by simp
      have him : ((a0 : ℂ) + t * I).im = t := by simp
      have hreg : 1 / 4 ≤ ‖((a0 : ℂ) + t * I) - 1‖ := by
        have := Complex.abs_re_le_norm (((a0 : ℂ) + t * I) - 1)
        rw [Complex.sub_re, hre, Complex.one_re, abs_of_neg (by rw [ha0]; linarith)] at this
        linarith
      have h := hFb (a0 + t * I) (by rw [hre]) (by rw [hre, ha0]; linarith) (Or.inr hreg)
      rw [hre, him] at h
      refine h.trans ?_
      have hr := rpow_div_sq_le hε.le hε5 t
      calc _ ≤ K0 * (3 * (1 + |t|) ^ (-(2 - 5 * ε))) := by
            rw [hK0]; gcongr
        _ = _ := rfl
    rw [integral_const_mul, integral_const_mul] at hI
    unfold lineInt
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, F (a0 + t * I)‖
        ≤ (2 * Real.pi)⁻¹ * (K0 * (3 * ∫ t : ℝ, (1 + |t|) ^ (-(2 - 5 * ε)))) := by gcongr
      _ = _ := by ring
  -- 7. assembly
  have hMain' : MainNu θ P q σ T a = ((q : ℂ) - 1) / q * lineInt F (3 / 2) := by
    rw [hMain, hline]
  have hdiff : MainNu θ P q σ T a - ((q : ℂ) - 1) / q * resCirc F 1 r =
      ((q : ℂ) - 1) / q * lineInt F a0 := by
    rw [hMain', hres, ← hshift]; ring
  rw [hdiff, norm_mul]
  have hqq : ‖((q : ℂ) - 1) / q‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast]
    rw [div_le_one (by positivity)]
    have : ((q : ℂ) - 1) = ((q - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hJ : 0 ≤ 3 * ∫ y : ℝ, (1 + |y|) ^ (-(2 - 5 * ε)) := by
    have : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (-(2 - 5 * ε)) :=
      integral_nonneg fun y => by positivity
    positivity
  calc ‖((q : ℂ) - 1) / q‖ * ‖lineInt F a0‖ ≤ 1 * ‖lineInt F a0‖ := by gcongr
    _ = ‖lineInt F a0‖ := one_mul _
    _ ≤ (2 * Real.pi)⁻¹ * (CW * Kcal σ T * (q : ℝ) ^ a0 *
      (Pbound P * CD * Sred θ q a0)) * (3 * ∫ y : ℝ, (1 + |y|) ^ (-(2 - 5 * ε))) := hlineb
    _ = _ := by rw [ha0]; ring

end ZetaGap.Paper1
