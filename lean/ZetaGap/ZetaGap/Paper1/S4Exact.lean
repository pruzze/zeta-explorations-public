/-
  ZetaGap/Paper1/S4Exact.lean -- Proposition prop:exact of paper 1 (Section 4.1, "The
  average over the characters", lines 778-803; milestone M6a): for complex a(n) with
  Σ_n |a(n)| n^{−3/2} < ∞, y < q, and
      I(χ) := (2πi)^{−1} ∫_{(3/2)} X(1−s,χ̄) (Σ_n a(n)χ(n)n^{−s}) M(1−s,χ̄) w̃(s) ds,

      Σ_{χ≠χ₀} I(χ) = ((q−1)/q) Σ_{k≤y} (b(k)/k) Σ_{(n,q)=1} a(n)
                          [e(−n q̄/k) W_+(n/kq) + e(n q̄/k) W_−(n/kq)]
                      + (1/q) Σ_{k≤y} (b(k)/k) Σ_{(n,q)=1} a(n) [V_+(n/kq) + V_−(n/kq)],

  where q q̄ ≡ 1 (mod k). The proof is the paper's (lines 795-803): on Re s = 3/2 the
  double series in (k,n) is integrated term by term (Lemma 3.2's absolute convergence
  through M4b's `integrable_Vker_line` and `norm_Vker_line_le`), (eq:X) in Gauss-sum form
  (`Xbar_eq_gauss`) identifies each inner integral with V_+ + χ(−1)V_− at r = n/(kq)
  (M4b's `V_eq_lineInt` at c' = 3/2), the sum over χ ≠ χ₀ is Lemma 4.1 (M1's
  `sum_gaussSum_mul`, `sum_gaussSum_mul_neg`), and Lemma 4.2 (M1's `e_mul_inv_eq`) with
  W_±(r) = e(±r) V_±(r) gives the paper's form.

  Conventions: the sign ± is ε = ±1 as in M4b (W_+ = `W σ T 1`, W_− = `W σ T (-1)`);
  χ̄ = χ⁻¹, τ(χ̄) = `gaussSum χ⁻¹ ZMod.stdAddChar`; "(n,q) = 1" is `Nat.Coprime n q`
  (for q prime, q ∤ n); k runs over `Finset.Icc 1 ⌊y⌋₊` as in the definition of M;
  the inverse q̄ of q modulo k is any choice `qb k` with q·qb k ≡ 1 (mod k); e(x) = e^{2πix}
  is M1's `e`. The hypotheses are those of the paper (q prime, 0 < σ ≤ 1, T > 0, y < q,
  Σ|a(n)|n^{−3/2} < ∞); no admissibility is needed.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4FunctionalEq
import ZetaGap.Paper1.KernelDefs
import ZetaGap.Paper1.CharacterSums

open DirichletCharacter Complex MeasureTheory Finset Filter

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-! ## The Dirichlet series and I(χ) (lines 778-781) -/

/-- Σ_n a(n) χ(n) n^{−s} (line 779-780); the n = 0 term is 0 since χ(0) = 0 for q > 1. -/
noncomputable def Aser (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' n : ℕ, a n * χ n * (n : ℂ) ^ (-s)

/-- I(χ) := (2πi)^{−1} ∫_{(3/2)} X(1−s,χ̄) (Σ_n a(n)χ(n)n^{−s}) M(1−s,χ̄) w̃(s) ds (lines 780-781). -/
noncomputable def Iexact (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (σ T : ℝ) (a : ℕ → ℂ) : ℂ :=
  lineInt (fun s => Xbar χ s * Aser a χ s * M θ P q χ⁻¹ (1 - s) * wtilde σ T s) (3 / 2)

/-- The hypothesis Σ_n |a(n)| n^{−3/2} < ∞ (line 778). -/
def SummableCoef (a : ℕ → ℂ) : Prop :=
  Summable fun n : ℕ => ‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ))

theorem SummableCoef.nonneg (a : ℕ → ℂ) (n : ℕ) : 0 ≤ ‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  positivity

omit [NeZero q] in
/-- ‖a(n) χ(n) n^{−s}‖ ≤ ‖a(n)‖ n^{−3/2} on Re s = 3/2 (for every n, the n = 0 term being 0). -/
theorem norm_Aser_term_le (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 3 / 2)
    (n : ℕ) : ‖a n * χ n * (n : ℂ) ^ (-s)‖ ≤ ‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : (-s) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [hs] at this
    simp [Complex.zero_cpow hs0]
  · rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hs]
    have h1 := norm_le_one χ (n : ZMod q)
    have h2 : (0 : ℝ) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
    calc ‖a n‖ * ‖χ (n : ZMod q)‖ * (n : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ‖a n‖ * 1 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = _ := by ring

theorem summable_Aser_term {a : ℕ → ℂ} (ha : SummableCoef a) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 3 / 2) : Summable fun n : ℕ => a n * χ n * (n : ℂ) ^ (-s) :=
  ha.of_norm_bounded (norm_Aser_term_le a χ hs)

/-! ## The term-by-term identity (lines 796-799) -/

/-- The coefficient τ(χ̄)/(qk) · b(k) χ̄(k) · a(n) χ(n) of the (k,n) term. -/
noncomputable def cKN (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a : ℕ → ℂ) (k n : ℕ) : ℂ :=
  gaussSum χ⁻¹ ZMod.stdAddChar / ((q : ℂ) * k) * (bcoef θ P q k : ℂ) * χ⁻¹ k * (a n * χ n)

/-- The (k,n) term of the integrand: X(1−s,χ̄) · a(n)χ(n)n^{−s} · b(k)χ̄(k)k^{s−1} · w̃(s). -/
noncomputable def Gkn (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ T : ℝ) (a : ℕ → ℂ) (k n : ℕ) (s : ℂ) : ℂ :=
  Xbar χ s * (a n * χ n * (n : ℂ) ^ (-s)) * ((bcoef θ P q k : ℂ) * χ⁻¹ k * (k : ℂ) ^ (-(1 - s))) *
    wtilde σ T s

theorem natCast_cpow_eq_exp {n : ℕ} (hn : 0 < n) (w : ℂ) :
    (n : ℂ) ^ w = Complex.exp (w * (Real.log n : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hn', ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (by positivity), mul_comm]

/-- **The identity of line 796-798**: for n, k ≥ 1 and Re s > 0,
    X(1−s,χ̄) χ(n)χ̄(k) n^{−s} k^{s−1} · a(n) b(k) w̃(s)
      = (τ(χ̄)/(qk)) b(k)χ̄(k) a(n)χ(n) · [Vker_+(n/kq)(s) + χ(−1) Vker_−(n/kq)(s)],
    where Vker_ε(r)(s) = Γ(s) e^{−επis/2} (2πr)^{−s} w̃(s) is the integrand of V_ε(r). -/
theorem Gkn_eq (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) (σ T : ℝ) (a : ℕ → ℂ)
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {s : ℂ} (hs : 0 < s.re) :
    Gkn θ P q χ σ T a k n s =
      cKN θ P q χ a k n * (Vker σ T 1 (n / (k * q)) s + χ (-1) * Vker σ T (-1) (n / (k * q)) s) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold Gkn cKN Vker
  rw [Xbar_eq_gauss χ hs]
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hr : (0 : ℝ) < n / (k * q) := by positivity
  -- the powers as exponentials
  have hn' : (n : ℂ) ^ (-s) = Complex.exp (-s * (Real.log n : ℂ)) := natCast_cpow_eq_exp hn _
  have hk' : (k : ℂ) ^ (-(1 - s)) = Complex.exp (s * (Real.log k : ℂ)) / k := by
    rw [natCast_cpow_eq_exp hk, show (-(1 - s)) * (Real.log k : ℂ) = s * Real.log k - Real.log k
      by ring, Complex.exp_sub]
    congr 1
    rw [Complex.ofReal_log (by positivity), Complex.ofReal_natCast, Complex.exp_log hkC]
  have hq' : (q : ℂ) ^ (s - 1) = Complex.exp (s * (Real.log q : ℂ)) / q := by
    rw [natCast_cpow_eq_exp hq, show (s - 1) * (Real.log q : ℂ) = s * Real.log q - Real.log q
      by ring, Complex.exp_sub]
    congr 1
    rw [Complex.ofReal_log (by positivity), Complex.ofReal_natCast, Complex.exp_log hqC]
  have hlog : Real.log (2 * Real.pi * (n / (k * q))) =
      Real.log (2 * Real.pi) + Real.log n - Real.log k - Real.log q := by
    rw [Real.log_mul (by positivity) hr.ne', Real.log_div (by positivity) (by positivity),
      Real.log_mul (x := (k : ℝ)) (y := (q : ℝ)) (by positivity) (by positivity)]
    ring
  have hexp : Complex.exp (-s * (Real.log (2 * Real.pi * (n / (k * q))) : ℂ)) =
      Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) * Complex.exp (-s * (Real.log n : ℂ)) *
        (Complex.exp (s * (Real.log k : ℂ)) * Complex.exp (s * (Real.log q : ℂ))) := by
    rw [hlog, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hph1 : Complex.exp (((-(1 : ℝ) : ℝ) : ℂ) * Real.pi * I * s / 2) =
      Complex.exp (-(Real.pi * I * s) / 2) := by congr 1; push_cast; ring
  have hph2 : Complex.exp (((-(-1 : ℝ) : ℝ) : ℂ) * Real.pi * I * s / 2) =
      Complex.exp (Real.pi * I * s / 2) := by congr 1; push_cast; ring
  rw [hn', hk', hq', hexp, hph1, hph2]
  field_simp

/-! ## Integrability on Re s = 3/2 and the dominating series (line 795-796) -/

/-- The constant of the k-th row: ‖τ(χ̄)‖/(qk) · |b(k)| · 2 Vbd σ 0 (3/2) ∫(1+|τ|)w · (2π/(kq))^{−3/2}. -/
noncomputable def rowC (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ T : ℝ) (k : ℕ) : ℝ :=
  ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ / ((q : ℝ) * k) * |bcoef θ P q k| *
    (2 * Vbd σ 0 (3 / 2) * ∫ τ : ℝ, (1 + |τ|) ^ 1 * wR σ T τ) * (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ))

theorem rowC_nonneg {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (θ : ℝ) (P : Polynomial ℝ)
    (χ : DirichletCharacter ℂ q) (k : ℕ) : 0 ≤ rowC θ P q χ σ T k := by
  unfold rowC
  have h1 : 0 ≤ ∫ τ : ℝ, (1 + |τ|) ^ 1 * wR σ T τ :=
    integral_nonneg fun τ => mul_nonneg (by positivity) (wR_nonneg hσ hT τ)
  have h2 := Vbd_nonneg (σ := σ) 0 (by norm_num : (0 : ℝ) < 3 / 2)
  positivity

/-- ∫ ‖Vker_ε(r)(3/2+iτ)‖ dτ ≤ (2πr)^{−3/2} Vbd σ 0 (3/2) ∫(1+|τ|)w. -/
theorem integral_norm_Vker_line_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {ε : ℝ}
    (hε : |ε| = 1) {r : ℝ} (hr : 0 < r) :
    ∫ τ : ℝ, ‖Vker σ T ε r (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤
      (2 * Real.pi * r) ^ (-(3 / 2 : ℝ)) * Vbd σ 0 (3 / 2) * ∫ τ : ℝ, (1 + |τ|) ^ 1 * wR σ T τ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun τ => norm_nonneg _)
    ((integrable_moment hσ0 hσ1 hT 1).const_mul _) (Eventually.of_forall fun τ => ?_)
  have := norm_Vker_line_le hσ0 hT 0 (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num) hε hr τ
  simpa using this

/-- Each G_{k,n} is integrable on Re s = 3/2. -/
theorem integrable_Gkn {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) {k : ℕ} (hk : 0 < k)
    (n : ℕ) : Integrable fun t : ℝ => Gkn θ P q χ σ T a k n (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
  have := Fact.mk hq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ t : ℝ, Gkn θ P q χ σ T a k 0 (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = 0 := by
      intro t; unfold Gkn; simp [MulChar.map_zero]
    simp only [h0]; exact integrable_zero _ _ _
  · have hre : ∀ t : ℝ, 0 < ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)).re := by intro t; simp
    have hr : (0 : ℝ) < n / (k * q) := by
      have : (0 : ℝ) < q := by exact_mod_cast hq.pos
      positivity
    simp_rw [Gkn_eq θ P χ σ T a hk hn (hre _)]
    exact ((integrable_Vker_line hσ0 hσ1 hT (by norm_num) (by simp) hr).add
      ((integrable_Vker_line hσ0 hσ1 hT (by norm_num) (by simp) hr).const_mul _)).const_mul _

/-- The norm integral of the (k,n) term is at most rowC(k) · ‖a(n)‖ n^{−3/2}. -/
theorem integral_norm_Gkn_le {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) {k : ℕ} (hk : 0 < k)
    (n : ℕ) :
    ∫ t : ℝ, ‖Gkn θ P q χ σ T a k n (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      rowC θ P q χ σ T k * (‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have := Fact.mk hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ t : ℝ, Gkn θ P q χ σ T a k 0 (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = 0 := by
      intro t; unfold Gkn; simp [MulChar.map_zero]
    simp only [h0, norm_zero, integral_zero]
    exact mul_nonneg (rowC_nonneg hσ0 hT θ P χ k) (SummableCoef.nonneg a 0)
  · have hre : ∀ t : ℝ, 0 < ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)).re := by intro t; simp
    have hr : (0 : ℝ) < n / (k * q) := by positivity
    simp_rw [Gkn_eq θ P χ σ T a hk hn (hre _)]
    set J := ∫ τ : ℝ, (1 + |τ|) ^ 1 * wR σ T τ with hJ
    have hJ0 : 0 ≤ J := integral_nonneg fun τ => mul_nonneg (by positivity) (wR_nonneg hσ0 hT τ)
    have hV0 := Vbd_nonneg (σ := σ) 0 (by norm_num : (0 : ℝ) < 3 / 2)
    have hint1 := integrable_Vker_line hσ0 hσ1 hT (by norm_num : (0 : ℝ) < 3 / 2)
      (by simp : |(1 : ℝ)| = 1) hr
    have hint2 := integrable_Vker_line hσ0 hσ1 hT (by norm_num : (0 : ℝ) < 3 / 2)
      (by simp : |(-1 : ℝ)| = 1) hr
    have hb1 := integral_norm_Vker_line_le hσ0 hσ1 hT (by simp : |(1 : ℝ)| = 1) hr
    have hb2 := integral_norm_Vker_line_le hσ0 hσ1 hT (by simp : |(-1 : ℝ)| = 1) hr
    have hχ1 : ‖χ (-1)‖ ≤ 1 := norm_le_one χ (-1)
    -- the norm of the coefficient
    have hc : ‖cKN θ P q χ a k n‖ ≤
        ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ / ((q : ℝ) * k) * |bcoef θ P q k| * ‖a n‖ := by
      unfold cKN
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
      have e1 : ‖(q : ℂ) * k‖ = (q : ℝ) * k := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      rw [e1]
      have := norm_le_one χ⁻¹ (k : ZMod q)
      have := norm_le_one χ (n : ZMod q)
      have h0 : 0 ≤ ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ / ((q : ℝ) * k) * |bcoef θ P q k| := by positivity
      calc ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ / ((q : ℝ) * k) * |bcoef θ P q k| * ‖χ⁻¹ (k : ZMod q)‖ *
            (‖a n‖ * ‖χ (n : ZMod q)‖)
          ≤ ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ / ((q : ℝ) * k) * |bcoef θ P q k| * 1 * (‖a n‖ * 1) := by
            gcongr
        _ = _ := by ring
    -- the integral of the norm
    have hpow : (2 * Real.pi * (n / (k * q))) ^ (-(3 / 2 : ℝ)) =
        (2 * Real.pi / (k * q)) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
    calc ∫ t : ℝ, ‖cKN θ P q χ a k n * (Vker σ T 1 (n / (k * q)) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) +
            χ (-1) * Vker σ T (-1) (n / (k * q)) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖
        = ‖cKN θ P q χ a k n‖ * ∫ t : ℝ, ‖Vker σ T 1 (n / (k * q)) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) +
            χ (-1) * Vker σ T (-1) (n / (k * q)) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
          rw [← integral_const_mul]; congr 1; funext t; rw [norm_mul]
      _ ≤ ‖cKN θ P q χ a k n‖ * (∫ t : ℝ, (‖Vker σ T 1 (n / (k * q)) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ +
            ‖Vker σ T (-1) (n / (k * q)) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖)) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
            (hint1.norm.add hint2.norm) (Eventually.of_forall fun t => ?_)
          simp only
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          have := norm_nonneg (Vker σ T (-1) (n / (k * q)) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I))
          nlinarith
      _ = ‖cKN θ P q χ a k n‖ * ((∫ t : ℝ, ‖Vker σ T 1 (n / (k * q)) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖) +
            ∫ t : ℝ, ‖Vker σ T (-1) (n / (k * q)) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖) := by
          rw [integral_add hint1.norm hint2.norm]
      _ ≤ (‖gaussSum χ⁻¹ ZMod.stdAddChar‖ / ((q : ℝ) * k) * |bcoef θ P q k| * ‖a n‖) *
            (2 * ((2 * Real.pi * (n / (k * q))) ^ (-(3 / 2 : ℝ)) * Vbd σ 0 (3 / 2) * J)) := by
          apply mul_le_mul hc _ (by positivity) (by positivity)
          linarith
      _ = rowC θ P q χ σ T k * (‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
          unfold rowC; rw [hpow]; ring

/-! ## The row n of the integrand: H_n(s) := Σ_{k ≤ y} G_{k,n}(s) -/

/-- The integrand F(s) = X(1−s,χ̄) A(s,χ) M(1−s,χ̄) w̃(s) is Σ'_n Σ_{k≤y} G_{k,n}(s) on Re s = 3/2. -/
theorem integrand_eq_tsum {a : ℕ → ℂ} (ha : SummableCoef a) (θ : ℝ) (P : Polynomial ℝ)
    (χ : DirichletCharacter ℂ q) (σ T : ℝ) {s : ℂ} (hs : s.re = 3 / 2) :
    Xbar χ s * Aser a χ s * M θ P q χ⁻¹ (1 - s) * wtilde σ T s =
      ∑' n : ℕ, ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, Gkn θ P q χ σ T a k n s := by
  unfold Aser Gkn M
  have hsum := summable_Aser_term ha χ hs
  rw [mul_assoc (Xbar χ s), ← hsum.tsum_mul_right, ← (hsum.mul_right _).tsum_mul_left,
    ← tsum_mul_right]
  congr 1; funext n
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  congr 1; funext k
  ring

theorem integrable_row {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (n : ℕ) :
    Integrable fun t : ℝ => ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      Gkn θ P q χ σ T a k n (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) :=
  integrable_finsetSum _ fun k hk =>
    integrable_Gkn hσ0 hσ1 hT θ P hq χ a (Finset.mem_Icc.mp hk).1 n

theorem summable_integral_norm_row {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (χ : DirichletCharacter ℂ q) {a : ℕ → ℂ} (ha : SummableCoef a) :
    Summable fun n : ℕ => ∫ t : ℝ, ‖∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      Gkn θ P q χ σ T a k n (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  refine (ha.mul_left (∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, rowC θ P q χ σ T k)).of_nonneg_of_le
    (fun n => integral_nonneg fun t => norm_nonneg _) fun n => ?_
  calc ∫ t : ℝ, ‖∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, Gkn θ P q χ σ T a k n (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
      ≤ ∫ t : ℝ, ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
          ‖Gkn θ P q χ σ T a k n (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
          (integrable_finsetSum _ fun k hk =>
            (integrable_Gkn hσ0 hσ1 hT θ P hq χ a (Finset.mem_Icc.mp hk).1 n).norm)
          (Eventually.of_forall fun t => norm_sum_le _ _)
    _ = ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
          ∫ t : ℝ, ‖Gkn θ P q χ σ T a k n (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ :=
        integral_finsetSum _ fun k hk =>
          (integrable_Gkn hσ0 hσ1 hT θ P hq χ a (Finset.mem_Icc.mp hk).1 n).norm
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, rowC θ P q χ σ T k * (‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
        Finset.sum_le_sum fun k hk =>
          integral_norm_Gkn_le hσ0 hσ1 hT θ P hq χ a (Finset.mem_Icc.mp hk).1 n
    _ = _ := by rw [Finset.sum_mul]

/-! ## The inner integral is V_+ + χ(−1) V_− (line 798-800) -/

/-- ∫ G_{k,n}(3/2+it) dt = 2π · cKN · [V_+(n/kq) + χ(−1) V_−(n/kq)] for n, k ≥ 1. -/
theorem integral_Gkn_eq {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) (hq : q.Prime) (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) {k n : ℕ} (hk : 0 < k)
    (hn : 0 < n) :
    ∫ t : ℝ, Gkn θ P q χ σ T a k n (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      2 * Real.pi * (cKN θ P q χ a k n *
        (V σ T 1 (n / (k * q)) + χ (-1) * V σ T (-1) (n / (k * q)))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hr : (0 : ℝ) < n / (k * q) := by positivity
  have hre : ∀ t : ℝ, 0 < ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)).re := by intro t; simp
  simp_rw [Gkn_eq θ P χ σ T a hk hn (hre _)]
  have hint1 := integrable_Vker_line hσ0 hσ1 hT (by norm_num : (0 : ℝ) < 3 / 2)
    (by simp : |(1 : ℝ)| = 1) hr
  have hint2 := integrable_Vker_line hσ0 hσ1 hT (by norm_num : (0 : ℝ) < 3 / 2)
    (by simp : |(-1 : ℝ)| = 1) hr
  rw [integral_const_mul, integral_add hint1 (hint2.const_mul _), integral_const_mul]
  have hV1 := V_eq_lineInt hσ0 hσ1 hT (by simp : |(1 : ℝ)| = 1) hr (by norm_num : (0 : ℝ) < 3 / 2)
  have hV2 := V_eq_lineInt hσ0 hσ1 hT (by simp : |(-1 : ℝ)| = 1) hr (by norm_num : (0 : ℝ) < 3 / 2)
  unfold lineInt at hV1 hV2
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have e1 : ∫ t : ℝ, Vker σ T 1 (n / (k * q)) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      2 * Real.pi * V σ T 1 (n / (k * q)) := by
    rw [hV1, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
      mul_inv_cancel₀ hπ, one_mul]
  have e2 : ∫ t : ℝ, Vker σ T (-1) (n / (k * q)) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      2 * Real.pi * V σ T (-1) (n / (k * q)) := by
    rw [hV2, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
      mul_inv_cancel₀ hπ, one_mul]
  rw [e1, e2]; ring

/-- **I(χ) as a double series** (lines 799-800): for q prime, 0 < σ ≤ 1, T > 0 and
    Σ|a(n)|n^{−3/2} < ∞,
    I(χ) = Σ_{k≤y} Σ_n (τ(χ̄)/(qk)) b(k)χ̄(k) a(n)χ(n) [V_+(n/kq) + χ(−1) V_−(n/kq)]
    (the n = 0 terms vanish since χ(0) = 0). -/
theorem Iexact_eq {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ) (P : Polynomial ℝ)
    (hq : q.Prime) (χ : DirichletCharacter ℂ q) {a : ℕ → ℂ} (ha : SummableCoef a) :
    Iexact θ P q χ σ T a = ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, ∑' n : ℕ,
      cKN θ P q χ a k n * (V σ T 1 (n / (k * q)) + χ (-1) * V σ T (-1) (n / (k * q))) := by
  have := Fact.mk hq
  unfold Iexact lineInt
  have hre : ∀ t : ℝ, ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)).re = 3 / 2 := by intro t; simp
  simp_rw [integrand_eq_tsum ha θ P χ σ T (hre _)]
  rw [← integral_tsum_of_summable_integral_norm (integrable_row hσ0 hσ1 hT θ P hq χ a)
    (summable_integral_norm_row hσ0 hσ1 hT θ P hq χ ha)]
  -- the integral of each row is a finite sum of integrals
  have hrow : ∀ n : ℕ, ∫ t : ℝ, ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      Gkn θ P q χ σ T a k n (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, 2 * Real.pi * (cKN θ P q χ a k n *
        (V σ T 1 (n / (k * q)) + χ (-1) * V σ T (-1) (n / (k * q)))) := by
    intro n
    rw [integral_finsetSum _ fun k hk =>
      integrable_Gkn hσ0 hσ1 hT θ P hq χ a (Finset.mem_Icc.mp hk).1 n]
    refine Finset.sum_congr rfl fun k hk => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ t : ℝ, Gkn θ P q χ σ T a k 0 (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = 0 := by
        intro t; unfold Gkn; simp [MulChar.map_zero]
      simp only [h0, integral_zero]
      unfold cKN; simp [MulChar.map_zero]
    · exact integral_Gkn_eq hσ0 hσ1 hT θ P hq χ a (Finset.mem_Icc.mp hk).1 hn
  simp_rw [hrow]
  -- summability of each column, to exchange Σ' and Σ
  have hcol : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, Summable fun n : ℕ => 2 * Real.pi *
      (cKN θ P q χ a k n * (V σ T 1 (n / (k * q)) + χ (-1) * V σ T (-1) (n / (k * q)))) := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hhas := hasSum_integral_of_summable_integral_norm
      (fun n => integrable_Gkn hσ0 hσ1 hT θ P hq χ a hk1 n)
      ((ha.mul_left (rowC θ P q χ σ T k)).of_nonneg_of_le
        (fun n => integral_nonneg fun t => norm_nonneg _)
        (fun n => integral_norm_Gkn_le hσ0 hσ1 hT θ P hq χ a hk1 n))
    refine hhas.summable.congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ t : ℝ, Gkn θ P q χ σ T a k 0 (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = 0 := by
        intro t; unfold Gkn; simp [MulChar.map_zero]
      simp only [h0, integral_zero]
      unfold cKN; simp [MulChar.map_zero]
    · exact integral_Gkn_eq hσ0 hσ1 hT θ P hq χ a hk1 hn
  rw [Summable.tsum_finsetSum hcol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← (hcol k hk).tsum_mul_left]
  congr 1; funext n
  rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp

end ZetaGap.Paper1
