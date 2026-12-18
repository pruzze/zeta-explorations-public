/-
  ZetaGap/Paper1/S5SsumBound.lean -- Lemma lem:Ssum(b) of paper 1 (lines 1571-1573 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M5c):

      Assume the Riemann hypothesis. For Re ξ, Re η ≥ −1/4 − C/L and ε > 0,
      S(ξ,η) ≪_{ε,P,C} y^ε (1 + |Im ξ| + |Im η|)^ε.

  The Riemann hypothesis enters only through `ZetaRHBounds` (Lemma lem:zetaRH, carried
  as a hypothesis): the bound 1/ζ(s) ≪ (|Im s| + 3)^δ on Re s ≥ 1/2 + δ and ζ ≠ 0 there.

  Proof (a deviation from the paper's proof, lines 1577-1592; the statement is the
  paper's): S = Σ_{d ≤ y} J_c(d) U_d(ξ) U_d(η) (`Ssum_eq_sum_Ud`), and each U_d is a single
  Mellin integral of Ψ_d on Re z = 1 (`Ud_eq_lineInt`). For Re ξ ≥ −3/8 the integrand Ψ_d
  is holomorphic on Re z > 0 and ≪ y d^{−1−Re ξ}(1+|v|)^{−(2−δ)} on δ ≤ Re z ≤ 1, so the
  line moves to Re z = δ (no pole is crossed: the zero of ζ at 1 + ξ + z = 1 is a zero of
  the integrand, not a pole), where |Ψ_d| ≪ y^δ d^{−1−Re ξ−δ} 4^{ω(d)}(1+|Im ξ|)^δ
  (1+|v|)^{−(2−δ)}. With |J_c(d)| ≤ τ(d) d^{Re c} and τ(d)·16^{ω(d)} ≤ τ(d)^5 ≪ d^δ, the
  sum over d converges: Σ_d d^{−1−δ}. For the finitely many q with L < 8C (where
  Re ξ ≥ −1/4 − C/L does not give Re ξ ≥ −3/8) the trivial bound |S| ≤ ... is used.
-/
import ZetaGap.Paper1.S5SsumMellin
import ZetaGap.Paper1.LineShift

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Holomorphy of Ψ_d -/

theorem differentiableOn_PsiD (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q)
    (P : Polynomial ℝ) {d : ℕ} (hd : 1 ≤ d) {ξ : ℂ} (hξ : -1 / 2 ≤ ξ.re) :
    DifferentiableOn ℂ (PsiD θ P q ξ d) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy0 : 0 < ylen θ q := lt_trans one_pos (Real.one_lt_rpow hq1 hθ)
  have hs : 1 / 2 < (1 + ξ + z).re := by simp; linarith
  have hy' : ((ylen θ q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz'; simp at hz'
  have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 + ξ + z) z := by fun_prop
  have hE : DifferentiableAt ℂ (fun z : ℂ => (Efac d (1 + ξ + z))⁻¹) z :=
    ((differentiable_Efac d).differentiableAt.comp z h1).inv (Efac_ne_zero d hs.le)
  have hZ' : DifferentiableAt ℂ (fun z : ℂ => zetaInv (1 + ξ + z)) z :=
    (differentiableAt_zetaInv hZ hs).comp z h1
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (d : ℂ) ^ (-(1 + ξ + z))) z :=
    (h1.neg).const_cpow (Or.inl hd')
  have hyz : DifferentiableAt ℂ (fun z : ℂ => ((ylen θ q : ℝ) : ℂ) ^ z) z :=
    differentiableAt_id.const_cpow (Or.inl hy')
  unfold PsiD
  exact ((hyz.mul (differentiableAt_Phat P _ hz0)).mul
    ((hpow.const_mul _).mul (hE.mul hZ'))).differentiableWithinAt

/-! ## The majorant (1 + |v|)^{−(2−δ)} -/

theorem rpow_mul_inv_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (v : ℝ) :
    (|v| + 3) ^ δ * (1 + v ^ 2)⁻¹ ≤ 6 * (1 + |v|) ^ (-(2 - δ)) := by
  have hv : 0 ≤ |v| := abs_nonneg v
  have h1 : (|v| + 3) ^ δ ≤ 3 * (1 + |v|) ^ δ := by
    calc (|v| + 3) ^ δ ≤ (3 * (1 + |v|)) ^ δ :=
          Real.rpow_le_rpow (by positivity) (by linarith) hδ0
      _ = 3 ^ δ * (1 + |v|) ^ δ := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 3 * (1 + |v|) ^ δ := by
          gcongr
          calc (3 : ℝ) ^ δ ≤ 3 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
            _ = 3 := Real.rpow_one 3
  have h2 : (1 + v ^ 2)⁻¹ ≤ 2 * ((1 + |v|) ^ 2)⁻¹ := by
    have hsq : (1 + |v|) ^ 2 ≤ 2 * (1 + v ^ 2) := by
      have : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
      nlinarith [sq_nonneg (|v| - 1)]
    rw [inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
    rw [show (2 : ℝ)⁻¹ * (1 + |v|) ^ 2 = (1 + |v|) ^ 2 / 2 by ring]
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have h3 : (1 + |v|) ^ (-(2 - δ)) = (1 + |v|) ^ δ * ((1 + |v|) ^ 2)⁻¹ := by
    rw [show -(2 - δ) = δ + (-2 : ℝ) by ring, Real.rpow_add (by positivity),
      Real.rpow_neg (by positivity)]
    norm_cast
  rw [h3]
  calc (|v| + 3) ^ δ * (1 + v ^ 2)⁻¹ ≤ (3 * (1 + |v|) ^ δ) * (2 * ((1 + |v|) ^ 2)⁻¹) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 6 * ((1 + |v|) ^ δ * ((1 + |v|) ^ 2)⁻¹) := by ring

theorem integrable_one_add_abs_rpow_neg {r : ℝ} (hr : 1 < r) :
    Integrable (fun v : ℝ => (1 + |v|) ^ (-r)) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using this

theorem tendsto_one_add_abs_rpow_neg_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun v : ℝ => (1 + |v|) ^ (-r)) atTop (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => 1 + |v|) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop
  exact (tendsto_rpow_neg_atTop hr).comp h

theorem tendsto_one_add_abs_rpow_neg_atBot {r : ℝ} (hr : 0 < r) :
    Tendsto (fun v : ℝ => (1 + |v|) ^ (-r)) atBot (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => 1 + |v|) atBot atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_abs_atBot_atTop
  exact (tendsto_rpow_neg_atTop hr).comp h

/-! ## The pointwise bound for Ψ_d on the strip -/

/-- (|a+b| + 3)^δ ≤ (1+|a|)^δ (|b|+3)^δ. -/
theorem abs_add_three_rpow_le_mul {δ : ℝ} (hδ : 0 ≤ δ) (a b : ℝ) :
    (|a + b| + 3) ^ δ ≤ (1 + |a|) ^ δ * (|b| + 3) ^ δ := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hδ
  have := abs_add_le a b
  nlinarith [abs_nonneg a, abs_nonneg b]

/-- **The bound for Ψ_d on δ ≤ Re z ≤ 1**, given a bound |zetaInv(s)| ≤ C_z(|Im s|+3)^δ on
    Re s ≥ 1/2 + δ: for 0 < δ ≤ 1/8, Re ξ ≥ −3/8, d ≥ 1, x ≥ δ,
    |Ψ_d(x+iv)| ≤ y^x d^{−x} · d^{−(1+Re ξ)} K_P 4^{ω(d)} C_z (1+|Im ξ|)^δ · 6(1+|v|)^{−(2−δ)}. -/
theorem norm_PsiD_le {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    {d : ℕ} (hd : 1 ≤ d) {ξ : ℂ} (hξ : -3 / 8 ≤ ξ.re) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8)
    {Cz : ℝ} (hCz0 : 0 ≤ Cz)
    (hCz : ∀ s : ℂ, 1 / 2 + δ ≤ s.re → ‖zetaInv s‖ ≤ Cz * (|s.im| + 3) ^ δ)
    {x : ℝ} (hx : δ ≤ x) (v : ℝ) :
    ‖PsiD θ P q ξ d ((x : ℂ) + v * I)‖
      ≤ ylen θ q ^ x * (d : ℝ) ^ (-x) *
        ((d : ℝ) ^ (-(1 + ξ.re)) * KPhat P (Real.log (ylen θ q)) δ *
          4 ^ d.primeFactors.card * Cz * (1 + |ξ.im|) ^ δ * 6) *
        (1 + |v|) ^ (-(2 - δ)) := by
  set z : ℂ := (x : ℂ) + v * I with hz
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy0 : 0 < ylen θ q := lt_trans one_pos (Real.one_lt_rpow hq1 hθ)
  have hdpos : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hzre : z.re = x := by simp [hz]
  have hzim : z.im = v := by simp [hz]
  have hsre : (1 + ξ + z).re = 1 + ξ.re + x := by simp [hz]
  have hsim : (1 + ξ + z).im = ξ.im + v := by simp [hz]
  -- the factors
  have hY : ‖((ylen θ q : ℝ) : ℂ) ^ z‖ = ylen θ q ^ x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, hzre]
  have hP := norm_Phat_le_KPhat P (Real.log (ylen θ q)) hδ hx v
  have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hD : ‖(d : ℂ) ^ (-(1 + ξ + z))‖ = (d : ℝ) ^ (-(1 + ξ.re)) * (d : ℝ) ^ (-x) := by
    rw [norm_natCast_cpow_of_pos hdpos, ← Real.rpow_add hdR]
    congr 1; simp [hz]; ring
  have hE : ‖(Efac d (1 + ξ + z))⁻¹‖ ≤ 4 ^ d.primeFactors.card :=
    norm_Efac_inv_le d (by rw [hsre]; linarith)
  have hZ : ‖zetaInv (1 + ξ + z)‖ ≤ Cz * ((1 + |ξ.im|) ^ δ * (|v| + 3) ^ δ) := by
    refine (hCz _ (by rw [hsre]; linarith)).trans ?_
    rw [hsim]
    exact mul_le_mul_of_nonneg_left (abs_add_three_rpow_le_mul hδ.le _ _) hCz0
  have hR := rpow_mul_inv_le hδ.le (by linarith) v
  rw [← hz] at hP
  unfold PsiD
  simp only [norm_mul]
  rw [hY, hD]
  have hK := KPhat_nonneg P (Real.log (ylen θ q)) hδ
  have hpos1 : 0 ≤ ylen θ q ^ x := by positivity
  have hpos2 : 0 ≤ (d : ℝ) ^ (-(1 + ξ.re)) * (d : ℝ) ^ (-x) := by positivity
  have hpos3 : (0 : ℝ) ≤ 4 ^ d.primeFactors.card := by positivity
  have hpos4 : 0 ≤ (1 + |ξ.im|) ^ δ := by positivity
  calc ylen θ q ^ x * ‖Phat P (Real.log (ylen θ q)) z‖ *
        (‖(ArithmeticFunction.moebius d : ℂ)‖ * ((d : ℝ) ^ (-(1 + ξ.re)) * (d : ℝ) ^ (-x)) *
          (‖(Efac d (1 + ξ + z))⁻¹‖ * ‖zetaInv (1 + ξ + z)‖))
      ≤ ylen θ q ^ x * (KPhat P (Real.log (ylen θ q)) δ * (1 + v ^ 2)⁻¹) *
        (1 * ((d : ℝ) ^ (-(1 + ξ.re)) * (d : ℝ) ^ (-x)) *
          (4 ^ d.primeFactors.card * (Cz * ((1 + |ξ.im|) ^ δ * (|v| + 3) ^ δ)))) := by
        gcongr
    _ = ylen θ q ^ x * (d : ℝ) ^ (-x) *
        ((d : ℝ) ^ (-(1 + ξ.re)) * KPhat P (Real.log (ylen θ q)) δ *
          4 ^ d.primeFactors.card * Cz * (1 + |ξ.im|) ^ δ) *
        ((|v| + 3) ^ δ * (1 + v ^ 2)⁻¹) := by ring
    _ ≤ ylen θ q ^ x * (d : ℝ) ^ (-x) *
        ((d : ℝ) ^ (-(1 + ξ.re)) * KPhat P (Real.log (ylen θ q)) δ *
          4 ^ d.primeFactors.card * Cz * (1 + |ξ.im|) ^ δ) *
        (6 * (1 + |v|) ^ (-(2 - δ))) := by gcongr
    _ = _ := by ring

/-! ## Moving the line to Re z = δ, and the bound for U_d -/

/-- **The line shift** Re z = 1 → Re z = δ for Ψ_d (no pole is crossed). -/
theorem lineInt_PsiD_shift (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q)
    (P : Polynomial ℝ) {d : ℕ} (hd : 1 ≤ d) {ξ : ℂ} (hξ : -3 / 8 ≤ ξ.re) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 8) {Cz : ℝ} (hCz0 : 0 ≤ Cz)
    (hCz : ∀ s : ℂ, 1 / 2 + δ ≤ s.re → ‖zetaInv s‖ ≤ Cz * (|s.im| + 3) ^ δ) :
    lineInt (PsiD θ P q ξ d) 1 = lineInt (PsiD θ P q ξ d) δ := by
  set Kd : ℝ := (d : ℝ) ^ (-(1 + ξ.re)) * KPhat P (Real.log (ylen θ q)) δ *
    4 ^ d.primeFactors.card * Cz * (1 + |ξ.im|) ^ δ * 6 with hKd
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy1 : 1 < ylen θ q := Real.one_lt_rpow hq1 hθ
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hKd0 : 0 ≤ Kd := by
    have := KPhat_nonneg P (Real.log (ylen θ q)) hδ
    rw [hKd]; positivity
  have hB : ∀ x v : ℝ, δ ≤ x → x ≤ 1 →
      ‖PsiD θ P q ξ d ((x : ℂ) + v * I)‖ ≤ ylen θ q * Kd * (1 + |v|) ^ (-(2 - δ)) := by
    intro x v hx hx1
    refine (norm_PsiD_le hθ hq P hd hξ hδ hδ1 hCz0 hCz hx v).trans ?_
    have h1 : ylen θ q ^ x ≤ ylen θ q := by
      calc ylen θ q ^ x ≤ ylen θ q ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hy1.le hx1
        _ = ylen θ q := Real.rpow_one _
    have h2 : (d : ℝ) ^ (-x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hdR (by linarith)
    have h3 : 0 ≤ (1 + |v|) ^ (-(2 - δ)) := by positivity
    calc ylen θ q ^ x * (d : ℝ) ^ (-x) * Kd * (1 + |v|) ^ (-(2 - δ))
        ≤ ylen θ q * 1 * Kd * (1 + |v|) ^ (-(2 - δ)) := by gcongr
      _ = ylen θ q * Kd * (1 + |v|) ^ (-(2 - δ)) := by ring
  have htop : Tendsto (fun v : ℝ => ylen θ q * Kd * (1 + |v|) ^ (-(2 - δ))) atTop (𝓝 0) := by
    have := (tendsto_one_add_abs_rpow_neg_atTop (r := 2 - δ) (by linarith)).const_mul
      (ylen θ q * Kd)
    rwa [mul_zero] at this
  have hbot : Tendsto (fun v : ℝ => ylen θ q * Kd * (1 + |v|) ^ (-(2 - δ))) atBot (𝓝 0) := by
    have := (tendsto_one_add_abs_rpow_neg_atBot (r := 2 - δ) (by linarith)).const_mul
      (ylen θ q * Kd)
    rwa [mul_zero] at this
  have hshift := lineIntegral_shift (G := PsiD θ P q ξ d) (a := δ) (b := 1) (by linarith)
    (differentiableOn_PsiD hZ hθ hq P hd (by linarith))
    (fun s hs _ => show 0 < s.re by linarith) hB
    ((integrable_one_add_abs_rpow_neg (by linarith)).const_mul _) htop hbot
  unfold lineInt
  rw [hshift]

/-- KPhat is antitone in Ly > 0. -/
theorem KPhat_anti (P : Polynomial ℝ) {L₀ Ly δ : ℝ} (hL₀ : 0 < L₀) (h : L₀ ≤ Ly) (hδ : 0 < δ) :
    KPhat P Ly δ ≤ KPhat P L₀ δ := by
  unfold KPhat
  refine Finset.sum_le_sum fun j _ => ?_
  have hLy : 0 < Ly := lt_of_lt_of_le hL₀ h
  have hle : |L₀| ^ j ≤ |Ly| ^ j :=
    pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_pos hL₀, abs_of_pos hLy]; exact h) j
  gcongr

/-- **The bound for U_d(ξ)**: |U_d(ξ)| ≤ A (1+|Im ξ|)^δ y^δ 4^{ω(d)} d^{−(1+Re ξ+δ)} with
    A = (2π)^{−1} K_P(θ log 2, δ) C_z · 6 · ∫(1+|v|)^{−(2−δ)}dv. -/
theorem norm_Ud_le (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {d : ℕ} (hd : 1 ≤ d) {ξ : ℂ} (hξ : -3 / 8 ≤ ξ.re)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) {Cz : ℝ} (hCz0 : 0 ≤ Cz)
    (hCz : ∀ s : ℂ, 1 / 2 + δ ≤ s.re → ‖zetaInv s‖ ≤ Cz * (|s.im| + 3) ^ δ) :
    ‖Ud θ P q ξ d‖ ≤
      ((2 * Real.pi)⁻¹ * KPhat P (θ * Real.log 2) δ * Cz * 6 *
          ∫ v : ℝ, (1 + |v|) ^ (-(2 - δ))) *
        (1 + |ξ.im|) ^ δ * ylen θ q ^ δ * 4 ^ d.primeFactors.card *
        (d : ℝ) ^ (-(1 + ξ.re + δ)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy1 : 1 < ylen θ q := Real.one_lt_rpow hq1 hθ
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hL0 : 0 < θ * Real.log 2 := mul_pos hθ (Real.log_pos (by norm_num))
  have hLy : θ * Real.log 2 ≤ Real.log (ylen θ q) := by
    unfold ylen
    rw [Real.log_rpow (by linarith)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hq)) hθ.le
  have hK := KPhat_anti P hL0 hLy hδ
  have hK0 := KPhat_nonneg P (Real.log (ylen θ q)) hδ
  rw [Ud_eq_lineInt hθ hq hP0 hd (by linarith),
    lineInt_PsiD_shift hZ hθ hq P hd hξ hδ hδ1 hCz0 hCz]
  set Kd : ℝ := (d : ℝ) ^ (-(1 + ξ.re)) * KPhat P (Real.log (ylen θ q)) δ *
    4 ^ d.primeFactors.card * Cz * (1 + |ξ.im|) ^ δ * 6 with hKd
  have hbound : ∀ v : ℝ, ‖PsiD θ P q ξ d ((δ : ℂ) + v * I)‖
      ≤ ylen θ q ^ δ * (d : ℝ) ^ (-δ) * Kd * (1 + |v|) ^ (-(2 - δ)) :=
    fun v => norm_PsiD_le hθ hq P hd hξ hδ hδ1 hCz0 hCz le_rfl v
  have hint : Integrable (fun v : ℝ => ylen θ q ^ δ * (d : ℝ) ^ (-δ) * Kd *
      (1 + |v|) ^ (-(2 - δ))) := (integrable_one_add_abs_rpow_neg (by linarith)).const_mul _
  unfold lineInt
  rw [norm_mul]
  have hI : ‖∫ v : ℝ, PsiD θ P q ξ d ((δ : ℂ) + v * I)‖
      ≤ ylen θ q ^ δ * (d : ℝ) ^ (-δ) * Kd * ∫ v : ℝ, (1 + |v|) ^ (-(2 - δ)) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
  have h2π : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2π]
  have hKint : 0 ≤ ∫ v : ℝ, (1 + |v|) ^ (-(2 - δ)) := integral_nonneg fun _ => by positivity
  have hdexp : (d : ℝ) ^ (-δ) * (d : ℝ) ^ (-(1 + ξ.re)) = (d : ℝ) ^ (-(1 + ξ.re + δ)) := by
    rw [← Real.rpow_add hdR]; ring_nf
  calc (2 * Real.pi)⁻¹ * ‖∫ v : ℝ, PsiD θ P q ξ d ((δ : ℂ) + v * I)‖
      ≤ (2 * Real.pi)⁻¹ * (ylen θ q ^ δ * (d : ℝ) ^ (-δ) * Kd *
          ∫ v : ℝ, (1 + |v|) ^ (-(2 - δ))) := by gcongr
    _ = ((2 * Real.pi)⁻¹ * KPhat P (Real.log (ylen θ q)) δ * Cz * 6 *
          ∫ v : ℝ, (1 + |v|) ^ (-(2 - δ))) *
        (1 + |ξ.im|) ^ δ * ylen θ q ^ δ * 4 ^ d.primeFactors.card *
        ((d : ℝ) ^ (-δ) * (d : ℝ) ^ (-(1 + ξ.re))) := by rw [hKd]; ring
    _ ≤ _ := by
        rw [hdexp]
        gcongr

/-! ## Lemma lem:Ssum(b) for Re ξ, Re η ≥ −3/8 -/

/-- τ(d)·4^{ω(d)}·4^{ω(d)} ≤ τ(d)^5. -/
theorem card_mul_four_pow_le {d : ℕ} (hd : d ≠ 0) :
    (d.divisors.card : ℝ) * 4 ^ d.primeFactors.card * 4 ^ d.primeFactors.card
      ≤ (d.divisors.card : ℝ) ^ 5 := by
  have h2 : (2 : ℝ) ^ d.primeFactors.card ≤ d.divisors.card := by
    exact_mod_cast two_pow_card_primeFactors_le_card_divisors hd
  have h4 : (4 : ℝ) ^ d.primeFactors.card = ((2 : ℝ) ^ d.primeFactors.card) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4le : (4 : ℝ) ^ d.primeFactors.card ≤ (d.divisors.card : ℝ) ^ 2 := by
    rw [h4]; exact pow_le_pow_left₀ (by positivity) h2 2
  have hτ : (0 : ℝ) ≤ d.divisors.card := by positivity
  calc (d.divisors.card : ℝ) * 4 ^ d.primeFactors.card * 4 ^ d.primeFactors.card
      ≤ (d.divisors.card : ℝ) * (d.divisors.card : ℝ) ^ 2 * (d.divisors.card : ℝ) ^ 2 := by
        gcongr
    _ = (d.divisors.card : ℝ) ^ 5 := by ring

/-- **Lemma lem:Ssum(b)** for Re ξ, Re η ≥ −3/8 (the case L ≥ 8C of the paper's range):
    for every ε > 0 there is K (depending on ε, θ, P) with
    |S(ξ,η)| ≤ K y^ε (1 + |Im ξ| + |Im η|)^ε for all q ≥ 2. -/
theorem norm_Ssum_le_of_re (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℕ, 2 ≤ q → ∀ ξ η : ℂ, -3 / 8 ≤ ξ.re → -3 / 8 ≤ η.re →
      ‖Ssum θ P q ξ η‖ ≤ K * ylen θ q ^ ε * (1 + |ξ.im| + |η.im|) ^ ε := by
  set δ : ℝ := min (ε / 2) (1 / 16) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ16 : δ ≤ 1 / 16 := min_le_right _ _
  have hδ8 : δ ≤ 1 / 8 := by linarith
  have hδε : 2 * δ ≤ ε := by have := min_le_left (ε / 2) (1 / 16); linarith
  obtain ⟨Cz, hCz0, hCz⟩ := exists_norm_zetaInv_le hZ hδ hδ16
  obtain ⟨Cτ, hCτ1, hCτ⟩ := exists_card_divisors_le (δ / 5) (by positivity)
  set A0 : ℝ := (2 * Real.pi)⁻¹ * KPhat P (θ * Real.log 2) δ * Cz * 6 *
    ∫ v : ℝ, (1 + |v|) ^ (-(2 - δ)) with hA0
  have hA00 : 0 ≤ A0 := by
    have := KPhat_nonneg P (θ * Real.log 2) hδ
    have hKint : 0 ≤ ∫ v : ℝ, (1 + |v|) ^ (-(2 - δ)) := integral_nonneg fun _ => by positivity
    rw [hA0]; positivity
  have hsumm : Summable (fun d : ℕ => (d : ℝ) ^ (-(1 + δ))) :=
    Real.summable_nat_rpow.2 (by linarith)
  set Zδ : ℝ := ∑' d : ℕ, (d : ℝ) ^ (-(1 + δ)) with hZδ
  have hZδ0 : 0 ≤ Zδ := tsum_nonneg fun _ => by positivity
  refine ⟨A0 ^ 2 * Cτ ^ 5 * Zδ, by positivity, fun q hq ξ η hξ hη => ?_⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy1 : 1 < ylen θ q := Real.one_lt_rpow hq1 hθ
  set Mξ : ℝ := (1 + |ξ.im|) ^ δ with hMξ
  set Mη : ℝ := (1 + |η.im|) ^ δ with hMη
  have hper : ∀ d ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      ‖Jfun (1 + ξ + η) d * Ud θ P q ξ d * Ud θ P q η d‖
        ≤ (A0 ^ 2 * Cτ ^ 5 * (Mξ * Mη) * ylen θ q ^ (2 * δ)) * (d : ℝ) ^ (-(1 + δ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have hd0 : d ≠ 0 := by omega
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
    have hcre : (1 + ξ + η).re = 1 + ξ.re + η.re := by simp
    have hJ := norm_Jfun_le (c := 1 + ξ + η) (by rw [hcre]; linarith) d
    have hU1 := norm_Ud_le hZ hθ hq hP0 hd1 hξ hδ hδ8 hCz0 hCz
    have hU2 := norm_Ud_le hZ hθ hq hP0 hd1 hη hδ hδ8 hCz0 hCz
    rw [← hA0] at hU1 hU2
    have hτ5 : (d.divisors.card : ℝ) ^ 5 ≤ Cτ ^ 5 * (d : ℝ) ^ δ := by
      have h1 := hCτ d hd1
      calc (d.divisors.card : ℝ) ^ 5 ≤ (Cτ * (d : ℝ) ^ (δ / 5)) ^ 5 :=
            pow_le_pow_left₀ (by positivity) h1 5
        _ = Cτ ^ 5 * (d : ℝ) ^ δ := by
            rw [mul_pow, ← Real.rpow_mul_natCast hdR.le]; norm_num
    have hτ := (card_mul_four_pow_le hd0).trans hτ5
    have hexp : (d : ℝ) ^ (1 + ξ + η).re * (d : ℝ) ^ (-(1 + ξ.re + δ)) *
        (d : ℝ) ^ (-(1 + η.re + δ)) * (d : ℝ) ^ δ = (d : ℝ) ^ (-(1 + δ)) := by
      rw [← Real.rpow_add hdR, ← Real.rpow_add hdR, ← Real.rpow_add hdR, hcre]
      ring_nf
    have hy2 : ylen θ q ^ δ * ylen θ q ^ δ = ylen θ q ^ (2 * δ) := by
      rw [← Real.rpow_add (by linarith)]; ring_nf
    rw [norm_mul, norm_mul]
    have hM : 0 ≤ Mξ * Mη := by positivity
    calc ‖Jfun (1 + ξ + η) d‖ * ‖Ud θ P q ξ d‖ * ‖Ud θ P q η d‖
        ≤ ((d.divisors.card : ℝ) * (d : ℝ) ^ (1 + ξ + η).re) *
            (A0 * Mξ * ylen θ q ^ δ * 4 ^ d.primeFactors.card * (d : ℝ) ^ (-(1 + ξ.re + δ))) *
            (A0 * Mη * ylen θ q ^ δ * 4 ^ d.primeFactors.card *
              (d : ℝ) ^ (-(1 + η.re + δ))) := by
          gcongr
      _ = A0 ^ 2 * (Mξ * Mη) * (ylen θ q ^ δ * ylen θ q ^ δ) *
            ((d.divisors.card : ℝ) * 4 ^ d.primeFactors.card * 4 ^ d.primeFactors.card) *
            ((d : ℝ) ^ (1 + ξ + η).re * (d : ℝ) ^ (-(1 + ξ.re + δ)) *
              (d : ℝ) ^ (-(1 + η.re + δ))) := by ring
      _ ≤ A0 ^ 2 * (Mξ * Mη) * (ylen θ q ^ δ * ylen θ q ^ δ) *
            (Cτ ^ 5 * (d : ℝ) ^ δ) *
            ((d : ℝ) ^ (1 + ξ + η).re * (d : ℝ) ^ (-(1 + ξ.re + δ)) *
              (d : ℝ) ^ (-(1 + η.re + δ))) := by gcongr
      _ = A0 ^ 2 * Cτ ^ 5 * (Mξ * Mη) * (ylen θ q ^ δ * ylen θ q ^ δ) *
            ((d : ℝ) ^ (1 + ξ + η).re * (d : ℝ) ^ (-(1 + ξ.re + δ)) *
              (d : ℝ) ^ (-(1 + η.re + δ)) * (d : ℝ) ^ δ) := by ring
      _ = _ := by rw [hexp, hy2]
  have hW : 0 ≤ A0 ^ 2 * Cτ ^ 5 * (Mξ * Mη) * ylen θ q ^ (2 * δ) := by positivity
  have hsumle : ‖Ssum θ P q ξ η‖ ≤ (A0 ^ 2 * Cτ ^ 5 * (Mξ * Mη) * ylen θ q ^ (2 * δ)) * Zδ := by
    rw [Ssum_eq_sum_Ud]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hsumm.sum_le_tsum _ fun _ _ => by positivity) hW
  -- from (2δ, δ, δ) to ε
  set T : ℝ := 1 + |ξ.im| + |η.im| with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith [abs_nonneg ξ.im, abs_nonneg η.im]
  have hMM : Mξ * Mη ≤ T ^ ε := by
    calc Mξ * Mη ≤ T ^ δ * T ^ δ := by
          rw [hMξ, hMη]
          gcongr
          · linarith [abs_nonneg η.im]
          · linarith [abs_nonneg ξ.im]
      _ = T ^ (2 * δ) := by rw [← Real.rpow_add (by linarith)]; ring_nf
      _ ≤ T ^ ε := Real.rpow_le_rpow_of_exponent_le hT1 hδε
  have hYY : ylen θ q ^ (2 * δ) ≤ ylen θ q ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hy1.le hδε
  refine hsumle.trans ?_
  have hMM0 : 0 ≤ Mξ * Mη := by positivity
  calc A0 ^ 2 * Cτ ^ 5 * (Mξ * Mη) * ylen θ q ^ (2 * δ) * Zδ
      ≤ A0 ^ 2 * Cτ ^ 5 * T ^ ε * ylen θ q ^ ε * Zδ := by gcongr
    _ = A0 ^ 2 * Cτ ^ 5 * Zδ * ylen θ q ^ ε * T ^ ε := by ring

/-! ## The trivial bound, and Lemma lem:Ssum(b) in the paper's range -/

/-- Σ_i |p_i|, a bound for |P| on [−1, 1]. -/
noncomputable def Pabs (P : Polynomial ℝ) : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|

theorem abs_eval_le_Pabs (P : Polynomial ℝ) {x : ℝ} (hx : |x| ≤ 1) : |P.eval x| ≤ Pabs P := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

/-- |b(h)| ≤ Σ_i |p_i| (q ≥ 2, θ > 0, h ≥ 1). -/
theorem abs_bcoef_le_Pabs {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ) {h : ℕ}
    (hh : 1 ≤ h) : |bcoef θ P q h| ≤ Pabs P := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy1 : 1 < ylen θ q := Real.one_lt_rpow hq1 hθ
  have hLy : 0 < Real.log (ylen θ q) := Real.log_pos hy1
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hP0 : 0 ≤ Pabs P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold bcoef
  split_ifs with hle
  · rw [abs_mul]
    have hmu : |(ArithmeticFunction.moebius h : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hx0 : 0 ≤ Real.log (ylen θ q / h) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    have hx1 : Real.log (ylen θ q / h) ≤ Real.log (ylen θ q) := by
      rw [Real.log_div (by linarith) (by linarith)]
      linarith [Real.log_nonneg hh1]
    have hx : |Real.log (ylen θ q / h) / Real.log (ylen θ q)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hx0 hLy.le), div_le_one hLy]; exact hx1
    calc |(ArithmeticFunction.moebius h : ℝ)| *
          |P.eval (Real.log (ylen θ q / h) / Real.log (ylen θ q))|
        ≤ 1 * Pabs P := mul_le_mul hmu (abs_eval_le_Pabs P hx) (abs_nonneg _) zero_le_one
      _ = Pabs P := one_mul _
  · simpa using hP0

/-- g^{e} h^{−e} ≤ h^R for 1 ≤ g ≤ h and e ≥ 1 − R, R ≥ 0. -/
theorem rpow_mul_rpow_neg_le {g h e R : ℝ} (hg : 1 ≤ g) (hgh : g ≤ h) (hR : 0 ≤ R)
    (he : 1 - R ≤ e) : g ^ e * h ^ (-e) ≤ h ^ R := by
  have hh : 1 ≤ h := hg.trans hgh
  have hg0 : 0 < g := by linarith
  rcases le_or_gt 0 e with he0 | he0
  · calc g ^ e * h ^ (-e) ≤ h ^ e * h ^ (-e) := by
          gcongr
      _ = 1 := by rw [← Real.rpow_add (by linarith)]; simp
      _ ≤ h ^ R := Real.one_le_rpow hh hR
  · calc g ^ e * h ^ (-e) ≤ 1 * h ^ (-e) := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos hg he0.le
      _ = h ^ (-e) := one_mul _
      _ ≤ h ^ R := Real.rpow_le_rpow_of_exponent_le hh (by linarith)

/-- **The trivial bound**: for Re ξ, Re η ≥ −R (R ≥ 0), |S(ξ,η)| ≤ y^{2+2R}(Σ_i|p_i|)². -/
theorem norm_Ssum_le_trivial {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    {R : ℝ} (hR : 0 ≤ R) {ξ η : ℂ} (hξ : -R ≤ ξ.re) (hη : -R ≤ η.re) :
    ‖Ssum θ P q ξ η‖ ≤ ylen θ q ^ (2 + 2 * R) * Pabs P ^ 2 := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy1 : 1 < ylen θ q := Real.one_lt_rpow hq1 hθ
  have hP0 : 0 ≤ Pabs P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set N := ⌊ylen θ q⌋₊
  have hterm : ∀ h ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N,
      ‖(bcoef θ P q h : ℂ) * (bcoef θ P q k : ℂ) * ((Nat.gcd h k : ℕ) : ℂ) ^ (1 + ξ + η) /
        ((h : ℂ) ^ (1 + ξ) * (k : ℂ) ^ (1 + η))‖ ≤ Pabs P ^ 2 * ylen θ q ^ (2 * R) := by
    intro h hh k hk
    have hh1 : 1 ≤ h := (Finset.mem_Icc.1 hh).1
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hhy : (h : ℝ) ≤ ylen θ q :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 hh).2).trans (Nat.floor_le (by linarith))
    have hky : (k : ℝ) ≤ ylen θ q :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2).trans (Nat.floor_le (by linarith))
    have hg1 : 1 ≤ Nat.gcd h k := Nat.gcd_pos_of_pos_left _ hh1
    have hgR : (1 : ℝ) ≤ (Nat.gcd h k : ℕ) := by exact_mod_cast hg1
    have hgh : ((Nat.gcd h k : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.gcd_le_left _ hh1
    have hgk : ((Nat.gcd h k : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.gcd_le_right _ hk1
    have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      norm_natCast_cpow_of_pos hg1, norm_natCast_cpow_of_pos hh1, norm_natCast_cpow_of_pos hk1]
    simp only [Real.norm_eq_abs, add_re, one_re]
    set g : ℝ := ((Nat.gcd h k : ℕ) : ℝ)
    have hg0 : 0 < g := by linarith
    -- g^{1+a+b} = g^{1+a} g^{1+b} g^{-1}
    have hsplit : g ^ (1 + ξ.re + η.re) / ((h : ℝ) ^ (1 + ξ.re) * (k : ℝ) ^ (1 + η.re))
        = (g ^ (1 + ξ.re) * (h : ℝ) ^ (-(1 + ξ.re))) * (g ^ (1 + η.re) * (k : ℝ) ^ (-(1 + η.re)))
          * g ^ (-1 : ℝ) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), Real.rpow_neg hg0.le,
        Real.rpow_one]
      have : g ^ (1 + ξ.re + η.re) = g ^ (1 + ξ.re) * g ^ (1 + η.re) * g⁻¹ := by
        rw [← Real.rpow_add hg0, ← Real.rpow_neg_one, ← Real.rpow_add hg0]; ring_nf
      rw [this]; field_simp
    have hA := rpow_mul_rpow_neg_le hgR hgh hR (by linarith : 1 - R ≤ 1 + ξ.re)
    have hB := rpow_mul_rpow_neg_le hgR hgk hR (by linarith : 1 - R ≤ 1 + η.re)
    have hginv : g ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hgR (by norm_num)
    have hhR' : (h : ℝ) ^ R ≤ ylen θ q ^ R := Real.rpow_le_rpow (by linarith) hhy hR
    have hkR' : (k : ℝ) ^ R ≤ ylen θ q ^ R := Real.rpow_le_rpow (by linarith) hky hR
    have hbh := abs_bcoef_le_Pabs hθ hq P hh1
    have hbk := abs_bcoef_le_Pabs hθ hq P hk1
    rw [mul_div_assoc, hsplit]
    have hy2 : ylen θ q ^ (2 * R) = ylen θ q ^ R * ylen θ q ^ R := by
      rw [← Real.rpow_add (by linarith)]; ring_nf
    rw [hy2]
    calc |bcoef θ P q h| * |bcoef θ P q k| *
          ((g ^ (1 + ξ.re) * (h : ℝ) ^ (-(1 + ξ.re))) *
            (g ^ (1 + η.re) * (k : ℝ) ^ (-(1 + η.re))) * g ^ (-1 : ℝ))
        ≤ Pabs P * Pabs P * ((ylen θ q ^ R * ylen θ q ^ R) * 1) := by
          gcongr
          · exact hA.trans hhR'
          · exact hB.trans hkR'
      _ = Pabs P ^ 2 * (ylen θ q ^ R * ylen θ q ^ R) := by ring
  unfold Ssum
  refine (norm_sum_le _ _).trans ?_
  have hN : (N : ℝ) ≤ ylen θ q := Nat.floor_le (by linarith)
  calc ∑ h ∈ Finset.Icc 1 N, ‖∑ k ∈ Finset.Icc 1 N,
        (bcoef θ P q h : ℂ) * (bcoef θ P q k : ℂ) * ((Nat.gcd h k : ℕ) : ℂ) ^ (1 + ξ + η) /
          ((h : ℂ) ^ (1 + ξ) * (k : ℂ) ^ (1 + η))‖
      ≤ ∑ _h ∈ Finset.Icc 1 N, ∑ _k ∈ Finset.Icc 1 N, Pabs P ^ 2 * ylen θ q ^ (2 * R) :=
        Finset.sum_le_sum fun h hh => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k hk => hterm h hh k hk)
    _ = (N : ℝ) * (N : ℝ) * (Pabs P ^ 2 * ylen θ q ^ (2 * R)) := by
        simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]; ring
    _ ≤ ylen θ q * ylen θ q * (Pabs P ^ 2 * ylen θ q ^ (2 * R)) := by gcongr
    _ = ylen θ q ^ (2 + 2 * R) * Pabs P ^ 2 := by
        rw [Real.rpow_add (by linarith), Real.rpow_two]; ring

/-- Lemma lem:Ssum(b) for C ≥ 0 (see `lemSsum_b`): for θ > 0, P with P(0) = 0, C ≥ 0 and
    ε > 0 there is
    K = K(ε, P, C, θ) such that for every q ≥ 2 and all ξ, η with
    Re ξ, Re η ≥ −1/4 − C/L (L = log q),
    |S(ξ,η)| ≤ K y^ε (1 + |Im ξ| + |Im η|)^ε,  y = q^θ. -/
theorem lemSsum_b_nonneg (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ q : ℕ, 2 ≤ q → ∀ ξ η : ℂ, -1 / 4 - C / Lq q ≤ ξ.re → -1 / 4 - C / Lq q ≤ η.re →
      ‖Ssum θ P q ξ η‖ ≤ K * ylen θ q ^ ε * (1 + |ξ.im| + |η.im|) ^ ε := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := norm_Ssum_le_of_re hZ hθ hP0 hε
  set E : ℝ := 2 + 2 * (1 / 4 + C / Real.log 2) with hE
  set K₂ : ℝ := Real.exp (8 * C * θ) ^ E * Pabs P ^ 2 with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨max K₁ K₂, fun q hq ξ η hξ hη => ?_⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy1 : 1 < ylen θ q := Real.one_lt_rpow hq1 hθ
  have hL : 0 < Lq q := Real.log_pos hq1
  have hT1 : 1 ≤ 1 + |ξ.im| + |η.im| := by linarith [abs_nonneg ξ.im, abs_nonneg η.im]
  have hY1 : 1 ≤ ylen θ q ^ ε := Real.one_le_rpow hy1.le hε.le
  have hT1' : 1 ≤ (1 + |ξ.im| + |η.im|) ^ ε := Real.one_le_rpow hT1 hε.le
  rcases le_or_gt (8 * C) (Lq q) with hbig | hsmall
  · -- C/L ≤ 1/8, so Re ξ, Re η ≥ −3/8
    have hCL : C / Lq q ≤ 1 / 8 := by rw [div_le_iff₀ hL]; linarith
    refine (hK₁ q hq ξ η (by linarith) (by linarith)).trans ?_
    gcongr
    exact le_max_left _ _
  · -- finitely many q: the trivial bound
    have hR : 0 ≤ 1 / 4 + C / Lq q := by have := div_nonneg hC hL.le; linarith
    have htriv := norm_Ssum_le_trivial hθ hq P hR (ξ := ξ) (η := η) (by linarith) (by linarith)
    have hlog2 : Real.log 2 ≤ Lq q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    have hCL : C / Lq q ≤ C / Real.log 2 :=
      div_le_div_of_nonneg_left hC (Real.log_pos (by norm_num)) hlog2
    have hexp : 2 + 2 * (1 / 4 + C / Lq q) ≤ E := by rw [hE]; linarith
    have hyexp : ylen θ q ≤ Real.exp (8 * C * θ) := by
      have : Real.log (ylen θ q) ≤ 8 * C * θ := by
        unfold ylen; rw [Real.log_rpow (by linarith)]
        have : Real.log q = Lq q := rfl
        rw [this]; nlinarith
      calc ylen θ q = Real.exp (Real.log (ylen θ q)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (8 * C * θ) := Real.exp_le_exp.2 this
    have hE0 : 0 ≤ E := by
      rw [hE]
      have := div_nonneg hC (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
      linarith
    have hbound : ylen θ q ^ (2 + 2 * (1 / 4 + C / Lq q)) * Pabs P ^ 2 ≤ K₂ := by
      rw [hK₂]
      gcongr
      calc ylen θ q ^ (2 + 2 * (1 / 4 + C / Lq q)) ≤ ylen θ q ^ E :=
            Real.rpow_le_rpow_of_exponent_le hy1.le hexp
        _ ≤ Real.exp (8 * C * θ) ^ E := Real.rpow_le_rpow (by linarith) hyexp hE0
    calc ‖Ssum θ P q ξ η‖ ≤ K₂ := htriv.trans hbound
      _ ≤ max K₁ K₂ := le_max_right _ _
      _ = max K₁ K₂ * 1 * 1 := by ring
      _ ≤ max K₁ K₂ * ylen θ q ^ ε * (1 + |ξ.im| + |η.im|) ^ ε := by
          have : 0 ≤ max K₁ K₂ := le_trans hK₂0 (le_max_right _ _)
          gcongr

/-- **Lemma lem:Ssum(b)** (lines 1571-1573), under `ZetaRHBounds` (Lemma lem:zetaRH, the
    RH input carried as a hypothesis): for θ > 0, P with P(0) = 0, every real C and ε > 0
    there is K = K(ε, P, C, θ) such that for every q ≥ 2 and all ξ, η with
    Re ξ, Re η ≥ −1/4 − C/L (L = log q),
    |S(ξ,η)| ≤ K y^ε (1 + |Im ξ| + |Im η|)^ε,  y = q^θ. -/
theorem lemSsum_b (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ q : ℕ, 2 ≤ q → ∀ ξ η : ℂ, -1 / 4 - C / Lq q ≤ ξ.re → -1 / 4 - C / Lq q ≤ η.re →
      ‖Ssum θ P q ξ η‖ ≤ K * ylen θ q ^ ε * (1 + |ξ.im| + |η.im|) ^ ε := by
  obtain ⟨K, hK⟩ := lemSsum_b_nonneg hZ hθ hP0 (le_max_right C 0) hε
  refine ⟨K, fun q hq ξ η hξ hη => hK q hq ξ η ?_ ?_⟩
  all_goals
    have hL : 0 < Lq q := Real.log_pos (by exact_mod_cast hq)
    have : C / Lq q ≤ max C 0 / Lq q := div_le_div_of_nonneg_right (le_max_left _ _) hL.le
    linarith

end ZetaGap.Paper1
