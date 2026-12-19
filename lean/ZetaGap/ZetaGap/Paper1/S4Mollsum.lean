/-
  ZetaGap/Paper1/S4Mollsum.lean -- Theorem thm:mollsum of paper 1 (Section 4.4, lines 957-990 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6c):

    Let ψ be a character modulo K ≥ 1 (K = 1 included) and 0 < ε ≤ 1/16, and suppose that
    1/L(u,ψ) is holomorphic on Re u > 1/2 and bounded by C_H(ε)(K(|Im u|+3))^ε on
    Re u ≥ 1/2+ε. Then for all d, e ≥ 1, y ≥ 2 and σ ≥ 1/2+2ε,
      |B(s,ψ,d,e)| ≤ C(ε,P) C_H(ε) κ(de) (K(|t|+3))^ε.

  Route (lines 969-990), with one deviation in the proof (not in the statement):
  1. `Bsum_eq_tsum`: b(me) = μ(e)1_{(m,e)=1}μ(m)P(log(y'/m)/log y), y' = y/e, and
     P(log x/log y) = (2πi)^{−1}∫_{(1)} x^z P̂(z) dz for x ≥ 1 (M5b's `lineInt_cpow_mul_Phat`,
     S5BMellin.lean, which is the paper's (2πi)^{−1}∫_{(1)} x^w w^{−j−1} dw = 1_{x≥1}(log x)^j/j!
     summed against p_j j!/(log y)^j), and = 0 for x < 1.
  2. `tsum_BTerm_eq_lineInt`: Fubini (the m-sum converges absolutely on Re z = 1 since
     Σ m^{−σ−1} < ∞), giving B = μ(e)(2πi)^{−1}∫_{(1)} G_h(s+z) y'^z P̂(z) dz with
     G_h(u) = Σ_{(m,h)=1} μ(m)ψ(m)m^{−u}, h = de.
  3. `tsum_cG_eq`: G_h(u) = 1/(L(u,ψ)Φ(u,ψ,h)) on Re u > 1 (Mathlib's `LFunction_changeLevel`
     and `LSeries.mul_mu_eq_one` for ψ lifted to modulus Kh).
  4. `norm_lineInt_G_le`: the paper moves the line to Re w = −ε and picks up the residue at
     w = 0, bounding G_h^{(i)}(s) by Cauchy's formula. Here the line is moved to
     Re z = r := 1/(1/ε + log y') > 0 instead (M3b's `lineIntegral_shift`, no pole crossed):
     on that line |y'^z| ≤ e, |G_h(s+z)| ≤ κ(h)C_H(K(|t|+3))^ε(1+|v|)^ε, and
     ∫(1+|v|)^ε |z|^{−j−1} dv ≤ C₁ r^{−j} (`integral_lineMaj_le`), while
     (r log y)^{−1} ≤ 1/(ε log 2) + 1. "No term depends on y" (line 990) holds in the same way.
  5. `mollsum`.

  The hypothesis "1/L(u,ψ) is holomorphic on Re u > 1/2" is stated as: there is `Hinv`,
  holomorphic on Re u > 1/2, with `Hinv u = (LFunction ψ u)⁻¹` on Re u > 1 (where
  `LFunction ψ` is the L-series and nonzero, so this is no junk value). For K = 1, ψ = 1 the
  continuation of 1/ζ vanishes at u = 1, while Lean's `(riemannZeta 1)⁻¹` is a junk nonzero
  number; stating the hypothesis through `Hinv` avoids it.

  Junk values: every `tsum` is shown summable (`hsum`, `tsum_cG_eq` via Mathlib's
  `LSeriesSummable`); every `lineInt` has an integrable integrand (`integrable_cpow_Phat_line`,
  the majorant `lineMaj`); P̂ has its pole at z = 0, off every line used; the real powers have
  positive bases; log y > 0 for y ≥ 2.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Kappa
import ZetaGap.Paper1.S4Shift
import ZetaGap.Paper1.S5BMellin
import ZetaGap.Paper1.LineShift

open DirichletCharacter Complex MeasureTheory Filter Topology Set
open scoped ArithmeticFunction.Moebius

namespace ZetaGap.Paper1

/-! ## The coefficients of G_h -/

/-- c_h(m) := 1_{(m,h)=1} μ(m) ψ(m), the coefficients of G_h(u) = Σ_{(m,h)=1} μ(m)ψ(m)m^{−u}
    (line 975). -/
noncomputable def cG {K : ℕ} (ψ : DirichletCharacter ℂ K) (h m : ℕ) : ℂ :=
  if Nat.Coprime m h then (μ m : ℂ) * ψ (m : ZMod K) else 0

theorem norm_cG_le {K : ℕ} (ψ : DirichletCharacter ℂ K) (h m : ℕ) : ‖cG ψ h m‖ ≤ 1 := by
  unfold cG
  split_ifs
  · rw [norm_mul]
    have h1 : ‖(μ m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact mul_le_one₀ h1 (norm_nonneg _) (ψ.norm_le_one _)
  · simp

/-- μ(me) = μ(e) · 1_{(m,e)=1} μ(m). -/
theorem moebius_mul_eq (m e : ℕ) :
    (μ (m * e) : ℂ) = (μ e : ℂ) * (if Nat.Coprime m e then (μ m : ℂ) else 0) := by
  split_ifs with hc
  · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc]; push_cast; ring
  · have : ¬ Squarefree (m * e) := by
      intro hsq
      apply hc
      exact Nat.coprime_of_squarefree_mul hsq
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree this]; simp

/-- (a/b)^z = a^z b^{−z} for a, b > 0. -/
theorem ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (((a / b : ℝ)) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ (-z) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hab : ((a / b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos ha hb).ne'
  rw [Complex.cpow_def_of_ne_zero hab, Complex.cpow_def_of_ne_zero ha',
    Complex.cpow_def_of_ne_zero hb', ← Complex.exp_add, ← Complex.ofReal_log (div_pos ha hb).le,
    Real.log_div ha.ne' hb.ne', ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le]
  congr 1; push_cast; ring


/-! ## G_h on Re u > 1 -/

/-- **G_h on Re u > 1** (line 975): Σ_{(m,h)=1} μ(m)ψ(m)m^{−u} = 1/(L(u,ψ)Φ(u,ψ,h)). -/
theorem tsum_cG_eq {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) {h : ℕ} (hh : 0 < h)
    {u : ℂ} (hu : 1 < u.re) :
    ∑' m : ℕ, (if m = 0 then 0 else cG ψ h m * (m : ℂ) ^ (-u)) =
      (LFunction ψ u)⁻¹ * (PhiE ψ h u)⁻¹ := by
  have : NeZero (K * h) := ⟨Nat.mul_ne_zero (NeZero.ne K) hh.ne'⟩
  set χ' := changeLevel (dvd_mul_right K h) ψ with hχ'
  have hu1 : u ≠ 1 := by rintro rfl; simp at hu
  have hL : LFunction χ' u = LFunction ψ u * PhiE ψ h u := by
    rw [hχ', LFunction_changeLevel (dvd_mul_right K h) ψ (Or.inr hu1),
      prod_primeFactors_mul_eq_PhiE ψ hh u]
  have hmu := LSeries.mul_mu_eq_one χ' hu
  rw [← LFunction_eq_LSeries χ' hu, hL] at hmu
  have hinv : LSeries (fun n => χ' n * (μ n : ℂ)) u = (LFunction ψ u * PhiE ψ h u)⁻¹ :=
    (eq_inv_of_mul_eq_one_right hmu)
  rw [← mul_inv, ← hinv]
  unfold LSeries
  congr 1; funext m
  unfold LSeries.term cG
  split_ifs with h0 hc
  · rfl
  · simp only [hχ']
    rw [changeLevel_apply_nat, ite_eq_left hc, Complex.cpow_neg, div_eq_mul_inv]; ring
  · simp only [hχ']
    rw [changeLevel_apply_nat, ite_eq_right hc]; simp

/-! ## B as a sum of Perron integrals -/

/-- The Perron integral of P̂ (S5BMellin's `lineInt_cpow_mul_Phat`) at x ≥ 1 is P(log x / log y)
    (for x = 1 both sides vanish since P(0) = 0). -/
theorem lineInt_Phat_of_one_le {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {Ly : ℝ} (hLy : 0 < Ly)
    {x : ℝ} (hx : 1 ≤ x) :
    lineInt (fun z => (x : ℂ) ^ z * Phat P Ly z) 1 = ((P.eval (Real.log x / Ly) : ℝ) : ℂ) := by
  rw [lineInt_cpow_mul_Phat P hLy one_pos (by linarith)]
  split_ifs with h1
  · rw [eval_eq_sum_Icc hP0]
  · have : x = 1 := le_antisymm (not_lt.1 h1) hx
    rw [this, Real.log_one, zero_div, hP0]

theorem lineInt_Phat_of_lt_one (P : Polynomial ℝ) {Ly : ℝ} (hLy : 0 < Ly) {x : ℝ} (hx0 : 0 < x)
    (hx : x < 1) : lineInt (fun z => (x : ℂ) ^ z * Phat P Ly z) 1 = 0 := by
  rw [lineInt_cpow_mul_Phat P hLy one_pos hx0, ite_eq_right (not_lt.2 hx.le)]; simp

/-- The m-th term of the Perron form of B. -/
noncomputable def BTerm (P : Polynomial ℝ) (y : ℝ) {K : ℕ} (ψ : DirichletCharacter ℂ K)
    (d e : ℕ) (s : ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0 else cG ψ (d * e) m * (m : ℂ) ^ (-s) *
    lineInt (fun z => (((y / e) / m : ℝ) : ℂ) ^ z * Phat P (Real.log y) z) 1

/-- **B as a sum of Perron integrals** (lines 970-975): with y' = y/e and h = de,
    B(s,ψ,d,e) = μ(e) Σ_{m≥1} 1_{(m,h)=1} μ(m)ψ(m)m^{−s} (2πi)^{−1}∫_{(1)} (y'/m)^z P̂(z) dz,
    where P̂(z) = Σ_j p_j j!/(log y)^j z^{−j−1}; the terms with m > y' vanish. -/
theorem Bsum_eq_tsum {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {y : ℝ} (hy : 2 ≤ y)
    {K : ℕ} (ψ : DirichletCharacter ℂ K) {d e : ℕ} (he : 0 < e) (s : ℂ) :
    Bsum P y ψ d e s = (μ e : ℂ) * ∑' m : ℕ, BTerm P y ψ d e s m := by
  have hy0 : 0 < y := by linarith
  have hLy : 0 < Real.log y := Real.log_pos (by linarith)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hy'0 : 0 < y / e := div_pos hy0 he'
  set S := (Finset.Icc 1 ⌊y / e⌋₊).filter (fun m => Nat.Coprime m d) with hS
  have hvan : ∀ m ∉ S, BTerm P y ψ d e s m = 0 := by
    intro m hm
    unfold BTerm
    split_ifs with h0
    · rfl
    rw [hS, Finset.mem_filter, Finset.mem_Icc, not_and_or] at hm
    rcases hm with hm | hm
    · have hm' : ⌊y / e⌋₊ < m := by omega
      have hlt : y / e < m := (Nat.floor_lt hy'0.le).1 hm'
      have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [lineInt_Phat_of_lt_one P hLy (div_pos hy'0 hm0) ((div_lt_one hm0).2 hlt), mul_zero]
    · unfold cG
      rw [ite_eq_right (fun h => hm (Nat.Coprime.coprime_mul_right_right h))]; ring
  rw [tsum_eq_sum (s := S) (fun m hm => hvan m hm), Finset.mul_sum]
  unfold Bsum
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
  obtain ⟨⟨hm1, hmy⟩, hmd⟩ := hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmy' : (m : ℝ) ≤ y / e := (Nat.le_floor_iff hy'0.le).1 hmy
  have hme : ((m * e : ℕ) : ℝ) ≤ y := by
    push_cast; rwa [le_div_iff₀ he'] at hmy'
  have hx1 : 1 ≤ y / e / m := by rw [le_div_iff₀ hm0, one_mul]; exact hmy'
  have hdiv : y / ((m * e : ℕ) : ℝ) = y / e / m := by push_cast; rw [div_div, mul_comm]
  unfold BTerm
  rw [ite_eq_right (by omega), lineInt_Phat_of_one_le hP0 hLy hx1]
  unfold bY
  rw [ite_eq_left hme, hdiv]
  unfold cG
  have hcop : Nat.Coprime m (d * e) ↔ Nat.Coprime m e := by
    rw [Nat.coprime_mul_iff_right]; exact ⟨fun h => h.2, fun h => ⟨hmd, h⟩⟩
  push_cast
  rw [moebius_mul_eq]
  by_cases hc : Nat.Coprime m e
  · rw [ite_eq_left hc, ite_eq_left (hcop.2 hc)]; ring
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcop.1 h))]; ring

/-! ## Exchanging the m-sum and the line integral (Fubini) -/

theorem integrable_Phat_line (P : Polynomial ℝ) (Ly : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Phat P Ly ((c : ℂ) + t * I)) := by
  unfold Phat
  refine integrable_finsetSum _ fun j hj => ?_
  exact (integrable_inv_pow_line (Finset.mem_Icc.1 hj).1 hc).const_mul _

theorem continuous_Phat_line (P : Polynomial ℝ) (Ly : ℝ) {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ => Phat P Ly ((c : ℂ) + t * I)) := by
  unfold Phat
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul (continuous_inv_pow_line hc)

theorem norm_ofReal_cpow_line {x : ℝ} (hx : 0 < x) (c t : ℝ) :
    ‖(x : ℂ) ^ ((c : ℂ) + t * I)‖ = x ^ c := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp

theorem integrable_cpow_Phat_line (P : Polynomial ℝ) (Ly : ℝ) {c : ℝ} (hc : 0 < c) {x : ℝ}
    (hx : 0 < x) :
    Integrable (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) * Phat P Ly ((c : ℂ) + t * I)) := by
  have hcont : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I)) := by
    have : Continuous (fun t : ℝ => (c : ℂ) + t * I) := by fun_prop
    exact this.const_cpow (Or.inl (by exact_mod_cast hx.ne'))
  refine ((integrable_Phat_line P Ly hc).norm.const_mul (x ^ c)).mono'
    (hcont.mul (continuous_Phat_line P Ly hc)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_ofReal_cpow_line hx]

/-- The Dirichlet series Σ_{m≥1} c_h(m) m^{−u}. -/
noncomputable def Gser {K : ℕ} (ψ : DirichletCharacter ℂ K) (h : ℕ) (u : ℂ) : ℂ :=
  ∑' m : ℕ, (if m = 0 then 0 else cG ψ h m * (m : ℂ) ^ (-u))

/-- **The Perron formula for B** (line 973): with y' = y/e, for Re s > 0,
    Σ_m BTerm(m) = (2πi)^{−1} ∫_{(1)} G_h(s+z) y'^z P̂(z) dz, G_h the Dirichlet series. -/
theorem tsum_BTerm_eq_lineInt {P : Polynomial ℝ} {y : ℝ} (hy : 2 ≤ y) {K : ℕ}
    (ψ : DirichletCharacter ℂ K) (d : ℕ) {e : ℕ} (he : 0 < e) {s : ℂ} (hs : 0 < s.re) :
    ∑' m : ℕ, BTerm P y ψ d e s m = lineInt (fun z => Gser ψ (d * e) (s + z) *
      (((y / e : ℝ)) : ℂ) ^ z * Phat P (Real.log y) z) 1 := by
  have hy0 : 0 < y := by linarith
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hy'0 : 0 < y / e := div_pos hy0 he'
  set Ly := Real.log y
  set F : ℕ → ℝ → ℂ := fun m t => if m = 0 then 0 else cG ψ (d * e) m * (m : ℂ) ^ (-s) *
    ((((y / e) / m : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) + t * I) * Phat P Ly (((1 : ℝ) : ℂ) + t * I))
    with hF
  have hFint : ∀ m, Integrable (F m) := by
    intro m
    by_cases h0 : m = 0
    · simp only [hF, ite_eq_left h0]; exact integrable_zero _ _ _
    · simp only [hF, ite_eq_right h0]
      have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
      exact (integrable_cpow_Phat_line P Ly one_pos (div_pos hy'0 hm0)).const_mul _
  set IP : ℝ := ∫ t : ℝ, ‖Phat P Ly (((1 : ℝ) : ℂ) + t * I)‖
  have hIP : 0 ≤ IP := integral_nonneg fun _ => norm_nonneg _
  have hFnorm : ∀ m, ∫ t, ‖F m t‖ ≤ y / e * IP * (m : ℝ) ^ (-(s.re + 1)) := by
    intro m
    by_cases h0 : m = 0
    · simp only [hF, ite_eq_left h0, norm_zero, integral_zero]
      subst h0
      rw [Nat.cast_zero, Real.zero_rpow (by linarith)]; simp
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hpt : ∀ t : ℝ, ‖F m t‖ ≤ (m : ℝ) ^ (-s.re) * (y / e / m) *
          ‖Phat P Ly (((1 : ℝ) : ℂ) + t * I)‖ := by
        intro t
        simp only [hF, ite_eq_right h0, norm_mul]
        rw [norm_ofReal_cpow_line (div_pos hy'0 hm0), Real.rpow_one,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0), neg_re]
        have := norm_cG_le ψ (d * e) m
        have h1 : 0 ≤ (m : ℝ) ^ (-s.re) := by positivity
        have h2 : 0 ≤ y / e / m := by positivity
        calc ‖cG ψ (d * e) m‖ * (m : ℝ) ^ (-s.re) * (y / e / m * ‖Phat P Ly _‖)
            ≤ 1 * (m : ℝ) ^ (-s.re) * (y / e / m * ‖Phat P Ly _‖) := by gcongr
          _ = _ := by ring
      calc ∫ t, ‖F m t‖ ≤ ∫ t : ℝ, (m : ℝ) ^ (-s.re) * (y / e / m) *
            ‖Phat P Ly (((1 : ℝ) : ℂ) + (t : ℂ) * I)‖ :=
            integral_mono (hFint m).norm
              ((integrable_Phat_line P Ly one_pos).norm.const_mul _) hpt
        _ = (m : ℝ) ^ (-s.re) * (y / e / m) * IP := integral_const_mul _ _
        _ = y / e * IP * (m : ℝ) ^ (-(s.re + 1)) := by
            rw [neg_add, Real.rpow_add hm0, Real.rpow_neg_one]; ring
  have hsum : Summable fun m => ∫ t, ‖F m t‖ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) hFnorm ?_
    refine Summable.mul_left _ ?_
    have := Real.summable_nat_rpow_inv.2 (show 1 < s.re + 1 by linarith)
    refine this.congr fun m => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg m)]
  have hterm : ∀ m, BTerm P y ψ d e s m = ((2 * Real.pi)⁻¹ : ℂ) * ∫ t, F m t := by
    intro m
    unfold BTerm lineInt
    by_cases h0 : m = 0
    · simp [hF, h0]
    · simp only [hF, ite_eq_right h0]
      rw [integral_const_mul]; push_cast; ring
  rw [tsum_congr hterm, tsum_mul_left, integral_tsum_of_summable_integral_norm hFint hsum]
  unfold lineInt
  congr 1
  · push_cast; ring
  refine integral_congr_ae (Eventually.of_forall fun (t : ℝ) => ?_)
  simp only
  unfold Gser
  rw [← tsum_mul_right, ← tsum_mul_right]
  congr 1; funext m
  simp only [hF]
  split_ifs with h0
  · simp
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast h0
    rw [ofReal_div_cpow hy'0 hm0, Complex.ofReal_natCast,
      show -(s + (((1 : ℝ) : ℂ) + t * I)) = -s + -(((1 : ℝ) : ℂ) + t * I) by ring,
      Complex.cpow_add _ _ hmC]
    ring

/-! ## The majorant (1+|v|)^ε/(r²+v²) on the line Re z = r -/

/-- M_r(v) := (1+|v|)^ε/(r²+v²). -/
noncomputable def lineMaj (ε r v : ℝ) : ℝ := (1 + |v|) ^ ε / (r ^ 2 + v ^ 2)

theorem lineMaj_nonneg (ε r v : ℝ) : 0 ≤ lineMaj ε r v := by
  unfold lineMaj; positivity

/-- M_r(v) ≤ 2 max(1, r^{−2}) (1+|v|)^{−3/2} for 0 ≤ ε ≤ 1/2, r > 0. -/
theorem lineMaj_le {ε : ℝ} (_hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) {r : ℝ} (hr : 0 < r) (v : ℝ) :
    lineMaj ε r v ≤ 2 * max 1 (r ^ 2)⁻¹ * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
  unfold lineMaj
  have h1v : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
  have hpow : (1 + |v|) ^ ε ≤ (1 + |v|) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1v hε2
  have hsq : (1 + |v|) ^ 2 ≤ 2 * (1 + v ^ 2) := by
    nlinarith [sq_abs v, abs_nonneg v, sq_nonneg (|v| - 1)]
  have hmin : min (r ^ 2) 1 * (1 + v ^ 2) ≤ r ^ 2 + v ^ 2 := by
    rcases le_total (r ^ 2) 1 with h | h
    · rw [min_eq_left h]; nlinarith [sq_nonneg v]
    · rw [min_eq_right h]; nlinarith
  have hmpos : 0 < min (r ^ 2) 1 := lt_min (by positivity) one_pos
  have hmax : (min (r ^ 2) 1)⁻¹ = max 1 (r ^ 2)⁻¹ := by
    rcases le_total (r ^ 2) 1 with h | h
    · rw [min_eq_left h, max_eq_right (one_le_inv₀ (by positivity) |>.2 h)]
    · rw [min_eq_right h, max_eq_left (inv_le_one_of_one_le₀ h), inv_one]
  have hA : 0 < 1 + |v| := by linarith
  -- (1+|v|)^{1/2} / ((1+|v|)^2/2) = 2 (1+|v|)^{−3/2}
  have hid : (1 + |v|) ^ (1 / 2 : ℝ) / (1 + |v|) ^ 2 = (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hA]; norm_num
  calc (1 + |v|) ^ ε / (r ^ 2 + v ^ 2)
      ≤ (1 + |v|) ^ (1 / 2 : ℝ) / (min (r ^ 2) 1 * (1 + v ^ 2)) :=
        div_le_div₀ (by positivity) hpow (by positivity) hmin
    _ ≤ (1 + |v|) ^ (1 / 2 : ℝ) / (min (r ^ 2) 1 * ((1 + |v|) ^ 2 / 2)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hmpos.le
    _ = 2 * (min (r ^ 2) 1)⁻¹ * ((1 + |v|) ^ (1 / 2 : ℝ) / (1 + |v|) ^ 2) := by
        field_simp
    _ = 2 * max 1 (r ^ 2)⁻¹ * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by rw [hmax, hid]

theorem integrable_one_add_abs_rpow : Integrable (fun v : ℝ => (1 + |v|) ^ (-(3 / 2 : ℝ))) := by
  have : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(3 / 2 : ℝ))) volume :=
    integrable_one_add_norm (by norm_num)
  simpa [Real.norm_eq_abs] using this

theorem continuous_lineMaj (ε r : ℝ) (hr : 0 < r) : Continuous (lineMaj ε r) := by
  unfold lineMaj
  refine Continuous.div ?_ (by fun_prop) fun v => by positivity
  exact (continuous_const.add continuous_abs).rpow_const fun v =>
    Or.inl (by positivity : (0 : ℝ) < 1 + |v|).ne'

theorem integrable_lineMaj {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) {r : ℝ} (hr : 0 < r) :
    Integrable (lineMaj ε r) :=
  (integrable_one_add_abs_rpow.const_mul _).mono' (continuous_lineMaj ε r hr).aestronglyMeasurable
    (Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (lineMaj_nonneg _ _ _)]; exact lineMaj_le hε hε2 hr v)

theorem tendsto_one_add_abs_rpow_atTop :
    Tendsto (fun v : ℝ => (1 + |v|) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num)).comp
    (tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop)

theorem tendsto_one_add_abs_rpow_atBot :
    Tendsto (fun v : ℝ => (1 + |v|) ^ (-(3 / 2 : ℝ))) atBot (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num)).comp
    (tendsto_atTop_add_const_left _ _ tendsto_abs_atBot_atTop)

theorem tendsto_lineMaj {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) {r : ℝ} (hr : 0 < r)
    {l : Filter ℝ} (hl : Tendsto (fun v : ℝ => (1 + |v|) ^ (-(3 / 2 : ℝ))) l (𝓝 0)) :
    Tendsto (lineMaj ε r) l (𝓝 0) := by
  have := hl.const_mul (2 * max 1 (r ^ 2)⁻¹)
  rw [mul_zero] at this
  exact squeeze_zero (lineMaj_nonneg _ _) (lineMaj_le hε hε2 hr) this

/-- C₁ := ∫ (1+|u|)^{1/2}/(1+u²) du. -/
noncomputable def majC : ℝ := ∫ u : ℝ, lineMaj (1 / 2) 1 u

/-- **∫ M_r ≤ C₁/r** for 0 < r ≤ 1, 0 ≤ ε ≤ 1/2 (substitution v = ru; cf. the paper's
    ∫(|v|+1)^ε(ε²+v²)^{−1} dv ≤ π/ε + 3, line 987). -/
theorem integral_lineMaj_le {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : ∫ v : ℝ, lineMaj ε r v ≤ majC / r := by
  have hsub : ∫ v : ℝ, lineMaj ε r v = r * ∫ u : ℝ, lineMaj ε r (r * u) := by
    rw [Measure.integral_comp_mul_left (fun v => lineMaj ε r v) r, abs_inv, abs_of_pos hr, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hpt : ∀ u : ℝ, lineMaj ε r (r * u) ≤ (r ^ 2)⁻¹ * lineMaj (1 / 2) 1 u := by
    intro u
    unfold lineMaj
    have h1 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
    have h2 : 1 + |r * u| ≤ 1 + |u| := by
      rw [abs_mul, abs_of_pos hr]; nlinarith [abs_nonneg u]
    have h3 : (1 + |r * u|) ^ ε ≤ (1 + |u|) ^ (1 / 2 : ℝ) :=
      (Real.rpow_le_rpow (by positivity) h2 hε).trans (Real.rpow_le_rpow_of_exponent_le h1 hε2)
    have h4 : r ^ 2 + (r * u) ^ 2 = r ^ 2 * (1 ^ 2 + u ^ 2) := by ring
    rw [h4, show (r ^ 2)⁻¹ * ((1 + |u|) ^ (1 / 2 : ℝ) / (1 ^ 2 + u ^ 2)) =
      (1 + |u|) ^ (1 / 2 : ℝ) / (r ^ 2 * (1 ^ 2 + u ^ 2)) by field_simp]
    exact div_le_div_of_nonneg_right h3 (by positivity)
  have hint1 : Integrable (fun u : ℝ => lineMaj ε r (r * u)) :=
    (integrable_lineMaj hε hε2 hr).comp_mul_left' hr.ne'
  have hint2 : Integrable (fun u : ℝ => (r ^ 2)⁻¹ * lineMaj (1 / 2) 1 u) :=
    (integrable_lineMaj (by norm_num) le_rfl one_pos).const_mul _
  rw [hsub]
  calc r * ∫ u : ℝ, lineMaj ε r (r * u) ≤ r * ∫ u : ℝ, (r ^ 2)⁻¹ * lineMaj (1 / 2) 1 u :=
        mul_le_mul_of_nonneg_left (integral_mono hint1 hint2 hpt) hr.le
    _ = majC / r := by
        rw [integral_const_mul, majC]; field_simp

/-! ## The bounds on the lines -/

/-- PB(r) := Σ_j |p_j| j!/((log y)^j r^{j−1}). -/
noncomputable def PB (P : Polynomial ℝ) (Ly r : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 P.natDegree, |P.coeff j| * (j.factorial : ℝ) / (Ly ^ j * r ^ (j - 1))

theorem PB_nonneg (P : Polynomial ℝ) {Ly r : ℝ} (hLy : 0 < Ly) (hr : 0 < r) : 0 ≤ PB P Ly r :=
  Finset.sum_nonneg fun j _ => by positivity

/-- |P̂(z)| ≤ PB(r)/(r² + (Im z)²) for Re z ≥ r > 0. -/
theorem norm_Phat_le (P : Polynomial ℝ) {Ly : ℝ} (hLy : 0 < Ly) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : r ≤ z.re) : ‖Phat P Ly z‖ ≤ PB P Ly r / (r ^ 2 + z.im ^ 2) := by
  have hz2 : r ^ 2 + z.im ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
  have hzr : r ≤ ‖z‖ := le_trans hz (Complex.re_le_norm z)
  have hden : 0 < r ^ 2 + z.im ^ 2 := by positivity
  unfold Phat PB
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  have hz0 : 0 < ‖z‖ := hr.trans_le hzr
  rw [norm_mul, norm_div, norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_real,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hLy]
  have hpow : r ^ (j - 1) * (r ^ 2 + z.im ^ 2) ≤ ‖z‖ ^ (j + 1) := by
    have : ‖z‖ ^ (j + 1) = ‖z‖ ^ (j - 1) * ‖z‖ ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    exact mul_le_mul (pow_le_pow_left₀ hr.le hzr _) hz2 hden.le (by positivity)
  have h1 : (‖z‖ ^ (j + 1))⁻¹ ≤ (r ^ (j - 1) * (r ^ 2 + z.im ^ 2))⁻¹ :=
    inv_anti₀ (by positivity) hpow
  calc |P.coeff j| * (j.factorial : ℝ) / Ly ^ j * (‖z‖ ^ (j + 1))⁻¹
      ≤ |P.coeff j| * (j.factorial : ℝ) / Ly ^ j * (r ^ (j - 1) * (r ^ 2 + z.im ^ 2))⁻¹ := by
        gcongr
    _ = |P.coeff j| * (j.factorial : ℝ) / (Ly ^ j * r ^ (j - 1)) / (r ^ 2 + z.im ^ 2) := by
        field_simp

/-- K(|t+v|+3) ≤ K(|t|+3)(1+|v|), hence (K(|t+v|+3))^ε ≤ (K(|t|+3))^ε (1+|v|)^ε. -/
theorem X_shift_rpow_le (K : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (t v : ℝ) :
    ((K : ℝ) * (|t + v| + 3)) ^ ε ≤ ((K : ℝ) * (|t| + 3)) ^ ε * (1 + |v|) ^ ε := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hε
  have := abs_add_le t v
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have : |t + v| + 3 ≤ (|t| + 3) * (1 + |v|) := by nlinarith [abs_nonneg t, abs_nonneg v]
  nlinarith

/-- The constant of thm:mollsum: Σ_j |p_j| j! (1/(ε log 2) + 1)^j. -/
noncomputable def PC (ε : ℝ) (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 P.natDegree, |P.coeff j| * (j.factorial : ℝ) * (ε⁻¹ / Real.log 2 + 1) ^ j

theorem PC_nonneg {ε : ℝ} (hε : 0 < ε) (P : Polynomial ℝ) : 0 ≤ PC ε P :=
  Finset.sum_nonneg fun j _ => by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity

theorem majC_nonneg : 0 ≤ majC := integral_nonneg fun _ => lineMaj_nonneg _ _ _

theorem norm_lineInt_le (f : ℂ → ℂ) (c : ℝ) :
    ‖lineInt f c‖ ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖f (c + t * I)‖ := by
  unfold lineInt
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

set_option maxHeartbeats 800000 in
-- the line shift and the strip bounds elaborate slowly
/-- **The core of the proof of Theorem thm:mollsum** (lines 976-990): G holomorphic on
    Re u > 1/2 with |G(u)| ≤ A(K(|Im u|+3))^ε on Re u ≥ 1/2+ε, 1 ≤ y' ≤ y, y ≥ 2,
    σ ≥ 1/2+2ε. Then |(2πi)^{−1}∫_{(1)} G(s+z) y'^z P̂(z) dz| ≤ C A (K(|t|+3))^ε with
    C = e C₁ PC(ε,P)/(2π) independent of y, y', K, G, s.

    Deviation from the paper's route: the line is moved to Re z = r := 1/(1/ε + log y') > 0,
    not to Re z = −ε, so no pole is crossed and no residue appears; on Re z = r,
    |y'^z| ≤ e and ∫|P̂| ≪ Σ_j |p_j| j! (r log y)^{−j} ≤ PC(ε,P). -/
theorem norm_lineInt_G_le {P : Polynomial ℝ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16)
    {K : ℕ} (hK : 1 ≤ K) {G : ℂ → ℂ} {A : ℝ} (hG : DifferentiableOn ℂ G {u | 1 / 2 < u.re})
    (hGb : ∀ u : ℂ, 1 / 2 + ε ≤ u.re → ‖G u‖ ≤ A * ((K : ℝ) * (|u.im| + 3)) ^ ε)
    {y y' : ℝ} (hy : 2 ≤ y) (hy'1 : 1 ≤ y') (hy'y : y' ≤ y) {s : ℂ} (hs : 1 / 2 + 2 * ε ≤ s.re) :
    ‖lineInt (fun z => G (s + z) * (y' : ℂ) ^ z * Phat P (Real.log y) z) 1‖ ≤
      (2 * Real.pi)⁻¹ * Real.exp 1 * majC * PC ε P * A * ((K : ℝ) * (|s.im| + 3)) ^ ε := by
  set Ly := Real.log y with hLydef
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLy2 : Real.log 2 ≤ Ly := Real.log_le_log (by norm_num) hy
  have hLy : 0 < Ly := hlog2.trans_le hLy2
  have hly' : 0 ≤ Real.log y' := Real.log_nonneg hy'1
  have hly'y : Real.log y' ≤ Ly := Real.log_le_log (by linarith) hy'y
  set r : ℝ := (ε⁻¹ + Real.log y')⁻¹ with hrdef
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε
  have hr : 0 < r := inv_pos.2 (by positivity)
  have hrε : r ≤ ε := by
    rw [hrdef]; calc (ε⁻¹ + Real.log y')⁻¹ ≤ (ε⁻¹)⁻¹ := inv_anti₀ hεi (by linarith)
      _ = ε := inv_inv ε
  have hr1 : r ≤ 1 := by linarith
  have hrlog : r * Real.log y' ≤ 1 := by
    rw [hrdef, inv_mul_le_iff₀ (by positivity)]; linarith
  set X : ℝ := (K : ℝ) * (|s.im| + 3) with hX
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hXpos : 0 < X := by positivity
  have hX0 : 0 < X ^ ε := by positivity
  have hA : 0 ≤ A := by
    have h2 := hGb 2 (by norm_num; linarith)
    have hc : 0 < ((K : ℝ) * (|(2 : ℂ).im| + 3)) ^ ε := by positivity
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h2) hc
  set g : ℂ → ℂ := fun z => G (s + z) * (y' : ℂ) ^ z * Phat P Ly z with hg
  -- bound of G(s+z) for Re z ≥ 0
  have hGz : ∀ z : ℂ, 0 ≤ z.re → ‖G (s + z)‖ ≤ A * X ^ ε * (1 + |z.im|) ^ ε := by
    intro z hz
    have h1 := hGb (s + z) (by rw [add_re]; linarith)
    rw [add_im] at h1
    calc ‖G (s + z)‖ ≤ A * ((K : ℝ) * (|s.im + z.im| + 3)) ^ ε := h1
      _ ≤ A * (X ^ ε * (1 + |z.im|) ^ ε) :=
          mul_le_mul_of_nonneg_left (X_shift_rpow_le K hε.le _ _) hA
      _ = A * X ^ ε * (1 + |z.im|) ^ ε := by ring
  have hy'0 : 0 < y' := by linarith
  have hcpow : ∀ z : ℂ, ‖(y' : ℂ) ^ z‖ = y' ^ z.re := fun z =>
    Complex.norm_cpow_eq_rpow_re_of_pos hy'0 z
  have hPB := PB_nonneg P hLy hr
  -- the pointwise bound on the strip r ≤ Re z ≤ 1
  have hstrip : ∀ x v : ℝ, r ≤ x → x ≤ 1 →
      ‖g (x + v * I)‖ ≤ A * X ^ ε * y' * PB P Ly r * lineMaj ε r v := by
    intro x v hx1 hx2
    have hre : ((x : ℂ) + v * I).re = x := by simp
    have him : ((x : ℂ) + v * I).im = v := by simp
    simp only [hg, norm_mul]
    have e1 := hGz (x + v * I) (by rw [hre]; linarith)
    have e2 : ‖(y' : ℂ) ^ ((x : ℂ) + v * I)‖ ≤ y' := by
      rw [hcpow, hre]
      calc y' ^ x ≤ y' ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy'1 hx2
        _ = y' := Real.rpow_one y'
    have e3 := norm_Phat_le P hLy hr (z := (x : ℂ) + v * I) (by rw [hre]; exact hx1)
    rw [him] at e1 e3
    unfold lineMaj
    calc ‖G (s + (x + v * I))‖ * ‖(y' : ℂ) ^ ((x : ℂ) + v * I)‖ * ‖Phat P Ly (x + v * I)‖
        ≤ (A * X ^ ε * (1 + |v|) ^ ε) * y' * (PB P Ly r / (r ^ 2 + v ^ 2)) := by
          gcongr
      _ = A * X ^ ε * y' * PB P Ly r * ((1 + |v|) ^ ε / (r ^ 2 + v ^ 2)) := by ring
  have hε2 : ε ≤ 1 / 2 := by linarith
  have hmajint := integrable_lineMaj hε.le hε2 hr
  -- the shift from Re z = 1 to Re z = r
  have hU : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} := by
    intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hGd : DifferentiableAt ℂ (fun z => G (s + z)) z := by
      have : DifferentiableAt ℂ G (s + z) :=
        (hG (s + z) (by simp only [Set.mem_ofPred_eq, add_re]; simp at hz; linarith)).differentiableAt
          (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds
            (by simp only [Set.mem_ofPred_eq, add_re]; simp at hz; linarith))
      exact this.comp z (differentiableAt_id.const_add s)
    have hcd : DifferentiableAt ℂ (fun z => (y' : ℂ) ^ z) z :=
      DifferentiableAt.const_cpow differentiableAt_id (Or.inl (by exact_mod_cast hy'0.ne'))
    have hPd : DifferentiableAt ℂ (Phat P Ly) z := by
      unfold Phat
      refine DifferentiableAt.fun_sum fun j _ => ?_
      exact (differentiableAt_const _).mul ((differentiableAt_id.pow _).inv (pow_ne_zero _ hz0))
    exact ((hGd.mul hcd).mul hPd).differentiableWithinAt
  have hUs : ∀ z : ℂ, r ≤ z.re → z.re ≤ 1 → z ∈ {z : ℂ | 0 < z.re} := fun z h1 _ => by
    show 0 < z.re; linarith
  have htop : Tendsto (fun v => A * X ^ ε * y' * PB P Ly r * lineMaj ε r v) atTop (𝓝 0) := by
    have := (tendsto_lineMaj hε.le hε2 hr tendsto_one_add_abs_rpow_atTop).const_mul
      (A * X ^ ε * y' * PB P Ly r)
    rwa [mul_zero] at this
  have hbot : Tendsto (fun v => A * X ^ ε * y' * PB P Ly r * lineMaj ε r v) atBot (𝓝 0) := by
    have := (tendsto_lineMaj hε.le hε2 hr tendsto_one_add_abs_rpow_atBot).const_mul
      (A * X ^ ε * y' * PB P Ly r)
    rwa [mul_zero] at this
  have hshift := lineIntegral_shift (G := g) hr1 hU hUs hstrip (hmajint.const_mul _) htop hbot
  have heq : lineInt g 1 = lineInt g r := by
    unfold lineInt; rw [hshift]
  rw [heq]
  -- the bound on Re z = r
  have hline : ∀ v : ℝ, ‖g (r + v * I)‖ ≤ A * X ^ ε * Real.exp 1 * PB P Ly r * lineMaj ε r v := by
    intro v
    have hre : ((r : ℂ) + v * I).re = r := by simp
    have him : ((r : ℂ) + v * I).im = v := by simp
    simp only [hg, norm_mul]
    have e1 := hGz (r + v * I) (by rw [hre]; exact hr.le)
    have e2 : ‖(y' : ℂ) ^ ((r : ℂ) + v * I)‖ ≤ Real.exp 1 := by
      rw [hcpow, hre, Real.rpow_def_of_pos hy'0]
      exact Real.exp_le_exp.2 (by rw [mul_comm]; exact hrlog)
    have e3 := norm_Phat_le P hLy hr (z := (r : ℂ) + v * I) (by rw [hre])
    rw [him] at e1 e3
    unfold lineMaj
    calc ‖G (s + (r + v * I))‖ * ‖(y' : ℂ) ^ ((r : ℂ) + v * I)‖ * ‖Phat P Ly (r + v * I)‖
        ≤ (A * X ^ ε * (1 + |v|) ^ ε) * Real.exp 1 * (PB P Ly r / (r ^ 2 + v ^ 2)) := by
          gcongr
      _ = A * X ^ ε * Real.exp 1 * PB P Ly r * ((1 + |v|) ^ ε / (r ^ 2 + v ^ 2)) := by ring
  have hgint : ∫ v : ℝ, ‖g (r + v * I)‖ ≤
      A * X ^ ε * Real.exp 1 * PB P Ly r * (majC / r) := by
    have hcont : Continuous (fun v : ℝ => g (r + v * I)) := by
      have hmap : Continuous (fun v : ℝ => (r : ℂ) + v * I) := by fun_prop
      refine hU.continuousOn.comp_continuous hmap fun v => ?_
      simp only [Set.mem_ofPred_eq]; simp [hr]
    calc ∫ v : ℝ, ‖g (r + v * I)‖
        ≤ ∫ v : ℝ, A * X ^ ε * Real.exp 1 * PB P Ly r * lineMaj ε r v := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hmajint.const_mul _) (Eventually.of_forall hline)
      _ = A * X ^ ε * Real.exp 1 * PB P Ly r * ∫ v : ℝ, lineMaj ε r v := integral_const_mul _ _
      _ ≤ A * X ^ ε * Real.exp 1 * PB P Ly r * (majC / r) :=
          mul_le_mul_of_nonneg_left (integral_lineMaj_le hε.le hε2 hr hr1) (by positivity)
  -- PB(r)/r ≤ PC(ε,P)
  have hAε : (Ly * r)⁻¹ ≤ ε⁻¹ / Real.log 2 + 1 := by
    rw [mul_inv, hrdef, inv_inv]
    have : Ly⁻¹ * (ε⁻¹ + Real.log y') = ε⁻¹ / Ly + Real.log y' / Ly := by ring
    rw [this]
    have h1 : ε⁻¹ / Ly ≤ ε⁻¹ / Real.log 2 := div_le_div_of_nonneg_left hεi.le hlog2 hLy2
    have h2 : Real.log y' / Ly ≤ 1 := (div_le_one hLy).2 hly'y
    linarith
  have hPBr : PB P Ly r / r ≤ PC ε P := by
    unfold PB PC
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have hrj : r ^ (j - 1) * r = r ^ j := by rw [← pow_succ]; congr 1; omega
    have e : |P.coeff j| * (j.factorial : ℝ) / (Ly ^ j * r ^ (j - 1)) / r =
        |P.coeff j| * (j.factorial : ℝ) * ((Ly * r)⁻¹) ^ j := by
      rw [div_div, mul_assoc (Ly ^ j), hrj, ← mul_pow, inv_pow, div_eq_mul_inv]
    rw [e]
    gcongr
  calc ‖lineInt g r‖ ≤ (2 * Real.pi)⁻¹ * ∫ v : ℝ, ‖g (r + v * I)‖ := norm_lineInt_le g r
    _ ≤ (2 * Real.pi)⁻¹ * (A * X ^ ε * Real.exp 1 * PB P Ly r * (majC / r)) :=
        mul_le_mul_of_nonneg_left hgint (by positivity)
    _ = (2 * Real.pi)⁻¹ * Real.exp 1 * majC * (PB P Ly r / r) * A * X ^ ε := by ring
    _ ≤ (2 * Real.pi)⁻¹ * Real.exp 1 * majC * PC ε P * A * X ^ ε := by
        have := majC_nonneg
        gcongr

/-! ## Theorem thm:mollsum -/

/-- The constant C(ε,P) of Theorem thm:mollsum. -/
noncomputable def mollC (ε : ℝ) (P : Polynomial ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp 1 * majC * PC ε P

theorem mollC_nonneg {ε : ℝ} (hε : 0 < ε) (P : Polynomial ℝ) : 0 ≤ mollC ε P := by
  unfold mollC
  have := majC_nonneg; have := PC_nonneg hε P
  positivity

/-- **Theorem thm:mollsum** (lines 959-969). Let ψ be a character modulo K ≥ 1 (K = 1
    included), 0 < ε ≤ 1/16, and suppose that 1/L(u,ψ) is holomorphic on Re u > 1/2 and bounded
    by C_H (K(|Im u|+3))^ε on Re u ≥ 1/2+ε: here, that there is `Hinv`, holomorphic on
    Re u > 1/2, equal to 1/L(u,ψ) on Re u > 1 (so `Hinv` is the continuation of 1/L), with
    |Hinv(u)| ≤ C_H(K(|Im u|+3))^ε on Re u ≥ 1/2+ε. Then for all d, e ≥ 1, y ≥ 2 and
    σ ≥ 1/2+2ε,
      |B(s,ψ,d,e)| ≤ C(ε,P) C_H κ(de) (K(|t|+3))^ε,
    with C(ε,P) = `mollC ε P` depending only on ε and P. P is the mollifier polynomial with
    P(0) = 0 (line 224); B is formed with b(n) = μ(n)P(log(y/n)/log y) for n ≤ y (`bY`).
    No literature input: the hypothesis on 1/L is part of the statement, as in the paper. -/
theorem mollsum {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) [NeZero K] (ψ : DirichletCharacter ℂ K) (CH : ℝ)
      (Hinv : ℂ → ℂ), DifferentiableOn ℂ Hinv {u | 1 / 2 < u.re} →
      (∀ u : ℂ, 1 < u.re → Hinv u = (LFunction ψ u)⁻¹) →
      (∀ u : ℂ, 1 / 2 + ε ≤ u.re → ‖Hinv u‖ ≤ CH * ((K : ℝ) * (|u.im| + 3)) ^ ε) →
      ∀ d e : ℕ, 1 ≤ d → 1 ≤ e → ∀ y : ℝ, 2 ≤ y → ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re →
        ‖Bsum P y ψ d e s‖ ≤ C * CH * kappaH (d * e) * ((K : ℝ) * (|s.im| + 3)) ^ ε := by
  refine ⟨mollC ε P, mollC_nonneg hε P, ?_⟩
  intro K _ ψ CH Hinv hHd hHeq hHb d e hd he y hy s hs
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (NeZero.ne K)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hCH : 0 ≤ CH := by
    have h2 := hHb 2 (by norm_num; linarith)
    have hc : 0 < ((K : ℝ) * (|(2 : ℂ).im| + 3)) ^ ε := by positivity
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h2) hc
  have hh : 0 < d * e := Nat.mul_pos hd he
  have hκ := kappaH_pos (d * e)
  have hRHS : 0 ≤ mollC ε P * CH * kappaH (d * e) * ((K : ℝ) * (|s.im| + 3)) ^ ε := by
    have := mollC_nonneg hε P; positivity
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hy0 : 0 < y := by linarith
  rcases lt_or_ge (y / e) 1 with hy1 | hy1
  · -- y/e < 1: the sum is empty
    have hfl : ⌊y / e⌋₊ = 0 := Nat.floor_eq_zero.2 hy1
    unfold Bsum; rw [hfl]; simpa using hRHS
  have hy'y : y / e ≤ y := div_le_self hy0.le (by exact_mod_cast he)
  -- the Perron form
  rw [Bsum_eq_tsum hP0 hy ψ he s, tsum_BTerm_eq_lineInt hy ψ d he (by linarith)]
  set Gc : ℂ → ℂ := fun u => Hinv u * (PhiE ψ (d * e) u)⁻¹ with hGc
  have hline : lineInt (fun z => Gser ψ (d * e) (s + z) * (((y / e : ℝ)) : ℂ) ^ z *
      Phat P (Real.log y) z) 1 =
      lineInt (fun z => Gc (s + z) * (((y / e : ℝ)) : ℂ) ^ z * Phat P (Real.log y) z) 1 := by
    unfold lineInt
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun (t : ℝ) => ?_)
    have hre : 1 < (s + (((1 : ℝ) : ℂ) + t * I)).re := by simp; linarith
    simp only [hGc]
    unfold Gser
    rw [tsum_cG_eq ψ hh hre, hHeq _ hre]
  rw [hline]
  have hGd : DifferentiableOn ℂ Gc {u | 1 / 2 < u.re} := by
    intro u hu
    have hu' : 0 < u.re := by simp only [Set.mem_ofPred_eq] at hu; linarith
    exact (hHd u hu).mul ((differentiable_PhiE ψ (d * e) u).inv
      (PhiE_ne_zero ψ (d * e) hu')).differentiableWithinAt
  have hGb : ∀ u : ℂ, 1 / 2 + ε ≤ u.re →
      ‖Gc u‖ ≤ (kappaH (d * e) * CH) * ((K : ℝ) * (|u.im| + 3)) ^ ε := by
    intro u hu
    simp only [hGc, norm_mul]
    have h1 := hHb u hu
    have h2 := norm_PhiE_inv_le ψ (d * e) (u := u) (by linarith)
    calc ‖Hinv u‖ * ‖(PhiE ψ (d * e) u)⁻¹‖
        ≤ (CH * ((K : ℝ) * (|u.im| + 3)) ^ ε) * kappaH (d * e) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hcore := norm_lineInt_G_le (P := P) hε hε1 hK hGd hGb hy hy1 hy'y hs
  have hμ : ‖((μ e : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [norm_mul]
  calc ‖((μ e : ℤ) : ℂ)‖ * ‖lineInt (fun z => Gc (s + z) * (((y / e : ℝ)) : ℂ) ^ z *
        Phat P (Real.log y) z) 1‖
      ≤ 1 * ((2 * Real.pi)⁻¹ * Real.exp 1 * majC * PC ε P * (kappaH (d * e) * CH) *
          ((K : ℝ) * (|s.im| + 3)) ^ ε) :=
        mul_le_mul hμ hcore (norm_nonneg _) zero_le_one
    _ = mollC ε P * CH * kappaH (d * e) * ((K : ℝ) * (|s.im| + 3)) ^ ε := by
        unfold mollC; ring

end ZetaGap.Paper1
