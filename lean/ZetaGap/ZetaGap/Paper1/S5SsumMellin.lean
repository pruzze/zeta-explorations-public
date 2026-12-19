/-
  ZetaGap/Paper1/S5SsumMellin.lean -- U_d(ξ) as a single Mellin integral (milestone M5c;
  the Mellin step of the proof of Lemma lem:Ssum, lines 1577-1588 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`, in the form used here):

      U_d(ξ) = Σ_{h ≤ y, d | h} b(h) h^{−1−ξ}
             = (2πi)^{−1} ∫_{(1)} y^z P̂(z) μ(d) d^{−(1+ξ+z)} E_d(1+ξ+z)^{−1} ζ(1+ξ+z)^{−1} dz

  for d ≥ 1 and Re ξ ≥ −1/2, where E_d(s) = ∏_{p | d}(1 − p^{−s}). The proof inserts the
  Mellin form of b(h) (`bcoef_eq_lineInt`, M5b), interchanges the sum over h with the
  integral (absolute convergence on Re z = 1: Σ_h h^{−2−Re ξ} < ∞), and sums the Dirichlet
  series Σ_{d | h} μ(h) h^{−s} = μ(d) d^{−s} Σ_{(m,d)=1} μ(m) m^{−s} = μ(d) d^{−s} E_d(s)^{−1}
  ζ(s)^{−1} on Re s > 1 (`LSeries_muCop`).
-/
import ZetaGap.Paper1.S5SsumDecomp
import ZetaGap.Paper1.S5ZetaInv

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## P̂ on vertical lines -/

theorem continuous_Phat_vline (P : Polynomial ℝ) (Ly : ℝ) {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ => Phat P Ly ((c : ℂ) + t * I)) := by
  unfold Phat
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_inv_pow_line hc)

/-- The constant K(P, Ly, δ) of the bound |P̂(x+iv)| ≤ K (1+v²)^{−1} on Re z = x ≥ δ. -/
noncomputable def KPhat (P : Polynomial ℝ) (Ly δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 P.natDegree,
    |P.coeff j| * (j.factorial : ℝ) / |Ly| ^ j * ((δ ^ (j - 1))⁻¹ * max 1 (δ ^ 2)⁻¹)

theorem KPhat_nonneg (P : Polynomial ℝ) (Ly : ℝ) {δ : ℝ} (hδ : 0 < δ) : 0 ≤ KPhat P Ly δ := by
  unfold KPhat
  exact Finset.sum_nonneg fun j _ => by positivity

/-- |P̂(x+iv)| ≤ K(P,Ly,δ)(1+v²)^{−1} for 0 < δ ≤ x. -/
theorem norm_Phat_le_KPhat (P : Polynomial ℝ) (Ly : ℝ) {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (v : ℝ) :
    ‖Phat P Ly ((x : ℂ) + v * I)‖ ≤ KPhat P Ly δ * (1 + v ^ 2)⁻¹ := by
  unfold Phat KPhat
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  have hx0 : 0 < x := lt_of_lt_of_le hδ hx
  have hb := norm_inv_pow_le hj1 hx0 v
  have hmono : (x ^ (j - 1))⁻¹ * max 1 (x ^ 2)⁻¹ ≤ (δ ^ (j - 1))⁻¹ * max 1 (δ ^ 2)⁻¹ := by
    refine mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le hx _))
      (max_le_max le_rfl (inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le hx _)))
      (by positivity) (by positivity)
  have hc : ‖(P.coeff j : ℂ) * (j.factorial : ℂ) / (Ly : ℂ) ^ j‖
      = |P.coeff j| * (j.factorial : ℝ) / |Ly| ^ j := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs, Real.norm_eq_abs]
  rw [norm_mul, hc]
  calc |P.coeff j| * (j.factorial : ℝ) / |Ly| ^ j * ‖(((x : ℂ) + v * I) ^ (j + 1))⁻¹‖
      ≤ |P.coeff j| * (j.factorial : ℝ) / |Ly| ^ j *
          ((x ^ (j - 1))⁻¹ * max 1 (x ^ 2)⁻¹ * (1 + v ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ |P.coeff j| * (j.factorial : ℝ) / |Ly| ^ j *
          ((δ ^ (j - 1))⁻¹ * max 1 (δ ^ 2)⁻¹ * (1 + v ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hmono (by positivity)) (by positivity)
    _ = _ := by ring

theorem integrable_Phat_vline (P : Polynomial ℝ) (Ly : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Phat P Ly ((c : ℂ) + t * I)) := by
  refine (integrable_inv_one_add_sq.const_mul (KPhat P Ly c)).mono'
    (continuous_Phat_vline P Ly hc).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  exact norm_Phat_le_KPhat P Ly hc le_rfl t

theorem differentiableAt_Phat (P : Polynomial ℝ) (Ly : ℝ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (Phat P Ly) z := by
  have : Phat P Ly = fun z => ∑ j ∈ Finset.Icc 1 P.natDegree,
      (P.coeff j : ℂ) * (j.factorial : ℂ) / (Ly : ℂ) ^ j * (z ^ (j + 1))⁻¹ := by
    funext w; rfl
  rw [this]
  refine DifferentiableAt.fun_sum fun j _ => ?_
  exact ((differentiableAt_id.pow (j + 1)).inv (pow_ne_zero _ hz)).const_mul _

/-- x^z P̂(z) is integrable on Re z = c > 0 for x > 0. -/
theorem integrable_cpow_mul_Phat (P : Polynomial ℝ) (Ly : ℝ) {c : ℝ} (hc : 0 < c) {x : ℝ}
    (hx : 0 < x) :
    Integrable (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) * Phat P Ly ((c : ℂ) + t * I)) := by
  have hcont : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I)) := by
    have : Continuous (fun t : ℝ => (c : ℂ) + t * I) := by fun_prop
    exact this.const_cpow (Or.inl (by exact_mod_cast hx.ne'))
  refine ((integrable_Phat_vline P Ly hc).norm.const_mul (x ^ c)).mono'
    (hcont.mul (continuous_Phat_vline P Ly hc)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-! ## The Dirichlet series Σ_{d | h} μ(h) h^{−s} -/

/-- μ(dm) = μ(d) · μ(m)1_{(m,d)=1}. -/
theorem moebius_mul_eq_muCop (d m : ℕ) :
    (ArithmeticFunction.moebius (d * m) : ℂ) = (ArithmeticFunction.moebius d : ℂ) * muCop d m := by
  unfold muCop
  by_cases hm : m.Coprime d
  · rw [ite_eq_left hm, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hm.symm]
    push_cast; ring
  · rw [ite_eq_right hm, mul_zero]
    have : ¬ Squarefree (d * m) := fun h => hm (Nat.squarefree_mul_iff.1 h).1.symm
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree this]
    simp

/-- The coefficients μ(h)1_{d | h}. -/
noncomputable def muDvd (d : ℕ) (h : ℕ) : ℂ :=
  if d ∣ h then (ArithmeticFunction.moebius h : ℂ) else 0

/-- Σ_{d | h} μ(h) h^{−s} = μ(d) d^{−s} Σ_{(m,d)=1} μ(m) m^{−s} (as tsums, for every s). -/
theorem LSeries_muDvd {d : ℕ} (hd : d ≠ 0) (s : ℂ) :
    LSeries (muDvd d) s = (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
      LSeries (muCop d) s := by
  unfold LSeries
  rw [← tsum_mul_left]
  have hinj : Function.Injective (fun m : ℕ => d * m) := mul_right_injective₀ hd
  have hsupp : Function.support (LSeries.term (muDvd d) s) ⊆ Set.range (fun m : ℕ => d * m) := by
    intro h hh
    rw [Function.mem_support, LSeries.term_def] at hh
    by_cases h0 : h = 0
    · exact absurd (ite_eq_left h0) hh
    rw [ite_eq_right h0] at hh
    unfold muDvd at hh
    by_cases hdh : d ∣ h
    · obtain ⟨m, rfl⟩ := hdh; exact ⟨m, rfl⟩
    · rw [ite_eq_right hdh, zero_div] at hh; exact absurd rfl hh
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun m => ?_
  simp only [LSeries.term_def]
  by_cases hm : m = 0
  · simp [hm]
  have hdm : d * m ≠ 0 := mul_ne_zero hd hm
  rw [ite_eq_right hdm, ite_eq_right hm]
  unfold muDvd
  rw [ite_eq_left (dvd_mul_right d m), moebius_mul_eq_muCop, Nat.cast_mul, natCast_mul_cpow,
    Complex.cpow_neg]
  ring

/-! ## U_d(ξ) as a Mellin integral on Re z = 1 -/

/-- The integrand Ψ_d(z) = y^z P̂(z) μ(d) d^{−(1+ξ+z)} E_d(1+ξ+z)^{−1} ζ(1+ξ+z)^{−1}
    (with the holomorphic `zetaInv` for 1/ζ). -/
noncomputable def PsiD (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (ξ : ℂ) (d : ℕ) (z : ℂ) : ℂ :=
  ((ylen θ q : ℝ) : ℂ) ^ z * Phat P (Real.log (ylen θ q)) z *
    ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + ξ + z)) *
      ((Efac d (1 + ξ + z))⁻¹ * zetaInv (1 + ξ + z)))

/-- h^{−(a+z)} y^z = h^{−a} (y/h)^z for y, h > 0. -/
theorem cpow_split {y h : ℝ} (hy : 0 < y) (hh : 0 < h) (a z : ℂ) :
    (h : ℂ) ^ (-(a + z)) * (y : ℂ) ^ z = (h : ℂ) ^ (-a) * ((y / h : ℝ) : ℂ) ^ z := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hyh : ((y / h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hy hh).ne'
  rw [cpow_def_of_ne_zero hh', cpow_def_of_ne_zero hy', cpow_def_of_ne_zero hh',
    cpow_def_of_ne_zero hyh, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [← ofReal_log hy.le, ← ofReal_log hh.le, ← ofReal_log (div_pos hy hh).le,
    Real.log_div hy.ne' hh.ne']
  push_cast; ring

theorem norm_muDvd_le (d h : ℕ) : ‖muDvd d h‖ ≤ 1 := by
  unfold muDvd
  split_ifs
  · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

theorem muDvd_zero (d : ℕ) : muDvd d 0 = 0 := by
  simp [muDvd]

theorem bcoef_zero (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) : bcoef θ P q 0 = 0 := by
  unfold bcoef; split_ifs <;> simp

theorem bcoef_eq_zero_of_floor_lt {θ : ℝ} {P : Polynomial ℝ} {q h : ℕ}
    (hh : ⌊ylen θ q⌋₊ < h) : bcoef θ P q h = 0 := by
  unfold bcoef
  rw [ite_eq_right (not_le.2 (Nat.lt_of_floor_lt hh))]

/-- **U_d(ξ) as a Mellin integral**: for θ > 0, q ≥ 2, P(0) = 0, d ≥ 1 and Re ξ ≥ −1/2,
    U_d(ξ) = (2πi)^{−1}∫_{(1)} Ψ_d(z) dz. -/
theorem Ud_eq_lineInt {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {d : ℕ} (hd : 1 ≤ d) {ξ : ℂ} (hξ : -1 / 2 ≤ ξ.re) :
    Ud θ P q ξ d = lineInt (PsiD θ P q ξ d) 1 := by
  set y := ylen θ q with hy
  set Ly := Real.log y with hLydef
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy1 : 1 < y := Real.one_lt_rpow hq1 hθ
  have hy0 : 0 < y := by linarith
  have hd0 : d ≠ 0 := by omega
  set a : ℕ → ℂ := fun h => muDvd d h * (h : ℂ) ^ (-(1 + ξ)) with ha
  set F : ℕ → ℝ → ℂ := fun h t =>
    a h * (((y / h : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) + t * I) * Phat P Ly (((1 : ℝ) : ℂ) + t * I))
    with hF
  have ha0 : a 0 = 0 := by simp only [ha, muDvd_zero, zero_mul]
  have hF0 : F 0 = fun _ => 0 := by funext t; simp only [hF, ha0, zero_mul]
  -- Step A: the integral of each term
  have hA : ∀ h : ℕ, (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t, F h t
      = if d ∣ h then (bcoef θ P q h : ℂ) / (h : ℂ) ^ (1 + ξ) else 0 := by
    intro h
    by_cases h0 : h = 0
    · subst h0
      rw [hF0, integral_zero, mul_zero, bcoef_zero]
      simp
    have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.2 h0
    have hb := bcoef_eq_lineInt hθ hq hP0 hh1 (c := 1) one_pos
    simp only [hF]
    rw [integral_const_mul]
    unfold lineInt at hb
    simp only [ha, muDvd]
    split_ifs with hdh
    · rw [hb, Complex.cpow_neg, div_eq_mul_inv]
      ring
    · simp
  -- Step B: U_d as a tsum
  have hB : Ud θ P q ξ d
      = ∑' h : ℕ, (if d ∣ h then (bcoef θ P q h : ℂ) / (h : ℂ) ^ (1 + ξ) else 0) := by
    unfold Ud
    rw [Finset.sum_filter, tsum_eq_sum (s := Finset.Icc 1 ⌊ylen θ q⌋₊)]
    intro h hh
    rw [Finset.mem_Icc, not_and_or] at hh
    rcases hh with hh | hh
    · have : h = 0 := by omega
      subst this; rw [bcoef_zero]; simp
    · rw [bcoef_eq_zero_of_floor_lt (by omega)]; simp
  -- integrability and summability for the interchange
  have hInt : ∀ h : ℕ, Integrable (F h) := by
    intro h
    by_cases h0 : h = 0
    · subst h0; rw [hF0]; exact integrable_zero _ _ _
    have hh : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero h0
    exact (integrable_cpow_mul_Phat P Ly one_pos (div_pos hy0 hh)).const_mul (a h)
  set K1 : ℝ := ∫ t : ℝ, ‖Phat P Ly (((1 : ℝ) : ℂ) + t * I)‖ with hK1
  have hK1 : 0 ≤ K1 := integral_nonneg fun _ => norm_nonneg _
  have hnormF : ∀ h : ℕ, ∫ t, ‖F h t‖ ≤ y * K1 * (h : ℝ) ^ (-(2 + ξ.re)) := by
    intro h
    by_cases h0 : h = 0
    · subst h0; rw [hF0]; simp only [norm_zero, integral_zero]
      rw [Nat.cast_zero, Real.zero_rpow (by linarith)]; simp
    have hh : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hpt : ∀ t : ℝ, ‖F h t‖ = ‖a h‖ * (y / h) * ‖Phat P Ly (((1 : ℝ) : ℂ) + t * I)‖ := by
      intro t
      simp only [hF, norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hy0 hh)]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, Real.rpow_one]
      ring
    simp_rw [hpt]
    rw [integral_const_mul]
    have han : ‖a h‖ ≤ (h : ℝ) ^ (-(1 + ξ.re)) := by
      simp only [ha]
      rw [norm_mul, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0)]
      have : (-(1 + ξ)).re = -(1 + ξ.re) := by simp
      rw [this]
      exact (mul_le_of_le_one_left (by positivity) (norm_muDvd_le d h))
    have hsplit : (h : ℝ) ^ (-(2 + ξ.re)) = (h : ℝ) ^ (-(1 + ξ.re)) * (h : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hh]; ring_nf
    rw [hsplit]
    calc ‖a h‖ * (y / h) * K1 ≤ (h : ℝ) ^ (-(1 + ξ.re)) * (y / h) * K1 := by
          gcongr
      _ = y * K1 * ((h : ℝ) ^ (-(1 + ξ.re)) * (h : ℝ)⁻¹) := by ring
  have hSum : Summable (fun h : ℕ => ∫ t, ‖F h t‖) := by
    refine Summable.of_nonneg_of_le (fun h => integral_nonneg fun _ => norm_nonneg _) hnormF ?_
    exact (Real.summable_nat_rpow.2 (by linarith)).mul_left (y * K1)
  -- Step D: the pointwise sum
  have hD : ∀ t : ℝ, ∑' h : ℕ, F h t = PsiD θ P q ξ d (((1 : ℝ) : ℂ) + t * I) := by
    intro t
    set z : ℂ := ((1 : ℝ) : ℂ) + t * I with hz
    have hre : 1 < (1 + ξ + z).re := by simp [hz]; linarith
    have hterm : ∀ h : ℕ, F h t
        = muDvd d h * (h : ℂ) ^ (-(1 + ξ + z)) * ((y : ℂ) ^ z * Phat P Ly z) := by
      intro h
      by_cases h0 : h = 0
      · subst h0; rw [hF0, muDvd_zero]; simp
      have hh : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero h0
      simp only [hF, ha]
      have hs := cpow_split hy0 hh (1 + ξ) z
      rw [Complex.ofReal_natCast] at hs
      rw [← hz, mul_assoc, ← mul_assoc ((h : ℂ) ^ (-(1 + ξ))), ← hs]
      ring
    simp_rw [hterm]
    rw [tsum_mul_right]
    have hL : ∑' h : ℕ, muDvd d h * (h : ℂ) ^ (-(1 + ξ + z)) = LSeries (muDvd d) (1 + ξ + z) := by
      unfold LSeries
      refine tsum_congr fun h => ?_
      rw [LSeries.term_def]
      by_cases h0 : h = 0
      · subst h0; rw [ite_eq_left rfl, muDvd_zero, zero_mul]
      · rw [ite_eq_right h0, Complex.cpow_neg, div_eq_mul_inv]
    rw [hL, LSeries_muDvd hd0, LSeries_muCop hd0 hre]
    unfold PsiD
    ring
  -- assemble
  rw [hB]
  simp_rw [← hA]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hInt hSum]
  unfold lineInt
  simp_rw [hD]

end ZetaGap.Paper1
