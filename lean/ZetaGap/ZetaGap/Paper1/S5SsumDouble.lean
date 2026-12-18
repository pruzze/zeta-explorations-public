/-
  ZetaGap/Paper1/S5SsumDouble.lean -- S(ξ,η) as a double Mellin integral (milestone M5e;
  lines 1577-1581 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`), in the form reached
  through the decomposition over common divisors (M5c):

      S(ξ,η) = (2πi)^{−2} ∫_{(1)} ∫_{(1)} y^z y^w P̂(z) P̂(w) ζ(1+ξ+z)^{−1} ζ(1+η+w)^{−1}
                 H(ξ,η,z,w) dw dz,

  for θ > 0, q ≥ 2, P(0) = 0 and ‖ξ‖, ‖η‖ ≤ 1/8, unconditionally (no `ZetaRHBounds`), where
  H(ξ,η,z,w) = Σ_d J_{1+ξ+η}(d) μ(d)² d^{−(1+ξ+z)} d^{−(1+η+w)} E_d(1+ξ+z)^{−1} E_d(1+η+w)^{−1}
  (`Hser`, `SsumKer` in S5SsumADefs.lean).

  Proof: S = Σ_{d ≤ y} J_c(d) U_d(ξ) U_d(η) (`Ssum_eq_sum_Ud`) and U_d(ξ) = (2πi)^{−1}
  ∫_{(1)} Ψ_d (`Ud_eq_lineInt`). For fixed z with Re z ≥ 1 the inner integrand is
  Σ_d J_c(d) Ψ_d(ξ; z) Ψ_d(η; w); the d-series is absolutely convergent uniformly on
  Re w = 1, |d-th term of H| ≤ τ(d)·16^{ω(d)}·d^{−3} ≤ C d^{−2} (`norm_Jfun_le`,
  `norm_Efac_inv_le`, `card_mul_four_pow_le`, the divisor bound), so the sum and the
  w-integral interchange (`integral_tsum_of_summable_integral_norm`); the w-integral of
  Ψ_d(η; ·) is U_d(η), which vanishes for d > y, leaving a finite sum over d in which the
  z-integral is taken term by term. On the lines, 1/ζ is evaluated at real part ≥ 15/8,
  where |1/ζ(s)| ≤ Σ_n n^{−3/2} unconditionally (1/ζ = Σ μ(n) n^{−s}, `LSeries_muCop`).

  Also proved: `summable_Hser_norm`, the absolute convergence of H for Re z, Re w ≥ 1.
-/
import ZetaGap.Paper1.S5SsumADefs

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## The terms of H -/

/-- μ(d) d^{−(1+ξ+z)} E_d(1+ξ+z)^{−1}. -/
noncomputable def aT_sdi (ξ z : ℂ) (d : ℕ) : ℂ :=
  (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + ξ + z)) * (Efac d (1 + ξ + z))⁻¹

/-- The d-th term of H(ξ,η,z,w). -/
noncomputable def hT_sdi (ξ η z w : ℂ) (d : ℕ) : ℂ :=
  Jfun (1 + ξ + η) d * aT_sdi ξ z d * aT_sdi η w d

theorem Hser_eq_tsum_sdi (ξ η z w : ℂ) : Hser ξ η z w = ∑' d, hT_sdi ξ η z w d := rfl

theorem re_ge_of_norm_le_sdi {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) : -1 / 8 ≤ ξ.re := by
  have h1 := Complex.abs_re_le_norm ξ
  have h2 := neg_abs_le ξ.re
  linarith

theorem Jfun_zero_sdi (c : ℂ) : Jfun c 0 = 0 := by
  unfold Jfun; simp

theorem Ud_eq_zero_sdi {θ : ℝ} {P : Polynomial ℝ} {q : ℕ} {ξ : ℂ} {d : ℕ}
    (hd : ⌊ylen θ q⌋₊ < d) : Ud θ P q ξ d = 0 := by
  unfold Ud
  refine Finset.sum_eq_zero fun h hh => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hh
  have := Nat.le_of_dvd (by omega) hh.2
  omega

theorem norm_aT_le_sdi {ξ z : ℂ} (hs : 1 / 2 ≤ (1 + ξ + z).re) (d : ℕ) :
    ‖aT_sdi ξ z d‖ ≤ 4 ^ d.primeFactors.card * (d : ℝ) ^ (-(1 + ξ.re + z.re)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show aT_sdi ξ z 0 = 0 by simp [aT_sdi], norm_zero]
    positivity
  unfold aT_sdi
  rw [norm_mul, norm_mul, norm_natCast_cpow_of_pos hd]
  have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hre : (-(1 + ξ + z)).re = -(1 + ξ.re + z.re) := by simp
  rw [hre]
  have hE := norm_Efac_inv_le d hs
  calc ‖(ArithmeticFunction.moebius d : ℂ)‖ * (d : ℝ) ^ (-(1 + ξ.re + z.re)) *
        ‖(Efac d (1 + ξ + z))⁻¹‖
      ≤ 1 * (d : ℝ) ^ (-(1 + ξ.re + z.re)) * 4 ^ d.primeFactors.card := by gcongr
    _ = _ := by ring

/-- A uniform bound for the terms of H: |h_d| ≤ C d^{−2} for Re z, Re w ≥ 1. -/
theorem norm_hT_le_sdi : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ η z w : ℂ, ‖ξ‖ ≤ 1 / 8 → ‖η‖ ≤ 1 / 8 →
    1 ≤ z.re → 1 ≤ w.re → ∀ d : ℕ, ‖hT_sdi ξ η z w d‖ ≤ C * (d : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨Cτ, hCτ1, hCτ⟩ := exists_card_divisors_le (1 / 5) (by norm_num)
  refine ⟨Cτ ^ 5, by positivity, fun ξ η z w hξ hη hz hw d => ?_⟩
  have hξr := re_ge_of_norm_le_sdi hξ
  have hηr := re_ge_of_norm_le_sdi hη
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show hT_sdi ξ η z w 0 = 0 by simp [hT_sdi, Jfun_zero_sdi], norm_zero]
    positivity
  have hd0 : d ≠ 0 := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcre : (1 + ξ + η).re = 1 + ξ.re + η.re := by simp
  have hJ := norm_Jfun_le (c := 1 + ξ + η) (by rw [hcre]; linarith) d
  have ha := norm_aT_le_sdi (ξ := ξ) (z := z) (by simp; linarith) d
  have hb := norm_aT_le_sdi (ξ := η) (z := w) (by simp; linarith) d
  have hτ5 : (d.divisors.card : ℝ) ^ 5 ≤ Cτ ^ 5 * (d : ℝ) ^ (1 : ℝ) := by
    have h1 := hCτ d hd
    calc (d.divisors.card : ℝ) ^ 5 ≤ (Cτ * (d : ℝ) ^ (1 / 5 : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) h1 5
      _ = Cτ ^ 5 * (d : ℝ) ^ (1 : ℝ) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hdR.le]; norm_num
  have hτ := (card_mul_four_pow_le hd0).trans hτ5
  have hexp : (d : ℝ) ^ (1 + ξ + η).re * (d : ℝ) ^ (-(1 + ξ.re + z.re)) *
      (d : ℝ) ^ (-(1 + η.re + w.re)) = (d : ℝ) ^ (-(1 + z.re + w.re)) := by
    rw [← Real.rpow_add hdR, ← Real.rpow_add hdR, hcre]
    ring_nf
  have hle3 : (d : ℝ) ^ (-(1 + z.re + w.re)) ≤ (d : ℝ) ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  unfold hT_sdi
  rw [norm_mul, norm_mul]
  calc ‖Jfun (1 + ξ + η) d‖ * ‖aT_sdi ξ z d‖ * ‖aT_sdi η w d‖
      ≤ ((d.divisors.card : ℝ) * (d : ℝ) ^ (1 + ξ + η).re) *
          (4 ^ d.primeFactors.card * (d : ℝ) ^ (-(1 + ξ.re + z.re))) *
          (4 ^ d.primeFactors.card * (d : ℝ) ^ (-(1 + η.re + w.re))) := by gcongr
    _ = ((d.divisors.card : ℝ) * 4 ^ d.primeFactors.card * 4 ^ d.primeFactors.card) *
          ((d : ℝ) ^ (1 + ξ + η).re * (d : ℝ) ^ (-(1 + ξ.re + z.re)) *
            (d : ℝ) ^ (-(1 + η.re + w.re))) := by ring
    _ ≤ (Cτ ^ 5 * (d : ℝ) ^ (1 : ℝ)) * (d : ℝ) ^ (-3 : ℝ) := by
        rw [hexp]; gcongr
    _ = Cτ ^ 5 * (d : ℝ) ^ (-2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hdR]; norm_num

/-- **Absolute convergence of the d-series H(ξ,η,z,w)** for ‖ξ‖, ‖η‖ ≤ 1/8 and
    Re z, Re w ≥ 1. -/
theorem summable_Hser_norm {ξ η z w : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) (hη : ‖η‖ ≤ 1 / 8) (hz : 1 ≤ z.re)
    (hw : 1 ≤ w.re) :
    Summable (fun d : ℕ => ‖Jfun (1 + ξ + η) d *
      ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + ξ + z)) * (Efac d (1 + ξ + z))⁻¹) *
      ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + η + w)) *
        (Efac d (1 + η + w))⁻¹)‖) := by
  obtain ⟨C, _, hC⟩ := norm_hT_le_sdi
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hC ξ η z w hξ hη hz hw)
    ((Real.summable_nat_rpow.2 (by norm_num)).mul_left C)

/-! ## 1/ζ on Re s ≥ 3/2, unconditionally -/

/-- |1/ζ(s)| ≤ Σ_n n^{−3/2} on Re s ≥ 3/2 (from 1/ζ(s) = Σ μ(n) n^{−s}). -/
theorem norm_zetaInv_le_sdi : ∃ Z : ℝ, 0 ≤ Z ∧ ∀ s : ℂ, 3 / 2 ≤ s.re → ‖zetaInv s‖ ≤ Z := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.2 (by norm_num)
  refine ⟨∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)), tsum_nonneg fun _ => by positivity,
    fun s hs => ?_⟩
  have hL := LSeries_muCop (d := 1) one_ne_zero (s := s) (by linarith)
  have hE : Efac 1 s = 1 := by unfold Efac; simp
  rw [hE, inv_one, one_mul] at hL
  rw [← hL]
  unfold LSeries
  refine tsum_of_norm_bounded hsum.hasSum fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hnR : (0 : ℝ) < n := by linarith
  have hmu : ‖muCop 1 n‖ ≤ 1 := by
    unfold muCop
    split_ifs
    · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  calc ‖muCop 1 n‖ / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re := by gcongr
    _ = (n : ℝ) ^ (-s.re) := by rw [Real.rpow_neg hnR.le, one_div]
    _ ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

theorem continuousAt_zetaInv_sdi {s : ℂ} (hs : 1 < s.re) : ContinuousAt zetaInv s := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hev : (fun s => (riemannZeta s)⁻¹) =ᶠ[𝓝 s] zetaInv := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
    exact (zetaInv_of_ne_one hw).symm
  exact ((differentiableAt_riemannZeta hs1).continuousAt.inv₀
    (riemannZeta_ne_zero_of_one_lt_re hs)).congr hev

/-! ## The factors on the line Re z = 1 -/

/-- y^z P̂(z) ζ(1+ξ+z)^{−1}. -/
noncomputable def Afac_sdi (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (ξ z : ℂ) : ℂ :=
  ((ylen θ q : ℝ) : ℂ) ^ z * Phat P (Real.log (ylen θ q)) z * zetaInv (1 + ξ + z)

theorem re_line_sdi (ξ : ℂ) (t : ℝ) : (1 + ξ + (((1 : ℝ) : ℂ) + t * I)).re = 2 + ξ.re := by
  simp; ring

theorem continuous_zetaInv_line_sdi {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) :
    Continuous (fun t : ℝ => zetaInv (1 + ξ + (((1 : ℝ) : ℂ) + t * I))) := by
  have hξr := re_ge_of_norm_le_sdi hξ
  have hc : Continuous (fun t : ℝ => 1 + ξ + (((1 : ℝ) : ℂ) + t * I)) := by fun_prop
  refine continuous_iff_continuousAt.2 fun t => ?_
  exact (continuousAt_zetaInv_sdi (by rw [re_line_sdi]; linarith)).comp hc.continuousAt

theorem integrable_Afac_sdi {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) :
    Integrable (fun t : ℝ => Afac_sdi θ P q ξ (((1 : ℝ) : ℂ) + t * I)) := by
  have hξr := re_ge_of_norm_le_sdi hξ
  obtain ⟨Z, -, hZ⟩ := norm_zetaInv_le_sdi
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy0 : 0 < ylen θ q := lt_trans one_pos (Real.one_lt_rpow hq1 hθ)
  have h1 := integrable_cpow_mul_Phat P (Real.log (ylen θ q)) one_pos hy0
  unfold Afac_sdi
  exact h1.mul_bdd (continuous_zetaInv_line_sdi hξ).aestronglyMeasurable
    (ae_of_all _ fun t => hZ _ (by rw [re_line_sdi]; linarith))

theorem continuous_aT_line_sdi {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) (d : ℕ) :
    Continuous (fun t : ℝ => aT_sdi ξ (((1 : ℝ) : ℂ) + t * I) d) := by
  have hξr := re_ge_of_norm_le_sdi hξ
  unfold aT_sdi
  have hc : Continuous (fun t : ℝ => 1 + ξ + (((1 : ℝ) : ℂ) + t * I)) := by fun_prop
  have hpow : Continuous (fun t : ℝ => (d : ℂ) ^ (-(1 + ξ + (((1 : ℝ) : ℂ) + t * I)))) := by
    have hc' : Continuous (fun t : ℝ => -(1 + ξ + (((1 : ℝ) : ℂ) + t * I))) := by fun_prop
    refine hc'.const_cpow (Or.inr fun t h => ?_)
    have := congrArg Complex.re h
    simp only [neg_re, re_line_sdi, zero_re] at this
    linarith
  have hE : Continuous (fun t : ℝ => (Efac d (1 + ξ + (((1 : ℝ) : ℂ) + t * I)))⁻¹) :=
    ((differentiable_Efac d).continuous.comp hc).inv₀
      fun t => Efac_ne_zero d (by rw [re_line_sdi]; linarith)
  exact (continuous_const.mul hpow).mul hE

theorem integrable_PsiD_sdi {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) (d : ℕ) :
    Integrable (fun t : ℝ => PsiD θ P q ξ d (((1 : ℝ) : ℂ) + t * I)) := by
  have hξr := re_ge_of_norm_le_sdi hξ
  have heq : (fun t : ℝ => PsiD θ P q ξ d (((1 : ℝ) : ℂ) + t * I))
      = fun t : ℝ => Afac_sdi θ P q ξ (((1 : ℝ) : ℂ) + t * I) *
          aT_sdi ξ (((1 : ℝ) : ℂ) + t * I) d := by
    funext t; unfold PsiD Afac_sdi aT_sdi; ring
  rw [heq]
  refine (integrable_Afac_sdi hθ hq P hξ).mul_bdd
    (c := 4 ^ d.primeFactors.card * (d : ℝ) ^ (-(1 + ξ.re + 1)))
    (continuous_aT_line_sdi hξ d).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have h1 : (((1 : ℝ) : ℂ) + t * I).re = 1 := by simp
  have := norm_aT_le_sdi (ξ := ξ) (z := ((1 : ℝ) : ℂ) + t * I)
    (by rw [re_line_sdi]; linarith) d
  rwa [h1] at this

theorem lineInt_congr_sdi {f g : ℂ → ℂ} {c : ℝ} (h : ∀ t : ℝ, f (c + t * I) = g (c + t * I)) :
    lineInt f c = lineInt g c := by
  unfold lineInt
  simp only [h]

/-! ## The inner integral -/

/-- For Re z ≥ 1: (2πi)^{−1} ∫_{(1)} SsumKer(z, w) dw = Σ_{1 ≤ d ≤ y} J_c(d) Ψ_d(ξ; z) U_d(η). -/
theorem lineInt_SsumKer_sdi {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {ξ η : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) (hη : ‖η‖ ≤ 1 / 8) {z : ℂ}
    (hz : 1 ≤ z.re) :
    lineInt (fun w => SsumKer θ P q ξ η z w) 1 = ∑ d ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      Jfun (1 + ξ + η) d * PsiD θ P q ξ d z * Ud θ P q η d := by
  have hηr := re_ge_of_norm_le_sdi hη
  obtain ⟨C, hC0, hC⟩ := norm_hT_le_sdi
  set F : ℕ → ℝ → ℂ := fun d s => Jfun (1 + ξ + η) d * PsiD θ P q ξ d z *
    PsiD θ P q η d (((1 : ℝ) : ℂ) + s * I) with hFdef
  have hFeq : ∀ d s, F d s = Afac_sdi θ P q ξ z * Afac_sdi θ P q η (((1 : ℝ) : ℂ) + s * I) *
      hT_sdi ξ η z (((1 : ℝ) : ℂ) + s * I) d := by
    intro d s
    simp only [hFdef]
    unfold PsiD Afac_sdi hT_sdi aT_sdi
    ring
  have hker : ∀ s : ℝ, SsumKer θ P q ξ η z (((1 : ℝ) : ℂ) + s * I) = ∑' d, F d s := by
    intro s
    rw [tsum_congr (hFeq · s), tsum_mul_left]
    unfold SsumKer Afac_sdi
    rw [Hser_eq_tsum_sdi]
    ring
  have hInt : ∀ d, Integrable (F d) := fun d =>
    (integrable_PsiD_sdi hθ hq P hη d).const_mul _
  have hIntB := integrable_Afac_sdi hθ hq P hη
  have hnorm : ∀ d s, ‖F d s‖ ≤ ‖Afac_sdi θ P q ξ z‖ * C * (d : ℝ) ^ (-2 : ℝ) *
      ‖Afac_sdi θ P q η (((1 : ℝ) : ℂ) + s * I)‖ := by
    intro d s
    rw [hFeq, norm_mul, norm_mul]
    have := hC ξ η z (((1 : ℝ) : ℂ) + s * I) hξ hη hz (by simp) d
    calc ‖Afac_sdi θ P q ξ z‖ * ‖Afac_sdi θ P q η (((1 : ℝ) : ℂ) + s * I)‖ *
          ‖hT_sdi ξ η z (((1 : ℝ) : ℂ) + s * I) d‖
        ≤ ‖Afac_sdi θ P q ξ z‖ * ‖Afac_sdi θ P q η (((1 : ℝ) : ℂ) + s * I)‖ *
          (C * (d : ℝ) ^ (-2 : ℝ)) := by gcongr
      _ = _ := by ring
  have hSum : Summable (fun d => ∫ s, ‖F d s‖) := by
    refine Summable.of_nonneg_of_le (fun d => integral_nonneg fun _ => norm_nonneg _)
      (fun d => ?_) ((Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1)).mul_left
        (‖Afac_sdi θ P q ξ z‖ * C *
          ∫ s : ℝ, ‖Afac_sdi θ P q η (((1 : ℝ) : ℂ) + s * I)‖))
    calc ∫ s, ‖F d s‖ ≤ ∫ s : ℝ, ‖Afac_sdi θ P q ξ z‖ * C * (d : ℝ) ^ (-2 : ℝ) *
          ‖Afac_sdi θ P q η (((1 : ℝ) : ℂ) + s * I)‖ :=
          integral_mono (hInt d).norm (hIntB.norm.const_mul _) (fun s => hnorm d s)
      _ = _ := by rw [integral_const_mul]; ring
  have hint : (∫ s : ℝ, SsumKer θ P q ξ η z (((1 : ℝ) : ℂ) + s * I)) = ∑' d, ∫ s, F d s := by
    rw [integral_tsum_of_summable_integral_norm hInt hSum]
    simp only [hker]
  have hL : lineInt (fun w => SsumKer θ P q ξ η z w) 1
      = ∑' d, Jfun (1 + ξ + η) d * PsiD θ P q ξ d z * lineInt (PsiD θ P q η d) 1 := by
    unfold lineInt
    rw [hint, ← tsum_mul_left]
    refine tsum_congr fun d => ?_
    simp only [hFdef]
    rw [integral_const_mul]
    ring
  rw [hL, tsum_eq_sum (s := Finset.Icc 1 ⌊ylen θ q⌋₊)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Ud_eq_lineInt hθ hq hP0 (ξ := η) (Finset.mem_Icc.1 hd).1 (by linarith)]
  · intro d hd
    rw [Finset.mem_Icc, not_and_or] at hd
    rcases hd with hd | hd
    · have : d = 0 := by omega
      subst this
      rw [Jfun_zero_sdi]; ring
    · rw [← Ud_eq_lineInt hθ hq hP0 (d := d) (ξ := η) (by omega) (by linarith),
        Ud_eq_zero_sdi (by omega), mul_zero]

/-! ## The double integral -/

/-- **S(ξ,η) as a double Mellin integral** (lines 1577-1581): for θ > 0, q ≥ 2, P(0) = 0 and
    ‖ξ‖, ‖η‖ ≤ 1/8,
    S(ξ,η) = (2πi)^{−2} ∫_{(1)} ∫_{(1)} y^z y^w P̂(z) P̂(w) ζ(1+ξ+z)^{−1} ζ(1+η+w)^{−1}
    H(ξ,η,z,w) dw dz, unconditionally. -/
theorem Ssum_eq_lineInt_lineInt {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {ξ η : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) (hη : ‖η‖ ≤ 1 / 8) :
    Ssum θ P q ξ η = lineInt (fun z => lineInt (fun w => SsumKer θ P q ξ η z w) 1) 1 := by
  have hξr := re_ge_of_norm_le_sdi hξ
  rw [Ssum_eq_sum_Ud, lineInt_congr_sdi (g := fun z => ∑ d ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      Jfun (1 + ξ + η) d * PsiD θ P q ξ d z * Ud θ P q η d)
    (fun t => lineInt_SsumKer_sdi hθ hq hP0 hξ hη (by simp))]
  have hI : ∀ d ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, Integrable (fun t : ℝ =>
      Jfun (1 + ξ + η) d * PsiD θ P q ξ d (((1 : ℝ) : ℂ) + t * I) * Ud θ P q η d) :=
    fun d _ => ((integrable_PsiD_sdi hθ hq P hξ d).const_mul _).mul_const _
  unfold lineInt
  beta_reduce
  rw [integral_finsetSum _ hI, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Ud_eq_lineInt hθ hq hP0 (ξ := ξ) (Finset.mem_Icc.1 hd).1 (by linarith)]
  unfold lineInt
  rw [integral_mul_const, integral_const_mul]
  ring

end ZetaGap.Paper1
