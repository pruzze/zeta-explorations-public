/-
  ZetaGap/Paper1/LandauLemma.lean -- Landau's lemma on a disc: the logarithmic
  derivative of an analytic function equals the sum of 1/(z−ρ) over the zeros
  ρ in a smaller concentric disc up to O(log B), where B bounds |f| on the
  disc (Titchmarsh, The Theory of the Riemann Zeta-function, §3.9; Montgomery–
  Vaughan, Multiplicative Number Theory I, Lemma 6.1). This is the analytic
  input behind the paper's citation of Davenport ch. 16 at lines 433-434
  ("(L'/L)(s,χ) = Σ_{|γ−t|≤1}(s−ρ)^{-1} + O(log q|t|)").

  Route: the vendored PrimeNumberTheoremAnd prefix (`StrongPNTPrefix.lean`)
  provides the Blaschke product `BlaschkeB r R f` (analytic on the closed
  disc of radius R, zero-free on the closed disc of radius r, bounded by B,
  with |BlaschkeB r R f 0| ≥ |f 0|), a holomorphic logarithm
  (`LogOfAnalyticFunction'`), the Borel–Carathéodory derivative bound
  (`BorelCaratheodoryDeriv`) and Jensen's count (`ZerosBound`). What is
  added here is the computation of the logarithmic derivative of the
  Blaschke product at a non-zero of f and the assembly.

  Everything is centred at 0 with the outer disc of radius 1, as in the
  vendored machinery; `LogDerivL.lean` rescales to L(s,χ).
-/
import ZetaGap.Upstream.FromPNTPlus.StrongPNTPrefix

open Complex Set Metric Filter

namespace ZetaGap.Paper1

/-- The constant of Landau's lemma for the radii r₀ < r < R < 1:
    16 r²/(r−r₀)³ from Borel–Carathéodory, plus r/((R²−r²) log(R/r)) from the
    Blaschke factors times Jensen's count. -/
noncomputable def landauC (r₀ r R : ℝ) : ℝ :=
  16 * r ^ 2 / (r - r₀) ^ 3 + r / ((R ^ 2 - r ^ 2) * Real.log (R / r))

theorem landauC_pos {r₀ r R : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r < R) : 0 < landauC r₀ r R := by
  unfold landauC
  have hr : 0 < r := hr₀.trans hr₀r
  have h1 : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have h2 : 0 < Real.log (R / r) := Real.log_pos (by rw [one_lt_div hr]; exact hrR)
  have h3 : 0 < r - r₀ := by linarith
  positivity

/-- The Blaschke factor R − z ρ̄/R does not vanish for |z| ≤ r, |ρ| ≤ r < R. -/
theorem blaschke_factor_ne_zero {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) {z ρ : ℂ}
    (hz : ‖z‖ ≤ r) (hρ : ‖ρ‖ ≤ r) : (R : ℂ) - z * (starRingEnd ℂ) ρ / R ≠ 0 := by
  have hR : 0 < R := hr.trans_lt hrR
  intro h
  have h1 : ‖z * (starRingEnd ℂ) ρ / R‖ ≤ r * r / R := by
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact div_le_div_of_nonneg_right (mul_le_mul hz hρ (norm_nonneg _) hr) hR.le
  have h2 : (R : ℂ) = z * (starRingEnd ℂ) ρ / R := sub_eq_zero.mp h
  have h3 : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  have h4 : ‖(R : ℂ)‖ ≤ r * r / R := by rw [h2]; exact h1
  rw [h3] at h4
  have : r * r / R < R := by
    rw [div_lt_iff₀ hR]; nlinarith
  linarith

/-- A lower bound for the Blaschke factor: |R − z ρ̄/R| ≥ (R² − r²)/R for |z|, |ρ| ≤ r. -/
theorem norm_blaschke_factor_ge {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) {z ρ : ℂ}
    (hz : ‖z‖ ≤ r) (hρ : ‖ρ‖ ≤ r) :
    (R ^ 2 - r ^ 2) / R ≤ ‖(R : ℂ) - z * (starRingEnd ℂ) ρ / R‖ := by
  have hR : 0 < R := hr.trans_lt hrR
  have h1 : ‖z * (starRingEnd ℂ) ρ / R‖ ≤ r * r / R := by
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact div_le_div_of_nonneg_right (mul_le_mul hz hρ (norm_nonneg _) hr) hR.le
  have h3 : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  calc (R ^ 2 - r ^ 2) / R = R - r * r / R := by field_simp
    _ ≤ ‖(R : ℂ)‖ - ‖z * (starRingEnd ℂ) ρ / R‖ := by rw [h3]; linarith
    _ ≤ ‖(R : ℂ) - z * (starRingEnd ℂ) ρ / R‖ := norm_sub_norm_le _ _

/-- The logarithmic derivative of the Blaschke product at a point z with f z ≠ 0,
    |z| ≤ r: logDeriv f z − Σ_ρ m_ρ/(z−ρ) − Σ_ρ m_ρ ρ̄/(R² − z ρ̄), the sums over the
    zeros of f in the closed disc of radius r. -/
theorem logDeriv_BlaschkeB_eq {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR1 : R < 1)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hfin : (SetOfZeros 1 f).Finite)
    {z : ℂ} (hz : ‖z‖ ≤ r) (hfz : f z ≠ 0) :
    logDeriv (BlaschkeB r R f) z =
      logDeriv f z
        - ∑ ρ ∈ (finiteSetOfZeros_mono (hrR.trans hR1) hfin).toFinset,
            (analyticOrderNatAt f ρ : ℂ) / (z - ρ)
        - ∑ ρ ∈ (finiteSetOfZeros_mono (hrR.trans hR1) hfin).toFinset,
            (analyticOrderNatAt f ρ : ℂ) * ((starRingEnd ℂ) ρ / R) / ((R : ℂ) - z * (starRingEnd ℂ) ρ / R) := by
  have hr1 : r < 1 := hrR.trans hR1
  have hR : 0 < R := hr.trans hrR
  set hfinr := finiteSetOfZeros_mono hr1 hfin with hfinr_def
  set Z : Finset ℂ := hfinr.toFinset with hZ
  have hzZ : z ∉ SetOfZeros r f := fun h => hfz h.2
  -- the finite zero set is closed, so near z the function is f/∏ · ∏
  set P : ℂ → ℂ := fun w => ∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ with hP
  set Q : ℂ → ℂ := fun w => ∏ ρ ∈ Z, ((R : ℂ) - w * (starRingEnd ℂ) ρ / R) ^ analyticOrderNatAt f ρ
    with hQ
  have hev : BlaschkeB r R f =ᶠ[nhds z] fun w => f w / P w * Q w := by
    filter_upwards [IsOpen.mem_nhds (isOpen_compl_iff.mpr hfinr.isClosed) hzZ] with w hw
    simp only [BlaschkeB, Cf, dite_eq_left hfinr, dite_eq_right (show w ∉ SetOfZeros r f from hw)]
    rfl
  have hmemZ : ∀ ρ ∈ Z, ‖ρ‖ ≤ r ∧ f ρ = 0 := fun ρ hρ => hfinr.mem_toFinset.mp hρ
  have hsub_ne : ∀ ρ ∈ Z, z - ρ ≠ 0 := by
    intro ρ hρ h
    have : z = ρ := sub_eq_zero.mp h
    exact hfz (this ▸ (hmemZ ρ hρ).2)
  have hbl_ne : ∀ ρ ∈ Z, (R : ℂ) - z * (starRingEnd ℂ) ρ / R ≠ 0 := fun ρ hρ =>
    blaschke_factor_ne_zero hr.le hrR hz (hmemZ ρ hρ).1
  have hPz : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hsub_ne ρ hρ)
  have hQz : Q z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hbl_ne ρ hρ)
  have hdf : DifferentiableAt ℂ f z :=
    (hf z (by rw [mem_closedBall_zero_iff]; linarith)).differentiableAt
  have hdP : DifferentiableAt ℂ P z := by
    apply DifferentiableAt.fun_finsetProd
    intro ρ _
    exact (differentiableAt_id.sub_const _).pow _
  have hdQ : DifferentiableAt ℂ Q z := by
    apply DifferentiableAt.fun_finsetProd
    intro ρ _
    exact ((differentiableAt_id.mul_const _).div_const _).const_sub _ |>.pow _
  rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply]
  show logDeriv ((f / P) * Q) z = _
  rw [logDeriv_mul (f := f / P) (g := Q) z (div_ne_zero hfz hPz) hQz
      (hdf.div hdP hPz) hdQ,
    logDeriv_div (f := f) (g := P) z hfz hPz hdf hdP]
  have hlogP : logDeriv P z = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ) := by
    have h := logDeriv_prod (f := fun ρ w => (w - ρ) ^ analyticOrderNatAt f ρ) (x := z) (s := Z)
      (fun ρ hρ => pow_ne_zero _ (hsub_ne ρ hρ))
      (fun ρ _ => (differentiableAt_id.sub_const _).pow _)
    have hPeq : P = ∏ ρ ∈ Z, fun w => (w - ρ) ^ analyticOrderNatAt f ρ := by
      funext w; simp only [hP, Finset.prod_apply]
    rw [hPeq]
    refine h.trans (Finset.sum_congr rfl fun ρ _ => ?_)
    show logDeriv (fun w => (w - ρ) ^ analyticOrderNatAt f ρ) z = _
    rw [logDeriv_fun_pow (differentiableAt_id.sub_const _), logDeriv_apply, deriv_sub_const,
      deriv_id'']
    ring
  have hlogQ : logDeriv Q z = -∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * ((starRingEnd ℂ) ρ / R) /
      ((R : ℂ) - z * (starRingEnd ℂ) ρ / R) := by
    have h := logDeriv_prod
      (f := fun ρ w => ((R : ℂ) - w * (starRingEnd ℂ) ρ / R) ^ analyticOrderNatAt f ρ) (x := z)
      (s := Z) (fun ρ hρ => pow_ne_zero _ (hbl_ne ρ hρ))
      (fun ρ _ => ((differentiableAt_id.mul_const _).div_const _).const_sub _ |>.pow _)
    rw [← Finset.sum_neg_distrib]
    have hQeq : Q = ∏ ρ ∈ Z, fun w => ((R : ℂ) - w * (starRingEnd ℂ) ρ / R) ^ analyticOrderNatAt f ρ := by
      funext w; simp only [hQ, Finset.prod_apply]
    rw [hQeq]
    refine h.trans (Finset.sum_congr rfl fun ρ _ => ?_)
    show logDeriv (fun w => ((R : ℂ) - w * (starRingEnd ℂ) ρ / R) ^ analyticOrderNatAt f ρ) z = _
    rw [logDeriv_fun_pow (((differentiableAt_id.mul_const _).div_const _).const_sub _),
      logDeriv_apply]
    have hd : deriv (fun w : ℂ => (R : ℂ) - w * (starRingEnd ℂ) ρ / R) z = -((starRingEnd ℂ) ρ / R) := by
      have : HasDerivAt (fun w : ℂ => (R : ℂ) - w * (starRingEnd ℂ) ρ / R)
          (-(1 * (starRingEnd ℂ) ρ / R)) z :=
        ((hasDerivAt_id z).mul_const _).div_const _ |>.const_sub _
      rw [this.deriv]; ring
    rw [hd]
    ring
  rw [hlogP, hlogQ]
  ring

/-- **Landau's lemma** (Titchmarsh §3.9; Montgomery–Vaughan Lemma 6.1), centred at 0:
    f analytic on the closed unit disc, f(0) = 1, |f| ≤ B on the closed disc of
    radius R < 1; then for |z| ≤ r₀ < r < R with f(z) ≠ 0,
      |f'/f(z) − Σ_{|ρ| ≤ r} m_ρ/(z−ρ)| ≤ landauC(r₀,r,R) · log B,
    the sum over the zeros of f in the closed disc of radius r with multiplicity. -/
theorem landau_logDeriv {f : ℂ → ℂ} {B r₀ r R : ℝ}
    (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r < R) (hR1 : R < 1)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hf0 : f 0 = 1)
    (hfin : (SetOfZeros 1 f).Finite)
    (hB : 1 < B) (hfB : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ r₀) (hfz : f z ≠ 0) :
    ‖logDeriv f z - ∑ ρ ∈ (finiteSetOfZeros_mono (hrR.trans hR1) hfin).toFinset,
        (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤ landauC r₀ r R * Real.log B := by
  have hr : 0 < r := hr₀.trans hr₀r
  have hr1 : r < 1 := hrR.trans hR1
  have hR : 0 < R := hr.trans hrR
  have hf0ne : f 0 ≠ 0 := by rw [hf0]; exact one_ne_zero
  have hlogB : 0 < Real.log B := Real.log_pos hB
  set Bl := BlaschkeB r R f with hBl
  have hBan : AnalyticOnNhd ℂ Bl (closedBall 0 R) := BlaschkeAnalytic hr hrR hR1 hfin hf hf0ne
  have hBnz : ∀ w ∈ closedBall (0 : ℂ) r, Bl w ≠ 0 := BlaschkeNonzero hr hrR hR1 hfin hf hf0ne
  have hBle : ∀ w ∈ closedBall (0 : ℂ) R, ‖Bl w‖ ≤ B := fun w hw =>
    DiskBound hr hrR hR1 hfin hf hf0ne hfB hw
  have hB0 : 1 ≤ ‖Bl 0‖ := by
    have := norm_fOfZero_le_norm_BlaschkeOfZero hr hrR hR1 hfin hf0ne
    rwa [hf0, norm_one] at this
  -- the holomorphic logarithm of Bl/Bl(0)
  set r' : ℝ := (r₀ + r) / 2 with hr'
  have hr'pos : 0 < r' := by rw [hr']; linarith
  have hr'r : r' < r := by rw [hr']; linarith
  have hr₀r' : r₀ < r' := by rw [hr']; linarith
  obtain ⟨J, hJan, hJ0, hJd, hJre⟩ := LogOfAnalyticFunction' hr'pos hr'r hrR hBan hBnz
  have hJre' : ∀ w ∈ ball (0 : ℂ) r, (J w).re ≤ Real.log B := by
    intro w hw
    rw [← hJre w hw]
    have hw' : w ∈ closedBall (0 : ℂ) R := ball_subset_closedBall.trans
      (closedBall_subset_closedBall hrR.le) hw
    have hpos : 0 < ‖Bl w‖ := norm_pos_iff.mpr (hBnz w (ball_subset_closedBall hw))
    have h1 : Real.log ‖Bl w‖ ≤ Real.log B := Real.log_le_log hpos (hBle w hw')
    have h2 : 0 ≤ Real.log ‖Bl 0‖ := Real.log_nonneg hB0
    linarith
  have hzr₀ : z ∈ closedBall (0 : ℂ) r₀ := by rwa [mem_closedBall_zero_iff]
  have hBC := BorelCaratheodoryDeriv hlogB hr₀ hr₀r hJan.analyticOn hJ0 hJre' hzr₀
  -- deriv J z = logDeriv Bl z
  have hdJ : deriv J z = logDeriv Bl z := by
    rw [hJd z (closedBall_subset_closedBall hr₀r'.le hzr₀), logDeriv_apply]
  have hzr : ‖z‖ ≤ r := hz.trans hr₀r.le
  have hlogBl := logDeriv_BlaschkeB_eq hr hrR hR1 hf hfin hzr hfz
  set Z := (finiteSetOfZeros_mono hr1 hfin).toFinset with hZ
  have hmemZ : ∀ ρ ∈ Z, ‖ρ‖ ≤ r ∧ f ρ = 0 := fun ρ hρ =>
    (finiteSetOfZeros_mono hr1 hfin).mem_toFinset.mp hρ
  -- Jensen's count
  have hcount := ZerosBound hr hr1 hrR hR1 hf hf0 hfin hfB
  have hlogRr : 0 < Real.log (R / r) := Real.log_pos (by rw [one_lt_div hr]; exact hrR)
  -- the Blaschke-factor sum
  have hbl : ‖∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * ((starRingEnd ℂ) ρ / R) /
      ((R : ℂ) - z * (starRingEnd ℂ) ρ / R)‖ ≤
      (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) * (r / (R ^ 2 - r ^ 2)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨hρr, -⟩ := hmemZ ρ hρ
    have hlow := norm_blaschke_factor_ge hr.le hrR hzr hρr
    have hposl : 0 < (R ^ 2 - r ^ 2) / R := by
      apply div_pos _ hR; nlinarith
    rw [norm_div, norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hR.le, Complex.norm_natCast]
    rw [div_le_iff₀ (hposl.trans_le hlow)]
    calc (analyticOrderNatAt f ρ : ℝ) * (‖ρ‖ / R)
        ≤ (analyticOrderNatAt f ρ : ℝ) * (r / R) := by gcongr
      _ = (analyticOrderNatAt f ρ : ℝ) * (r / (R ^ 2 - r ^ 2)) * ((R ^ 2 - r ^ 2) / R) := by
          have : (0 : ℝ) < R ^ 2 - r ^ 2 := by nlinarith
          field_simp
      _ ≤ (analyticOrderNatAt f ρ : ℝ) * (r / (R ^ 2 - r ^ 2)) *
          ‖(R : ℂ) - z * (starRingEnd ℂ) ρ / R‖ := by
          gcongr
          · have : (0 : ℝ) < R ^ 2 - r ^ 2 := by nlinarith
            positivity
  have hsumcast : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) =
      ((∑ ρ ∈ Z, analyticOrderNatAt f ρ : ℕ) : ℝ) := by push_cast; rfl
  have hN : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ 1 / Real.log (R / r) * Real.log B := by
    rw [hsumcast]; exact hcount
  -- assemble
  have hkey : logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ) =
      deriv J z + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * ((starRingEnd ℂ) ρ / R) /
        ((R : ℂ) - z * (starRingEnd ℂ) ρ / R) := by
    rw [hdJ, hlogBl]; ring
  rw [hkey]
  refine (norm_add_le _ _).trans ?_
  have hpos1 : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have hpos2 : 0 < r - r₀ := by linarith
  have hsumnn : 0 ≤ ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc ‖deriv J z‖ + ‖∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * ((starRingEnd ℂ) ρ / R) /
        ((R : ℂ) - z * (starRingEnd ℂ) ρ / R)‖
      ≤ 16 * Real.log B * r ^ 2 / (r - r₀) ^ 3 +
        (1 / Real.log (R / r) * Real.log B) * (r / (R ^ 2 - r ^ 2)) := by
        apply add_le_add hBC
        refine hbl.trans ?_
        gcongr
    _ = landauC r₀ r R * Real.log B := by
        unfold landauC
        field_simp

end ZetaGap.Paper1
