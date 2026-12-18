/-
  ZetaGap/Paper1/S5Remaining.lean -- the bound for the two remaining integrals in the proof
  of Theorem thm:twisted (lines 1719-1725 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M5c):

      On Re u = −1/4, |g_κ| ≪ (1+|t|+|v|)^{−1/4}(1+|v|), |G(u)| = e^{1/16−v²},
      |(q/π)^u| ≪ q^{−1/4}, ζ(1/2+α+β+2iv) ≪ (1+|v|)^{1/2}, and S ≪ y^ε(1+|v|)^ε by
      Lemma lem:Ssum(b); so the two remaining integrals are ≪ q^{−1/4} y^ε.

  The integrand is that of D_κ (line 1700):
      g_κ(u;α,β,t) G(u) (q/π)^u ζ(1+α+β+2u) S(β+u,α+u) / u;
  the integrand of D*_κ is the same with (α,β) replaced by (−β,−α), so one statement covers
  both. The convexity bound ζ(1/2+it) ≪ (1+|t|)^{1/2} of line 1722 is NOT used: the Gaussian
  G(u) absorbs any polynomial growth, and the linear bound |ζ(s)| ≤ (5/2+δ^{−1})|Im s| for
  Re s ≥ δ, |Im s| ≥ 1 (the vendored `Zeta23.RvM.riemannZeta_linear_growth`, proved from the
  Euler–Maclaurin formula of PNT+) suffices. The RH input is `ZetaRHBounds`, through
  Lemma lem:Ssum(b) (`lemSsum_b`).
-/
import ZetaGap.Paper1.S5SsumBound
import ZetaGap.Paper1.S5GBound
import ZetaGap.Paper1.S5VBound
import ZetaGap.Upstream.RvM.ZetaGrowth

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-- The integrand of D_κ (line 1700):
    g_κ(u;α,β,t) G(u) (q/π)^u ζ(1+α+β+2u) S(β+u,α+u) / u. -/
noncomputable def Dker (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) (u : ℂ) : ℂ :=
  gK κ α β t u * Gfun u * ((q : ℂ) / Real.pi) ^ u * riemannZeta (1 + α + β + 2 * u) *
    Ssum θ P q (β + u) (α + u) / u

/-- A polynomial bound for ζ on the strip 1/4 ≤ Re s ≤ 3/4: |ζ(s)| ≤ C(1 + |Im s|)
    (compactness for |Im s| ≤ 1, `riemannZeta_linear_growth` for |Im s| ≥ 1). No RH. -/
theorem exists_norm_zeta_strip_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 3 / 4 →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) := by
  set Kset : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) ''
    (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (-1 : ℝ) 1) with hKset
  have hK : IsCompact Kset :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hcont : ContinuousOn riemannZeta Kset := by
    rintro _ ⟨p, hp, rfl⟩
    have hne : (p.1 : ℂ) + p.2 * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [hp.1.2]
    exact (differentiableAt_riemannZeta hne).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max (max M 0) (5 / 2 + 4), by positivity, fun s hs1 hs2 => ?_⟩
  have hpos : 0 ≤ |s.im| := abs_nonneg _
  rcases le_or_gt 1 |s.im| with him | him
  · have h := Zeta23.RvM.riemannZeta_linear_growth (δ := 1 / 4) (by norm_num) hs1 him
    norm_num at h
    calc ‖riemannZeta s‖ ≤ 13 / 2 * |s.im| := by linarith
      _ ≤ (5 / 2 + 4) * (1 + |s.im|) := by nlinarith
      _ ≤ max (max M 0) (5 / 2 + 4) * (1 + |s.im|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  · have hmem : s ∈ Kset := by
      refine ⟨(s.re, s.im), ⟨⟨hs1, hs2⟩, ?_⟩, ?_⟩
      · exact ⟨by linarith [neg_abs_le s.im], by linarith [le_abs_self s.im]⟩
      · simp [Complex.re_add_im]
    calc ‖riemannZeta s‖ ≤ M := hM s hmem
      _ ≤ max (max M 0) (5 / 2 + 4) := (le_max_left _ _).trans (le_max_left _ _)
      _ ≤ max (max M 0) (5 / 2 + 4) * (1 + |s.im|) :=
          le_mul_of_one_le_right (by positivity) (by linarith)

/-- S(ξ,η) is continuous in (ξ,η) along any continuous path. -/
theorem continuous_Ssum_comp (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun v => Ssum θ P q (f v) (g v)) := by
  unfold Ssum
  refine continuous_finsetSum _ fun h hh => continuous_finsetSum _ fun k hk => ?_
  have hh0' : (h : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hh).1; exact_mod_cast (show h ≠ 0 by omega)
  have hk0' : (k : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hk).1; exact_mod_cast (show k ≠ 0 by omega)
  have hg0 : ((Nat.gcd h k : ℕ) : ℂ) ≠ 0 := by
    have := Nat.gcd_pos_of_pos_left k (Finset.mem_Icc.1 hh).1
    exact_mod_cast this.ne'
  refine Continuous.div (continuous_const.mul (((continuous_const.add hf).add hg).const_cpow
    (Or.inl hg0))) ((((continuous_const.add hf).const_cpow (Or.inl hh0')).mul
      ((continuous_const.add hg).const_cpow (Or.inl hk0')))) fun v => ?_
  exact mul_ne_zero (by rw [cpow_def_of_ne_zero hh0']; exact Complex.exp_ne_zero _)
    (by rw [cpow_def_of_ne_zero hk0']; exact Complex.exp_ne_zero _)

/-- The integrand of D_κ is continuous on Re u = −1/4 (‖α‖, ‖β‖ ≤ 1/8). -/
theorem continuous_Dker_line (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    Continuous (fun v : ℝ => Dker θ P q κ α β t (((-1 / 4 : ℝ) : ℂ) + v * I)) := by
  have hu : Continuous (fun v : ℝ => ((-1 / 4 : ℝ) : ℂ) + v * I) := by fun_prop
  have hre : ∀ v : ℝ, (((-1 / 4 : ℝ) : ℂ) + v * I).re = -1 / 4 := by intro v; simp
  have hαr := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβr := abs_le.mp (abs_re_le_of_norm_le hβ)
  unfold Dker
  refine Continuous.div ?_ hu fun v h0 => by
    have := congrArg Complex.re h0; rw [hre] at this; simp at this
  refine Continuous.mul (Continuous.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_) ?_) ?_
  · refine continuous_iff_continuousAt.2 fun v => ?_
    exact ((differentiableAt_gK κ hα hβ t (by rw [hre]; norm_num)).continuousAt).comp
      hu.continuousAt
  · unfold Gfun; fun_prop
  · have hq0 : ((q : ℂ) / Real.pi) ≠ 0 ∨ True := Or.inr trivial
    by_cases hq : (q : ℂ) / Real.pi = 0
    · rw [hq]
      exact continuous_iff_continuousAt.2 fun v => by
        have hne : (((-1 / 4 : ℝ) : ℂ) + v * I) ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; rw [hre] at this; simp at this
        exact ContinuousAt.comp (g := fun u : ℂ => (0 : ℂ) ^ u) (continuousAt_const_cpow' hne)
          hu.continuousAt
    · exact hu.const_cpow (Or.inl hq)
  · refine continuous_iff_continuousAt.2 fun v => ?_
    have hne : 1 + α + β + 2 * (((-1 / 4 : ℝ) : ℂ) + v * I) ≠ 1 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hc : Continuous (fun v : ℝ => 1 + α + β + 2 * (((-1 / 4 : ℝ) : ℂ) + v * I)) := by
      fun_prop
    exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
      hc.continuousAt
  · exact continuous_Ssum_comp θ P q (continuous_const.add hu) (continuous_const.add hu)

/-- **The remaining integrals of the proof of Theorem thm:twisted** (lines 1719-1725), under
    `ZetaRHBounds` (through Lemma lem:Ssum(b)): for θ > 0, P(0) = 0, C₀ and ε > 0 there is
    K = K(θ, P, C₀, ε) such that for all q ≥ 2 with L ≥ 8C₀, κ ≤ 1, ‖α‖, ‖β‖ ≤ C₀/L and real
    t, the integrand of D_κ is integrable on Re u = −1/4 and
    |(2πi)^{−1}∫_{(−1/4)} g_κ(u;α,β,t)G(u)(q/π)^u ζ(1+α+β+2u)S(β+u,α+u) du/u|
      ≤ K q^{−1/4} y^ε.
    (The integral of D*_κ is the instance (α,β) ↦ (−β,−α).) -/
theorem remaining_integral_bound (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ q : ℕ, 2 ≤ q → 8 * C₀ ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 → ∀ α β : ℂ,
      ‖α‖ ≤ C₀ / Lq q → ‖β‖ ≤ C₀ / Lq q → ∀ t : ℝ,
        Integrable (fun v : ℝ => Dker θ P q κ α β t (((-1 / 4 : ℝ) : ℂ) + v * I)) ∧
        ‖lineInt (Dker θ P q κ α β t) (-1 / 4)‖ ≤ K * (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε := by
  set ε' : ℝ := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨Ks, hKs⟩ := lemSsum_b hZ hθ hP0 C₀ hε'0
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_gK_le (-1 / 4) (-1 / 4) (by norm_num) le_rfl
  obtain ⟨Cζ, hCζ0, hCζ⟩ := exists_norm_zeta_strip_le
  set Ks' : ℝ := max Ks 0
  set K0 : ℝ := Cg * Real.exp (1 / 16) * Real.pi ^ (1 / 4 : ℝ) * (2 * Cζ) * (2 * Ks') * 4 *
    Real.exp ((3 : ℕ) ^ 2 / 2) with hK0
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  refine ⟨(2 * Real.pi)⁻¹ * (K0 * Real.sqrt (2 * Real.pi)),
    fun q hq hL8 κ hκ α β hα hβ t => ?_⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hy1 : 1 < ylen θ q := Real.one_lt_rpow hq1 hθ
  have hL : 0 < Lq q := Real.log_pos hq1
  have hCL : C₀ / Lq q ≤ 1 / 8 := by rw [div_le_iff₀ hL]; linarith
  have hα8 : ‖α‖ ≤ 1 / 8 := hα.trans hCL
  have hβ8 : ‖β‖ ≤ 1 / 8 := hβ.trans hCL
  have hαr := abs_le.mp (abs_re_le_of_norm_le hα8)
  have hβr := abs_le.mp (abs_re_le_of_norm_le hβ8)
  have hαi := abs_le.mp (abs_im_le_norm α |>.trans hα8)
  have hβi := abs_le.mp (abs_im_le_norm β |>.trans hβ8)
  -- the pointwise bound
  have hpt : ∀ v : ℝ, ‖Dker θ P q κ α β t (((-1 / 4 : ℝ) : ℂ) + v * I)‖
      ≤ K0 * (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε * Real.exp (-(1 / 2) * v ^ 2) := by
    intro v
    set u : ℂ := ((-1 / 4 : ℝ) : ℂ) + v * I with hu
    have hure : u.re = -1 / 4 := by simp [hu]
    have huim : u.im = v := by simp [hu]
    -- g_κ
    have hg : ‖gK κ α β t u‖ ≤ Cg * (1 + |v|) := by
      have h := hCg κ hκ α β hα8 hβ8 t u (by rw [hure]) (by rw [hure])
      rw [hure, huim] at h
      have h1 : (1 + |t| + |v|) ^ (-1 / 4 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t, abs_nonneg v])
          (by norm_num)
      calc ‖gK κ α β t u‖ ≤ Cg * (1 + |t| + |v|) ^ (-1 / 4 : ℝ) * (1 + |v|) := h
        _ ≤ Cg * 1 * (1 + |v|) := by gcongr
        _ = Cg * (1 + |v|) := by ring
    -- G
    have hG : ‖Gfun u‖ = Real.exp (1 / 16) * Real.exp (-v ^ 2) := by
      rw [norm_Gfun, hure, huim, ← Real.exp_add]; congr 1; ring
    -- (q/π)^u
    have hQ : ‖((q : ℂ) / Real.pi) ^ u‖ ≤ Real.pi ^ (1 / 4 : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hb : ((q : ℂ) / Real.pi) = (((q : ℝ) / Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hq0 Real.pi_pos), hure,
        Real.div_rpow hq0.le Real.pi_pos.le]
      rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, Real.rpow_neg Real.pi_pos.le, div_inv_eq_mul,
        mul_comm]
    -- ζ
    have hZt : ‖riemannZeta (1 + α + β + 2 * u)‖ ≤ 2 * Cζ * (1 + |v|) := by
      have hsre : (1 + α + β + 2 * u).re = 1 / 2 + α.re + β.re := by simp [hu]; ring
      have hsim : (1 + α + β + 2 * u).im = α.im + β.im + 2 * v := by simp [hu]
      have h := hCζ (1 + α + β + 2 * u) (by rw [hsre]; linarith) (by rw [hsre]; linarith)
      rw [hsim] at h
      have : |α.im + β.im + 2 * v| ≤ 1 / 4 + 2 * |v| := by
        have := abs_add_le (α.im + β.im) (2 * v)
        have h2 := abs_add_le α.im β.im
        rw [abs_mul, abs_two] at this
        have : |α.im| ≤ 1 / 8 := abs_le.2 hαi
        have : |β.im| ≤ 1 / 8 := abs_le.2 hβi
        linarith
      calc ‖riemannZeta (1 + α + β + 2 * u)‖ ≤ Cζ * (1 + |α.im + β.im + 2 * v|) := h
        _ ≤ Cζ * (2 * (1 + |v|)) := by gcongr; linarith [abs_nonneg v]
        _ = 2 * Cζ * (1 + |v|) := by ring
    -- S
    have hS : ‖Ssum θ P q (β + u) (α + u)‖ ≤ Ks' * ylen θ q ^ ε * (2 * (1 + |v|)) := by
      have hβ' := abs_le.mp (abs_re_le_of_norm_le hβ)
      have hα' := abs_le.mp (abs_re_le_of_norm_le hα)
      have h := hKs q hq (β + u) (α + u) (by simp [hu]; linarith) (by simp [hu]; linarith)
      have him1 : |(β + u).im| ≤ 1 / 8 + |v| := by
        simp [hu]; have := abs_add_le β.im v; have : |β.im| ≤ 1 / 8 := abs_le.2 hβi; linarith
      have him2 : |(α + u).im| ≤ 1 / 8 + |v| := by
        simp [hu]; have := abs_add_le α.im v; have : |α.im| ≤ 1 / 8 := abs_le.2 hαi; linarith
      have hbase : 1 + |(β + u).im| + |(α + u).im| ≤ 2 * (1 + |v|) := by linarith
      have hb1 : 1 ≤ 1 + |(β + u).im| + |(α + u).im| := by
        linarith [abs_nonneg (β + u).im, abs_nonneg (α + u).im]
      have hpow : (1 + |(β + u).im| + |(α + u).im|) ^ ε' ≤ 2 * (1 + |v|) := by
        calc (1 + |(β + u).im| + |(α + u).im|) ^ ε'
            ≤ (1 + |(β + u).im| + |(α + u).im|) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hb1 hε'1
          _ ≤ 2 * (1 + |v|) := by rw [Real.rpow_one]; exact hbase
      have hyε : ylen θ q ^ ε' ≤ ylen θ q ^ ε := Real.rpow_le_rpow_of_exponent_le hy1.le hε'ε
      calc ‖Ssum θ P q (β + u) (α + u)‖
          ≤ Ks * ylen θ q ^ ε' * (1 + |(β + u).im| + |(α + u).im|) ^ ε' := h
        _ ≤ Ks' * ylen θ q ^ ε' * (1 + |(β + u).im| + |(α + u).im|) ^ ε' := by
            gcongr; exact le_max_left _ _
        _ ≤ Ks' * ylen θ q ^ ε * (2 * (1 + |v|)) := by
            have : 0 ≤ Ks' := le_max_right _ _
            gcongr
    -- 1/u
    have hU : ‖u‖⁻¹ ≤ 4 := by
      have : 1 / 4 ≤ ‖u‖ := by
        have := Complex.abs_re_le_norm u
        rw [hure] at this; norm_num at this; linarith
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hgauss := one_add_abs_rpow_mul_gauss_le (c := 3) (N := 3) (by norm_num) v
    rw [show ((1 + |v|) ^ (3 : ℝ)) = (1 + |v|) ^ (3 : ℕ) by norm_cast] at hgauss
    unfold Dker
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, hG, div_eq_mul_inv]
    have hKs' : 0 ≤ Ks' := le_max_right _ _
    have hyε0 : 0 ≤ ylen θ q ^ ε := by positivity
    calc ‖gK κ α β t u‖ * (Real.exp (1 / 16) * Real.exp (-v ^ 2)) *
          ‖((q : ℂ) / Real.pi) ^ u‖ * ‖riemannZeta (1 + α + β + 2 * u)‖ *
          ‖Ssum θ P q (β + u) (α + u)‖ * ‖u‖⁻¹
        ≤ (Cg * (1 + |v|)) * (Real.exp (1 / 16) * Real.exp (-v ^ 2)) *
          (Real.pi ^ (1 / 4 : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ))) * (2 * Cζ * (1 + |v|)) *
          (Ks' * ylen θ q ^ ε * (2 * (1 + |v|))) * 4 := by gcongr
      _ = (Cg * Real.exp (1 / 16) * Real.pi ^ (1 / 4 : ℝ) * (2 * Cζ) * (2 * Ks') * 4) *
          (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε * ((1 + |v|) ^ 3 * Real.exp (-v ^ 2)) := by
          ring
      _ ≤ (Cg * Real.exp (1 / 16) * Real.pi ^ (1 / 4 : ℝ) * (2 * Cζ) * (2 * Ks') * 4) *
          (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε *
          (Real.exp (((3 : ℕ) : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2)) := by gcongr
      _ = K0 * (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε * Real.exp (-(1 / 2) * v ^ 2) := by
          rw [hK0]; push_cast; ring
  refine ⟨?_, ?_⟩
  · refine (integrable_gauss_half (K0 * (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε)).mono'
      (continuous_Dker_line θ P q κ hα8 hβ8 t).aestronglyMeasurable
      (Eventually.of_forall hpt)
  · have h := norm_lineInt_le_of_gauss (f := Dker θ P q κ α β t) (c := -1 / 4)
      (K := K0 * (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε) (by
        intro v; have := hpt v; push_cast at this ⊢; exact this)
    calc ‖lineInt (Dker θ P q κ α β t) (-1 / 4)‖
        ≤ (2 * Real.pi)⁻¹ * (K0 * (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε *
            Real.sqrt (2 * Real.pi)) := h
      _ = (2 * Real.pi)⁻¹ * (K0 * Real.sqrt (2 * Real.pi)) * (q : ℝ) ^ (-(1 / 4 : ℝ)) *
            ylen θ q ^ ε := by ring

end ZetaGap.Paper1
