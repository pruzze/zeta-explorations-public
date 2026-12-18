/-
  ZetaGap/Paper1/S5DShift.lean -- the shift of D_κ and D*_κ to Re u = −1/4 in the proof of
  Theorem thm:twisted (lines 1709-1716 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`;
  milestone M5c):

      Let α+β ≠ 0 and move both integrals to Re u = −1/4. The residues at u = 0 give 𝓜_κ.
      The poles of ζ at u₀ = −(α+β)/2 (in D_κ) and u₁ = (α+β)/2 (in D*_κ) have residues
      ∓(α+β)^{−1} g(u_j)G(u_j)(q/π)^{u_j} S((β−α)/2,(α−β)/2), ...; the residue in D_κ and
      𝒳_κ times the residue in D*_κ cancel.

  Here D_κ = (2πi)^{−1}∫_{(1)} Dker(u) du (`Dker`, S5Remaining.lean), D*_κ the same with
  (α,β) ↦ (−β,−α), and 𝓜_κ(α,β,t) = ζ(1+α+β)S(β,α) + 𝒳_κ ζ(1−α−β)S(−α,−β) (lines 1643-1647,
  for α+β ≠ 0). Result (`DK_add_XK_DKstar`): for α+β ≠ 0,
      D_κ + 𝒳_κ D*_κ = 𝓜_κ + R_κ,
  R_κ the sum of the two integrals on Re u = −1/4 (bounded by `remaining_integral_bound`).

  The pole of ζ is handled through Z(s) := (s−1)ζ(s), an entire function (`Zfun`, value 1
  at s = 1; Mathlib's `riemannZeta 1` is a junk value and is never used): on the lines,
  Dker(u) = Φ(u)/(u(u−u₀)) = u₀^{−1}(Φ(u)/(u−u₀) − Φ(u)/u) with Φ holomorphic, and each
  term is shifted across its simple pole by M5a's `lineInt_shift_simple_pole`.
-/
import ZetaGap.Paper1.S5Remaining
import ZetaGap.Paper1.S5AFE
import ZetaGap.Paper1.S5XBound

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## The entire function Z(s) = (s − 1)ζ(s) -/

/-- Z(s) := (s−1)ζ(s) for s ≠ 1, Z(1) := 1 (the residue of ζ at 1). -/
noncomputable def Zfun : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem Zfun_of_ne_one {s : ℂ} (hs : s ≠ 1) : Zfun s = (s - 1) * riemannZeta s := by
  unfold Zfun; rw [Function.update_of_ne hs]

theorem Zfun_one : Zfun 1 = 1 := by
  unfold Zfun; rw [Function.update_self]

/-- Z is entire (removable singularity at s = 1, from `riemannZeta_residue_one`). -/
theorem differentiable_Zfun : Differentiable ℂ Zfun := by
  intro s
  by_cases hs : s = 1
  · subst hs
    set f : ℂ → ℂ := fun s => (s - 1) * riemannZeta s with hf
    have hlim : Tendsto f (𝓝[≠] 1) (𝓝 1) := riemannZeta_residue_one
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hlim.norm.eventually (gt_mem_nhds (by norm_num :
        ‖(1 : ℂ)‖ < 2))))
    have hd : DifferentiableOn ℂ f (Metric.ball 1 r \ {1}) := by
      intro s hs'
      exact ((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hs'.2)).differentiableWithinAt
    have hb : BddAbove (norm ∘ f '' (Metric.ball 1 r \ {1})) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨s, hs', rfl⟩
      exact (hball (Metric.mem_ball.1 hs'.1) hs'.2).le
    have hD := Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds 1 hr) hd hb
    rw [hlim.limUnder_eq] at hD
    exact hD.differentiableAt (Metric.ball_mem_nhds 1 hr)
  · have hev : (fun s => (s - 1) * riemannZeta s) =ᶠ[𝓝 s] Zfun := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs] with w hw
      exact (Zfun_of_ne_one hw).symm
    exact ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq hev.symm

/-- |Z(s)| ≤ C(1+|Im s|)² on 1/4 ≤ Re s ≤ 13/4. -/
theorem exists_norm_Zfun_strip_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 13 / 4 →
      ‖Zfun s‖ ≤ C * (1 + |s.im|) ^ 2 := by
  set Kset : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) ''
    (Icc (1 / 4 : ℝ) (13 / 4) ×ˢ Icc (-1 : ℝ) 1) with hKset
  have hK : IsCompact Kset :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn differentiable_Zfun.continuous.continuousOn
  refine ⟨max (max M 0) 15, by positivity, fun s hs1 hs2 => ?_⟩
  have hpos : 0 ≤ |s.im| := abs_nonneg _
  have hsq : 1 ≤ (1 + |s.im|) ^ 2 := by nlinarith
  rcases le_or_gt 1 |s.im| with him | him
  · have hs1' : s ≠ 1 := by intro h; rw [h] at him; simp at him; linarith
    have h := Zeta23.RvM.riemannZeta_linear_growth (δ := 1 / 4) (by norm_num) hs1 him
    norm_num at h
    rw [Zfun_of_ne_one hs1', norm_mul]
    have hn : ‖s - 1‖ ≤ 9 / 4 + |s.im| := by
      have := Complex.norm_le_abs_re_add_abs_im (s - 1)
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at this
      have : |s.re - 1| ≤ 9 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    calc ‖s - 1‖ * ‖riemannZeta s‖ ≤ (9 / 4 + |s.im|) * (13 / 2 * |s.im|) := by
          gcongr
      _ ≤ 15 * (1 + |s.im|) ^ 2 := by nlinarith
      _ ≤ max (max M 0) 15 * (1 + |s.im|) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hmem : s ∈ Kset := by
      refine ⟨(s.re, s.im), ⟨⟨hs1, hs2⟩, ?_⟩, ?_⟩
      · exact ⟨by linarith [neg_abs_le s.im], by linarith [le_abs_self s.im]⟩
      · simp [Complex.re_add_im]
    calc ‖Zfun s‖ ≤ M := hM s hmem
      _ ≤ max (max M 0) 15 := (le_max_left _ _).trans (le_max_left _ _)
      _ ≤ max (max M 0) 15 * (1 + |s.im|) ^ 2 := le_mul_of_one_le_right (by positivity) hsq

/-! ## S is entire in its arguments -/

theorem differentiable_Ssum_comp (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun u => Ssum θ P q (f u) (g u)) := by
  unfold Ssum
  intro u
  refine DifferentiableAt.fun_sum fun h hh => DifferentiableAt.fun_sum fun k hk => ?_
  have hh0' : (h : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hh).1; exact_mod_cast (show h ≠ 0 by omega)
  have hk0' : (k : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hk).1; exact_mod_cast (show k ≠ 0 by omega)
  have hg0 : ((Nat.gcd h k : ℕ) : ℂ) ≠ 0 := by
    have := Nat.gcd_pos_of_pos_left k (Finset.mem_Icc.1 hh).1
    exact_mod_cast this.ne'
  refine DifferentiableAt.div ((((differentiableAt_const _).add (hf u)).add (hg u)).const_cpow
    (Or.inl hg0) |>.const_mul _)
    ((((differentiableAt_const _).add (hf u)).const_cpow (Or.inl hh0')).mul
      (((differentiableAt_const _).add (hg u)).const_cpow (Or.inl hk0'))) ?_
  exact mul_ne_zero (by rw [cpow_def_of_ne_zero hh0']; exact Complex.exp_ne_zero _)
    (by rw [cpow_def_of_ne_zero hk0']; exact Complex.exp_ne_zero _)

/-! ## The holomorphic numerator Φ of D_κ -/

/-- Φ(u) := g_κ(u;α,β,t) G(u) (q/π)^u S(β+u,α+u) Z(1+α+β+2u)/2, so that
    Dker(u) = Φ(u)/(u(u−u₀)) with u₀ = −(α+β)/2. -/
noncomputable def DPhi (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) (u : ℂ) : ℂ :=
  gK κ α β t u * Gfun u * ((q : ℂ) / Real.pi) ^ u * Ssum θ P q (β + u) (α + u) *
    Zfun (1 + α + β + 2 * u) / 2

theorem differentiableOn_DPhi (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} (hq : 1 ≤ q) (κ : ℕ)
    {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    DifferentiableOn ℂ (DPhi θ P q κ α β t) {u : ℂ | -3 / 8 < u.re} := by
  intro u hu
  have hq0 : ((q : ℂ) / Real.pi) ≠ 0 := by
    have : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    exact div_ne_zero this (by exact_mod_cast Real.pi_ne_zero)
  have hS := differentiable_Ssum_comp θ P q (f := fun u => β + u) (g := fun u => α + u)
    (by fun_prop) (by fun_prop)
  have hZ : Differentiable ℂ (fun u : ℂ => Zfun (1 + α + β + 2 * u)) :=
    differentiable_Zfun.comp (by fun_prop)
  unfold DPhi
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.div_const (DifferentiableAt.mul (DifferentiableAt.mul
    (DifferentiableAt.mul (DifferentiableAt.mul (differentiableAt_gK κ hα hβ t hu) ?_) ?_)
    (hS u)) (hZ u)) _
  · unfold Gfun; fun_prop
  · exact differentiableAt_id.const_cpow (Or.inl hq0)

/-- A Gaussian majorant for Φ on the strip −1/4 ≤ Re u ≤ 1 (the constant may depend on all
    parameters; it is used only for the line shifts). -/
theorem exists_DPhi_majorant (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {C₀ : ℝ} {q : ℕ} (hq : 2 ≤ q) (hL8 : 8 * C₀ ≤ Lq q) {κ : ℕ}
    (hκ : κ ≤ 1) {α β : ℂ} (hα : ‖α‖ ≤ C₀ / Lq q) (hβ : ‖β‖ ≤ C₀ / Lq q) (t : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x v : ℝ, -1 / 4 ≤ x → x ≤ 1 →
      ‖DPhi θ P q κ α β t ((x : ℂ) + v * I)‖ ≤ K * Real.exp (-(1 / 2) * v ^ 2) := by
  obtain ⟨Ks, hKs⟩ := lemSsum_b hZ hθ hP0 C₀ one_pos
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_gK_le (-1 / 4) 1 (by norm_num) (by norm_num)
  obtain ⟨CZ, hCZ0, hCZ⟩ := exists_norm_Zfun_strip_le
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hy1 : 1 < ylen θ q := Real.one_lt_rpow hq1 hθ
  have hL : 0 < Lq q := Real.log_pos hq1
  have hCL : C₀ / Lq q ≤ 1 / 8 := by rw [div_le_iff₀ hL]; linarith
  have hα8 : ‖α‖ ≤ 1 / 8 := hα.trans hCL
  have hβ8 : ‖β‖ ≤ 1 / 8 := hβ.trans hCL
  have hαr := abs_le.mp (abs_re_le_of_norm_le hα8)
  have hβr := abs_le.mp (abs_re_le_of_norm_le hβ8)
  have hαi : |α.im| ≤ 1 / 8 := (abs_im_le_norm α).trans hα8
  have hβi : |β.im| ≤ 1 / 8 := (abs_im_le_norm β).trans hβ8
  have hα' := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβ' := abs_le.mp (abs_re_le_of_norm_le hβ)
  set b : ℝ := (q : ℝ) / Real.pi with hb
  have hb0 : 0 < b := div_pos hq0 Real.pi_pos
  set Ks' : ℝ := max Ks 0
  set Kc : ℝ := Cg * (1 + |t|) * Real.exp 1 * (b + b ^ (-(1 / 4 : ℝ))) *
    (Ks' * ylen θ q * 2) * (4 * CZ) / 2 with hKc
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  refine ⟨Kc * Real.exp ((5 : ℕ) ^ 2 / 2), by positivity, fun x v hx1 hx2 => ?_⟩
  set u : ℂ := (x : ℂ) + v * I with hu
  have hure : u.re = x := by simp [hu]
  have huim : u.im = v := by simp [hu]
  have hv0 : 0 ≤ |v| := abs_nonneg v
  -- g_κ
  have hg : ‖gK κ α β t u‖ ≤ Cg * (1 + |t|) * (1 + |v|) ^ 2 := by
    have h := hCg κ hκ α β hα8 hβ8 t u (by rw [hure]; exact hx1) (by rw [hure]; exact hx2)
    rw [hure, huim] at h
    have h1 : (1 + |t| + |v|) ^ x ≤ (1 + |t|) * (1 + |v|) := by
      calc (1 + |t| + |v|) ^ x ≤ (1 + |t| + |v|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hx2
        _ ≤ (1 + |t|) * (1 + |v|) := by
            rw [Real.rpow_one]; nlinarith [abs_nonneg t]
    calc ‖gK κ α β t u‖ ≤ Cg * (1 + |t| + |v|) ^ x * (1 + |v|) := h
      _ ≤ Cg * ((1 + |t|) * (1 + |v|)) * (1 + |v|) := by gcongr
      _ = Cg * (1 + |t|) * (1 + |v|) ^ 2 := by ring
  -- G
  have hG : ‖Gfun u‖ ≤ Real.exp 1 * Real.exp (-v ^ 2) := by
    rw [norm_Gfun, hure, huim, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  -- (q/π)^u
  have hQ : ‖((q : ℂ) / Real.pi) ^ u‖ ≤ b + b ^ (-(1 / 4 : ℝ)) := by
    have hb' : ((q : ℂ) / Real.pi) = ((b : ℝ) : ℂ) := by rw [hb]; push_cast; ring
    rw [hb', Complex.norm_cpow_eq_rpow_re_of_pos hb0, hure]
    have hb1 : 0 ≤ b ^ (-(1 / 4 : ℝ)) := by positivity
    rcases le_or_gt 1 b with h1 | h1
    · have : b ^ x ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hx2
      rw [Real.rpow_one] at this; linarith
    · have : b ^ x ≤ b ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hb0 h1.le (by linarith)
      linarith
  -- S
  have hS : ‖Ssum θ P q (β + u) (α + u)‖ ≤ Ks' * ylen θ q * 2 * (1 + |v|) := by
    have h := hKs q hq (β + u) (α + u) (by simp [hu]; linarith) (by simp [hu]; linarith)
    have him1 : |(β + u).im| ≤ 1 / 8 + |v| := by
      simp only [add_im, huim]; have := abs_add_le β.im v; linarith
    have him2 : |(α + u).im| ≤ 1 / 8 + |v| := by
      simp only [add_im, huim]; have := abs_add_le α.im v; linarith
    rw [Real.rpow_one, Real.rpow_one] at h
    calc ‖Ssum θ P q (β + u) (α + u)‖
        ≤ Ks * ylen θ q * (1 + |(β + u).im| + |(α + u).im|) := h
      _ ≤ Ks' * ylen θ q * (1 + |(β + u).im| + |(α + u).im|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (by positivity)) (by positivity)
      _ ≤ Ks' * ylen θ q * (2 * (1 + |v|)) := by
          have : 0 ≤ Ks' := le_max_right _ _
          gcongr; linarith
      _ = Ks' * ylen θ q * 2 * (1 + |v|) := by ring
  -- Z
  have hZt : ‖Zfun (1 + α + β + 2 * u)‖ ≤ 4 * CZ * (1 + |v|) ^ 2 := by
    have hsre : (1 + α + β + 2 * u).re = 1 + α.re + β.re + 2 * x := by simp [hu]
    have hsim : (1 + α + β + 2 * u).im = α.im + β.im + 2 * v := by simp [hu]
    have h := hCZ (1 + α + β + 2 * u) (by rw [hsre]; linarith) (by rw [hsre]; linarith)
    rw [hsim] at h
    have h2 : |α.im + β.im + 2 * v| ≤ 1 / 4 + 2 * |v| := by
      have := abs_add_le (α.im + β.im) (2 * v)
      have := abs_add_le α.im β.im
      rw [abs_mul, abs_two] at *
      linarith
    calc ‖Zfun (1 + α + β + 2 * u)‖ ≤ CZ * (1 + |α.im + β.im + 2 * v|) ^ 2 := h
      _ ≤ CZ * (2 * (1 + |v|)) ^ 2 := by gcongr; linarith
      _ = 4 * CZ * (1 + |v|) ^ 2 := by ring
  have hgauss := one_add_abs_rpow_mul_gauss_le (c := 5) (N := 5) (by norm_num) v
  rw [show ((1 + |v|) ^ (5 : ℝ)) = (1 + |v|) ^ (5 : ℕ) by norm_cast] at hgauss
  unfold DPhi
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two]
  have hKs' : 0 ≤ Ks' := le_max_right _ _
  calc ‖gK κ α β t u‖ * ‖Gfun u‖ * ‖((q : ℂ) / Real.pi) ^ u‖ *
        ‖Ssum θ P q (β + u) (α + u)‖ * ‖Zfun (1 + α + β + 2 * u)‖ / 2
      ≤ (Cg * (1 + |t|) * (1 + |v|) ^ 2) * (Real.exp 1 * Real.exp (-v ^ 2)) *
        (b + b ^ (-(1 / 4 : ℝ))) * (Ks' * ylen θ q * 2 * (1 + |v|)) *
        (4 * CZ * (1 + |v|) ^ 2) / 2 := by gcongr
    _ = Kc * ((1 + |v|) ^ 5 * Real.exp (-v ^ 2)) := by rw [hKc]; ring
    _ ≤ Kc * (Real.exp (((5 : ℕ) : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2)) := by gcongr
    _ = Kc * Real.exp ((5 : ℕ) ^ 2 / 2) * Real.exp (-(1 / 2) * v ^ 2) := by push_cast; ring

/-! ## The shift of D_κ -/

/-- Linearity of `lineInt` for a pointwise identity h = k(f − g) on the line. -/
theorem lineInt_eq_mul_sub {f g h : ℂ → ℂ} {c : ℝ} (k : ℂ)
    (hf : Integrable (fun t : ℝ => f ((c : ℂ) + t * I)))
    (hg : Integrable (fun t : ℝ => g ((c : ℂ) + t * I)))
    (hpt : ∀ t : ℝ, h ((c : ℂ) + t * I) = k * (f ((c : ℂ) + t * I) - g ((c : ℂ) + t * I))) :
    lineInt h c = k * (lineInt f c - lineInt g c) := by
  unfold lineInt
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub hf hg]
  ring

/-- On a line Re u = c whose distance to Re p is at least 1/8, Φ(u)/(u − p) is integrable. -/
theorem integrable_DPhi_div (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} (hq : 1 ≤ q) (κ : ℕ)
    {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) {c : ℝ} (hc : -1 / 4 ≤ c)
    (hc1 : c ≤ 1) {p : ℂ} (hcp : 1 / 8 ≤ |c - p.re|) {K : ℝ}
    (hK : ∀ x v : ℝ, -1 / 4 ≤ x → x ≤ 1 →
      ‖DPhi θ P q κ α β t ((x : ℂ) + v * I)‖ ≤ K * Real.exp (-(1 / 2) * v ^ 2)) :
    Integrable (fun v : ℝ => DPhi θ P q κ α β t ((c : ℂ) + v * I) / ((c : ℂ) + v * I - p)) := by
  have hline : Continuous (fun v : ℝ => (c : ℂ) + v * I) := by fun_prop
  have hne : ∀ v : ℝ, (c : ℂ) + v * I - p ≠ 0 := by
    intro v h0
    have := congrArg Complex.re h0
    simp at this
    rw [this, abs_zero] at hcp; norm_num at hcp
  have hcont : Continuous (fun v : ℝ => DPhi θ P q κ α β t ((c : ℂ) + v * I) /
      ((c : ℂ) + v * I - p)) := by
    refine Continuous.div ?_ (hline.sub continuous_const) hne
    exact (differentiableOn_DPhi θ P hq κ hα hβ t).continuousOn.comp_continuous hline
      (fun v => show -3 / 8 < ((c : ℂ) + v * I).re by simp; linarith)
  refine ((integrable_gauss_half K).const_mul 8).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [norm_div]
  have hd : 1 / 8 ≤ ‖(c : ℂ) + v * I - p‖ := by
    refine hcp.trans ?_
    have := Complex.abs_re_le_norm ((c : ℂ) + v * I - p)
    simpa using this
  have hK0 : 0 ≤ K * Real.exp (-(1 / 2) * v ^ 2) := (norm_nonneg _).trans (hK c v hc hc1)
  rw [div_le_iff₀ (by linarith)]
  calc ‖DPhi θ P q κ α β t ((c : ℂ) + v * I)‖ ≤ K * Real.exp (-(1 / 2) * v ^ 2) := hK c v hc hc1
    _ = 8 * (K * Real.exp (-(1 / 2) * v ^ 2)) * (1 / 8) := by ring
    _ ≤ 8 * (K * Real.exp (-(1 / 2) * v ^ 2)) * ‖(c : ℂ) + v * I - p‖ := by gcongr

/-- **The shift of D_κ to Re u = −1/4** (lines 1709-1713): for α+β ≠ 0,
    D_κ = ζ(1+α+β)S(β,α) + Φ(u₀)/u₀ + (2πi)^{−1}∫_{(−1/4)} Dker, u₀ = −(α+β)/2; the second
    term is the residue at the pole u₀ of ζ(1+α+β+2u). -/
theorem DK_shift (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {C₀ : ℝ} {q : ℕ} (hq : 2 ≤ q) (hL8 : 8 * C₀ ≤ Lq q) {κ : ℕ}
    (hκ : κ ≤ 1) {α β : ℂ} (hα : ‖α‖ ≤ C₀ / Lq q) (hβ : ‖β‖ ≤ C₀ / Lq q) (hαβ : α + β ≠ 0)
    (t : ℝ) :
    lineInt (Dker θ P q κ α β t) 1 =
      riemannZeta (1 + α + β) * Ssum θ P q β α +
        DPhi θ P q κ α β t (-(α + β) / 2) / (-(α + β) / 2) +
        lineInt (Dker θ P q κ α β t) (-1 / 4) := by
  obtain ⟨K, hK0, hK⟩ := exists_DPhi_majorant hZ hθ hP0 hq hL8 hκ hα hβ t
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hL : 0 < Lq q := Real.log_pos hq1
  have hCL : C₀ / Lq q ≤ 1 / 8 := by rw [div_le_iff₀ hL]; linarith
  have hα8 : ‖α‖ ≤ 1 / 8 := hα.trans hCL
  have hβ8 : ‖β‖ ≤ 1 / 8 := hβ.trans hCL
  have hαr := abs_le.mp (abs_re_le_of_norm_le hα8)
  have hβr := abs_le.mp (abs_re_le_of_norm_le hβ8)
  have hq1' : 1 ≤ q := by omega
  set u₀ : ℂ := -(α + β) / 2 with hu₀
  have hu₀0 : u₀ ≠ 0 := by
    rw [hu₀]; intro h; apply hαβ; linear_combination -2 * h
  have hu₀re : u₀.re = -(α.re + β.re) / 2 := by simp [hu₀]
  -- the two simple-pole shifts
  have hU : ∀ s : ℂ, -1 / 4 ≤ s.re → s.re ≤ 1 → s ∈ {u : ℂ | -3 / 8 < u.re} :=
    fun s hs _ => show -3 / 8 < s.re by linarith
  have hDiff := differentiableOn_DPhi θ P hq1' κ hα8 hβ8 t
  have hsh0 := lineInt_shift_simple_pole (Φ := DPhi θ P q κ α β t) (a := -1 / 4) (b := 1)
    (p := 0) (by simp; norm_num) (by simp) hDiff hU hK (integrable_gauss_half K)
    (tendsto_gauss_half_atTop K) (tendsto_gauss_half_atBot K)
  have hsh1 := lineInt_shift_simple_pole (Φ := DPhi θ P q κ α β t) (a := -1 / 4) (b := 1)
    (p := u₀) (by rw [hu₀re]; linarith) (by rw [hu₀re]; linarith) hDiff hU hK
    (integrable_gauss_half K) (tendsto_gauss_half_atTop K) (tendsto_gauss_half_atBot K)
  -- the partial-fraction identity on the two lines
  have hpt : ∀ c : ℝ, (c = 1 ∨ c = -1 / 4) → ∀ v : ℝ,
      Dker θ P q κ α β t ((c : ℂ) + v * I) = u₀⁻¹ *
        (DPhi θ P q κ α β t ((c : ℂ) + v * I) / ((c : ℂ) + v * I - u₀) -
          DPhi θ P q κ α β t ((c : ℂ) + v * I) / ((c : ℂ) + v * I - 0)) := by
    intro c hc v
    set u : ℂ := (c : ℂ) + v * I with hu
    have hure : u.re = c := by simp [hu]
    have hu0 : u ≠ 0 := by
      intro h; have := congrArg Complex.re h; rw [hure] at this; simp at this
      rcases hc with hc | hc <;> rw [hc] at this <;> norm_num at this
    have huu₀ : u - u₀ ≠ 0 := by
      intro h; have := congrArg Complex.re h
      simp only [sub_re, zero_re, hure, hu₀re] at this
      rcases hc with hc | hc <;> rw [hc] at this <;> linarith
    have hs1 : 1 + α + β + 2 * u ≠ 1 := by
      intro h; apply huu₀; rw [hu₀]; linear_combination h / 2
    have hζ : riemannZeta (1 + α + β + 2 * u) = Zfun (1 + α + β + 2 * u) / (2 * (u - u₀)) := by
      rw [Zfun_of_ne_one hs1]
      have : (1 + α + β + 2 * u - 1) = 2 * (u - u₀) := by rw [hu₀]; ring
      rw [this]; field_simp
    unfold Dker DPhi
    rw [hζ, sub_zero]
    field_simp
    ring
  -- integrability on the lines
  have hI : ∀ c : ℝ, (c = 1 ∨ c = -1 / 4) → ∀ p : ℂ, (p = 0 ∨ p = u₀) →
      Integrable (fun v : ℝ => DPhi θ P q κ α β t ((c : ℂ) + v * I) /
        ((c : ℂ) + v * I - p)) := by
    intro c hc p hp
    have hc1 : -1 / 4 ≤ c := by rcases hc with rfl | rfl <;> norm_num
    have hc2 : c ≤ 1 := by rcases hc with rfl | rfl <;> norm_num
    refine integrable_DPhi_div θ P hq1' κ hα8 hβ8 t (c := c) hc1 hc2 ?_ hK
    rcases hp with hp | hp <;> rcases hc with hc | hc <;> rw [hp, hc]
    · simp; norm_num [abs_of_pos]
    · simp; norm_num
    · rw [hu₀re, abs_of_pos (by linarith)]; linarith
    · rw [hu₀re, abs_of_neg (by linarith)]; linarith
  have h1 := lineInt_eq_mul_sub (h := Dker θ P q κ α β t) (c := 1)
    (f := fun s => DPhi θ P q κ α β t s / (s - u₀)) (g := fun s => DPhi θ P q κ α β t s / (s - 0))
    u₀⁻¹
    (hI 1 (Or.inl rfl) u₀ (Or.inr rfl)) (hI 1 (Or.inl rfl) 0 (Or.inl rfl)) (hpt 1 (Or.inl rfl))
  have h2 := lineInt_eq_mul_sub (h := Dker θ P q κ α β t) (c := -1 / 4)
    (f := fun s => DPhi θ P q κ α β t s / (s - u₀)) (g := fun s => DPhi θ P q κ α β t s / (s - 0))
    u₀⁻¹
    (hI (-1 / 4) (Or.inr rfl) u₀ (Or.inr rfl)) (hI (-1 / 4) (Or.inr rfl) 0 (Or.inl rfl))
    (hpt (-1 / 4) (Or.inr rfl))
  -- the residue at u = 0
  have hΦ0 : DPhi θ P q κ α β t 0 = Ssum θ P q β α * ((α + β) * riemannZeta (1 + α + β)) / 2 := by
    unfold DPhi
    have hs : 1 + α + β ≠ 1 := by intro h; apply hαβ; linear_combination h
    rw [gK_zero κ hα8 hβ8 t, Gfun_zero, cpow_zero, add_zero, add_zero, mul_zero, add_zero,
      Zfun_of_ne_one hs]
    ring_nf
  have key : lineInt (Dker θ P q κ α β t) 1 - lineInt (Dker θ P q κ α β t) (-1 / 4) =
      u₀⁻¹ * (DPhi θ P q κ α β t u₀ - DPhi θ P q κ α β t 0) := by
    rw [h1, h2, ← hsh1, ← hsh0]
    ring
  have hfin : u₀⁻¹ * (DPhi θ P q κ α β t u₀ - DPhi θ P q κ α β t 0) =
      riemannZeta (1 + α + β) * Ssum θ P q β α + DPhi θ P q κ α β t u₀ / u₀ := by
    rw [hΦ0, hu₀]
    field_simp
    ring
  linear_combination key + hfin

/-! ## D_κ + 𝒳_κ D*_κ = 𝓜_κ + R_κ -/

/-- 𝓜_κ(α,β,t) := ζ(1+α+β)S(β,α) + 𝒳_κ(α,β,t)ζ(1−α−β)S(−α,−β) (lines 1643-1647). The paper
    defines it for α+β ≠ 0 only; at α+β = 0 this Lean expression uses the junk value
    `riemannZeta 1` and is not the paper's (holomorphically extended) 𝓜_κ. -/
noncomputable def Mk (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) : ℂ :=
  riemannZeta (1 + α + β) * Ssum θ P q β α +
    XK κ q α β t * riemannZeta (1 - α - β) * Ssum θ P q (-α) (-β)

/-- 𝒳_κ g_κ(u₁;−β,−α,t) = (q/π)^{−α−β} g_κ(u₀;α,β,t) for u₀ = −(α+β)/2 = −u₁ (line 1712:
    "g(u₀) and g(u₁) have the same numerator"). -/
theorem XK_mul_gK_neg (κ q : ℕ) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    XK κ q α β t * gK κ (-β) (-α) t ((α + β) / 2) =
      ((q : ℂ) / Real.pi) ^ (-α - β) * gK κ α β t (-(α + β) / 2) := by
  have hden := gK_den_ne_zero κ (by rwa [norm_neg] : ‖-β‖ ≤ 1 / 8)
    (by rwa [norm_neg] : ‖-α‖ ≤ 1 / 8) t
  have hden' := gK_den_ne_zero κ hα hβ t
  unfold XK gK
  have e1 : (1 - s2 β t + κ) / 2 = (s1 (-β) t + κ) / 2 := by unfold s1 s2; ring
  have e2 : (1 - s1 α t + κ) / 2 = (s2 (-α) t + κ) / 2 := by unfold s1 s2; ring
  have e3 : (s1 (-β) t + (α + β) / 2 + κ) / 2 = (s1 α t + -(α + β) / 2 + κ) / 2 := by
    unfold s1; ring
  have e4 : (s2 (-α) t + (α + β) / 2 + κ) / 2 = (s2 β t + -(α + β) / 2 + κ) / 2 := by
    unfold s2; ring
  rw [e1, e2, e3, e4]
  generalize Complex.Gamma ((s1 (-β) t + κ) / 2) = A at hden ⊢
  generalize Complex.Gamma ((s2 (-α) t + κ) / 2) = B at hden ⊢
  generalize Complex.Gamma ((s1 α t + κ) / 2) = C at hden' ⊢
  generalize Complex.Gamma ((s2 β t + κ) / 2) = D at hden' ⊢
  have hA : A ≠ 0 := left_ne_zero_of_mul hden
  have hB : B ≠ 0 := right_ne_zero_of_mul hden
  have hC : C ≠ 0 := left_ne_zero_of_mul hden'
  have hD : D ≠ 0 := right_ne_zero_of_mul hden'
  field_simp

/-- **D_κ + 𝒳_κ D*_κ = 𝓜_κ + R_κ** for α+β ≠ 0 (lines 1709-1716): the residues at u = 0 give
    𝓜_κ, the residues at the poles u₀ = −(α+β)/2 of ζ(1+α+β+2u) (in D_κ) and u₁ = (α+β)/2 of
    ζ(1−α−β+2u) (in D*_κ) cancel, and R_κ is the sum of the two integrals on Re u = −1/4.
    D_κ = (2πi)^{−1}∫_{(1)} Dker(α,β), D*_κ = (2πi)^{−1}∫_{(1)} Dker(−β,−α). Hypotheses:
    `ZetaRHBounds` (through the majorant of S on the strip), θ > 0, P(0) = 0, q ≥ 2,
    L ≥ 8C₀, κ ≤ 1, ‖α‖, ‖β‖ ≤ C₀/L, α+β ≠ 0, t real. -/
theorem DK_add_XK_DKstar (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {C₀ : ℝ} {q : ℕ} (hq : 2 ≤ q) (hL8 : 8 * C₀ ≤ Lq q) {κ : ℕ}
    (hκ : κ ≤ 1) {α β : ℂ} (hα : ‖α‖ ≤ C₀ / Lq q) (hβ : ‖β‖ ≤ C₀ / Lq q) (hαβ : α + β ≠ 0)
    (t : ℝ) :
    lineInt (Dker θ P q κ α β t) 1 + XK κ q α β t * lineInt (Dker θ P q κ (-β) (-α) t) 1 =
      Mk θ P q κ α β t +
        (lineInt (Dker θ P q κ α β t) (-1 / 4) +
          XK κ q α β t * lineInt (Dker θ P q κ (-β) (-α) t) (-1 / 4)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hL : 0 < Lq q := Real.log_pos hq1
  have hCL : C₀ / Lq q ≤ 1 / 8 := by rw [div_le_iff₀ hL]; linarith
  have hα8 : ‖α‖ ≤ 1 / 8 := hα.trans hCL
  have hβ8 : ‖β‖ ≤ 1 / 8 := hβ.trans hCL
  have hαβ' : -β + -α ≠ 0 := by intro h; apply hαβ; linear_combination -h
  have h1 := DK_shift hZ hθ hP0 hq hL8 hκ hα hβ hαβ t
  have h2 := DK_shift hZ hθ hP0 hq hL8 hκ (by rwa [norm_neg] : ‖-β‖ ≤ C₀ / Lq q)
    (by rwa [norm_neg] : ‖-α‖ ≤ C₀ / Lq q) hαβ' t
  set u₀ : ℂ := -(α + β) / 2 with hu₀
  have hu₀0 : u₀ ≠ 0 := by rw [hu₀]; intro h; apply hαβ; linear_combination -2 * h
  have hu₁ : -(-β + -α) / 2 = -u₀ := by rw [hu₀]; ring
  rw [hu₁] at h2
  have hz2 : 1 + -β + -α = 1 - α - β := by ring
  rw [hz2] at h2
  -- the cancellation of the residues at u₀ and u₁ = −u₀
  have hcancel : XK κ q α β t * DPhi θ P q κ (-β) (-α) t (-u₀) = DPhi θ P q κ α β t u₀ := by
    have hQ : ((q : ℂ) / Real.pi) ≠ 0 := by
      have : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      exact div_ne_zero this (by exact_mod_cast Real.pi_ne_zero)
    have hX := XK_mul_gK_neg κ q hα8 hβ8 t
    have hm : -u₀ = (α + β) / 2 := by rw [hu₀]; ring
    have hZ1 : 1 + -β + -α + 2 * ((α + β) / 2) = 1 := by ring
    have hZ2 : 1 + α + β + 2 * u₀ = 1 := by rw [hu₀]; ring
    have hS1 : -α + (α + β) / 2 = β + u₀ := by rw [hu₀]; ring
    have hS2 : -β + (α + β) / 2 = α + u₀ := by rw [hu₀]; ring
    have hG : Gfun ((α + β) / 2) = Gfun u₀ := by
      rw [hu₀, ← Gfun_neg]; congr 1; ring
    have hcp : ((q : ℂ) / Real.pi) ^ (-α - β) * ((q : ℂ) / Real.pi) ^ ((α + β) / 2) =
        ((q : ℂ) / Real.pi) ^ u₀ := by
      rw [← Complex.cpow_add _ _ hQ, hu₀]; ring_nf
    have hgu : gK κ α β t (-(α + β) / 2) = gK κ α β t u₀ := by rw [hu₀]
    rw [hm]
    unfold DPhi
    rw [hZ1, hZ2, hS1, hS2, hG]
    calc XK κ q α β t * (gK κ (-β) (-α) t ((α + β) / 2) * Gfun u₀ *
          ((q : ℂ) / Real.pi) ^ ((α + β) / 2) * Ssum θ P q (β + u₀) (α + u₀) * Zfun 1 / 2)
        = (XK κ q α β t * gK κ (-β) (-α) t ((α + β) / 2)) * Gfun u₀ *
          ((q : ℂ) / Real.pi) ^ ((α + β) / 2) * Ssum θ P q (β + u₀) (α + u₀) * Zfun 1 / 2 := by
          ring
      _ = gK κ α β t u₀ * Gfun u₀ *
          (((q : ℂ) / Real.pi) ^ (-α - β) * ((q : ℂ) / Real.pi) ^ ((α + β) / 2)) *
          Ssum θ P q (β + u₀) (α + u₀) * Zfun 1 / 2 := by rw [hX, hgu]; ring
      _ = gK κ α β t u₀ * Gfun u₀ * ((q : ℂ) / Real.pi) ^ u₀ *
          Ssum θ P q (β + u₀) (α + u₀) * Zfun 1 / 2 := by rw [hcp]
  have hres : DPhi θ P q κ α β t u₀ / u₀ +
      XK κ q α β t * (DPhi θ P q κ (-β) (-α) t (-u₀) / -u₀) = 0 := by
    rw [mul_div_assoc', hcancel, div_neg]
    ring
  rw [h1, h2]
  unfold Mk
  linear_combination hres

/-- **D_κ + 𝒳_κ D*_κ = 𝓜_κ + O(q^{−1/4} y^ε)** for α+β ≠ 0 and |t| ≤ q (lines 1709-1724,
    before the factor (q−1)/2): under `ZetaRHBounds`, for θ > 0, P(0) = 0, C₀ and ε > 0 there
    is K = K(θ, P, C₀, ε) with
    |D_κ + 𝒳_κ D*_κ − 𝓜_κ| ≤ K q^{−1/4} y^ε
    for q ≥ 3 with L ≥ 8C₀, κ ≤ 1, ‖α‖, ‖β‖ ≤ C₀/L, α+β ≠ 0 and |t| ≤ q. -/
theorem DK_add_XK_DKstar_sub_Mk_le (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) (C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ q : ℕ, 3 ≤ q → 8 * C₀ ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 → ∀ α β : ℂ,
      ‖α‖ ≤ C₀ / Lq q → ‖β‖ ≤ C₀ / Lq q → α + β ≠ 0 → ∀ t : ℝ, |t| ≤ q →
        ‖lineInt (Dker θ P q κ α β t) 1 + XK κ q α β t * lineInt (Dker θ P q κ (-β) (-α) t) 1 -
          Mk θ P q κ α β t‖ ≤ K * (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε := by
  obtain ⟨KR, hKR⟩ := remaining_integral_bound hZ hθ hP0 C₀ hε
  obtain ⟨KX, hKX0, hKX⟩ := exists_norm_XK_le
  refine ⟨max KR 0 * (1 + KX * Real.exp (4 * C₀)), fun q hq hL8 κ hκ α β hα hβ hαβ t ht => ?_⟩
  have hq2 : 2 ≤ q := by omega
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq2
  have hL : 0 < Lq q := Real.log_pos hq1
  have hCL : C₀ / Lq q ≤ 1 / 8 := by rw [div_le_iff₀ hL]; linarith
  have hα8 : ‖α‖ ≤ 1 / 8 := hα.trans hCL
  have hβ8 : ‖β‖ ≤ 1 / 8 := hβ.trans hCL
  have hid := DK_add_XK_DKstar hZ hθ hP0 hq2 hL8 hκ hα hβ hαβ t
  have hR1 := (hKR q hq2 hL8 κ hκ α β hα hβ t).2
  have hR2 := (hKR q hq2 hL8 κ hκ (-β) (-α) (by rwa [norm_neg]) (by rwa [norm_neg]) t).2
  have hX := hKX C₀ q hq κ hκ α β hα8 hβ8 hα hβ t ht
  rw [hid, add_sub_cancel_left]
  have hQ : 0 ≤ (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε := by
    have : 0 ≤ ylen θ q := by unfold ylen; positivity
    positivity
  have hKR' : KR ≤ max KR 0 := le_max_left _ _
  calc ‖lineInt (Dker θ P q κ α β t) (-1 / 4) +
        XK κ q α β t * lineInt (Dker θ P q κ (-β) (-α) t) (-1 / 4)‖
      ≤ ‖lineInt (Dker θ P q κ α β t) (-1 / 4)‖ +
        ‖XK κ q α β t‖ * ‖lineInt (Dker θ P q κ (-β) (-α) t) (-1 / 4)‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    _ ≤ max KR 0 * ((q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε) +
        (KX * Real.exp (4 * C₀)) * (max KR 0 * ((q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε)) := by
        gcongr
        · calc ‖lineInt (Dker θ P q κ α β t) (-1 / 4)‖
              ≤ KR * (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε := hR1
            _ ≤ max KR 0 * ((q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hKR' hQ
        · calc ‖lineInt (Dker θ P q κ (-β) (-α) t) (-1 / 4)‖
              ≤ KR * (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε := hR2
            _ ≤ max KR 0 * ((q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hKR' hQ
    _ = max KR 0 * (1 + KX * Real.exp (4 * C₀)) * (q : ℝ) ^ (-(1 / 4 : ℝ)) * ylen θ q ^ ε := by
        ring

end ZetaGap.Paper1
