/-
  ZetaGap/Paper1/S5ContPoint.lean -- the pointwise core of Theorem thm:cont of paper 1
  (milestone M5e), lines 1845-1856: for every prime q with L ≥ 24 and real t with |t| ≤ q,

    Σ_{χ≠χ₀} ℓ_κ(1/2+it)³ |L(1/2+it,χ)M(1/2+it,χ)|²
      = (q−1)L³[𝓜*(0,0) + O(log(|t|+2)/L)] + O(E_t L³),
    Σ_{χ≠χ₀} ℓ_κ(1/2+it) |L'(1/2+it,χ)M(1/2+it,χ)|²
      = (q−1)L³[∂_a∂_b𝓜*(0,0) + O(log(|t|+2)/L)] + O(E_t L³),

  with κ = κ(χ), E_t = y q^{1/2+ε}(1+|t|)^{1/2+ε} + q^{3/4+ε}, and the values (eq:Mstar0)
  𝓜*(0,0) = 1 + J/θ, ∂_a∂_b𝓜*(0,0) = θI₂ + 1/2 + J/(3θ) inserted (`cont_pointwise_scp`).

  Proof (the paper's): split the sum over χ by parity (`parity_split_scp`); the two sums of
  parity κ are Φ_κ(0,0,t) and ∂_α∂_βΦ_κ(0,0,t) (S5TrivialPrep.lean). Theorem thm:twisted with
  C₀ = 3 bounds Φ_κ − (q−1)/2·𝓜_κ by K E_t on |α|, |β| ≤ 3/L; its mixed derivative at (0,0)
  is bounded by the Cauchy estimate on the torus |α| = |β| = 2/L, which costs L²/4 (the paper
  says "circles of radius 1/L"; any radius ≍ 1/L inside 3/L does). Lemma lem:Mstar with C = 1
  at a = b = 0 gives 𝓜_κ(0,0) − 𝓜*(0,0) and, through the scaling ∂_α∂_β = L²∂_a∂_b
  (`deriv_deriv_scale_scp`), L⁻²∂_α∂_β𝓜_κ(0,0) − ∂_a∂_b𝓜*(0,0), both ≪ log(|t|+2)/L.
  Finally |ℓ_κ − L| ≤ log(|t|+2) + 6 (Lemma 5.2(c)) gives |ℓ_κ| ≤ 3L, |ℓ_κ − L| ≪ log(|t|+2)
  and |ℓ_κ³ − L³| ≪ L² log(|t|+2) for |t| ≤ q, L ≥ 24 (`ell_bounds_scp`).

  The statement is real-valued; Φ_κ and 𝓜_κ are complex and the estimates are carried out
  in ℂ through the cast of the real sums. The constant K depends on θ, P, ε only.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition).
-/
import ZetaGap.Paper1.S5MstarMain
import ZetaGap.Paper1.S5Trivial
import ZetaGap.Paper1.EllBound

open Complex MeasureTheory Filter Topology Set DirichletCharacter Finset

namespace ZetaGap.Paper1

/-! ## Polydisc calculus -/

theorem polydisc_eq_scp (R : ℝ) :
    Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R = {p : ℂ × ℂ | ‖p.1‖ < R ∧ ‖p.2‖ < R} := by
  ext p; simp

/-- A jointly holomorphic function on the polydisc is holomorphic in the first variable. -/
theorem sep_fst_scp {f : ℂ → ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2) {p : ℂ × ℂ | ‖p.1‖ < R ∧ ‖p.2‖ < R}) :
    ∀ b ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (fun a => f a b) (Metric.ball 0 R) := by
  intro b hb
  refine hf.comp (g := fun p : ℂ × ℂ => f p.1 p.2) (f := fun a : ℂ => (a, b)) (by fun_prop)
    fun a ha => ?_
  rw [mem_ball_zero_iff] at ha hb
  exact ⟨ha, hb⟩

/-- A jointly holomorphic function on the polydisc is holomorphic in the second variable. -/
theorem sep_snd_scp {f : ℂ → ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2) {p : ℂ × ℂ | ‖p.1‖ < R ∧ ‖p.2‖ < R}) :
    ∀ a ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (fun b => f a b) (Metric.ball 0 R) := by
  intro a ha
  refine hf.comp (g := fun p : ℂ × ℂ => f p.1 p.2) (f := fun b : ℂ => (a, b)) (by fun_prop)
    fun b hb => ?_
  rw [mem_ball_zero_iff] at ha hb
  exact ⟨ha, hb⟩

/-- A jointly holomorphic function on the polydisc is jointly continuous there. -/
theorem cont_scp {f : ℂ → ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2) {p : ℂ × ℂ | ‖p.1‖ < R ∧ ‖p.2‖ < R}) :
    ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2) (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R) := by
  rw [polydisc_eq_scp]; exact hf.continuousOn

/-- a ↦ ∂_b f(a, 0) is holomorphic at 0 (`differentiableOn_deriv_snd_twc`). -/
theorem diffAt_deriv_snd_scp {f : ℂ → ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2) {p : ℂ × ℂ | ‖p.1‖ < R ∧ ‖p.2‖ < R}) :
    DifferentiableAt ℂ (fun a => deriv (fun b => f a b) 0) 0 :=
  (differentiableOn_deriv_snd_twc (cont_scp hf) (sep_fst_scp hf) (sep_snd_scp hf)).differentiableAt
    (Metric.ball_mem_nhds 0 hR)

/-- b ↦ f(a, b) is holomorphic at 0 for ‖a‖ < R. -/
theorem diffAt_snd_scp {f : ℂ → ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2) {p : ℂ × ℂ | ‖p.1‖ < R ∧ ‖p.2‖ < R})
    {a : ℂ} (ha : ‖a‖ < R) : DifferentiableAt ℂ (fun b => f a b) 0 :=
  (sep_snd_scp hf a (mem_ball_zero_iff.2 ha)).differentiableAt (Metric.ball_mem_nhds 0 hR)

/-- ∂_a∂_b of a difference is the difference of the ∂_a∂_b. -/
theorem deriv_deriv_sub_scp {f g : ℂ → ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2) {p : ℂ × ℂ | ‖p.1‖ < R ∧ ‖p.2‖ < R})
    (hg : DifferentiableOn ℂ (fun p : ℂ × ℂ => g p.1 p.2) {p : ℂ × ℂ | ‖p.1‖ < R ∧ ‖p.2‖ < R}) :
    deriv (fun a => deriv (fun b => f a b - g a b) 0) 0 =
      deriv (fun a => deriv (fun b => f a b) 0) 0 -
        deriv (fun a => deriv (fun b => g a b) 0) 0 := by
  have hev : (fun a => deriv (fun b => f a b - g a b) 0) =ᶠ[𝓝 0]
      fun a => deriv (fun b => f a b) 0 - deriv (fun b => g a b) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with a ha
    rw [mem_ball_zero_iff] at ha
    exact deriv_sub (diffAt_snd_scp hR hf ha) (diffAt_snd_scp hR hg ha)
  rw [hev.deriv_eq]
  exact deriv_sub (diffAt_deriv_snd_scp hR hf) (diffAt_deriv_snd_scp hR hg)

/-- Scaling: ∂_a∂_b f(a/L, b/L) at (0,0) is L⁻² ∂_α∂_β f(0,0). -/
theorem deriv_deriv_scale_scp {f : ℂ → ℂ → ℂ} {R : ℝ} (hR : 0 < R) {L : ℂ} (hL : L ≠ 0)
    (hf : DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.1 p.2) {p : ℂ × ℂ | ‖p.1‖ < R ∧ ‖p.2‖ < R}) :
    deriv (fun a => deriv (fun b => f (a / L) (b / L)) 0) 0 =
      deriv (fun α => deriv (fun β => f α β) 0) 0 / L ^ 2 := by
  have hdiv : ∀ x : ℂ, HasDerivAt (fun b : ℂ => b / L) (1 / L) x := fun x => by
    simpa using (hasDerivAt_id x).div_const L
  set G : ℂ → ℂ := fun α => deriv (fun β => f α β) 0 with hG
  have hU : {a : ℂ | ‖a / L‖ < R} ∈ 𝓝 (0 : ℂ) := by
    have hc : Continuous fun a : ℂ => ‖a / L‖ := by fun_prop
    exact hc.isOpen_preimage _ isOpen_Iio |>.mem_nhds (by simp [hR])
  have hev : (fun a => deriv (fun b => f (a / L) (b / L)) 0) =ᶠ[𝓝 0]
      fun a => G (a / L) * (1 / L) := by
    filter_upwards [hU] with a ha
    have h1 : HasDerivAt (fun β => f (a / L) β) (G (a / L)) ((fun b : ℂ => b / L) 0) := by
      change HasDerivAt _ _ ((0 : ℂ) / L)
      rw [zero_div]; exact (diffAt_snd_scp hR hf ha).hasDerivAt
    exact (h1.comp (0 : ℂ) (hdiv 0)).deriv
  rw [hev.deriv_eq]
  have h2 : HasDerivAt G (deriv G 0) ((fun b : ℂ => b / L) 0) := by
    change HasDerivAt _ _ ((0 : ℂ) / L)
    rw [zero_div]; exact (diffAt_deriv_snd_scp hR hf).hasDerivAt
  have h3 := ((h2.comp (0 : ℂ) (hdiv 0)).mul_const (1 / L)).deriv
  simp only [Function.comp_def] at h3
  rw [h3]
  field_simp


/-! ## The factors ℓ_κ and the parity split -/

/-- The bounds on ℓ_κ(1/2+it) used in Theorem thm:cont (from Lemma 5.2(c), `ellHalf_sub_Lq_le`):
    for q ≥ 2 with L ≥ 24 and |t| ≤ q, log(|t|+2) ≥ log 2, |ℓ_κ| ≤ 3L, |ℓ_κ − L| ≤ 10 log(|t|+2)
    and |ℓ_κ³ − L³| ≤ 130 L² log(|t|+2). -/
theorem ell_bounds_scp {κ q : ℕ} (hκ : κ ≤ 1) (hq : 2 ≤ q) (hL : 24 ≤ Lq q) {t : ℝ}
    (ht : |t| ≤ q) :
    Real.log 2 ≤ Real.log (|t| + 2) ∧ |ellHalf κ q t| ≤ 3 * Lq q ∧
      |ellHalf κ q t - Lq q| ≤ 10 * Real.log (|t| + 2) ∧
      |ellHalf κ q t ^ 3 - Lq q ^ 3| ≤ 130 * Lq q ^ 2 * Real.log (|t| + 2) := by
  have h := ellHalf_sub_Lq_le (q := q) hκ (by omega) t
  have hq0 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog2 : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlogL : Real.log (|t| + 2) ≤ Lq q + 1 := by
    have : Real.log (|t| + 2) ≤ Real.log (2 * q) :=
      Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    unfold Lq; linarith
  have h10 : |ellHalf κ q t - Lq q| ≤ 10 * Real.log (|t| + 2) := by linarith
  have h3 : |ellHalf κ q t| ≤ 3 * Lq q := by
    have := abs_sub_abs_le_abs_sub (ellHalf κ q t) (Lq q)
    rw [abs_of_pos (by linarith : (0 : ℝ) < Lq q)] at this
    linarith
  refine ⟨hlog2, h3, h10, ?_⟩
  have hL0 : 0 ≤ Lq q := by linarith
  have e : ellHalf κ q t ^ 3 - Lq q ^ 3 =
      (ellHalf κ q t - Lq q) * (ellHalf κ q t ^ 2 + ellHalf κ q t * Lq q + Lq q ^ 2) := by ring
  have h13 : |ellHalf κ q t ^ 2 + ellHalf κ q t * Lq q + Lq q ^ 2| ≤ 13 * Lq q ^ 2 := by
    have hsq : |ellHalf κ q t| ^ 2 ≤ (3 * Lq q) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    calc |ellHalf κ q t ^ 2 + ellHalf κ q t * Lq q + Lq q ^ 2|
        ≤ |ellHalf κ q t ^ 2| + |ellHalf κ q t * Lq q| + |Lq q ^ 2| := abs_add_three _ _ _
      _ = |ellHalf κ q t| ^ 2 + |ellHalf κ q t| * Lq q + Lq q ^ 2 := by
          have a1 : |ellHalf κ q t ^ 2| = |ellHalf κ q t| ^ 2 := abs_pow _ _
          have a2 : |ellHalf κ q t * Lq q| = |ellHalf κ q t| * Lq q := by
            rw [abs_mul, abs_of_nonneg hL0]
          have a3 : |Lq q ^ 2| = Lq q ^ 2 := abs_of_nonneg (by positivity)
          rw [a1, a2, a3]
      _ ≤ (3 * Lq q) ^ 2 + 3 * Lq q * Lq q + Lq q ^ 2 := by gcongr
      _ = 13 * Lq q ^ 2 := by ring
  rw [e, abs_mul]
  calc |ellHalf κ q t - Lq q| * |ellHalf κ q t ^ 2 + ellHalf κ q t * Lq q + Lq q ^ 2|
      ≤ (10 * Real.log (|t| + 2)) * (13 * Lq q ^ 2) :=
        mul_le_mul h10 h13 (abs_nonneg _) (by linarith)
    _ = 130 * Lq q ^ 2 * Real.log (|t| + 2) := by ring

/-- Splitting a sum over the non-principal characters by parity, with a weight depending
    on κ(χ) only. -/
theorem parity_split_scp {q : ℕ} [NeZero q] (g : ℕ → ℝ) (s : DirichletCharacter ℂ q → ℝ) :
    ((∑ χ ∈ nonprincipal q, g (kappa χ) * s χ : ℝ) : ℂ) =
      ((g 0 : ℝ) : ℂ) *
          ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ 0), ((s χ : ℝ) : ℂ) +
        ((g 1 : ℝ) : ℂ) *
          ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ 1), ((s χ : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum, sum_nonprincipal_parity, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun χ hχ => ?_
    rw [kappa_eq_of_parity (by norm_num) (Finset.mem_filter.1 hχ).2, Complex.ofReal_mul]
  · refine Finset.sum_congr rfl fun χ hχ => ?_
    rw [kappa_eq_of_parity le_rfl (Finset.mem_filter.1 hχ).2, Complex.ofReal_mul]


/-! ## One parity κ -/

/-- The first estimate of Theorem thm:cont for one parity κ, as pure algebra:
    ℓ³Φ − (Q/2)L³m = ℓ³(Φ − (Q/2)𝓜) + ℓ³(Q/2)(𝓜 − m) + (ℓ³ − L³)(Q/2)m. -/
theorem part1_kappa_scp {ℓ L Q E lg K1 K2 m : ℝ} {Φ Mk : ℂ} (hL : 0 < L) (hQ : 0 ≤ Q)
    (hℓ : |ℓ| ≤ 3 * L)
    (hℓ3 : |ℓ ^ 3 - L ^ 3| ≤ 130 * L ^ 2 * lg)
    (hA : ‖Φ - ((Q / 2 : ℝ) : ℂ) * Mk‖ ≤ K1 * E) (hB : ‖Mk - (m : ℂ)‖ ≤ K2 * lg / L) :
    ‖((ℓ ^ 3 : ℝ) : ℂ) * Φ - ((Q / 2 * L ^ 3 * m : ℝ) : ℂ)‖ ≤
      27 * K1 * E * L ^ 3 + 27 / 2 * K2 * Q * L ^ 2 * lg + 65 * |m| * Q * L ^ 2 * lg := by
  have e : ((ℓ ^ 3 : ℝ) : ℂ) * Φ - ((Q / 2 * L ^ 3 * m : ℝ) : ℂ) =
      ((ℓ ^ 3 : ℝ) : ℂ) * (Φ - ((Q / 2 : ℝ) : ℂ) * Mk) +
        ((ℓ ^ 3 * (Q / 2) : ℝ) : ℂ) * (Mk - (m : ℂ)) +
          (((ℓ ^ 3 - L ^ 3) * (Q / 2) * m : ℝ) : ℂ) := by
    push_cast; ring
  have hℓ3' : |ℓ ^ 3| ≤ 27 * L ^ 3 := by
    rw [abs_pow]
    calc |ℓ| ^ 3 ≤ (3 * L) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hℓ 3
      _ = 27 * L ^ 3 := by ring
  have hL3 : 0 ≤ L ^ 3 := by positivity
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have t1 : |ℓ ^ 3| * ‖Φ - ((Q / 2 : ℝ) : ℂ) * Mk‖ ≤ 27 * L ^ 3 * (K1 * E) :=
    mul_le_mul hℓ3' hA (norm_nonneg _) (by positivity)
  have hK2lg : 0 ≤ K2 * lg / L := (norm_nonneg _).trans hB
  have t2 : |ℓ ^ 3 * (Q / 2)| * ‖Mk - (m : ℂ)‖ ≤ 27 * L ^ 3 * (Q / 2) * (K2 * lg / L) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Q / 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hℓ3' (by positivity)) hB (norm_nonneg _)
      (by positivity)
  have t3 : |(ℓ ^ 3 - L ^ 3) * (Q / 2) * m| ≤ 130 * L ^ 2 * lg * (Q / 2) * |m| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Q / 2)]
    gcongr
  have e2 : 27 * L ^ 3 * (Q / 2) * (K2 * lg / L) = 27 / 2 * K2 * Q * L ^ 2 * lg := by
    field_simp
  linarith

/-- The second estimate of Theorem thm:cont for one parity κ, as pure algebra:
    ℓD − (Q/2)L³m = ℓ(D − (Q/2)𝓓) + ℓ(Q/2)L²(𝓓/L² − m) + (ℓ − L)(Q/2)L²m. -/
theorem part2_kappa_scp {ℓ L Q E lg K1 K2 m : ℝ} {D Mdd : ℂ} (hL : 0 < L) (hQ : 0 ≤ Q)
    (hℓ : |ℓ| ≤ 3 * L)
    (hℓ1 : |ℓ - L| ≤ 10 * lg)
    (hA : ‖D - ((Q / 2 : ℝ) : ℂ) * Mdd‖ ≤ K1 * E / (2 / L) ^ 2)
    (hB : ‖Mdd / (L : ℂ) ^ 2 - (m : ℂ)‖ ≤ K2 * lg / L) :
    ‖(ℓ : ℂ) * D - ((Q / 2 * L ^ 3 * m : ℝ) : ℂ)‖ ≤
      3 / 4 * K1 * E * L ^ 3 + 3 / 2 * K2 * Q * L ^ 2 * lg + 5 * |m| * Q * L ^ 2 * lg := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have e : (ℓ : ℂ) * D - ((Q / 2 * L ^ 3 * m : ℝ) : ℂ) =
      (ℓ : ℂ) * (D - ((Q / 2 : ℝ) : ℂ) * Mdd) +
        ((ℓ * (Q / 2) * L ^ 2 : ℝ) : ℂ) * (Mdd / (L : ℂ) ^ 2 - (m : ℂ)) +
          (((ℓ - L) * (Q / 2) * L ^ 2 * m : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have hA' : K1 * E / (2 / L) ^ 2 = K1 * E * L ^ 2 / 4 := by field_simp; ring
  rw [hA'] at hA
  have t1 : |ℓ| * ‖D - ((Q / 2 : ℝ) : ℂ) * Mdd‖ ≤ 3 * L * (K1 * E * L ^ 2 / 4) :=
    mul_le_mul hℓ hA (norm_nonneg _) (by positivity)
  have t2 : |ℓ * (Q / 2) * L ^ 2| * ‖Mdd / (L : ℂ) ^ 2 - (m : ℂ)‖ ≤
      3 * L * (Q / 2) * L ^ 2 * (K2 * lg / L) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Q / 2),
      abs_of_nonneg (by positivity : 0 ≤ L ^ 2)]
    exact mul_le_mul (by gcongr) hB (norm_nonneg _) (by positivity)
  have t3 : |(ℓ - L) * (Q / 2) * L ^ 2 * m| ≤ 10 * lg * (Q / 2) * L ^ 2 * |m| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Q / 2),
      abs_of_nonneg (by positivity : 0 ≤ L ^ 2)]
    gcongr
  have e2 : 3 * L * (Q / 2) * L ^ 2 * (K2 * lg / L) = 3 / 2 * K2 * Q * L ^ 2 * lg := by
    field_simp
  have e1 : 3 * L * (K1 * E * L ^ 2 / 4) = 3 / 4 * K1 * E * L ^ 3 := by ring
  linarith


/-- Theorem thm:twisted (C₀ = 3) and Lemma lem:Mstar (C = 1) at one parity κ: the two inputs
    of `part1_kappa_scp` and `part2_kappa_scp`. -/
theorem kappa_inputs_scp {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hL : 24 ≤ Lq q) {κ : ℕ} (hκ : κ ≤ 1) (t : ℝ) {B1 B2 : ℝ}
    (h1 : ∀ α β : ℂ, ‖α‖ ≤ 3 / Lq q → ‖β‖ ≤ 3 / Lq q →
      ‖PhiK θ P q κ α β t - ((q : ℂ) - 1) / 2 * MkExt θ P q κ α β t‖ ≤ B1)
    (h2 : ‖deriv (fun a' => deriv (fun b' =>
              MkExt θ P q κ (a' / Lq q) (b' / Lq q) t - Mstar θ P a' b') 0) 0‖ ≤ B2) :
    ‖deriv (fun α => deriv (fun β => PhiK θ P q κ α β t) 0) 0 -
        ((((q : ℝ) - 1) / 2 : ℝ) : ℂ) * deriv (fun α => deriv (fun β => MkExt θ P q κ α β t) 0) 0‖
        ≤ B1 / (2 / Lq q) ^ 2 ∧
      ‖deriv (fun α => deriv (fun β => MkExt θ P q κ α β t) 0) 0 / (Lq q : ℂ) ^ 2 -
        ((θ * I2Mstar P + 1 / 2 + JMstar P / (3 * θ) : ℝ) : ℂ)‖ ≤ B2 := by
  set L := Lq q with hLdef
  have hL0 : 0 < L := by linarith
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  have hc : ((q : ℂ) - 1) / 2 = ((((q : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  set c : ℂ := ((((q : ℝ) - 1) / 2 : ℝ) : ℂ) with hcdef
  have hMk := differentiableOn_MkExt hθ P hq hκ t
  have hPh := (differentiable_PhiK θ P κ t (q := q)).differentiableOn
    (s := {p : ℂ × ℂ | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8})
  have hcMk : DifferentiableOn ℂ (fun p : ℂ × ℂ => c * MkExt θ P q κ p.1 p.2 t)
      {p : ℂ × ℂ | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8} := hMk.const_mul c
  constructor
  · -- the error term of Theorem thm:twisted, differentiated by the torus Cauchy estimate
    have hf : DifferentiableOn ℂ
        (fun p : ℂ × ℂ => PhiK θ P q κ p.1 p.2 t - c * MkExt θ P q κ p.1 p.2 t)
        {p : ℂ × ℂ | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8} := hPh.sub hcMk
    have h38 : 3 / L ≤ 1 / 8 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    have hfR : DifferentiableOn ℂ
        (fun p : ℂ × ℂ => PhiK θ P q κ p.1 p.2 t - c * MkExt θ P q κ p.1 p.2 t)
        {p : ℂ × ℂ | ‖p.1‖ < 3 / L ∧ ‖p.2‖ < 3 / L} :=
      hf.mono fun p hp => ⟨hp.1.trans_le h38, hp.2.trans_le h38⟩
    have hr : (0 : ℝ) < 2 / L := by positivity
    have hrR : 2 / L < 3 / L := by gcongr; norm_num
    have h23 : 2 / L ≤ 3 / L := hrR.le
    set f : ℂ → ℂ → ℂ := fun a b => PhiK θ P q κ a b t - c * MkExt θ P q κ a b t with hfdef
    have hT := norm_deriv_deriv_le_of_torus_twc
      (f := f) (c₁ := 0) (c₂ := 0)
      (M := B1) hr hrR (cont_scp (f := f) hfR) (sep_fst_scp (f := f) hfR)
      (sep_snd_scp (f := f) hfR)
      (fun a b ha hb => by
        rw [sub_zero] at ha hb
        have := h1 a b (ha.le.trans h23) (hb.le.trans h23)
        rwa [hc] at this)
    have hsub := deriv_deriv_sub_scp (by norm_num : (0 : ℝ) < 1 / 8)
      (f := fun a b => PhiK θ P q κ a b t) (g := fun a b => c * MkExt θ P q κ a b t) hPh hcMk
    have hcm : deriv (fun a => deriv (fun b => c * MkExt θ P q κ a b t) 0) 0 =
        c * deriv (fun α => deriv (fun β => MkExt θ P q κ α β t) 0) 0 := by
      simp only [deriv_const_mul_field']
    rw [← hcm, ← hsub]
    exact hT
  · -- the scaling ∂_α∂_β = L²∂_a∂_b and (eq:Mstar0)
    have hF : DifferentiableOn ℂ
        (fun p : ℂ × ℂ => MkExt θ P q κ (p.1 / L) (p.2 / L) t)
        {p : ℂ × ℂ | ‖p.1‖ < L / 8 ∧ ‖p.2‖ < L / 8} := by
      refine hMk.comp (g := fun p : ℂ × ℂ => MkExt θ P q κ p.1 p.2 t)
        (f := fun p : ℂ × ℂ => (p.1 / (L : ℂ), p.2 / (L : ℂ))) (by fun_prop) fun p hp => ?_
      have hn : ‖(L : ℂ)‖ = L := by rw [Complex.norm_real, Real.norm_of_nonneg hL0.le]
      have k : ∀ z : ℂ, ‖z‖ < L / 8 → ‖z / (L : ℂ)‖ < 1 / 8 := fun z hz => by
        rw [norm_div, hn, div_lt_iff₀ hL0]; linarith
      exact ⟨k _ hp.1, k _ hp.2⟩
    have hS : DifferentiableOn ℂ (fun p : ℂ × ℂ => Mstar θ P p.1 p.2)
        {p : ℂ × ℂ | ‖p.1‖ < L / 8 ∧ ‖p.2‖ < L / 8} :=
      (differentiable_Mstar_smd θ P).differentiableOn
    have hsub := deriv_deriv_sub_scp (by positivity : (0 : ℝ) < L / 8)
      (f := fun a b => MkExt θ P q κ (a / L) (b / L) t) (g := fun a b => Mstar θ P a b) hF hS
    have hsc := deriv_deriv_scale_scp (by norm_num : (0 : ℝ) < 1 / 8) hL'
      (f := fun a b => MkExt θ P q κ a b t) hMk
    rw [hsub, hsc, deriv_deriv_Mstar_zero_smd] at h2
    push_cast
    exact h2


/-! ## Main result -/

/-- **Theorem thm:cont, the pointwise estimate** (lines 1845-1856): assume `ZetaRHBounds`,
    0 < θ < 1/2, P admissible, ε > 0. There is K such that for every prime q with L ≥ 24 and
    every real t with |t| ≤ q, with κ = κ(χ) and E_t = y q^{1/2+ε}(1+|t|)^{1/2+ε} + q^{3/4+ε},
    |Σ_{χ≠χ₀} ℓ_κ(1/2+it)³|LM(1/2+it,χ)|² − (q−1)L³(1 + J/θ)| ≤ K((q−1)L² log(|t|+2) + E_t L³)
    and |Σ_{χ≠χ₀} ℓ_κ(1/2+it)|L'M(1/2+it,χ)|² − (q−1)L³(θI₂ + 1/2 + J/(3θ))| ≤ the same. -/
theorem cont_pointwise_scp (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2)
    {P : Polynomial ℝ} (hP : AdmissibleP P) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) [NeZero q], q.Prime → 24 ≤ Lq q → ∀ t : ℝ, |t| ≤ q →
      |∑ χ ∈ nonprincipal q, ellHalf (kappa χ) q t ^ 3 *
          ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 -
        ((q : ℝ) - 1) * Lq q ^ 3 * (1 + JMstar P / θ)| ≤
        K * (((q : ℝ) - 1) * Lq q ^ 2 * Real.log (|t| + 2) +
          (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
            Lq q ^ 3) ∧
      |∑ χ ∈ nonprincipal q, ellHalf (kappa χ) q t *
          ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 -
        ((q : ℝ) - 1) * Lq q ^ 3 * (θ * I2Mstar P + 1 / 2 + JMstar P / (3 * θ))| ≤
        K * (((q : ℝ) - 1) * Lq q ^ 2 * Real.log (|t| + 2) +
          (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
            Lq q ^ 3) := by
  obtain ⟨K1, hK1⟩ := thm_twisted hZ hθ hθ2 hP.1 (C₀ := 3) (by norm_num) hε
  obtain ⟨K2, hK2⟩ := lemMstar hZ hθ hP (C := 1) le_rfl
  set M0 : ℝ := 1 + JMstar P / θ with hM0
  set M2 : ℝ := θ * I2Mstar P + 1 / 2 + JMstar P / (3 * θ) with hM2
  set K1' := max K1 0 with hK1'
  set K2' := max K2 0 with hK2'
  have hK10 : 0 ≤ K1' := le_max_right _ _
  have hK20 : 0 ≤ K2' := le_max_right _ _
  refine ⟨54 * K1' + 27 * K2' + 130 * |M0| + 10 * |M2|, fun q _ hq hL t ht => ?_⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hq3 : 3 ≤ q := three_le_of_Lq hq2 (C₀ := 3) (by norm_num) (by linarith)
  set L := Lq q with hLdef
  have hL0 : 0 < L := by linarith
  set E : ℝ := ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
    (q : ℝ) ^ (3 / 4 + ε) with hE
  have hE0 : 0 ≤ E := by
    have : 0 ≤ ylen θ q := by unfold ylen; positivity
    positivity
  set lg := Real.log (|t| + 2) with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg (by linarith [abs_nonneg t])
  have hQ0 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    linarith
  have hc : ((q : ℂ) - 1) / 2 = ((((q : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  -- the inputs at each parity
  have hin : ∀ κ : ℕ, κ ≤ 1 →
      ‖PhiK θ P q κ 0 0 t - ((((q : ℝ) - 1) / 2 : ℝ) : ℂ) * MkExt θ P q κ 0 0 t‖ ≤ K1' * E ∧
      ‖MkExt θ P q κ 0 0 t - (M0 : ℂ)‖ ≤ K2' * lg / L ∧
      ‖deriv (fun α => deriv (fun β => PhiK θ P q κ α β t) 0) 0 -
        ((((q : ℝ) - 1) / 2 : ℝ) : ℂ) * deriv (fun α => deriv (fun β => MkExt θ P q κ α β t) 0) 0‖
        ≤ K1' * E / (2 / L) ^ 2 ∧
      ‖deriv (fun α => deriv (fun β => MkExt θ P q κ α β t) 0) 0 / (L : ℂ) ^ 2 - (M2 : ℂ)‖ ≤
        K2' * lg / L := by
    intro κ hκ
    have h1 : ∀ α β : ℂ, ‖α‖ ≤ 3 / L → ‖β‖ ≤ 3 / L →
        ‖PhiK θ P q κ α β t - ((q : ℂ) - 1) / 2 * MkExt θ P q κ α β t‖ ≤ K1' * E :=
      fun α β hα hβ => (hK1 q hq (by linarith) κ hκ t ht α β hα hβ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0)
    have hK2b : K2 * lg / L ≤ K2' * lg / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlg0) hL0.le
    have h2 := hK2 q hq3 (by linarith) κ hκ t ht 0 0 (by simp) (by simp)
    have hin2 := kappa_inputs_scp hθ P hq2 hL hκ t h1 (h2.2.trans hK2b)
    refine ⟨?_, ?_, hin2.1, ?_⟩
    · have h00 : ‖(0 : ℂ)‖ ≤ 3 / L := by rw [norm_zero]; positivity
      have := h1 0 0 h00 h00
      rwa [hc] at this
    · have := h2.1
      rw [zero_div, Mstar_zero_smd] at this
      refine (le_of_eq ?_).trans (this.trans hK2b)
      rw [hM0]; push_cast; rfl
    · refine (le_of_eq ?_).trans hin2.2
      rw [hM2]
  have hb0 := ell_bounds_scp (κ := 0) (by norm_num) hq2 hL ht
  have hb1 := ell_bounds_scp (κ := 1) le_rfl hq2 hL ht
  have hin0 := hin 0 (by norm_num)
  have hin1 := hin 1 le_rfl
  have hfin : ∀ a b : ℝ, a ≤ 54 * K1' * E * L ^ 3 + 27 * K2' * ((q : ℝ) - 1) * L ^ 2 * lg +
      130 * |M0| * ((q : ℝ) - 1) * L ^ 2 * lg + 10 * |M2| * ((q : ℝ) - 1) * L ^ 2 * lg → b ≤ a →
      b ≤ (54 * K1' + 27 * K2' + 130 * |M0| + 10 * |M2|) *
        (((q : ℝ) - 1) * L ^ 2 * lg + E * L ^ 3) := by
    intro a b ha hb
    refine hb.trans (ha.trans (le_of_sub_nonneg ?_))
    have hA : 0 ≤ ((q : ℝ) - 1) * L ^ 2 * lg := by positivity
    have hB : 0 ≤ E * L ^ 3 := by positivity
    have e : (54 * K1' + 27 * K2' + 130 * |M0| + 10 * |M2|) *
        (((q : ℝ) - 1) * L ^ 2 * lg + E * L ^ 3) -
        (54 * K1' * E * L ^ 3 + 27 * K2' * ((q : ℝ) - 1) * L ^ 2 * lg +
          130 * |M0| * ((q : ℝ) - 1) * L ^ 2 * lg + 10 * |M2| * ((q : ℝ) - 1) * L ^ 2 * lg) =
        54 * K1' * (((q : ℝ) - 1) * L ^ 2 * lg) +
          (27 * K2' + 130 * |M0| + 10 * |M2|) * (E * L ^ 3) := by
      ring
    rw [e]
    have : 0 ≤ 27 * K2' + 130 * |M0| + 10 * |M2| := by positivity
    positivity
  constructor
  · -- Σ ℓ_κ³ |LM|²
    set X := ∑ χ ∈ nonprincipal q, ellHalf (kappa χ) q t ^ 3 *
          ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 with hXdef
    have hX : ((X : ℝ) : ℂ) = ((ellHalf 0 q t ^ 3 : ℝ) : ℂ) * PhiK θ P q 0 0 0 t +
        ((ellHalf 1 q t ^ 3 : ℝ) : ℂ) * PhiK θ P q 1 0 0 t := by
      rw [PhiK_zero_zero, PhiK_zero_zero]
      exact parity_split_scp (fun κ => ellHalf κ q t ^ 3)
        (fun χ => ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2)
    have p0 := part1_kappa_scp hL0 hQ0 hb0.2.1 hb0.2.2.2 hin0.1 hin0.2.1
    have p1 := part1_kappa_scp hL0 hQ0 hb1.2.1 hb1.2.2.2 hin1.1 hin1.2.1
    refine hfin (‖((ellHalf 0 q t ^ 3 : ℝ) : ℂ) * PhiK θ P q 0 0 0 t -
          (((((q : ℝ) - 1) / 2) * L ^ 3 * M0 : ℝ) : ℂ)‖ +
        ‖((ellHalf 1 q t ^ 3 : ℝ) : ℂ) * PhiK θ P q 1 0 0 t -
          (((((q : ℝ) - 1) / 2) * L ^ 3 * M0 : ℝ) : ℂ)‖) _ ?_ ?_
    · have : 0 ≤ |M2| * ((q : ℝ) - 1) * L ^ 2 * lg := by positivity
      linarith
    · rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hX]
      refine le_of_eq_of_le ?_ (norm_add_le _ _)
      congr 1
      push_cast
      ring
  · -- Σ ℓ_κ |L'M|²
    set Y := ∑ χ ∈ nonprincipal q, ellHalf (kappa χ) q t *
          ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 with hYdef
    have hY : ((Y : ℝ) : ℂ) =
        ((ellHalf 0 q t : ℝ) : ℂ) * deriv (fun α => deriv (fun β => PhiK θ P q 0 α β t) 0) 0 +
        ((ellHalf 1 q t : ℝ) : ℂ) * deriv (fun α => deriv (fun β => PhiK θ P q 1 α β t) 0) 0 := by
      rw [deriv_deriv_PhiK_zero, deriv_deriv_PhiK_zero]
      exact parity_split_scp (fun κ => ellHalf κ q t)
        (fun χ => ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2)
    have p0 := part2_kappa_scp hL0 hQ0 hb0.2.1 hb0.2.2.1 hin0.2.2.1 hin0.2.2.2
    have p1 := part2_kappa_scp hL0 hQ0 hb1.2.1 hb1.2.2.1 hin1.2.2.1 hin1.2.2.2
    refine hfin (‖((ellHalf 0 q t : ℝ) : ℂ) *
          deriv (fun α => deriv (fun β => PhiK θ P q 0 α β t) 0) 0 -
          (((((q : ℝ) - 1) / 2) * L ^ 3 * M2 : ℝ) : ℂ)‖ +
        ‖((ellHalf 1 q t : ℝ) : ℂ) *
          deriv (fun α => deriv (fun β => PhiK θ P q 1 α β t) 0) 0 -
          (((((q : ℝ) - 1) / 2) * L ^ 3 * M2 : ℝ) : ℂ)‖) _ ?_ ?_
    · have : 0 ≤ |M0| * ((q : ℝ) - 1) * L ^ 2 * lg := by positivity
      have : 0 ≤ K1' * E * L ^ 3 := by positivity
      have : 0 ≤ K2' * ((q : ℝ) - 1) * L ^ 2 * lg := by positivity
      linarith
    · rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hY]
      refine le_of_eq_of_le ?_ (norm_add_le _ _)
      congr 1
      push_cast
      ring

end ZetaGap.Paper1
