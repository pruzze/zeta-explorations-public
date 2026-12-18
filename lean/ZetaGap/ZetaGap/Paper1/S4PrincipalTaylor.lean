/-
  ZetaGap/Paper1/S4PrincipalTaylor.lean -- the first step of the proof of Theorem
  thm:principal of paper 1 (Section 4.5, lines 1435-1439 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6d):

    "Since 𝒟_ν has a pole of order at most 5 at s = 1 and Ŵ is analytic there,
     Res_{s=1} Ŵ q^s 𝒟_ν = Σ_{i≤4} Ŵ^{(i)}(1) i!^{−1} Res_{s=1}[(s−1)^i q^s 𝒟_ν]."

  `res_taylor`: the identity for any G with a pole of order at most 5 at 1 (G holomorphic on
  the punctured disc |s − 1| < 1/2 with (s−1)⁵G holomorphic on the disc) and any f holomorphic
  on the disc, residues being `resCirc` (S4Residue.lean). `res_Whatsum_calD`: the case
  f = Ŵ, G = q^s𝒟_ν with 𝒟_ν the continuation `calD θ P q D1c` / `calD θ P q (D2c θ P q)`,
  under `ZetaRHBounds`. The two inputs named in the proof (Ŵ(1) = 𝔪(w), M4's `Whatsum_one`;
  |Ŵ^{(i)}(1)|/i! ≤ C_W 𝔪(w)(log(T+e⁴))^i, M4c's
  `norm_iteratedDeriv_Whatsum_one_div_factorial_le`) are already in the development.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Reduction

open DirichletCharacter Complex MeasureTheory Filter Topology

namespace ZetaGap.Paper1

/-- resCirc only depends on the values on the circle. -/
theorem resCirc_congr {F G : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : Set.EqOn F G (Metric.sphere c r)) : resCirc F c r = resCirc G c r := by
  unfold resCirc
  rw [circleIntegral.integral_congr hr h]

/-- **The Taylor step of thm:principal** (lines 1435-1437), abstractly: f holomorphic on
    |s−1| < 1/2, G holomorphic on 0 < |s−1| < 1/2 with a pole of order at most 5 at 1. -/
theorem res_taylor {f G h : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 1 (1 / 2)))
    (hG : ∀ s ∈ Metric.ball (1 : ℂ) (1 / 2), s ≠ 1 → DifferentiableAt ℂ G s)
    (hh : DifferentiableOn ℂ h (Metric.ball 1 (1 / 2)))
    (hGh : ∀ s ∈ Metric.ball (1 : ℂ) (1 / 2), s ≠ 1 → (s - 1) ^ 5 * G s = h s)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1 / 2) :
    resCirc (fun s => f s * G s) 1 r =
      ∑ i ∈ Finset.range 5, iteratedDeriv i f 1 / (i.factorial : ℂ) *
        resCirc (fun s => (s - 1) ^ i * G s) 1 r := by
  obtain ⟨R, hR, hfR⟩ := exists_taylor_remainder hf 5
  have hsph : ∀ s ∈ Metric.sphere (1 : ℂ) |r|, s ∈ Metric.ball (1 : ℂ) (1 / 2) ∧ s ≠ 1 := by
    intro s hs
    rw [Metric.mem_sphere, abs_of_pos hr] at hs
    refine ⟨by rw [Metric.mem_ball, hs]; exact hr1, ?_⟩
    rintro rfl; simp at hs; linarith
  have hsph' : ∀ s ∈ Metric.sphere (1 : ℂ) r, s ∈ Metric.ball (1 : ℂ) (1 / 2) ∧ s ≠ 1 := by
    intro s hs; exact hsph s (by rwa [abs_of_pos hr])
  have hGc : ContinuousOn G (Metric.sphere 1 |r|) := fun s hs =>
    (hG s (hsph s hs).1 (hsph s hs).2).continuousAt.continuousWithinAt
  have hcong : Set.EqOn (fun s => f s * G s)
      (fun s => (∑ i ∈ Finset.range 5, iteratedDeriv i f 1 / (i.factorial : ℂ) *
        ((s - 1) ^ i * G s)) + R s * h s) (Metric.sphere 1 r) := by
    intro s hs
    obtain ⟨hb, hs1⟩ := hsph' s hs
    simp only
    rw [hfR s hb, ← hGh s hb hs1, add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; ring
    · ring
  rw [resCirc_congr hr.le hcong]
  have hc1 : ContinuousOn (fun s => ∑ i ∈ Finset.range 5, iteratedDeriv i f 1 /
      (i.factorial : ℂ) * ((s - 1) ^ i * G s)) (Metric.sphere 1 |r|) :=
    continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul (((continuous_id.sub continuous_const).pow i).continuousOn.mul hGc)
  have hc2 : ContinuousOn (fun s => R s * h s) (Metric.sphere 1 |r|) := fun s hs =>
    ((hR.differentiableAt (Metric.isOpen_ball.mem_nhds (hsph s hs).1)).mul
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds (hsph s hs).1))).continuousAt
      |>.continuousWithinAt
  rw [resCirc_add hc1 hc2, resCirc_eq_zero (F := fun s => R s * h s) hr hr1 (hR.mul hh), add_zero,
    resCirc_sum (F := fun i s => iteratedDeriv i f 1 / (i.factorial : ℂ) * ((s - 1) ^ i * G s))
      _ fun i _ => continuousOn_const.mul
      (((continuous_id.sub continuous_const).pow i).continuousOn.mul hGc)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [resCirc_const_mul]

/-- The ball |s − 1| < 1/2 lies in Re s > 1/2. -/
theorem re_gt_of_mem_ball {s : ℂ} (hs : s ∈ Metric.ball (1 : ℂ) (1 / 2)) : 1 / 2 < s.re := by
  rw [Metric.mem_ball, Complex.dist_eq] at hs
  have h := (Complex.abs_re_le_norm (s - 1)).trans_lt hs
  rw [Complex.sub_re, Complex.one_re] at h
  linarith [neg_abs_le (s.re - 1)]

/-- The pole of order ≤ 5 of q^s𝒟_c(s) at s = 1, for a family D_c with poles of order ≤ 5. -/
theorem calD_pole (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {Dc : ℕ → ℕ → ℂ → ℂ}
    (hDd : ∀ l k' : ℕ, ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → DifferentiableAt ℂ (Dc l k') s)
    (hDp : ∀ l k' : ℕ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → (s - 1) ^ 5 * Dc l k' s = h s) (hq : q ≠ 0) :
    (∀ s ∈ Metric.ball (1 : ℂ) (1 / 2), s ≠ 1 →
      DifferentiableAt ℂ (fun s => (q : ℂ) ^ s * calD θ P q Dc s) s) ∧
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 1 (1 / 2)) ∧
      ∀ s ∈ Metric.ball (1 : ℂ) (1 / 2), s ≠ 1 →
        (s - 1) ^ 5 * ((q : ℂ) ^ s * calD θ P q Dc s) = h s := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hkd : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, Differentiable ℂ (fun s : ℂ => (k : ℂ) ^ (s - 1)) := by
    intro k hk s
    have hk0 : (k : ℂ) ≠ 0 := by
      exact_mod_cast (show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega)
    exact (differentiableAt_id.sub_const 1).const_cpow (Or.inl hk0)
  choose hfun hhol heq using hDp
  refine ⟨fun s hs hs1 => ?_, ?_⟩
  · refine (differentiableAt_id.const_cpow (Or.inl hq0)).mul ?_
    unfold calD
    refine DifferentiableAt.fun_sum fun k hk => DifferentiableAt.fun_sum fun l _ => ?_
    split_ifs
    · exact ((((differentiableAt_const _).mul (hkd k hk s)).div_const _)).mul
        (hDd l (k * q) s (re_gt_of_mem_ball hs) hs1)
    · exact differentiableAt_const _
  · refine ⟨fun s => (q : ℂ) ^ s * ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      ∑ l ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      (if k * l ≤ ⌊ylen θ q⌋₊ ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l then
        (bcoef θ P q (k * l) : ℂ) * ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
          (k : ℂ) ^ (s - 1) / ((l : ℂ) * ((Nat.totient k : ℕ) : ℂ)) * hfun l (k * q) s
      else 0), ?_, ?_⟩
    · intro s hs
      refine (differentiableAt_id.const_cpow (Or.inl hq0)).differentiableWithinAt.mul ?_
      refine DifferentiableWithinAt.fun_sum fun k hk =>
        DifferentiableWithinAt.fun_sum fun l _ => ?_
      split_ifs
      · exact (((((differentiableAt_const _).mul (hkd k hk s)).div_const _)).differentiableWithinAt).mul
          ((hhol l (k * q) s (re_gt_of_mem_ball hs)).mono (fun z hz => re_gt_of_mem_ball hz))
      · exact differentiableWithinAt_const _
    · intro s hs hs1
      have hs' := re_gt_of_mem_ball hs
      simp only
      rw [show (s - 1) ^ 5 * ((q : ℂ) ^ s * calD θ P q Dc s) =
        (q : ℂ) ^ s * ((s - 1) ^ 5 * calD θ P q Dc s) by ring]
      congr 1
      unfold calD
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs
      · rw [← heq l (k * q) s hs' hs1]; ring
      · ring

/-- **The Taylor step of thm:principal** (lines 1435-1437) for ν = 1 and ν = 2: under
    `ZetaRHBounds`, for 0 < σ ≤ 1, T > 0, q ≥ 1 and 0 < r < 1/2,
      Res_{s=1} Ŵ q^s 𝒟_ν = Σ_{i≤4} Ŵ^{(i)}(1) i!^{−1} Res_{s=1}[(s−1)^i q^s 𝒟_ν]. -/
theorem res_Whatsum_calD (hZ : ZetaRHBounds) {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hT : 0 < T) (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} (hq : q ≠ 0) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1 / 2) :
    resCirc (fun s => Whatsum σ T s * (q : ℂ) ^ s * calD θ P q D1c s) 1 r =
      ∑ i ∈ Finset.range 5, iteratedDeriv i (Whatsum σ T) 1 / (i.factorial : ℂ) *
        resCirc (fun s => (s - 1) ^ i * ((q : ℂ) ^ s * calD θ P q D1c s)) 1 r ∧
    resCirc (fun s => Whatsum σ T s * (q : ℂ) ^ s * calD θ P q (D2c θ P q) s) 1 r =
      ∑ i ∈ Finset.range 5, iteratedDeriv i (Whatsum σ T) 1 / (i.factorial : ℂ) *
        resCirc (fun s => (s - 1) ^ i * ((q : ℂ) ^ s * calD θ P q (D2c θ P q) s)) 1 r := by
  have hWd : DifferentiableOn ℂ (Whatsum σ T) (Metric.ball 1 (1 / 2)) := fun s hs =>
    ((differentiableAt_What hσ0 hσ1 hT (ε := 1) (by simp)
      (by linarith [re_gt_of_mem_ball hs])).add
    (differentiableAt_What hσ0 hσ1 hT (ε := -1) (by simp)
      (by linarith [re_gt_of_mem_ball hs]))).differentiableWithinAt
  have hassoc : ∀ (D : ℕ → ℕ → ℂ → ℂ),
      (fun s => Whatsum σ T s * (q : ℂ) ^ s * calD θ P q D s) =
      fun s => Whatsum σ T s * ((q : ℂ) ^ s * calD θ P q D s) := fun D => by
    funext s; ring
  constructor
  · obtain ⟨hGd, h, hh, hGh⟩ := calD_pole θ P q (Dc := D1c)
      (fun l k' s hs hs1 => differentiableAt_D1c hZ l k' hs hs1)
      (fun l k' => by
        obtain ⟨h, hh, heq⟩ := pole_D1c hZ l k'
        refine ⟨fun s => (s - 1) ^ 2 * h s, fun s hs =>
          ((differentiableAt_id.sub_const 1).pow 2).differentiableWithinAt.mul (hh s hs),
          fun s hs hs1 => ?_⟩
        show (s - 1) ^ 5 * D1c l k' s = (s - 1) ^ 2 * h s
        rw [← heq s hs hs1]; ring) hq
    rw [hassoc]
    exact res_taylor hWd hGd hh hGh hr hr1
  · obtain ⟨hGd, h, hh, hGh⟩ := calD_pole θ P q (Dc := D2c θ P q)
      (fun l k' s hs hs1 => differentiableAt_D2c hZ θ P q l k' hs hs1)
      (fun l k' => pole_D2c hZ θ P q l k') hq
    rw [hassoc]
    exact res_taylor hWd hGd hh hGh hr hr1

end ZetaGap.Paper1
