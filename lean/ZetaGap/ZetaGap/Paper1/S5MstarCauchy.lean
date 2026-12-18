/-
  ZetaGap/Paper1/S5MstarCauchy.lean -- the two Cauchy steps at the end of the proof of
  Lemma lem:Mstar (milestone M5e), lines 1786-1789 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:

      "For |a+b| < 1/2 apply Cauchy's formula in a on the circle |a'−a| = 1, on which
       |a'+b| > 1/2 and |a'| ≤ C+1; the derivatives follow by Cauchy's formula on unit
       circles."

  For a function F(a,b), separately holomorphic and jointly continuous on the polydisc
  ‖a‖, ‖b‖ < R₀, a bound B on {‖a‖, ‖b‖ ≤ C+2r, ‖a+b‖ ≥ δ} (2δ ≤ r) gives the bound B on
  ‖a‖, ‖b‖ ≤ C+r (`norm_le_of_sum_ge_smc`, maximum principle in a on the circle of radius r,
  as in M5d's `norm_MkExt_le_L4`), and then ‖∂_a∂_b F‖ ≤ B/r² on ‖a‖, ‖b‖ ≤ C
  (`norm_deriv_deriv_le_smc`, M5d's torus Cauchy estimate with radius r). lem:Mstar uses
  r = 1/2, δ = 1/4 instead of the paper's r = 1, δ = 1/2, so that all circles stay inside the
  open polydisc ‖α‖, ‖β‖ < 1/8 where 𝓜_κ is proved holomorphic also for C = 1, L = 24.
-/
import ZetaGap.Paper1.S5TorusCauchy

open Complex Set Metric

namespace ZetaGap.Paper1

/-- **Maximum principle step**: a bound on ‖a+b‖ ≥ δ (‖a‖, ‖b‖ ≤ C+2r) extends to
    ‖a‖, ‖b‖ ≤ C+r, by the maximum principle in a on the circle of radius r ≥ 2δ. -/
theorem norm_le_of_sum_ge_smc {F : ℂ → ℂ → ℂ} {C R₀ B r δ : ℝ} (hr : 0 < r) (hδ : 2 * δ ≤ r)
    (hR : C + 2 * r < R₀)
    (hd : ∀ b : ℂ, ‖b‖ < R₀ → DifferentiableOn ℂ (fun a => F a b) (ball 0 R₀))
    (hB : ∀ a b : ℂ, ‖a‖ ≤ C + 2 * r → ‖b‖ ≤ C + 2 * r → δ ≤ ‖a + b‖ → ‖F a b‖ ≤ B)
    {a b : ℂ} (ha : ‖a‖ ≤ C + r) (hb : ‖b‖ ≤ C + r) : ‖F a b‖ ≤ B := by
  by_cases hab : δ ≤ ‖a + b‖
  · exact hB a b (by linarith) (by linarith) hab
  push Not at hab
  have hbR : ‖b‖ < R₀ := by linarith
  have hsub : closedBall a r ⊆ ball (0 : ℂ) R₀ := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_zero_right]
    calc ‖x‖ = ‖(x - a) + a‖ := by ring_nf
      _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
      _ < R₀ := by linarith
  have hdc : DiffContOnCl ℂ (fun a' => F a' b) (ball a r) :=
    ((hd b hbR).mono (closure_ball a hr.ne' ▸ hsub)).diffContOnCl_ball le_rfl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (fun x hx => ?_)
    (subset_closure (mem_ball_self hr))
  rw [frontier_ball a hr.ne', mem_sphere, dist_eq_norm] at hx
  refine hB x b ?_ (by linarith) ?_
  · calc ‖x‖ = ‖(x - a) + a‖ := by ring_nf
      _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ C + 2 * r := by linarith
  · have : ‖x - a‖ ≤ ‖x + b‖ + ‖a + b‖ := by
      calc ‖x - a‖ = ‖(x + b) - (a + b)‖ := by ring_nf
        _ ≤ ‖x + b‖ + ‖a + b‖ := norm_sub_le _ _
    linarith

/-- **Torus Cauchy step**: with the bound B on ‖a‖, ‖b‖ ≤ C+r, ‖∂_a∂_b F‖ ≤ B/r² on
    ‖a‖, ‖b‖ ≤ C. -/
theorem norm_deriv_deriv_le_smc {F : ℂ → ℂ → ℂ} {C R₀ B r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : C + R ≤ R₀)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) {p | ‖p.1‖ < R₀ ∧ ‖p.2‖ < R₀})
    (hd₁ : ∀ b : ℂ, ‖b‖ < R₀ → DifferentiableOn ℂ (fun a => F a b) (ball 0 R₀))
    (hd₂ : ∀ a : ℂ, ‖a‖ < R₀ → DifferentiableOn ℂ (fun b => F a b) (ball 0 R₀))
    (hB : ∀ a b : ℂ, ‖a‖ ≤ C + r → ‖b‖ ≤ C + r → ‖F a b‖ ≤ B)
    {a b : ℂ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) :
    ‖deriv (fun a' => deriv (fun b' => F a' b') b) a‖ ≤ B / r ^ 2 := by
  have hsub : ∀ c : ℂ, ‖c‖ ≤ C → ball c R ⊆ ball (0 : ℂ) R₀ := by
    intro c hc x hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball, dist_zero_right]
    calc ‖x‖ = ‖(x - c) + c‖ := by ring_nf
      _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
      _ < R₀ := by linarith
  have hnorm : ∀ c x : ℂ, ‖c‖ ≤ C → x ∈ ball c R → ‖x‖ < R₀ := fun c x hc hx => by
    have := hsub c hc hx; rwa [mem_ball, dist_zero_right] at this
  exact norm_deriv_deriv_le_of_torus_twc (f := F) (c₁ := a) (c₂ := b) (r := r) (R := R)
    (M := B) hr hrR
    (hcont.mono fun p hp => ⟨hnorm a p.1 ha hp.1, hnorm b p.2 hb hp.2⟩)
    (fun b' hb' => (hd₁ b' (hnorm b b' hb hb')).mono (hsub a ha))
    (fun a' ha' => (hd₂ a' (hnorm a a' ha ha')).mono (hsub b hb))
    (fun a' b' ha' hb' => hB a' b' (by
        calc ‖a'‖ = ‖(a' - a) + a‖ := by ring_nf
          _ ≤ ‖a' - a‖ + ‖a‖ := norm_add_le _ _
          _ ≤ C + r := by linarith)
      (by
        calc ‖b'‖ = ‖(b' - b) + b‖ := by ring_nf
          _ ≤ ‖b' - b‖ + ‖b‖ := norm_add_le _ _
          _ ≤ C + r := by linarith))

end ZetaGap.Paper1
