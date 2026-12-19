/-
  ZetaGap/Paper1/S5ZetaInv.lean -- the holomorphic function 1/ζ and the L-series of
  μ restricted to the integers coprime to d (milestone M5c; inputs of the proof of
  Lemma lem:Ssum(b), lines 1588-1592 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`).

  * `zetaInv` is 1/ζ with the value 0 at s = 1. Mathlib's `riemannZeta 1` is a junk
    finite value, so `(riemannZeta 1)⁻¹` is not the value of the holomorphic function
    1/ζ at its zero s = 1; `zetaInv` is. It is holomorphic at s = 1 unconditionally
    (removable singularity, from Mathlib's `riemannZeta_residue_one`), and holomorphic
    on Re s > 1/2 under `ZetaRHBounds` (which contains ζ ≠ 0 there).
  * The bound |zetaInv(s)| ≤ C(ε)(|Im s|+3)^ε on Re s ≥ 1/2+ε, from the fields
    `zeta_pm` and `inv_bounded_low` of `ZetaRHBounds` (Lemma lem:zetaRH, a hypothesis).
  * E_d(s) := ∏_{p | d}(1 − p^{−s}), nonzero with |E_d(s)^{−1}| ≤ 4^{ω(d)} on Re s ≥ 1/2,
    and 2^{ω(d)} ≤ τ(d).
  * Σ_{(m,d)=1} μ(m) m^{−s} = E_d(s)^{−1} ζ(s)^{−1} on Re s > 1 (Mathlib's L-series of the
    trivial Dirichlet character mod d and its inverse L(χμ, s)).
-/
import ZetaGap.Paper1.ZetaRH
import ZetaGap.Paper1.S5Divisor

open Complex Filter Topology Set

namespace ZetaGap.Paper1

/-! ## The holomorphic function 1/ζ -/

/-- 1/ζ(s) as an entire-on-its-domain function: (ζ s)⁻¹ for s ≠ 1, and 0 at s = 1
    (the value of the holomorphic function 1/ζ at the pole of ζ). -/
noncomputable def zetaInv : ℂ → ℂ := Function.update (fun s => (riemannZeta s)⁻¹) 1 0

theorem zetaInv_of_ne_one {s : ℂ} (hs : s ≠ 1) : zetaInv s = (riemannZeta s)⁻¹ := by
  unfold zetaInv; rw [Function.update_of_ne hs]

theorem zetaInv_one : zetaInv 1 = 0 := by
  unfold zetaInv; rw [Function.update_self]

/-- Near s = 1 (punctured), ζ(s) ≠ 0 and |1/ζ(s)| ≤ 2|s − 1|. -/
theorem eventually_zeta_inv_le :
    ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ 2 * ‖s - 1‖ := by
  have h := riemannZeta_residue_one
  have hball : ∀ᶠ s in 𝓝[≠] (1 : ℂ), ‖(s - 1) * riemannZeta s - 1‖ < 1 / 2 := by
    have := (h.sub_const 1)
    rw [sub_self] at this
    exact this.norm.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hball, self_mem_nhdsWithin] with s hs hs1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hlow : 1 / 2 < ‖(s - 1) * riemannZeta s‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - (s - 1) * riemannZeta s)
    rw [sub_sub_cancel, norm_one, ← norm_neg, neg_sub] at this
    linarith
  have hz : riemannZeta s ≠ 0 := by
    intro h0; rw [h0, mul_zero, norm_zero] at hlow; linarith
  refine ⟨hz, ?_⟩
  have hinv : (riemannZeta s)⁻¹ = (s - 1) * ((s - 1) * riemannZeta s)⁻¹ := by
    field_simp
  rw [hinv, norm_mul, norm_inv]
  have hpos : 0 < ‖(s - 1) * riemannZeta s‖ := by linarith
  have : ‖(s - 1) * riemannZeta s‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos (by norm_num)]; linarith
  nlinarith [norm_nonneg (s - 1)]

/-- **1/ζ is holomorphic at s = 1** (with the value 0), unconditionally. -/
theorem differentiableAt_zetaInv_one : DifferentiableAt ℂ zetaInv 1 := by
  set f : ℂ → ℂ := fun s => (riemannZeta s)⁻¹ with hf
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 eventually_zeta_inv_le)
  have hd : DifferentiableOn ℂ f (Metric.ball 1 r \ {1}) := by
    intro s hs
    have hs1 : s ≠ 1 := hs.2
    have hz := (hball (Metric.mem_ball.1 hs.1) hs1).1
    exact ((differentiableAt_riemannZeta hs1).inv hz).differentiableWithinAt
  have hb : BddAbove (norm ∘ f '' (Metric.ball 1 r \ {1})) := by
    refine ⟨2 * r, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h1 := (hball (Metric.mem_ball.1 hs.1) hs.2).2
    have h2 : ‖s - 1‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hs.1
    simp only [Function.comp_apply, hf]
    linarith
  have hlim : Tendsto f (𝓝[≠] 1) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℂ => 2 * ‖s - 1‖) (𝓝[≠] 1) (𝓝 0) := by
      have : Tendsto (fun s : ℂ => 2 * ‖s - 1‖) (𝓝 1) (𝓝 (2 * ‖(1 : ℂ) - 1‖)) :=
        ((continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto 1)
      rw [sub_self, norm_zero, mul_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_zeta_inv_le] with s hs
    exact hs.2
  have hD := Complex.differentiableOn_update_limUnder_of_bddAbove
    (Metric.ball_mem_nhds 1 hr) hd hb
  rw [hlim.limUnder_eq] at hD
  exact hD.differentiableAt (Metric.ball_mem_nhds 1 hr)

/-- Under `ZetaRHBounds`, `zetaInv` is holomorphic at every s with Re s > 1/2. -/
theorem differentiableAt_zetaInv (hZ : ZetaRHBounds) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ zetaInv s := by
  by_cases hs1 : s = 1
  · rw [hs1]; exact differentiableAt_zetaInv_one
  · have hz := hZ.riemannZeta_ne_zero hs hs1
    have hev : (fun s => (riemannZeta s)⁻¹) =ᶠ[𝓝 s] zetaInv := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
      exact (zetaInv_of_ne_one hw).symm
    exact ((differentiableAt_riemannZeta hs1).inv hz).congr_of_eventuallyEq hev.symm

/-- **The bound for 1/ζ** (Lemma lem:zetaRH, through `ZetaRHBounds`): for 0 < ε ≤ 1/16
    there is C ≥ 0 with |zetaInv(s)| ≤ C(|Im s| + 3)^ε on Re s ≥ 1/2 + ε. -/
theorem exists_norm_zetaInv_le (hZ : ZetaRHBounds) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 + ε ≤ s.re → ‖zetaInv s‖ ≤ C * (|s.im| + 3) ^ ε := by
  obtain ⟨C₁, hC₁⟩ := hZ.zeta_pm ε hε hε1
  obtain ⟨C₂, hC₂⟩ := hZ.inv_bounded_low ε hε hε1
  refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun s hs => ?_⟩
  have hpow : 1 ≤ (|s.im| + 3) ^ ε := Real.one_le_rpow (by linarith [abs_nonneg s.im]) hε.le
  have hM : 0 ≤ max (max C₁ C₂) 0 := le_max_right _ _
  by_cases hs1 : s = 1
  · rw [hs1, zetaInv_one, norm_zero]; positivity
  rw [zetaInv_of_ne_one hs1]
  rcases le_or_gt 2 |s.im| with h2 | h2
  · have := (hC₁ s hs h2).2.2
    calc ‖(riemannZeta s)⁻¹‖ ≤ C₁ * (|s.im| + 3) ^ ε := this
      _ ≤ max (max C₁ C₂) 0 * (|s.im| + 3) ^ ε :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
            (by linarith)
  · have := (hC₂ s hs h2.le hs1).2
    calc ‖(riemannZeta s)⁻¹‖ ≤ C₂ := this
      _ ≤ max (max C₁ C₂) 0 := (le_max_right _ _).trans (le_max_left _ _)
      _ ≤ max (max C₁ C₂) 0 * (|s.im| + 3) ^ ε := le_mul_of_one_le_right hM hpow

/-! ## The finite Euler factor E_d(s) = ∏_{p | d} (1 − p^{−s}) -/

/-- E_d(s) := ∏_{p | d} (1 − p^{−s}). -/
noncomputable def Efac (d : ℕ) (s : ℂ) : ℂ := ∏ p ∈ d.primeFactors, (1 - (p : ℂ) ^ (-s))

/-- |1 − p^{−s}| ≥ 1/4 for p prime and Re s ≥ 1/2. -/
theorem norm_one_sub_prime_cpow_ge {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    1 / 4 ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
  have hp0 : 0 < p := hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hn : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [norm_natCast_cpow_of_pos hp0]; simp
  have hle : (p : ℝ) ^ (-s.re) ≤ 3 / 4 := by
    have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
    have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      rw [show ((3 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num]
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
  rw [norm_one, hn] at this
  linarith

theorem Efac_ne_zero (d : ℕ) {s : ℂ} (hs : 1 / 2 ≤ s.re) : Efac d s ≠ 0 := by
  unfold Efac
  rw [Finset.prod_ne_zero_iff]
  intro p hp h0
  have := norm_one_sub_prime_cpow_ge (Nat.prime_of_mem_primeFactors hp) hs
  rw [h0, norm_zero] at this
  norm_num at this

/-- |E_d(s)^{−1}| ≤ 4^{ω(d)} on Re s ≥ 1/2. -/
theorem norm_Efac_inv_le (d : ℕ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖(Efac d s)⁻¹‖ ≤ 4 ^ d.primeFactors.card := by
  unfold Efac
  rw [← Finset.prod_inv_distrib, norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  have := norm_one_sub_prime_cpow_ge (Nat.prime_of_mem_primeFactors hp) hs
  rw [norm_inv]
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

theorem differentiable_Efac (d : ℕ) : Differentiable ℂ (Efac d) := by
  intro s
  unfold Efac
  refine DifferentiableAt.fun_finsetProd fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiableAt_id.neg.const_cpow (Or.inl hp0)).const_sub 1

/-- 2^{ω(d)} ≤ τ(d) for d ≥ 1. -/
theorem two_pow_card_primeFactors_le_card_divisors {d : ℕ} (hd : d ≠ 0) :
    2 ^ d.primeFactors.card ≤ d.divisors.card := by
  rw [Nat.card_divisors hd, ← Finset.prod_const]
  refine Finset.prod_le_prod fun p hp => ?_
  have : 1 ≤ d.factorization p :=
    (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hd
      (Nat.dvd_of_mem_primeFactors hp))
  omega

/-! ## The L-series of μ restricted to the integers coprime to d -/

/-- The arithmetic function m ↦ μ(m) 1_{(m,d)=1}. -/
noncomputable def muCop (d : ℕ) (m : ℕ) : ℂ :=
  if m.Coprime d then (ArithmeticFunction.moebius m : ℂ) else 0

/-- **Σ_{(m,d)=1} μ(m) m^{−s} = E_d(s)^{−1} ζ(s)^{−1}** for d ≥ 1 and Re s > 1. -/
theorem LSeries_muCop {d : ℕ} (hd : d ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    LSeries (muCop d) s = (Efac d s)⁻¹ * zetaInv s := by
  have : NeZero d := ⟨hd⟩
  set χ : DirichletCharacter ℂ d := 1
  have hfun : ((fun n : ℕ => χ n) * fun n => (ArithmeticFunction.moebius n : ℂ)) = muCop d := by
    funext m
    simp only [Pi.mul_apply, muCop]
    by_cases hm : m.Coprime d
    · rw [ite_eq_left hm, MulChar.one_apply ((ZMod.isUnit_iff_coprime m d).2 hm), one_mul]
    · rw [ite_eq_right hm, MulChar.map_nonunit _ (fun h => hm ((ZMod.isUnit_iff_coprime m d).1 h)),
        zero_mul]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [hfun] at hmul
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hL : LSeries (fun n : ℕ => χ n) s = Efac d s * riemannZeta s := by
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1
  rw [hL] at hmul
  rw [zetaInv_of_ne_one hs1, ← mul_inv]
  exact (eq_inv_of_mul_eq_one_right hmul)

end ZetaGap.Paper1
