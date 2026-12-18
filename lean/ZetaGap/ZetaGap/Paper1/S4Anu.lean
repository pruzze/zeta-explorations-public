/-
  ZetaGap/Paper1/S4Anu.lean -- Proposition prop:Anu of paper 1 (Section 4.4, lines 992-1034 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6c).

  The proposition (lines 992-1002): for ψ non-principal modulo K with L(s,ψ) ≠ 0 on
  Re s > 1/2, 0 < ε ≤ 1/16 and d ≥ 1, A_ν(s,ψ,d) := Σ_m a_ν(md)ψ(m)m^{−s} continues
  holomorphically to Re s > 1/2, and |A_ν(s,ψ,d)| ≤ C(ε,P)(dK(|t|+3))^{5ε} for σ ≥ 1/2+2ε.

  Proved here, for the continuations `A1cont`, `A2cont` (S4AnuDefs.lean):
  * `A1cont_eq`, `A2cont_eq`: they equal A₁, A₂ on Re s > 1 (lines 1012-1024, via S4Shift);
  * `differentiableOn_A1cont`, `differentiableOn_A2cont`: holomorphy on Re s > 1/2 ("each
    factor is holomorphic on Re s > 1/2", line 1025);
  * `propAnu`: the bound, by the paper's proof (lines 1025-1033). The constant depends only
    on ε and P (it is chosen before θ, q, K, ψ, d, s). Hypothesis: `LindelofBounds` (the
    literature input of Lemma lem:lindelof, S4Lindelof.lean); Theorem thm:mollsum is applied
    with the continuation of 1/L(u,ψ) taken to be u ↦ L(u,ψ)^{−1} itself (holomorphic on
    Re u > 1/2 by the non-vanishing hypothesis).

  The constant: with C_L from `lemLindelof`, M = C(ε,P) from `mollsum` and T from
  `exists_tau4_kappa_log_le` (exponent 5ε), c₁ = 2ε^{−1}C_L² + 4 bounds F₁ against
  X^{2ε} log 3d, c₂ = 2C_L + 2ε^{−1}C_L bounds F₂ against κ(d) log(3d) X^ε, and
  C = c₁c₂T + c₁c₂²(M C_L)T.

  Junk values: `LFunction ψ` is entire (ψ ≠ 1); `(LFunction ψ s)⁻¹` and L'/L are used only
  where L(s,ψ) ≠ 0 (Re s > 1/2); logs are of naturals ≥ 1.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4AnuDefs
import ZetaGap.Paper1.S4Lindelof
import ZetaGap.Paper1.S4Mollsum
import ZetaGap.Paper1.ContourIdentity

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-! ## Agreement with the Dirichlet series on Re s > 1 -/

/-- F₁(s;d₁) closed form = Dirichlet series for d₁ ≥ 1, Re s > 1 (lines 1016-1018). -/
theorem F1c_eq_F1ser {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) {d1 : ℕ} (hd1 : 0 < d1)
    {s : ℂ} (hs : 1 < s.re) : F1c ψ d1 s = F1ser ψ d1 s := by
  unfold F1c
  split_ifs with h1 hpp
  · subst h1; exact (F1ser_one ψ hs).symm
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    rw [Nat.Prime.pow_minFac hp hk.ne', F1ser_prime_pow ψ hp hk hs]
  · exact (F1ser_eq_zero ψ h1 hpp s).symm

/-- F₂(s;g;d₂) closed form = Dirichlet series for g, d₂ ≥ 1, Re s > 1 (lines 1019-1023). -/
theorem F2c_eq_F2ser {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) {g d2 : ℕ} (hg : 0 < g)
    (hd2 : 0 < d2) {s : ℂ} (hs : 1 < s.re) : F2c ψ g d2 s = F2ser ψ g d2 s :=
  (F2ser_eq ψ hg hd2 hs).symm

/-- `A1cont` agrees with A₁(s,ψ,d) on Re s > 1 (line 1024). -/
theorem A1cont_eq {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) {d : ℕ} (hd : 0 < d) {s : ℂ}
    (hs : 1 < s.re) : A1cont ψ d s = Apsi (cplxAF a1) ψ d s := by
  rw [Apsi_a1_eq ψ hd hs]
  unfold A1cont
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨h1, h2⟩ := pos_of_mem_dA hx
  rw [F1c_eq_F1ser ψ h1 hs, F2c_eq_F2ser ψ h1 h2 hs]

/-- `A2cont` agrees with A₂(s,ψ,d) on Re s > 1 (lines 1012-1015). -/
theorem A2cont_eq (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {K : ℕ} [NeZero K]
    (ψ : DirichletCharacter ℂ K) {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : 1 < s.re) :
    A2cont θ P q ψ d s = Apsi (cplxAF (a2 θ P q)) ψ d s := by
  rw [Apsi_a2_eq θ P q ψ hd hs]
  unfold A2cont
  congr 1
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun x' hx' =>
    Finset.sum_congr rfl fun x'' hx'' => ?_
  obtain ⟨h1, -⟩ := pos_of_mem_dA hx
  obtain ⟨h1', -⟩ := pos_of_mem_dA hx'
  obtain ⟨h1'', -⟩ := pos_of_mem_dA hx''
  rw [F1c_eq_F1ser ψ h1 hs, F2c_eq_F2ser ψ h1 h1' hs,
    F2c_eq_F2ser ψ (Nat.mul_pos h1 h1') h1'' hs]

/-! ## Holomorphy on Re s > 1/2 (line 1025) -/

/-- The derivative of an entire function is entire. -/
theorem differentiable_deriv_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) := by
  have h : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  exact differentiableOn_univ.mp h.deriv.differentiableOn

/-- 1 − ψ(p)p^{−s} ≠ 0 for p ≥ 2 and Re s > 0. -/
theorem one_sub_char_cpow_ne_zero {K : ℕ} (ψ : DirichletCharacter ℂ K) {p : ℕ} (hp : 2 ≤ p)
    {s : ℂ} (hs : 0 < s.re) : 1 - ψ (p : ZMod K) * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have hle := norm_PhiE_term_le ψ (by omega : 0 < p) s
  have h1 : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < p)) (by linarith)
  rw [sub_eq_zero] at h
  rw [← h, norm_one] at hle
  linarith

theorem differentiableAt_F1c {K : ℕ} [NeZero K] {ψ : DirichletCharacter ℂ K} (hψ : ψ ≠ 1)
    (hnz : ∀ s : ℂ, 1 / 2 < s.re → LFunction ψ s ≠ 0) (d1 : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (F1c ψ d1) s := by
  unfold F1c
  split_ifs with h1 hpp
  · exact ((differentiable_deriv_LFunction hψ s).div (differentiable_LFunction hψ s)
      (hnz s hs)).neg
  · have hp2 : 2 ≤ d1.minFac := (Nat.minFac_prime hpp.ne_one).two_le
    refine (differentiableAt_const _).div ?_
      (one_sub_char_cpow_ne_zero ψ hp2 (by linarith))
    exact (hasDerivAt_PhiE_factor ψ (by omega) s).differentiableAt
  · exact differentiableAt_const _

theorem differentiable_F2c {K : ℕ} [NeZero K] {ψ : DirichletCharacter ℂ K} (hψ : ψ ≠ 1)
    (g d2 : ℕ) : Differentiable ℂ (F2c ψ g d2) := by
  have hLP : Differentiable ℂ (fun u => LFunction ψ u * PhiE ψ g u) :=
    (differentiable_LFunction hψ).mul (differentiable_PhiE ψ g)
  unfold F2c
  exact (hLP.const_mul _).sub (differentiable_deriv_of_entire hLP)

theorem differentiable_Bsum (P : Polynomial ℝ) (y : ℝ) {K : ℕ} (ψ : DirichletCharacter ℂ K)
    (d e : ℕ) : Differentiable ℂ (Bsum P y ψ d e) := by
  unfold Bsum
  apply Differentiable.fun_sum
  intro m hm
  have hm0 : (m : ℂ) ≠ 0 := by
    have : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    exact_mod_cast (by omega : m ≠ 0)
  exact (differentiable_id.neg.const_cpow (Or.inl hm0)).const_mul _

/-- **A₁(s,ψ,d) continues holomorphically to Re s > 1/2** (line 1025). -/
theorem differentiableOn_A1cont {K : ℕ} [NeZero K] {ψ : DirichletCharacter ℂ K} (hψ : ψ ≠ 1)
    (hnz : ∀ s : ℂ, 1 / 2 < s.re → LFunction ψ s ≠ 0) (d : ℕ) :
    DifferentiableOn ℂ (A1cont ψ d) {s | 1 / 2 < s.re} := by
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold A1cont
  exact DifferentiableAt.fun_sum fun x _ =>
    (differentiableAt_F1c hψ hnz x.1 hs).mul (differentiable_F2c hψ x.1 x.2 s)

/-- **A₂(s,ψ,d) continues holomorphically to Re s > 1/2** (line 1025). -/
theorem differentiableOn_A2cont (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {K : ℕ} [NeZero K]
    {ψ : DirichletCharacter ℂ K} (hψ : ψ ≠ 1)
    (hnz : ∀ s : ℂ, 1 / 2 < s.re → LFunction ψ s ≠ 0) (d : ℕ) :
    DifferentiableOn ℂ (A2cont θ P q ψ d) {s | 1 / 2 < s.re} := by
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold A2cont
  refine DifferentiableAt.neg (DifferentiableAt.fun_sum fun x _ =>
    DifferentiableAt.fun_sum fun x' _ => DifferentiableAt.fun_sum fun x'' _ => ?_)
  exact (((differentiableAt_F1c hψ hnz x.1 hs).mul (differentiable_F2c hψ _ _ s)).mul
    (differentiable_F2c hψ _ _ s)).mul (differentiable_Bsum _ _ ψ _ _ s)


/-! ## The bound of Proposition prop:Anu (lines 999-1001, proof lines 1025-1033) -/

/-- log(3d) ≥ 1 for d ≥ 1. -/
theorem one_le_log_three_mul {d : ℕ} (hd : 1 ≤ d) : 1 ≤ Real.log (3 * d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : Real.exp 1 ≤ 3 * d := by
    have := Real.exp_one_lt_d9; linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 1) he

/-- log m ≤ log(3d) for m ∣ d, d ≥ 1. -/
theorem log_le_log_three_mul_of_dvd {d m : ℕ} (hd : 1 ≤ d) (hm : m ∣ d) :
    Real.log m ≤ Real.log (3 * d) := by
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm hd
  have hmd : (m : ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd hm
  exact Real.log_le_log (by exact_mod_cast hm0) (by linarith)

/-- (2X)^a ≤ 2X^a for X ≥ 0 and 0 ≤ a ≤ 1. -/
theorem two_mul_rpow_le {X a : ℝ} (hX : 0 ≤ X) (ha1 : a ≤ 1) :
    (2 * X) ^ a ≤ 2 * X ^ a := by
  rw [Real.mul_rpow (by norm_num) hX]
  have h2 : (2 : ℝ) ^ a ≤ 2 := by
    calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
      _ = 2 := Real.rpow_one 2
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The bound on F₁ (line 1030): |F₁(s;d₁)| ≤ (2ε^{−1}C² + 4) X^{2ε} log(3d) for d₁ ∣ d,
    from |(L'/L)(s,ψ)| ≤ ε^{−1}C²(2X)^{2ε} (d₁ = 1) and |log p/(1 − ψ(p)p^{−s})| ≤ 4 log p
    (d₁ = p^a, Re s ≥ 1/2). -/
theorem norm_F1c_le {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) {ε C X : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hX : 1 ≤ X) {d d1 : ℕ} (hd : 1 ≤ d) (hd1 : d1 ∣ d) {s : ℂ}
    (hs : 1 / 2 ≤ s.re)
    (hLL : ‖deriv (LFunction ψ) s / LFunction ψ s‖ ≤ ε⁻¹ * C ^ 2 * (2 * X) ^ (2 * ε)) :
    ‖F1c ψ d1 s‖ ≤ (2 * ε⁻¹ * C ^ 2 + 4) * X ^ (2 * ε) * Real.log (3 * d) := by
  have hlog := one_le_log_three_mul hd
  have hXe : 1 ≤ X ^ (2 * ε) := Real.one_le_rpow hX (by positivity)
  have h0 : 0 ≤ ε⁻¹ * C ^ 2 := by positivity
  have hRHS : 0 ≤ (2 * ε⁻¹ * C ^ 2 + 4) * X ^ (2 * ε) * Real.log (3 * d) := by positivity
  unfold F1c
  split_ifs with h1 hpp
  · rw [norm_neg]
    have h2X := two_mul_rpow_le (X := X) (a := 2 * ε) (by linarith) (by linarith)
    calc _ ≤ ε⁻¹ * C ^ 2 * (2 * X) ^ (2 * ε) := hLL
      _ ≤ ε⁻¹ * C ^ 2 * (2 * X ^ (2 * ε)) := mul_le_mul_of_nonneg_left h2X h0
      _ = (2 * ε⁻¹ * C ^ 2) * X ^ (2 * ε) * 1 := by ring
      _ ≤ (2 * ε⁻¹ * C ^ 2 + 4) * X ^ (2 * ε) * Real.log (3 * d) := by
          gcongr; linarith
  · set p := d1.minFac with hpdef
    have hpp' : p.Prime := Nat.minFac_prime hpp.ne_one
    have hpd : p ∣ d := (Nat.minFac_dvd d1).trans hd1
    have hlogp : Real.log p ≤ Real.log (3 * d) := log_le_log_three_mul_of_dvd hd hpd
    have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp'.one_lt.le)
    have hz := norm_PhiE_term_le_half ψ hpp' hs
    have hq := prime_rpow_neg_half_le hpp'
    have hw : (1 / 4 : ℝ) ≤ ‖1 - ψ (p : ZMod K) * (p : ℂ) ^ (-s)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (ψ (p : ZMod K) * (p : ℂ) ^ (-s))
      rw [norm_one] at this; linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogp0,
      div_le_iff₀ (by linarith)]
    calc Real.log p ≤ Real.log (3 * d) := hlogp
      _ = 4 * 1 * Real.log (3 * d) * (1 / 4) := by ring
      _ ≤ (2 * ε⁻¹ * C ^ 2 + 4) * X ^ (2 * ε) * Real.log (3 * d) * (1 / 4) := by
          gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hw hRHS
  · rw [norm_zero]; exact hRHS

/-- The bound on F₂ (line 1030): |F₂(s;g;d₂)| ≤ (2C + 2ε^{−1}C) κ(d) log(3d) X^ε for g, d₂ ∣ d,
    from |L(s,ψ)| ≤ C X^ε, |L'(s,ψ)| ≤ ε^{−1}C(2X)^ε, |Φ| ≤ κ(g), |Φ'| ≤ κ(g) log g. -/
theorem norm_F2c_le {K : ℕ} [NeZero K] {ψ : DirichletCharacter ℂ K} (hψ : ψ ≠ 1) {ε C X : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C) (hX : 1 ≤ X) {d g d2 : ℕ} (hd : 1 ≤ d)
    (hg : g ∣ d) (hd2 : d2 ∣ d) {s : ℂ} (hs : 1 / 2 ≤ s.re)
    (hLs : ‖LFunction ψ s‖ ≤ C * X ^ ε)
    (hL's : ‖deriv (LFunction ψ) s‖ ≤ ε⁻¹ * C * (2 * X) ^ ε) :
    ‖F2c ψ g d2 s‖ ≤ (2 * C + 2 * ε⁻¹ * C) * kappaH d * Real.log (3 * d) * X ^ ε := by
  have hd0 : d ≠ 0 := by omega
  have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg hd
  have hd21 : 1 ≤ d2 := Nat.pos_of_dvd_of_pos hd2 hd
  have hlog := one_le_log_three_mul hd
  have hκ : kappaH g ≤ kappaH d := kappaH_le_of_dvd hd0 hg
  have hκ1 := one_le_kappaH d
  have hΦ : ‖PhiE ψ g s‖ ≤ kappaH d := (norm_PhiE_le ψ g hs).trans hκ
  have hΦ' : ‖deriv (PhiE ψ g) s‖ ≤ kappaH d * Real.log (3 * d) :=
    (norm_deriv_PhiE_le ψ hg1 hs).trans (mul_le_mul hκ (log_le_log_three_mul_of_dvd hd hg)
      (Real.log_nonneg (by exact_mod_cast hg1)) (kappaH_pos d).le)
  have hlog2 : Real.log d2 ≤ Real.log (3 * d) := log_le_log_three_mul_of_dvd hd hd2
  have hlog20 : 0 ≤ Real.log d2 := Real.log_nonneg (by exact_mod_cast hd21)
  have hXe0 : 0 ≤ X ^ ε := by positivity
  have h2X : ‖deriv (LFunction ψ) s‖ ≤ 2 * ε⁻¹ * C * X ^ ε := by
    have := two_mul_rpow_le (X := X) (a := ε) (by linarith) hε1
    calc _ ≤ ε⁻¹ * C * (2 * X) ^ ε := hL's
      _ ≤ ε⁻¹ * C * (2 * X ^ ε) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hder : deriv (fun u => LFunction ψ u * PhiE ψ g u) s =
      deriv (LFunction ψ) s * PhiE ψ g s + LFunction ψ s * deriv (PhiE ψ g) s :=
    deriv_mul (differentiable_LFunction hψ s) (differentiable_PhiE ψ g s)
  unfold F2c
  rw [hder]
  set L := Real.log (3 * d)
  set κ := kappaH d
  have hn1 : ‖(Real.log d2 : ℂ) * (LFunction ψ s * PhiE ψ g s)‖ ≤ L * (C * X ^ ε) * κ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog20, ← mul_assoc]
    gcongr
  have hn2 : ‖deriv (LFunction ψ) s * PhiE ψ g s‖ ≤ (2 * ε⁻¹ * C * X ^ ε) * κ := by
    rw [norm_mul]; gcongr
  have hn3 : ‖LFunction ψ s * deriv (PhiE ψ g) s‖ ≤ (C * X ^ ε) * (κ * L) := by
    rw [norm_mul]; gcongr
  calc _ ≤ ‖(Real.log d2 : ℂ) * (LFunction ψ s * PhiE ψ g s)‖ +
        (‖deriv (LFunction ψ) s * PhiE ψ g s‖ + ‖LFunction ψ s * deriv (PhiE ψ g) s‖) :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ L * (C * X ^ ε) * κ + ((2 * ε⁻¹ * C * X ^ ε) * κ + (C * X ^ ε) * (κ * L)) := by
        gcongr
    _ ≤ L * (C * X ^ ε) * κ + ((2 * ε⁻¹ * C * X ^ ε) * κ * L + (C * X ^ ε) * (κ * L)) := by
        have : 0 ≤ (2 * ε⁻¹ * C * X ^ ε) * κ := by positivity
        nlinarith
    _ = (2 * C + 2 * ε⁻¹ * C) * κ * L * X ^ ε := by ring

/-- X^{5ε} d^{5ε} = (dK(|t|+3))^{5ε}. -/
theorem X_rpow_mul_d_rpow (K d : ℕ) (t a : ℝ) :
    ((K : ℝ) * (|t| + 3)) ^ a * (d : ℝ) ^ a = ((d : ℝ) * K * (|t| + 3)) ^ a := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1; ring

/-- The two-fold sum A₁ has at most τ₄(d) terms, each bounded by b₁b₂. -/
theorem norm_A1cont_le {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) {d : ℕ} {s : ℂ}
    {b1 b2 : ℝ} (hb1 : 0 ≤ b1)
    (hF1 : ∀ d1 : ℕ, d1 ∣ d → ‖F1c ψ d1 s‖ ≤ b1)
    (hF2 : ∀ g d2 : ℕ, g ∣ d → d2 ∣ d → ‖F2c ψ g d2 s‖ ≤ b2) :
    ‖A1cont ψ d s‖ ≤ (tauJ 4 d : ℝ) * (b1 * b2) := by
  unfold A1cont
  refine (norm_sum_le _ _).trans ?_
  have hb2 : 0 ≤ b2 := (norm_nonneg _).trans (hF2 1 1 (one_dvd d) (one_dvd d))
  calc _ ≤ ∑ _x ∈ d.divisorsAntidiagonal, b1 * b2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have h1 : x.1 ∣ d := Dvd.intro _ hx'.1
        have h2 : x.2 ∣ d := Dvd.intro_left _ hx'.1
        rw [norm_mul]
        exact mul_le_mul (hF1 _ h1) (hF2 _ _ h1 h2) (norm_nonneg _) hb1
    _ = ((d.divisorsAntidiagonal.card : ℕ) : ℝ) * (b1 * b2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_two_fold_le d) (by positivity)

/-- The four-fold sum A₂ has τ₄(d) terms, each bounded by b₁b₂²b₃. -/
theorem norm_A2cont_le (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {K : ℕ} [NeZero K]
    (ψ : DirichletCharacter ℂ K) {d : ℕ} {s : ℂ} {b1 b2 b3 : ℝ} (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (hF1 : ∀ d1 : ℕ, d1 ∣ d → ‖F1c ψ d1 s‖ ≤ b1)
    (hF2 : ∀ g d2 : ℕ, g ∣ d → d2 ∣ d → ‖F2c ψ g d2 s‖ ≤ b2)
    (hB : ∀ a b : ℕ, a * b = d → ‖Bsum P (ylen θ q) ψ a b s‖ ≤ b3) :
    ‖A2cont θ P q ψ d s‖ ≤ (tauJ 4 d : ℝ) * (b1 * b2 * b2 * b3) := by
  unfold A2cont
  rw [norm_neg, ← card_four_fold, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' hx' => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x'' hx'' => ?_)
  have e1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have e2 := (Nat.mem_divisorsAntidiagonal.mp hx').1
  have e3 := (Nat.mem_divisorsAntidiagonal.mp hx'').1
  have hd4 : x.1 * x'.1 * x''.1 * x''.2 = d := by rw [← e1, ← e2, ← e3]; ring
  have h1 : x.1 ∣ d := Dvd.intro _ e1
  have h2 : x'.1 ∣ d := (Dvd.intro _ e2).trans (Dvd.intro_left _ e1)
  have h12 : x.1 * x'.1 ∣ d := ⟨x''.1 * x''.2, by rw [← hd4]; ring⟩
  have h3 : x''.1 ∣ d := ⟨x.1 * x'.1 * x''.2, by rw [← hd4]; ring⟩
  rw [one_mul, norm_mul, norm_mul, norm_mul]
  have b1' := hF1 _ h1
  have b2' := hF2 _ _ h1 h2
  have b3' := hF2 _ _ h12 h3
  have b4' := hB _ _ hd4
  gcongr

/-- The arithmetic of the last step for A₁: τ(c₁X₂L)(c₂κLX₁) ≤ c₁c₂(τκ³L³X₅) when
    X₂X₁ ≤ X₅, κ, L ≥ 1. -/
theorem A1_arith {τ κ L X1 X2 X5 c1 c2 : ℝ} (hτ : 0 ≤ τ) (hκ : 1 ≤ κ) (hL : 1 ≤ L)
    (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) (hX : X2 * X1 ≤ X5) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    τ * (c1 * X2 * L * (c2 * κ * L * X1)) ≤ c1 * c2 * (τ * κ ^ 3 * L ^ 3 * X5) := by
  have hk : κ ≤ κ ^ 3 := le_self_pow₀ hκ (by norm_num)
  have hl : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
  calc τ * (c1 * X2 * L * (c2 * κ * L * X1)) = c1 * c2 * (τ * κ * L ^ 2 * (X2 * X1)) := by ring
    _ ≤ c1 * c2 * (τ * κ ^ 3 * L ^ 3 * X5) := by gcongr

/-- **Proposition prop:Anu**, the bound (lines 999-1001, proof lines 1025-1033): for
    0 < ε ≤ 1/16 and P with P(0) = 0 there is C = C(ε,P) such that for every θ, q with
    y = q^θ ≥ 2, every non-principal ψ modulo K ≥ 2 with L(s,ψ) ≠ 0 on Re s > 1/2, every d ≥ 1
    and σ ≥ 1/2+2ε, the continuations of A₁ and A₂ (`A1cont`, `A2cont`; they agree with
    A_ν(s,ψ,d) on Re s > 1 by `A1cont_eq`, `A2cont_eq` and are holomorphic on Re s > 1/2 by
    `differentiableOn_A1cont`, `differentiableOn_A2cont`) satisfy
      |A_ν(s,ψ,d)| ≤ C (dK(|t|+3))^{5ε}.
    Hypothesis: `LindelofBounds` (the literature input of Lemma lem:lindelof). The proof is
    the paper's: F₁ ≪ X^{2ε} log 3d, F₂ ≪ κ(d) log(3d) X^ε (Lemma lem:lindelof and the bounds
    on Φ), B ≪ κ(d) X^ε (Theorem thm:mollsum with 1/L as the continuation of 1/L), τ₄(d)
    terms, and τ₄(d)κ(d)³(log 3d)³ ≪ d^{5ε}. -/
theorem propAnu (hL : LindelofBounds) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : ℝ) (q : ℕ), 2 ≤ ylen θ q → ∀ (K : ℕ) [NeZero K]
      (ψ : DirichletCharacter ℂ K), 2 ≤ K → ψ ≠ 1 →
      (∀ s : ℂ, 1 / 2 < s.re → LFunction ψ s ≠ 0) → ∀ d : ℕ, 1 ≤ d →
      ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re →
        ‖A1cont ψ d s‖ ≤ C * ((d : ℝ) * K * (|s.im| + 3)) ^ (5 * ε) ∧
        ‖A2cont θ P q ψ d s‖ ≤ C * ((d : ℝ) * K * (|s.im| + 3)) ^ (5 * ε) := by
  obtain ⟨CL, hCL0, hCL⟩ := lemLindelof hL hε hε1
  obtain ⟨M, hM0, hM⟩ := mollsum hε hε1 hP0
  obtain ⟨T, hT0, hT⟩ := exists_tau4_kappa_log_le (ε := 5 * ε) (by positivity)
  obtain ⟨c1, hc1⟩ : ∃ c, c = 2 * ε⁻¹ * CL ^ 2 + 4 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = 2 * CL + 2 * ε⁻¹ * CL := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  have hc20 : 0 ≤ c2 := by rw [hc2]; positivity
  have hMCL : 0 ≤ M * CL := mul_nonneg hM0 hCL0
  refine ⟨c1 * c2 * T + c1 * c2 ^ 2 * (M * CL) * T, by positivity, ?_⟩
  intro θ q hy K _ ψ hK hψ hnz d hd s hs
  obtain ⟨hi, hii, hiii⟩ := hCL K ψ hK hψ hnz
  have hs' : 1 / 2 + ε ≤ s.re := by linarith
  have hs2 : 1 / 2 ≤ s.re := by linarith
  have hd0 : d ≠ 0 := by omega
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (K : ℝ) * (|s.im| + 3) := ⟨_, rfl⟩
  have hX : 1 ≤ X := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    have : 0 ≤ |s.im| := abs_nonneg _
    rw [hXdef]; nlinarith
  have hLs : ‖LFunction ψ s‖ ≤ CL * X ^ ε := hXdef ▸ (hi s hs').1
  have hL's : ‖deriv (LFunction ψ) s‖ ≤ ε⁻¹ * CL * (2 * X) ^ ε := by
    have := (hii s hs 1).1
    rw [hXdef]; simpa [iteratedDeriv_one] using this
  have hLL : ‖deriv (LFunction ψ) s / LFunction ψ s‖ ≤ ε⁻¹ * CL ^ 2 * (2 * X) ^ (2 * ε) :=
    hXdef ▸ (hiii s hs).2
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (3 * d) := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = kappaH d := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := hLdef ▸ one_le_log_three_mul hd
  have hκ1 : 1 ≤ κ := hκdef ▸ one_le_kappaH d
  have hF1 : ∀ d1 : ℕ, d1 ∣ d → ‖F1c ψ d1 s‖ ≤ c1 * X ^ (2 * ε) * L := fun d1 h => by
    rw [hc1, hLdef]; exact norm_F1c_le ψ hε (by linarith) hX hd h hs2 hLL
  have hF2 : ∀ g d2 : ℕ, g ∣ d → d2 ∣ d → ‖F2c ψ g d2 s‖ ≤ c2 * κ * L * X ^ ε :=
    fun g d2 hg hd2 => by
      rw [hc2, hκdef, hLdef]
      exact norm_F2c_le hψ hε (by linarith) hCL0 hX hd hg hd2 hs2 hLs hL's
  have hB : ∀ a b : ℕ, a * b = d →
      ‖Bsum P (ylen θ q) ψ a b s‖ ≤ (M * CL) * κ * X ^ ε := by
    intro a b hab
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hab ▸ hd0))
    have hb : 1 ≤ b := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hab ▸ hd0))
    have hHd : DifferentiableOn ℂ (fun u => (LFunction ψ u)⁻¹) {u | 1 / 2 < u.re} :=
      fun u hu => ((differentiable_LFunction hψ u).inv (hnz u hu)).differentiableWithinAt
    have := hM K ψ CL (fun u => (LFunction ψ u)⁻¹) hHd (fun u _ => rfl)
      (fun u hu => (hi u hu).2) a b ha hb (ylen θ q) hy s hs
    rw [hab, ← hκdef, ← hXdef] at this
    exact this
  have hX1 : 0 ≤ X ^ ε := by positivity
  have hX2 : 0 ≤ X ^ (2 * ε) := by positivity
  have hX5 : X ^ (2 * ε) * X ^ ε * X ^ ε * X ^ ε = X ^ (5 * ε) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith),
      ← Real.rpow_add (by linarith)]
    congr 1; ring
  have hX3 : X ^ (2 * ε) * X ^ ε ≤ X ^ (5 * ε) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ((d : ℝ) * K * (|s.im| + 3)) ^ (5 * ε) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  have hτ0 : (0 : ℝ) ≤ tauJ 4 d := Nat.cast_nonneg _
  have hP : (tauJ 4 d : ℝ) * κ ^ 3 * L ^ 3 * X ^ (5 * ε) ≤ T * R := by
    have hfin : X ^ (5 * ε) * (d : ℝ) ^ (5 * ε) = R := by
      rw [hXdef, hRdef]; exact X_rpow_mul_d_rpow K d s.im (5 * ε)
    rw [← hfin, hκdef, hLdef]
    calc _ ≤ T * (d : ℝ) ^ (5 * ε) * X ^ (5 * ε) :=
          mul_le_mul_of_nonneg_right (hT d hd) (by positivity)
      _ = _ := by ring
  rw [← hRdef]
  have hc12 : 0 ≤ c1 * c2 ^ 2 * (M * CL) * T * R := by positivity
  have hc12' : 0 ≤ c1 * c2 * T * R := by positivity
  constructor
  · have h := norm_A1cont_le ψ (by positivity) hF1 hF2
    have h' := A1_arith hτ0 hκ1 hL1 hX1 hX2 hX3 hc10 hc20
    have h'' : c1 * c2 * ((tauJ 4 d : ℝ) * κ ^ 3 * L ^ 3 * X ^ (5 * ε)) ≤ c1 * c2 * (T * R) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    calc _ ≤ _ := h
      _ ≤ _ := h'
      _ ≤ _ := h''
      _ ≤ (c1 * c2 * T + c1 * c2 ^ 2 * (M * CL) * T) * R := by
          rw [add_mul]; linarith
  · have h := norm_A2cont_le θ P q ψ (by positivity) (by positivity) hF1 hF2 hB
    have he : (tauJ 4 d : ℝ) * (c1 * X ^ (2 * ε) * L * (c2 * κ * L * X ^ ε) *
        (c2 * κ * L * X ^ ε) * (M * CL * κ * X ^ ε)) =
        c1 * c2 ^ 2 * (M * CL) * ((tauJ 4 d : ℝ) * κ ^ 3 * L ^ 3 * X ^ (5 * ε)) := by
      rw [← hX5]; ring
    have h'' : c1 * c2 ^ 2 * (M * CL) * ((tauJ 4 d : ℝ) * κ ^ 3 * L ^ 3 * X ^ (5 * ε)) ≤
        c1 * c2 ^ 2 * (M * CL) * (T * R) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    calc _ ≤ _ := h
      _ = _ := he
      _ ≤ _ := h''
      _ ≤ (c1 * c2 * T + c1 * c2 ^ 2 * (M * CL) * T) * R := by
          rw [add_mul]; linarith

end ZetaGap.Paper1
