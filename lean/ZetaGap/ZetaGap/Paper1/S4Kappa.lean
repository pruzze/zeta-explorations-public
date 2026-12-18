/-
  ZetaGap/Paper1/S4Kappa.lean -- the elementary facts of Section 4.4 of paper 1, "The
  non-principal characters" (lines 924-1070 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`;
  milestone M6c), used by Proposition prop:Anu and Proposition prop:nonprincipal:

  * |τ(ψ̄)| = K^{1/2} for ψ primitive modulo K, K composite allowed (line 1060;
    `norm_gaussSum_inv_of_primitive`). Mathlib proves |τ| = √K only for K prime. Here: from
    the discrete Fourier transform, 𝓕χ(k) = χ̄(−k) τ(χ) for χ primitive and 𝓕𝓕χ(j) = K χ(−j)
    give τ(χ) τ(χ̄) = χ(−1) K; with conj τ(χ) = χ̄(−1) τ(χ̄) this is |τ(χ)|² = K;
  * the number of primitive characters of conductor K summed over K ∣ k is φ(k) (lines 1062-1064;
    `sum_card_primitive`, with equality): each character modulo k is induced by exactly one
    primitive character (`sum_by_conductor`), and there are φ(k) characters modulo k;
  * for Φ(u,ψ,h) = ∏_{p∣h}(1 − ψ(p)p^{−u}) and κ(h) = ∏_{p∣h}(1 − p^{−1/2})^{−1}
    (lines 926-930): 1 ≤ κ(h), κ monotone under divisibility, |Φ| ≤ κ(h), |Φ^{−1}| ≤ κ(h) and
    |∂_uΦ| ≤ κ(h) log h for Re u ≥ 1/2, Φ ≠ 0 for Re u > 0, Φ entire, and κ(h) ≪_ε h^ε
    (via κ(h) ≤ τ(h)², each factor being ≤ 4 ≤ (v_p(h) + 1)²);
  * the divisor counts of Proposition prop:Anu (lines 1031-1032): the four-fold sum over
    d = a₁a₂a₃a₄ has τ₄(d) terms, τ(d) ≤ τ₄(d), and τ₄(d) κ(d)³ (log 3d)³ ≪_ε d^ε.

  Conventions: ψ̄ = ψ⁻¹; τ(ψ̄) = `gaussSum ψ⁻¹ ZMod.stdAddChar`; "primitive modulo K" is
  `ψ.conductor = K`; τ_j is `tauJ j` (S5Divisor.lean).

  Junk values: Real.log h for h = 0 is 0, so the derivative bound assumes h ≥ 1; the rpow
  bounds assume d ≥ 1 or h ≥ 1. Every p in `h.primeFactors` is a prime, so p^{−u} never meets
  the base 0.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4NPDefs
import ZetaGap.Paper1.S4GaussInduced
import ZetaGap.Paper1.S5Divisor

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-! ### Gauss sums of primitive characters -/

/-- τ(χ) τ(χ̄) = χ(−1) N for χ primitive modulo N, from the discrete Fourier transform
    (`ZMod.dft_dft`, `IsPrimitive.fourierTransform_eq_inv_mul_gaussSum`). -/
theorem gaussSum_mul_gaussSum_inv_of_isPrimitive {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : IsPrimitive χ) :
    gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = χ (-1) * N := by
  have hχ' : IsPrimitive χ⁻¹ := by rw [isPrimitive_def, conductor_inv]; exact hχ
  have h1 : (ZMod.dft (χ : ZMod N → ℂ)) =
      fun k => (fun j => (χ⁻¹ : DirichletCharacter ℂ N) (-j)) k * gaussSum χ ZMod.stdAddChar :=
    funext hχ.fourierTransform_eq_inv_mul_gaussSum
  have h2 := congrFun (ZMod.dft_dft (χ : ZMod N → ℂ)) 1
  rw [h1, ZMod.dft_mul_const, ZMod.dft_comp_neg] at h2
  simp only at h2
  rw [hχ'.fourierTransform_eq_inv_mul_gaussSum, inv_inv, neg_neg, map_one, one_mul] at h2
  rw [mul_comm, h2, smul_eq_mul, mul_comm]

/-- conj τ(χ) = χ̄(−1) τ(χ̄). -/
theorem conj_gaussSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar) =
      χ⁻¹ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar := by
  unfold gaussSum
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun a => ?_
  simp only [Equiv.neg_apply, map_mul]
  rw [← AddChar.map_neg_eq_conj, ← RCLike.star_def, MulChar.star_apply',
    ← mul_assoc, ← map_mul, neg_one_mul, neg_neg]

/-- |τ(χ)| = √N for χ primitive modulo N (any N ≥ 1, not only primes). -/
theorem norm_gaussSum_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt N := by
  have h : ((‖gaussSum χ ZMod.stdAddChar‖ ^ 2 : ℝ) : ℂ) = (N : ℂ) := by
    push_cast
    rw [← Complex.mul_conj', conj_gaussSum, mul_left_comm,
      gaussSum_mul_gaussSum_inv_of_isPrimitive hχ, ← mul_assoc, ← MulChar.mul_apply,
      inv_mul_cancel, MulChar.one_apply (isUnit_one.neg), one_mul]
  have h' : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (N : ℝ) := by exact_mod_cast h
  rw [← h', Real.sqrt_sq (norm_nonneg _)]

/-- |τ(ψ)| = √K for ψ primitive modulo K. -/
theorem norm_gaussSum_of_primitive {K : ℕ} [NeZero K] {ψ : DirichletCharacter ℂ K}
    (hψ : ψ.conductor = K) : ‖gaussSum ψ ZMod.stdAddChar‖ = Real.sqrt K :=
  norm_gaussSum_of_isPrimitive hψ

/-- |τ(ψ̄)| = √K for ψ primitive modulo K (used in prop:nonprincipal, line 1060). -/
theorem norm_gaussSum_inv_of_primitive {K : ℕ} [NeZero K] {ψ : DirichletCharacter ℂ K}
    (hψ : ψ.conductor = K) : ‖gaussSum ψ⁻¹ ZMod.stdAddChar‖ = Real.sqrt K := by
  refine norm_gaussSum_of_isPrimitive ?_
  rw [isPrimitive_def, conductor_inv]; exact hψ

/-! ### Counting primitive characters -/

/-- There are φ(k) Dirichlet characters modulo k. -/
theorem card_dirichletCharacter (k : ℕ) [NeZero k] :
    Fintype.card (DirichletCharacter ℂ k) = Nat.totient k := by
  rw [← Nat.card_eq_fintype_card, DirichletCharacter,
    MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-- Σ_{K∣k} #{ψ primitive modulo K} = φ(k) (lines 1062-1064: "the number of primitive characters
    of conductor K summed over K ∣ k is at most φ(k)"; here with equality). -/
theorem sum_card_primitive {k : ℕ} (hk : 0 < k) :
    ∑ K ∈ k.divisors, (if h : K ≠ 0 then haveI : NeZero K := ⟨h⟩;
      ((Finset.univ.filter fun ψ : DirichletCharacter ℂ K => ψ.conductor = K).card : ℝ)
      else 0) = Nat.totient k := by
  have : NeZero k := ⟨hk.ne'⟩
  have key := sum_by_conductor k (fun _ => (1 : ℂ))
  rw [Finset.sum_const, Finset.card_univ, card_dirichletCharacter, nsmul_eq_mul, mul_one] at key
  apply Complex.ofReal_injective
  push_cast
  rw [key]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hKk := Nat.dvd_of_mem_divisors hK
  have hK0 : K ≠ 0 := (Nat.pos_of_mem_divisors hK).ne'
  unfold primSum
  simp [hK0, hKk]

/-! ### κ(h) and Φ(u,ψ,h) -/

/-- For a prime p: p^{−1/2} = 1/√p ≤ 1/√2 < 3/4. -/
theorem prime_rpow_neg_half_le {p : ℕ} (hp : p.Prime) : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have hs : (4 / 3 : ℝ) ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

theorem prime_rpow_neg_half_nonneg (p : ℕ) : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity

/-- 1 − p^{−1/2} > 0 for p prime. -/
theorem kappa_one_sub_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  linarith [prime_rpow_neg_half_le hp]

/-- Each factor of κ: 1 ≤ (1 − p^{−1/2})^{−1} ≤ 4. -/
theorem one_le_kappa_factor {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  rw [one_le_inv₀ (kappa_one_sub_pos hp)]
  linarith [prime_rpow_neg_half_nonneg p]

theorem kappa_factor_le_four {p : ℕ} (hp : p.Prime) : (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
  rw [inv_le_comm₀ (kappa_one_sub_pos hp) (by norm_num)]
  linarith [prime_rpow_neg_half_le hp]

/-- κ(h) ≥ 1. -/
theorem one_le_kappaH (h : ℕ) : 1 ≤ kappaH h := by
  unfold kappaH
  calc (1 : ℝ) = ∏ p ∈ h.primeFactors, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        fun p hp => one_le_kappa_factor (Nat.prime_of_mem_primeFactors hp)

/-- κ(h) > 0. -/
theorem kappaH_pos (h : ℕ) : 0 < kappaH h := lt_of_lt_of_le one_pos (one_le_kappaH h)

/-- κ is monotone under divisibility: a ∣ b, b ≠ 0 ⟹ κ(a) ≤ κ(b). -/
theorem kappaH_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) : kappaH a ≤ kappaH b :=
  Finset.prod_le_prod_of_subset_of_one_le₀ (Nat.primeFactors_mono hab hb)
    (fun _ hp => (inv_pos.mpr (kappa_one_sub_pos (Nat.prime_of_mem_primeFactors hp))).le)
    fun _ hp _ => one_le_kappa_factor (Nat.prime_of_mem_primeFactors hp)

/-- κ(h) ≤ τ(h)²: each factor is ≤ 4 ≤ (v_p(h) + 1)². -/
theorem kappaH_le_card_divisors_sq {h : ℕ} (hh : h ≠ 0) :
    kappaH h ≤ ((h.divisors.card : ℕ) : ℝ) ^ 2 := by
  rw [Nat.card_divisors hh]
  push_cast
  rw [← Finset.prod_pow]
  unfold kappaH
  refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
  · exact (inv_pos.mpr (kappa_one_sub_pos (Nat.prime_of_mem_primeFactors hp))).le
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hv : 1 ≤ h.factorization p :=
      (Nat.Prime.factorization_pos_of_dvd hpp hh (Nat.dvd_of_mem_primeFactors hp))
    have hv' : (1 : ℝ) ≤ h.factorization p := by exact_mod_cast hv
    calc _ ≤ (4 : ℝ) := kappa_factor_le_four hpp
      _ ≤ _ := by nlinarith

/-- κ(h) ≪_ε h^ε (line 930). -/
theorem kappaH_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h → kappaH h ≤ C * (h : ℝ) ^ ε := by
  obtain ⟨C, hC1, hC⟩ := exists_tauJ_le 2 (by norm_num) (ε / 2) (by positivity)
  refine ⟨C ^ 2, by positivity, fun h hh => ?_⟩
  have h0 : h ≠ 0 := by omega
  have := hC h hh
  rw [tauJ_two] at this
  calc kappaH h ≤ ((h.divisors.card : ℕ) : ℝ) ^ 2 := kappaH_le_card_divisors_sq h0
    _ ≤ (C * (h : ℝ) ^ (ε / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    _ = C ^ 2 * (h : ℝ) ^ ε := by
        rw [mul_pow, ← Real.rpow_natCast ((h : ℝ) ^ (ε / 2)), ← Real.rpow_mul (by positivity)]
        norm_num

/-- ‖ψ(p) p^{−u}‖ ≤ p^{−Re u} for p ≥ 1. -/
theorem norm_PhiE_term_le {K : ℕ} (ψ : DirichletCharacter ℂ K) {p : ℕ} (hp : 0 < p)
    (u : ℂ) : ‖ψ (p : ZMod K) * (p : ℂ) ^ (-u)‖ ≤ (p : ℝ) ^ (-u.re) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp, neg_re]
  exact mul_le_of_le_one_left (by positivity) (norm_le_one ψ _)

/-- ‖ψ(p) p^{−u}‖ ≤ p^{−1/2} for p prime and Re u ≥ 1/2. -/
theorem norm_PhiE_term_le_half {K : ℕ} (ψ : DirichletCharacter ℂ K) {p : ℕ} (hp : p.Prime)
    {u : ℂ} (hu : 1 / 2 ≤ u.re) :
    ‖ψ (p : ZMod K) * (p : ℂ) ^ (-u)‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  refine (norm_PhiE_term_le ψ hp.pos u).trans ?_
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- ∂_u (1 − ψ(p) p^{−u}) = ψ(p) p^{−u} log p. -/
theorem hasDerivAt_PhiE_factor {K : ℕ} (ψ : DirichletCharacter ℂ K) {p : ℕ} (hp : 0 < p)
    (u : ℂ) : HasDerivAt (fun v : ℂ => 1 - ψ (p : ZMod K) * (p : ℂ) ^ (-v))
      (ψ (p : ZMod K) * (p : ℂ) ^ (-u) * Complex.log p) u := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h := ((hasDerivAt_id u).neg.const_cpow (c := (p : ℂ)) (Or.inl hp')).const_mul
    (ψ (p : ZMod K)) |>.const_sub 1
  exact h.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)

/-- Φ(·,ψ,h) is entire. -/
theorem differentiable_PhiE {K : ℕ} (ψ : DirichletCharacter ℂ K) (h : ℕ) :
    Differentiable ℂ (PhiE ψ h) := by
  intro u
  have : PhiE ψ h = ∏ p ∈ h.primeFactors, fun v : ℂ => 1 - ψ (p : ZMod K) * (p : ℂ) ^ (-v) := by
    funext v; simp [PhiE, Finset.prod_apply]
  rw [this]
  exact (HasDerivAt.finsetProd fun p hp =>
    hasDerivAt_PhiE_factor ψ (Nat.prime_of_mem_primeFactors hp).pos u).differentiableAt

/-- Φ(u,ψ,h) ≠ 0 for Re u > 0 (each factor has |ψ(p)p^{−u}| ≤ p^{−Re u} < 1). -/
theorem PhiE_ne_zero {K : ℕ} (ψ : DirichletCharacter ℂ K) (h : ℕ) {u : ℂ} (hu : 0 < u.re) :
    PhiE ψ h u ≠ 0 := by
  unfold PhiE
  rw [Finset.prod_ne_zero_iff]
  intro p hp hzero
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hle := norm_PhiE_term_le ψ hpp.pos u
  have h1 : (p : ℝ) ^ (-u.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
  rw [sub_eq_zero] at hzero
  rw [← hzero, norm_one] at hle
  linarith

/-- Each factor of Φ: |1 − ψ(p) p^{−u}| ≤ 1 + p^{−1/2} ≤ (1 − p^{−1/2})^{−1} (line 927). -/
theorem norm_PhiE_factor_le {K : ℕ} (ψ : DirichletCharacter ℂ K) {p : ℕ} (hpp : p.Prime)
    {u : ℂ} (hu : 1 / 2 ≤ u.re) :
    ‖1 - ψ (p : ZMod K) * (p : ℂ) ^ (-u)‖ ≤ (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  have hz := norm_PhiE_term_le_half ψ hpp hu
  set x := (p : ℝ) ^ (-(1 / 2 : ℝ))
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by norm_num)
  calc ‖1 - ψ (p : ZMod K) * (p : ℂ) ^ (-u)‖ ≤ 1 + x := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
    _ ≤ (1 - x)⁻¹ := by
        rw [le_inv_comm₀ (by linarith) (by linarith), inv_eq_one_div,
          le_div_iff₀ (by linarith)]
        nlinarith

/-- |Φ(u,ψ,h)| ≤ ∏_{p∣h}(1 + p^{−1/2}) ≤ κ(h) for Re u ≥ 1/2 (lines 927-929). -/
theorem norm_PhiE_le {K : ℕ} (ψ : DirichletCharacter ℂ K) (h : ℕ) {u : ℂ} (hu : 1 / 2 ≤ u.re) :
    ‖PhiE ψ h u‖ ≤ kappaH h := by
  unfold PhiE kappaH
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp =>
    norm_PhiE_factor_le ψ (Nat.prime_of_mem_primeFactors hp) hu

/-- |Φ(u,ψ,h)^{−1}| ≤ ∏_{p∣h}(1 − p^{−1/2})^{−1} = κ(h) for Re u ≥ 1/2. -/
theorem norm_PhiE_inv_le {K : ℕ} (ψ : DirichletCharacter ℂ K) (h : ℕ) {u : ℂ}
    (hu : 1 / 2 ≤ u.re) : ‖(PhiE ψ h u)⁻¹‖ ≤ kappaH h := by
  unfold PhiE kappaH
  rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hz := norm_PhiE_term_le_half ψ hpp hu
  set x := (p : ℝ) ^ (-(1 / 2 : ℝ))
  have hx1 : x < 1 := by
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by norm_num)
  have hlow : 1 - x ≤ ‖1 - ψ (p : ZMod K) * (p : ℂ) ^ (-u)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (ψ (p : ZMod K) * (p : ℂ) ^ (-u))
    rw [norm_one] at this; linarith
  exact inv_anti₀ (by linarith) hlow

/-- Σ_{p∣h} log p ≤ log h for h ≥ 1. -/
theorem sum_log_primeFactors_le {h : ℕ} (hh : 1 ≤ h) :
    ∑ p ∈ h.primeFactors, Real.log p ≤ Real.log h := by
  rw [← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hh (Nat.prod_primeFactors_dvd h)

/-- |∂_uΦ(u,ψ,h)| ≤ κ(h) log h for Re u ≥ 1/2 and h ≥ 1 (line 929): the derivative is
    Σ_p ψ(p)p^{−u} log p ∏_{p'≠p}(1 − ψ(p')p'^{−u}). -/
theorem norm_deriv_PhiE_le {K : ℕ} (ψ : DirichletCharacter ℂ K) {h : ℕ} (hh : 1 ≤ h) {u : ℂ}
    (hu : 1 / 2 ≤ u.re) : ‖deriv (PhiE ψ h) u‖ ≤ kappaH h * Real.log h := by
  classical
  have hfun : PhiE ψ h =
      ∏ p ∈ h.primeFactors, fun v : ℂ => 1 - ψ (p : ZMod K) * (p : ℂ) ^ (-v) := by
    funext v; simp [PhiE, Finset.prod_apply]
  have hd := HasDerivAt.finsetProd (u := h.primeFactors) (x := u) fun p hp =>
    hasDerivAt_PhiE_factor ψ (Nat.prime_of_mem_primeFactors hp).pos u
  rw [hfun, hd.deriv]
  calc _ ≤ ∑ p ∈ h.primeFactors, kappaH h * Real.log p := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        have hpp := Nat.prime_of_mem_primeFactors hp
        rw [smul_eq_mul, norm_mul, norm_prod]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) (kappaH_pos h).le
        · calc _ ≤ ∏ j ∈ h.primeFactors.erase p, (1 - (j : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj =>
                  norm_PhiE_factor_le ψ
                    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hj)) hu
            _ ≤ kappaH h :=
                Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _)
                  (fun j hj => (inv_pos.mpr (kappa_one_sub_pos (Nat.prime_of_mem_primeFactors
                    (Finset.mem_of_mem_erase hj)))).le)
                  fun j hj _ => one_le_kappa_factor (Nat.prime_of_mem_primeFactors hj)
        · have hlog : Complex.log (p : ℂ) = ((Real.log p : ℝ) : ℂ) := by
            exact (Complex.natCast_log).symm
          rw [norm_mul, hlog, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))]
          refine mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)) ?_
          refine (norm_PhiE_term_le ψ hpp.pos u).trans ?_
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpp.one_lt.le)
            (by linarith)
    _ = kappaH h * ∑ p ∈ h.primeFactors, Real.log p := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_log_primeFactors_le hh) (kappaH_pos h).le

/-! ### Divisor counts for Proposition prop:Anu -/

/-- Σ_{ab=n} τ_j(b) = τ_{j+1}(n). -/
theorem sum_antidiag_tauJ (j n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, (tauJ j x.2 : ℝ) = tauJ (j + 1) n := by
  rw [Nat.sum_divisorsAntidiagonal' (f := fun _ b => (tauJ j b : ℝ)), tauJ_succ]
  push_cast; rfl

/-- Σ_{ab=n} 1 = τ_2(n) = τ(n). -/
theorem sum_antidiag_one (n : ℕ) :
    ∑ _x ∈ n.divisorsAntidiagonal, (1 : ℝ) = tauJ 2 n := by
  rw [Nat.sum_divisorsAntidiagonal' (f := fun _ _ => (1 : ℝ)), tauJ_two]
  simp

/-- The four-fold sum over d = a₁a₂a₃a₄ has τ₄(d) terms (lines 1031-1032). -/
theorem card_four_fold (d : ℕ) :
    (∑ x ∈ d.divisorsAntidiagonal, ∑ x' ∈ x.2.divisorsAntidiagonal,
      ∑ _x'' ∈ x'.2.divisorsAntidiagonal, (1 : ℝ)) = tauJ 4 d := by
  simp_rw [sum_antidiag_one, sum_antidiag_tauJ]

/-- τ_j(n) ≤ τ_{j+1}(n). -/
theorem tauJ_le_tauJ_succ (j n : ℕ) : tauJ j n ≤ tauJ (j + 1) n := by
  rw [tauJ_succ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tauJ]
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn.ne')

/-- The number of factorizations d = ab is τ(d) ≤ τ₄(d). -/
theorem card_two_fold_le (d : ℕ) :
    ((d.divisorsAntidiagonal.card : ℕ) : ℝ) ≤ tauJ 4 d := by
  have h1 : ((d.divisorsAntidiagonal.card : ℕ) : ℝ) = tauJ 2 d := by
    rw [← sum_antidiag_one]; simp
  rw [h1]
  exact_mod_cast (tauJ_le_tauJ_succ 2 d).trans (tauJ_le_tauJ_succ 3 d)

/-- log(3d) ≤ (3^δ/δ) d^δ for d ≥ 1, δ > 0. -/
theorem log_three_mul_le {δ : ℝ} (hδ : 0 < δ) {d : ℕ} (hd : 1 ≤ d) :
    Real.log (3 * d) ≤ 3 ^ δ / δ * (d : ℝ) ^ δ := by
  have h := Real.log_le_rpow_div (x := 3 * (d : ℝ)) (by positivity) hδ
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- τ₄(d) κ(d)³ (log 3d)³ ≪_ε d^ε (lines 1031-1032, with ε for the paper's 4ε). -/
theorem exists_tau4_kappa_log_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      (tauJ 4 d : ℝ) * kappaH d ^ 3 * Real.log (3 * d) ^ 3 ≤ C * (d : ℝ) ^ ε := by
  obtain ⟨A, hA1, hA⟩ := exists_tauJ_le 4 (by norm_num) (ε / 3) (by positivity)
  obtain ⟨B, hB0, hB⟩ := kappaH_le_rpow (ε := ε / 9) (by positivity)
  set δ := ε / 9 with hδdef
  have hδ : 0 < δ := by positivity
  set L := (3 : ℝ) ^ δ / δ
  have hL : 0 < L := by positivity
  refine ⟨A * B ^ 3 * L ^ 3, by positivity, fun d hd => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog0 : 0 ≤ Real.log (3 * d) := Real.log_nonneg (by linarith)
  have hk : kappaH d ^ 3 ≤ (B * (d : ℝ) ^ δ) ^ 3 :=
    pow_le_pow_left₀ (kappaH_pos d).le (hB d hd) 3
  have hl : Real.log (3 * d) ^ 3 ≤ (L * (d : ℝ) ^ δ) ^ 3 :=
    pow_le_pow_left₀ hlog0 (log_three_mul_le hδ hd) 3
  have hpow : (d : ℝ) ^ (ε / 3) * ((d : ℝ) ^ δ) ^ 3 * ((d : ℝ) ^ δ) ^ 3 = (d : ℝ) ^ ε := by
    rw [← Real.rpow_natCast ((d : ℝ) ^ δ), ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity), hδdef]
    congr 1; push_cast; ring
  calc (tauJ 4 d : ℝ) * kappaH d ^ 3 * Real.log (3 * d) ^ 3
      ≤ (A * (d : ℝ) ^ (ε / 3)) * (B * (d : ℝ) ^ δ) ^ 3 * (L * (d : ℝ) ^ δ) ^ 3 := by
        have hk0 : 0 ≤ kappaH d ^ 3 := pow_nonneg (kappaH_pos d).le 3
        exact mul_le_mul (mul_le_mul (hA d hd) hk hk0 (by positivity)) hl
          (pow_nonneg hlog0 3) (by positivity)
    _ = A * B ^ 3 * L ^ 3 *
          ((d : ℝ) ^ (ε / 3) * ((d : ℝ) ^ δ) ^ 3 * ((d : ℝ) ^ δ) ^ 3) := by ring
    _ = _ := by rw [hpow]

end ZetaGap.Paper1
