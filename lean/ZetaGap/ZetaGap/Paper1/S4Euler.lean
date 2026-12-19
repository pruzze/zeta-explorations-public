/-
  ZetaGap/Paper1/S4Euler.lean -- Proposition prop:euler of paper 1 (Section 4.5, lines
  1188-1254 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6e), assembled from
  S4EulerGf (𝒢_f = ∏_p E_p), S4EulerNu (the arithmetic functions f^{(ν)}, their local factors,
  the Euler products of Z^{(ν)}) and S4EulerLocal (the local bounds on ℛ).

  Results:
  * `hasProd_A1Eu`, `hasProd_A2Eu`: A^{(ν)} = ∏_p A_p converges absolutely at every point of ℛ
    (‖A_p − 1‖ ≤ C p^{−7/5} for p ≠ q, ‖A_q − 1‖ ≤ C);
  * `exists_norm_A1Eu_le`, `exists_norm_A2Eu_le`: A^{(ν)} is bounded on ℛ, uniformly in q;
  * `differentiableOn_A1Eu`, `differentiableOn_A2Eu`: A^{(ν)} is holomorphic along any
    holomorphic parametrisation of an open set mapped into ℛ (in particular separately
    holomorphic in each variable on the interior of ℛ). Joint (several-variable) analyticity
    is not stated: Mathlib has no Osgood lemma; the consumers (Cauchy integrals and line
    shifts in one variable at a time, lem:scaling) need only this form;
  * `A1Eu_point`, `exists_norm_A1Eu_point_sub_one_le` (and ν = 2): at s = 1,
    w = w' = α = β = γ = 0 every A_p (p ≠ q) is 1 (`Ap1Eu_point`), so A^{(ν)} = A_q and
    A^{(ν)} = 1 + O(q^{−4/5});
  * `GfEu_f1_eq`, `GfEu_f2_eq`: 𝒢_{f^{(ν)}} = Z^{(ν)}A^{(ν)} for Re s ≥ 6/5, Re(x − w) < 0 and the
    shifts in ℛ (the range where 𝒢 converges absolutely and all zeta arguments have real part
    > 1; this is the range used for (eq:D1int), (eq:D2int), lines 1256-1259).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4EulerLocal
import ZetaGap.Paper1.S4EulerNu
import ZetaGap.Paper1.S4EulerGf

open Complex Filter Topology

namespace ZetaGap.Paper1

/-- ‖∏(1 + f_i) − 1‖ ≤ exp(Σ‖f_i‖) − 1 for an absolutely convergent product. -/
theorem eulEu_norm_tprod_sub_one_le {ι : Type*} {f : ι → ℂ} (hf : Summable (fun i => ‖f i‖)) :
    ‖∏' i, (1 + f i) - 1‖ ≤ Real.exp (∑' i, ‖f i‖) - 1 := by
  have hm := Complex.multipliable_one_add_of_summable (hf.of_norm)
  have ht : Tendsto (fun t : Finset ι => ∏ i ∈ t, (1 + f i) - 1) atTop
      (𝓝 (∏' i, (1 + f i) - 1)) := hm.hasProd.sub_const 1
  refine le_of_tendsto ht.norm (Eventually.of_forall fun t => ?_)
  refine (t.norm_prod_one_add_sub_one_le f).trans ?_
  have := hf.sum_le_tsum t (fun i _ => norm_nonneg (f i))
  linarith [Real.exp_le_exp.mpr this]

/-- A product ∏ F_i of holomorphic functions with ‖F_i − 1‖ ≤ u_i, Σu_i < ∞, on an open set
    is holomorphic there. -/
theorem eulEu_differentiableOn_tprod {ι : Type*} {F : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    {u : ι → ℝ} (hu : Summable u) (hb : ∀ i, ∀ z ∈ U, ‖F i z - 1‖ ≤ u i)
    (hd : ∀ i, DifferentiableOn ℂ (F i) U) :
    DifferentiableOn ℂ (fun z => ∏' i, F i z) U := by
  have h := Summable.hasProdLocallyUniformlyOn_one_add (f := fun i z => F i z - 1) hU hu
    (Eventually.of_forall fun i z hz => hb i z hz)
    (fun i => ((hd i).sub_const 1).continuousOn)
  simp only [add_sub_cancel] at h
  refine (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp h).differentiableOn
    (Eventually.of_forall fun t => ?_) hU
  exact DifferentiableOn.fun_finsetProd fun i _ => hd i

/-- 1 − p^{−z} ≠ 0 for Re z > 0. -/
theorem eulEu_cpow_ne_one {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.re) :
    1 - (p : ℂ) ^ (-z) ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-z) = 1 := by linear_combination -h
  have hn := congrArg norm h1
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, norm_one, neg_re] at hn
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have : (p : ℝ) ^ (-z.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  linarith

@[fun_prop]
theorem eulEu_differentiableAt_cpow {p : ℕ} (hp : p.Prime) {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) : DifferentiableAt ℂ (fun z => (p : ℂ) ^ (g z)) z :=
  hg.const_cpow (Or.inl (by exact_mod_cast hp.ne_zero))

theorem eulEu_differentiableAt_zloc {p : ℕ} (hp : p.Prime) {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) (hre : 0 < (g z).re) :
    DifferentiableAt ℂ (fun z => zlocEu p (g z)) z := by
  unfold zlocEu
  exact ((differentiableAt_const _).sub (eulEu_differentiableAt_cpow hp hg.neg)).inv
    (eulEu_cpow_ne_one hp hre)

/-- The factor of A^{(1)} at p is holomorphic along a holomorphic parametrisation in ℛ. -/
theorem eulEu_differentiableAt_Aloc1 {q p : ℕ} (hp : p.Prime) {s w α β : ℂ → ℂ} {z : ℂ}
    (hs : DifferentiableAt ℂ s z) (hw : DifferentiableAt ℂ w z) (hα : DifferentiableAt ℂ α z)
    (hβ : DifferentiableAt ℂ β z) (hR : InR1Eu (s z) (w z) (α z) (β z))
    (hZ : Zp1Eu p (s z) (w z) (α z) (β z) ≠ 0) :
    DifferentiableAt ℂ (fun z => Aloc1Eu q p (s z) (w z) (α z) (β z)) z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hR
  have a1 := abs_le.mp h4
  have a2 := abs_le.mp h5
  have hre : ∀ g : ℂ → ℂ, DifferentiableAt ℂ g z → 0 < (g z).re →
      DifferentiableAt ℂ (fun z => zlocEu p (g z)) z := fun g hg hr =>
    eulEu_differentiableAt_zloc hp hg hr
  have zsa := hre _ (hs.add hα) (by simp; linarith)
  have zsb := hre _ (hs.add hβ) (by simp; linarith)
  have zw1 := hre (fun z => 1 + w z - (s z - 1)) (by fun_prop) (by simp at h3 ⊢; linarith)
  have zw0 := hre (fun z => 1 + w z) (by fun_prop) (by simp; linarith)
  have hZd : DifferentiableAt ℂ (fun z => Zp1Eu p (s z) (w z) (α z) (β z)) z := by
    unfold Zp1Eu
    have := eulEu_differentiableAt_cpow hp (g := fun z => -s z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -(1 + w z + α z)) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -(1 + w z + β z)) (by fun_prop)
    fun_prop
  unfold Aloc1Eu
  split_ifs with hpq
  · unfold Aq1Eu EqEu fval1Eu
    have := eulEu_differentiableAt_cpow hp (g := fun z => s z - 1 - w z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -1 - w z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -α z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -β z) (by fun_prop)
    subst hpq
    exact DifferentiableAt.div (by fun_prop) hZd hZ
  · unfold Ap1Eu EpEu fp1Eu
    have := eulEu_differentiableAt_cpow hp (g := fun z => s z - 1 - w z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -s z) (by fun_prop)
    exact DifferentiableAt.div (by fun_prop) hZd hZ

/-! ## The bound for the factors of A^{(1)} -/

/-- The majorant of ‖A_p − 1‖: C p^{−7/5}, plus C at p = q. -/
noncomputable def uEu (C : ℝ) (q p : ℕ) : ℝ :=
  C * (p : ℝ) ^ (-(7 / 5 : ℝ)) + if p = q then C else 0

theorem summable_uEu (C : ℝ) (q : ℕ) : Summable (fun p : Nat.Primes => uEu C q p) := by
  have h1 : Summable (fun p : Nat.Primes => C * ((p : ℕ) : ℝ) ^ (-(7 / 5 : ℝ))) := by
    have h := (Real.summable_nat_rpow.mpr (show -(7 / 5 : ℝ) < -1 by norm_num)).mul_left C
    exact h.comp_injective Subtype.val_injective
  have h2 : Summable (fun p : Nat.Primes => if (p : ℕ) = q then C else 0) := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset ((Set.finite_singleton q).preimage Subtype.val_injective.injOn)
    intro p hp
    by_contra h
    exact hp (ite_eq_right h)
  exact h1.add h2

theorem uEu_nonneg {C : ℝ} (hC : 0 ≤ C) (q p : ℕ) : 0 ≤ uEu C q p := by
  unfold uEu; split_ifs <;> positivity

/-- ‖A_p − 1‖ ≤ u_p on ℛ, ν = 1. -/
theorem exists_norm_Aloc1Eu_sub_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ q p : ℕ, q.Prime → p.Prime →
    ∀ s w α β : ℂ, InR1Eu s w α β → ‖Aloc1Eu q p s w α β - 1‖ ≤ uEu C q p := by
  obtain ⟨C1, hC1, h1⟩ := exists_norm_Ap1Eu_sub_one_le
  obtain ⟨C2, hC2, h2⟩ := exists_norm_Aq1Eu_sub_one_le
  refine ⟨max C1 C2, le_max_of_le_left hC1, fun q p hq hp s w α β hR => ?_⟩
  have hp0 : 0 ≤ (max C1 C2) * (p : ℝ) ^ (-(7 / 5 : ℝ)) := by positivity
  unfold Aloc1Eu uEu
  split_ifs with hpq
  · subst hpq
    have hle : (p : ℝ) ^ (-(4 / 5 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by norm_num)
    calc ‖Aq1Eu p s w α β - 1‖ ≤ C2 * (p : ℝ) ^ (-(4 / 5 : ℝ)) := h2 p hp s w α β hR
      _ ≤ max C1 C2 * 1 := mul_le_mul (le_max_right _ _) hle (by positivity)
          (le_max_of_le_left hC1)
      _ ≤ _ := by linarith
  · calc ‖Ap1Eu p s w α β - 1‖ ≤ C1 * (p : ℝ) ^ (-(7 / 5 : ℝ)) := h1 p hp s w α β hR
      _ ≤ max C1 C2 * (p : ℝ) ^ (-(7 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by ring

/-- ‖A_p − 1‖ ≤ u_p on ℛ, ν = 2. -/
theorem exists_norm_Aloc2Eu_sub_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ q p : ℕ, q.Prime → p.Prime →
    ∀ s w w' α β γ : ℂ, InR2Eu s w w' α β γ → ‖Aloc2Eu q p s w w' α β γ - 1‖ ≤ uEu C q p := by
  obtain ⟨C1, hC1, h1⟩ := exists_norm_Ap2Eu_sub_one_le
  obtain ⟨C2, hC2, h2⟩ := exists_norm_Aq2Eu_sub_one_le
  refine ⟨max C1 C2, le_max_of_le_left hC1, fun q p hq hp s w w' α β γ hR => ?_⟩
  unfold Aloc2Eu uEu
  split_ifs with hpq
  · subst hpq
    have hle : (p : ℝ) ^ (-(4 / 5 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by norm_num)
    have hp0 : 0 ≤ (max C1 C2) * (p : ℝ) ^ (-(7 / 5 : ℝ)) := by positivity
    calc ‖Aq2Eu p s w w' α β γ - 1‖ ≤ C2 * (p : ℝ) ^ (-(4 / 5 : ℝ)) := h2 p hp s w w' α β γ hR
      _ ≤ max C1 C2 * 1 := mul_le_mul (le_max_right _ _) hle (by positivity)
          (le_max_of_le_left hC1)
      _ ≤ _ := by linarith
  · calc ‖Ap2Eu p s w w' α β γ - 1‖ ≤ C1 * (p : ℝ) ^ (-(7 / 5 : ℝ)) := h1 p hp s w w' α β γ hR
      _ ≤ max C1 C2 * (p : ℝ) ^ (-(7 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by ring

/-- The factor of A^{(2)} at p is holomorphic along a holomorphic parametrisation in ℛ. -/
theorem eulEu_differentiableAt_Aloc2 {q p : ℕ} (hp : p.Prime) {s w w' α β γ : ℂ → ℂ} {z : ℂ}
    (hs : DifferentiableAt ℂ s z) (hw : DifferentiableAt ℂ w z)
    (hw' : DifferentiableAt ℂ w' z) (hα : DifferentiableAt ℂ α z)
    (hβ : DifferentiableAt ℂ β z) (hγ : DifferentiableAt ℂ γ z)
    (hR : InR2Eu (s z) (w z) (w' z) (α z) (β z) (γ z))
    (hZ : Zp2Eu p (s z) (w z) (w' z) (α z) (β z) (γ z) ≠ 0) :
    DifferentiableAt ℂ (fun z => Aloc2Eu q p (s z) (w z) (w' z) (α z) (β z) (γ z)) z := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := hR
  have a1 := abs_le.mp h4
  have a2 := abs_le.mp h5
  have a3 := abs_le.mp h7
  have hre : ∀ g : ℂ → ℂ, DifferentiableAt ℂ g z → 0 < (g z).re →
      DifferentiableAt ℂ (fun z => zlocEu p (g z)) z := fun g hg hr =>
    eulEu_differentiableAt_zloc hp hg hr
  have zsa := hre _ (hs.add hα) (by simp; linarith)
  have zsb := hre _ (hs.add hβ) (by simp; linarith)
  have zsc := hre _ (hs.add hγ) (by simp; linarith)
  have zw1 := hre (fun z => 1 + w z - (s z - 1)) (by fun_prop) (by simp at h3 ⊢; linarith)
  have zw0 := hre (fun z => 1 + w z) (by fun_prop) (by simp; linarith)
  have zww := hre (fun z => 1 + w z + w' z) (by fun_prop) (by simp; linarith)
  have hZd : DifferentiableAt ℂ (fun z => Zp2Eu p (s z) (w z) (w' z) (α z) (β z) (γ z)) z := by
    unfold Zp2Eu
    have := eulEu_differentiableAt_cpow hp (g := fun z => -s z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -(s z + w' z)) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -(1 + w z + α z)) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -(1 + w z + β z)) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -(1 + w z + γ z)) (by fun_prop)
    fun_prop
  unfold Aloc2Eu
  split_ifs with hpq
  · unfold Aq2Eu EqEu fval2Eu
    have := eulEu_differentiableAt_cpow hp (g := fun z => s z - 1 - w z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -1 - w z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -α z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -β z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -γ z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -w' z) (by fun_prop)
    subst hpq
    exact DifferentiableAt.div (by fun_prop) hZd hZ
  · unfold Ap2Eu EpEu fp2Eu
    have := eulEu_differentiableAt_cpow hp (g := fun z => s z - 1 - w z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -s z) (by fun_prop)
    have := eulEu_differentiableAt_cpow hp (g := fun z => -(s z + w' z)) (by fun_prop)
    exact DifferentiableAt.div (by fun_prop) hZd hZ

/-! ## A^{(1)}, A^{(2)}: convergence, bound, holomorphy, value at the point -/

/-- Σ' over primes of the majorant: C Σ_p p^{−7/5} + C. -/
theorem tsum_uEu_le (C : ℝ) {q : ℕ} (hq : q.Prime) :
    ∑' p : Nat.Primes, uEu C q p =
      C * ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(7 / 5 : ℝ)) + C := by
  have h1 : Summable (fun p : Nat.Primes => C * ((p : ℕ) : ℝ) ^ (-(7 / 5 : ℝ))) := by
    have h := (Real.summable_nat_rpow.mpr (show -(7 / 5 : ℝ) < -1 by norm_num)).mul_left C
    exact h.comp_injective Subtype.val_injective
  have h2 : Summable (fun p : Nat.Primes => if (p : ℕ) = q then C else 0) := by
    have := (summable_uEu C q).sub h1
    simpa [uEu] using this
  unfold uEu
  rw [h1.tsum_add h2, tsum_mul_left]
  congr 1
  refine (tsum_eq_single (β := Nat.Primes) ⟨q, hq⟩ ?_).trans ?_
  · intro p hp
    have : (p : ℕ) ≠ q := fun h => hp (Subtype.ext h)
    simp [this]
  · simp

/-- The product A = ∏_p A_p with ‖A_p − 1‖ ≤ u_p: convergence and the bound
    ‖A‖ ≤ exp(Σ u_p). -/
theorem eulEu_hasProd_and_bound {F : Nat.Primes → ℂ} {u : Nat.Primes → ℝ} (hu : Summable u)
    (hF : ∀ p, ‖F p - 1‖ ≤ u p) :
    HasProd F (∏' p, F p) ∧ ‖∏' p, F p‖ ≤ Real.exp (∑' p, u p) := by
  have hs : Summable (fun p => ‖F p - 1‖) := hu.of_nonneg_of_le (fun p => norm_nonneg _) hF
  have hm := Complex.multipliable_one_add_of_summable (f := fun p => F p - 1) hs.of_norm
  simp only [add_sub_cancel] at hm
  refine ⟨hm.hasProd, ?_⟩
  have hb := eulEu_norm_tprod_sub_one_le (f := fun p => F p - 1) hs
  simp only [add_sub_cancel] at hb
  have hle : ∑' p, ‖F p - 1‖ ≤ ∑' p, u p := hs.tsum_le_tsum hF hu
  calc ‖∏' p, F p‖ ≤ ‖∏' p, F p - 1‖ + ‖(1 : ℂ)‖ := norm_le_norm_sub_add _ _
    _ ≤ Real.exp (∑' p, ‖F p - 1‖) - 1 + 1 := by rw [norm_one]; linarith
    _ ≤ Real.exp (∑' p, u p) := by linarith [Real.exp_le_exp.mpr hle]

/-- **prop:euler, A^{(1)} is an absolutely convergent Euler product on ℛ**. -/
theorem hasProd_A1Eu {q : ℕ} (hq : q.Prime) {s w α β : ℂ} (hR : InR1Eu s w α β) :
    HasProd (fun p : Nat.Primes => Aloc1Eu q p s w α β) (A1Eu q s w α β) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_Aloc1Eu_sub_one_le
  exact (eulEu_hasProd_and_bound (summable_uEu C q)
    (fun p => hb q p hq p.2 s w α β hR)).1

/-- **prop:euler, A^{(2)} is an absolutely convergent Euler product on ℛ**. -/
theorem hasProd_A2Eu {q : ℕ} (hq : q.Prime) {s w w' α β γ : ℂ} (hR : InR2Eu s w w' α β γ) :
    HasProd (fun p : Nat.Primes => Aloc2Eu q p s w w' α β γ) (A2Eu q s w w' α β γ) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_Aloc2Eu_sub_one_le
  exact (eulEu_hasProd_and_bound (summable_uEu C q)
    (fun p => hb q p hq p.2 s w w' α β γ hR)).1

/-- **prop:euler, A^{(1)} is bounded on ℛ**, uniformly in the prime q. -/
theorem exists_norm_A1Eu_le : ∃ B : ℝ, ∀ q : ℕ, q.Prime → ∀ s w α β : ℂ, InR1Eu s w α β →
    ‖A1Eu q s w α β‖ ≤ B := by
  obtain ⟨C, hC, hb⟩ := exists_norm_Aloc1Eu_sub_one_le
  refine ⟨Real.exp (C * ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(7 / 5 : ℝ)) + C),
    fun q hq s w α β hR => ?_⟩
  have h := (eulEu_hasProd_and_bound (summable_uEu C q)
    (fun p => hb q p hq p.2 s w α β hR)).2
  rwa [tsum_uEu_le C hq] at h

/-- **prop:euler, A^{(2)} is bounded on ℛ**, uniformly in the prime q. -/
theorem exists_norm_A2Eu_le : ∃ B : ℝ, ∀ q : ℕ, q.Prime → ∀ s w w' α β γ : ℂ,
    InR2Eu s w w' α β γ → ‖A2Eu q s w w' α β γ‖ ≤ B := by
  obtain ⟨C, hC, hb⟩ := exists_norm_Aloc2Eu_sub_one_le
  refine ⟨Real.exp (C * ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(7 / 5 : ℝ)) + C),
    fun q hq s w w' α β γ hR => ?_⟩
  have h := (eulEu_hasProd_and_bound (summable_uEu C q)
    (fun p => hb q p hq p.2 s w w' α β γ hR)).2
  rwa [tsum_uEu_le C hq] at h

/-- **prop:euler, A^{(1)} is analytic on ℛ**: along any holomorphic parametrisation
    z ↦ (s,w,α,β)(z) of an open set U whose image lies in ℛ, z ↦ A^{(1)} is holomorphic on U.
    (In particular A^{(1)} is holomorphic in each variable separately on the interior of ℛ.) -/
theorem differentiableOn_A1Eu {q : ℕ} (hq : q.Prime) {U : Set ℂ} (hU : IsOpen U)
    {s w α β : ℂ → ℂ} (hs : DifferentiableOn ℂ s U) (hw : DifferentiableOn ℂ w U)
    (hα : DifferentiableOn ℂ α U) (hβ : DifferentiableOn ℂ β U)
    (hR : ∀ z ∈ U, InR1Eu (s z) (w z) (α z) (β z)) :
    DifferentiableOn ℂ (fun z => A1Eu q (s z) (w z) (α z) (β z)) U := by
  obtain ⟨C, hC, hb⟩ := exists_norm_Aloc1Eu_sub_one_le
  refine eulEu_differentiableOn_tprod (F := fun (p : Nat.Primes) z => Aloc1Eu q (p : ℕ) (s z) (w z) (α z) (β z))
    hU (summable_uEu C q) (fun p z hz => hb q p hq p.2 _ _ _ _ (hR z hz)) ?_
  intro p z hz
  have hn := hU.mem_nhds hz
  exact (eulEu_differentiableAt_Aloc1 p.2 ((hs z hz).differentiableAt hn)
    ((hw z hz).differentiableAt hn) ((hα z hz).differentiableAt hn)
    ((hβ z hz).differentiableAt hn) (hR z hz) (Zp1Eu_ne_zero p.2 (hR z hz))).differentiableWithinAt

/-- **prop:euler, A^{(2)} is analytic on ℛ** (as `differentiableOn_A1Eu`). -/
theorem differentiableOn_A2Eu {q : ℕ} (hq : q.Prime) {U : Set ℂ} (hU : IsOpen U)
    {s w w' α β γ : ℂ → ℂ} (hs : DifferentiableOn ℂ s U) (hw : DifferentiableOn ℂ w U)
    (hw' : DifferentiableOn ℂ w' U) (hα : DifferentiableOn ℂ α U)
    (hβ : DifferentiableOn ℂ β U) (hγ : DifferentiableOn ℂ γ U)
    (hR : ∀ z ∈ U, InR2Eu (s z) (w z) (w' z) (α z) (β z) (γ z)) :
    DifferentiableOn ℂ (fun z => A2Eu q (s z) (w z) (w' z) (α z) (β z) (γ z)) U := by
  obtain ⟨C, hC, hb⟩ := exists_norm_Aloc2Eu_sub_one_le
  refine eulEu_differentiableOn_tprod
    (F := fun (p : Nat.Primes) z => Aloc2Eu q (p : ℕ) (s z) (w z) (w' z) (α z) (β z) (γ z))
    hU (summable_uEu C q) (fun p z hz => hb q p hq p.2 _ _ _ _ _ _ (hR z hz)) ?_
  intro p z hz
  have hn := hU.mem_nhds hz
  exact (eulEu_differentiableAt_Aloc2 p.2 ((hs z hz).differentiableAt hn)
    ((hw z hz).differentiableAt hn) ((hw' z hz).differentiableAt hn)
    ((hα z hz).differentiableAt hn) ((hβ z hz).differentiableAt hn)
    ((hγ z hz).differentiableAt hn) (hR z hz)
    (Zp2Eu_ne_zero p.2 (hR z hz))).differentiableWithinAt

theorem inR1Eu_point : InR1Eu 1 0 0 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem inR2Eu_point : InR2Eu 1 0 0 0 0 0 :=
  ⟨inR1Eu_point, by norm_num, by norm_num⟩

/-- **prop:euler, at the point** s = 1, w = α = β = 0: A^{(1)} = A_q, and
    A^{(1)} = 1 + O(q^{−4/5}). -/
theorem A1Eu_point {q : ℕ} (hq : q.Prime) : A1Eu q 1 0 0 0 = Aq1Eu q 1 0 0 0 := by
  unfold A1Eu
  rw [tprod_eq_mulSingle (β := Nat.Primes) ⟨q, hq⟩]
  · simp [Aloc1Eu]
  · intro p hp
    have : (p : ℕ) ≠ q := fun h => hp (Subtype.ext h)
    simp only [Aloc1Eu, ite_eq_right this]
    exact Ap1Eu_point p.2

theorem A2Eu_point {q : ℕ} (hq : q.Prime) : A2Eu q 1 0 0 0 0 0 = Aq2Eu q 1 0 0 0 0 0 := by
  unfold A2Eu
  rw [tprod_eq_mulSingle (β := Nat.Primes) ⟨q, hq⟩]
  · simp [Aloc2Eu]
  · intro p hp
    have : (p : ℕ) ≠ q := fun h => hp (Subtype.ext h)
    simp only [Aloc2Eu, ite_eq_right this]
    exact Ap2Eu_point p.2

theorem exists_norm_A1Eu_point_sub_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime →
    ‖A1Eu q 1 0 0 0 - 1‖ ≤ C * (q : ℝ) ^ (-(4 / 5 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_Aq1Eu_sub_one_le
  exact ⟨C, hC, fun q hq => by rw [A1Eu_point hq]; exact h q hq 1 0 0 0 inR1Eu_point⟩

theorem exists_norm_A2Eu_point_sub_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime →
    ‖A2Eu q 1 0 0 0 0 0 - 1‖ ≤ C * (q : ℝ) ^ (-(4 / 5 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_Aq2Eu_sub_one_le
  exact ⟨C, hC, fun q hq => by rw [A2Eu_point hq]; exact h q hq 1 0 0 0 0 0 inR2Eu_point⟩

/-! ## 𝒢_{f^{(ν)}} = Z^{(ν)} A^{(ν)} -/

/-- **prop:euler, 𝒢_{f^{(1)}} = Z^{(1)}A^{(1)}** where 𝒢 converges absolutely and all zeta
    arguments have real part > 1: for q prime, Re s ≥ 6/5, Re(x − w) < 0 and
    |Re α|, |Re β| ≤ 1/10 (the range used for (eq:D1int), lines 1256-1259). -/
theorem GfEu_f1_eq {q : ℕ} (hq : q.Prime) {s w α β : ℂ} (hs : 6 / 5 ≤ s.re)
    (hw : (s - 1 - w).re < 0) (hα : |α.re| ≤ 1 / 10) (hβ : |β.re| ≤ 1 / 10) :
    GfEu (f1AFEu α β) q s w = Z1Eu s w α β * A1Eu q s w α β := by
  have a1 := abs_le.mp hα
  have a2 := abs_le.mp hβ
  have hw' : s.re - 1 < w.re := by simp at hw; linarith
  have hR : InR1Eu s w α β := ⟨by linarith, by linarith, hw.le.trans (by norm_num), hα, hβ⟩
  have hmul := isMultiplicative_f1AFEu α β
  have hG := GfEu_hasProd (f := f1AFEu α β) hmul.map_one
    (fun m n h => hmul.map_mul_of_coprime h) hq hw (summable_f1AFEu hs hα hβ)
  have hZ := hasProd_Zp1Eu (s := s) (w := w) (α := α) (β := β) (by simp; linarith)
    (by simp; linarith) (by simp at hw ⊢; linarith) (by simp; linarith) (by linarith)
    (by simp; linarith) (by simp; linarith)
  have hA := hasProd_A1Eu hq hR
  have hEq : (fun p : Nat.Primes => EfacEu (f1AFEu α β) q p s w) =
      fun p : Nat.Primes => Zp1Eu p s w α β * Aloc1Eu q p s w α β := by
    funext p
    have hZ0 := Zp1Eu_ne_zero p.2 hR
    unfold EfacEu Aloc1Eu
    split_ifs with hpq
    · unfold Aq1Eu
      rw [← hpq, f1AFEu_prime p.2]
      field_simp
    · unfold Ap1Eu
      rw [(hasSum_f1AFEu_local p.2 (by simp; linarith) (by simp; linarith)).tsum_eq]
      field_simp
  rw [hEq] at hG
  exact hG.unique (hZ.mul hA)

/-- **prop:euler, 𝒢_{f^{(2)}} = Z^{(2)}A^{(2)}**: q prime, Re s ≥ 6/5, Re(x − w) < 0,
    Re w' ≥ −1/10, |Re α|, |Re β|, |Re γ| ≤ 1/10. -/
theorem GfEu_f2_eq {q : ℕ} (hq : q.Prime) {s w w' α β γ : ℂ} (hs : 6 / 5 ≤ s.re)
    (hw : (s - 1 - w).re < 0) (hw' : -(1 / 10) ≤ w'.re) (hα : |α.re| ≤ 1 / 10)
    (hβ : |β.re| ≤ 1 / 10) (hγ : |γ.re| ≤ 1 / 10) :
    GfEu (f2AFEu w' α β γ) q s w = Z2Eu s w w' α β γ * A2Eu q s w w' α β γ := by
  have a1 := abs_le.mp hα
  have a2 := abs_le.mp hβ
  have a3 := abs_le.mp hγ
  have hww : s.re - 1 < w.re := by simp at hw; linarith
  have hR : InR2Eu s w w' α β γ :=
    ⟨⟨by linarith, by linarith, hw.le.trans (by norm_num), hα, hβ⟩, hw', hγ⟩
  have hmul := isMultiplicative_f2AFEu w' α β γ
  have hG := GfEu_hasProd (f := f2AFEu w' α β γ) hmul.map_one
    (fun m n h => hmul.map_mul_of_coprime h) hq hw (summable_f2AFEu hs hw' hα hβ hγ)
  have hZ := hasProd_Zp2Eu (s := s) (w := w) (w' := w') (α := α) (β := β) (γ := γ)
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp at hw ⊢; linarith)
    (by simp; linarith) (by simp; linarith) (by linarith) (by simp; linarith)
    (by simp; linarith) (by simp; linarith) (by simp; linarith)
  have hA := hasProd_A2Eu hq hR
  have hEq : (fun p : Nat.Primes => EfacEu (f2AFEu w' α β γ) q p s w) =
      fun p : Nat.Primes => Zp2Eu p s w w' α β γ * Aloc2Eu q p s w w' α β γ := by
    funext p
    have hZ0 := Zp2Eu_ne_zero p.2 hR
    unfold EfacEu Aloc2Eu
    split_ifs with hpq
    · unfold Aq2Eu
      rw [← hpq, f2AFEu_prime p.2]
      field_simp
    · unfold Ap2Eu
      rw [(hasSum_f2AFEu_local p.2 (by simp; linarith) (by simp; linarith)
        (by simp; linarith)).tsum_eq]
      field_simp
  rw [hEq] at hG
  exact hG.unique (hZ.mul hA)

end ZetaGap.Paper1
