/-
  ZetaGap/Paper1/Statement.lean

  The formal statement of Theorem 1.1 of paper 1
  (`after-grh/paper1-arxiv/cgg-family-arxiv.tex`, lines 73-82), as a
  `def ... : Prop`, together with the unconditional sanity facts that make
  the counting definitions of Defs.lean honest: for q prime the
  non-principal characters number q − 2, the zero sets `zerosUpTo χ T` are
  finite, every zero has multiplicity ≥ 1, and N_s(T,χ) ≤ N(T,χ).

  Theorem 1.1 is a Prop here, not a theorem (no placeholder proof). The derivation
  Paper1Inputs + GRH ⇒ Theorem11 is in Assembly.lean.
-/
import ZetaGap.Paper1.Defs
import ZetaGap.Paper1.GRHStatements

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-! ## Theorem 1.1 -/

/-- **The conclusion of Theorem 1.1** (lines 73-82), clause by clause.

"Fix A ≥ 1 and T₀ > 0": `∀ A T₀, 1 ≤ A → 0 < T₀`.

"As q → ∞ through the primes ... ≥ (19/27 − o(1)) ... the term o(1) depends
only on q, A and T₀": for every ε > 0 there is a threshold Q₀ (depending on
A, T₀ and ε only, by the order of the quantifiers) such that for every prime
q ≥ Q₀ the inequality holds with 19/27 − ε.

"uniformly for T₀ ≤ T ≤ (log q)^A": `∀ T, InWindow A T₀ q T`, quantified
after q and before the inequality, so Q₀ does not depend on T.

"Σ_{χ≠χ₀} N_s(T,χ) ≥ (19/27 − o(1)) Σ_{χ≠χ₀} N(T,χ)": the sums over
`nonprincipal q` (the q − 2 non-principal characters, `card_nonprincipal`)
of `Ns χ T` ("the number of those that are simple") and `N χ T` ("the number
of zeros ... counted with multiplicity"), compared in ℝ.

The first conjunct asserts that the zero sets being counted are finite, so
that `N χ T` (a `finsum`, which is 0 on an infinite support) is the honest
count; it is proved unconditionally in `zerosUpTo_finite` below and kept in
the statement so that a reader of this definition alone cannot be misled by
a junk value. -/
def Theorem11Conclusion : Prop :=
  ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∀ ε > (0 : ℝ), ∃ Q₀ : ℕ,
    ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ∀ T : ℝ, InWindow A T₀ q T →
      (∀ χ ∈ nonprincipal q, (zerosUpTo χ T).Finite) ∧
      (19 / 27 - ε) * ∑ χ ∈ nonprincipal q, (N χ T : ℝ)
        ≤ ∑ χ ∈ nonprincipal q, (Ns χ T : ℝ)

/-- **Theorem 1.1** (lines 73-82): "Assume the generalised Riemann hypothesis
for Dirichlet L-functions. Fix A ≥ 1 and T₀ > 0. As q → ∞ through the
primes, Σ_{χ≠χ₀} N_s(T,χ) ≥ (19/27 − o(1)) Σ_{χ≠χ₀} N(T,χ), uniformly for
T₀ ≤ T ≤ (log q)^A; the term o(1) depends only on q, A and T₀."

The hypothesis is taken in the form the paper names in Remark 9.1 (lines
2408-2418): the statement `DirichletLZerosOnLine` of the Lean development,
"for every N ≥ 1, every Dirichlet character χ modulo N and every s with
0 < Re s < 1, L(χ,s) = 0 implies Re s = 1/2". The three forms in which the
paper uses the hypothesis (lines 88-94) are derived from it in
GRHBridge.lean. -/
def Theorem11 : Prop := DirichletLZerosOnLine → Theorem11Conclusion

/-- **The conclusion of Theorem 7.6** (lines 2187-2195) for a fixed θ and P:
"Σ_{χ≠χ₀} N_s(T,χ) ≥ (C_s(θ,P) − o(1)) Σ_{χ≠χ₀} N(T,χ)", with the same
quantifier structure as `Theorem11Conclusion` ("Fix θ ∈ (0,1/2), P with
P(0) = 0, P(1) = 1, A ≥ 1 and T₀ > 0. Then, as q → ∞, uniformly for
T₀ ≤ T ≤ (log q)^A"). Theorem 1.1 is its limit θ → 1/2 at P = P_θ
(lines 2252-2258); see `theorem11Conclusion_of_prop` in Assembly.lean. -/
def PropConclusion (θ : ℝ) (P : Polynomial ℝ) : Prop :=
  ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∀ ε > (0 : ℝ), ∃ Q₀ : ℕ,
    ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ∀ T : ℝ, InWindow A T₀ q T →
      (∀ χ ∈ nonprincipal q, (zerosUpTo χ T).Finite) ∧
      (Cs θ P - ε) * ∑ χ ∈ nonprincipal q, (N χ T : ℝ)
        ≤ ∑ χ ∈ nonprincipal q, (Ns χ T : ℝ)

/-! ## Sanity facts about the definitions (unconditional) -/

variable {q : ℕ} [NeZero q]

/-- For q prime, `nonprincipal q` has q − 2 elements ("the q − 2 non-principal
    characters modulo q", line 67). -/
theorem card_nonprincipal (hq : q.Prime) : (nonprincipal q).card = q - 2 := by
  classical
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hset : nonprincipal q = (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 := by
    ext χ; simp [nonprincipal]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, hcard, Nat.totient_prime hq]
  have := hq.two_le
  omega

/-- L(·,χ) is entire for χ ≠ 1 (Mathlib's `differentiable_LFunction`), hence
    analytic on all of ℂ. -/
theorem LFunction_analyticOnNhd {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    AnalyticOnNhd ℂ (LFunction χ) Set.univ :=
  fun z _ => (differentiable_LFunction hχ).analyticAt z

/-- L(2,χ) ≠ 0 for χ ≠ 1 (Mathlib's `LFunction_ne_zero_of_one_le_re`): the
    L-function is not identically zero. -/
theorem LFunction_two_ne_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    LFunction χ 2 ≠ 0 :=
  LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)

/-- The set of zeros of L(·,χ) in the closed box 0 ≤ Re s ≤ 1, |Im s| ≤ T is
    finite for χ ≠ 1: the zeros of a non-zero entire function are isolated. -/
theorem zerosUpTo_finite {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T : ℝ) :
    (zerosUpTo χ T).Finite := by
  have hcod : (LFunction χ) ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin (Set.univ : Set ℂ) :=
    (LFunction_analyticOnNhd hχ).preimage_zero_mem_codiscreteWithin
      (LFunction_two_ne_zero hχ) (Set.mem_univ 2) isConnected_univ
  set K : Set ℂ := Complex.re ⁻¹' Set.Icc 0 1 ∩ Complex.im ⁻¹' Set.Icc (-T) T with hKdef
  have hK : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_Icc.preimage Complex.continuous_im)
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + |T|)).subset ?_
      intro z hz
      rw [mem_closedBall_zero_iff]
      obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := hz
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ 1 + |T| := by
          apply add_le_add
          · exact abs_le.mpr ⟨by linarith, h1⟩
          · exact (abs_le.mpr ⟨h2, h3⟩).trans (le_abs_self T)
  have hmem : (LFunction χ) ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin K :=
    Filter.codiscreteWithin_mono (Set.subset_univ K) hcod
  refine (hK.finite_sdiff_of_mem_codiscreteWithin hmem).subset ?_
  intro ρ hρ
  obtain ⟨⟨h0, hre0, hre1⟩, him⟩ := hρ
  refine ⟨⟨⟨hre0.le, hre1.le⟩, ?_⟩, ?_⟩
  · exact abs_le.mp him
  · simp [h0]

/-- Every zero of L(·,χ) in the strip has multiplicity ≥ 1 when χ ≠ 1: the
    analytic order is neither 0 (L(ρ,χ) = 0) nor ⊤ (L ≢ 0), so its `toNat`
    is the true order. This rules out the junk value 0 of `mult`. -/
theorem one_le_mult_of_isZero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ρ : ℂ}
    (h : IsZero χ ρ) : 1 ≤ mult χ ρ := by
  unfold mult analyticOrderNatAt
  have hA : AnalyticAt ℂ (LFunction χ) ρ := (differentiable_LFunction hχ).analyticAt ρ
  have hne0 : analyticOrderAt (LFunction χ) ρ ≠ 0 := by
    rw [Ne, hA.analyticOrderAt_eq_zero]
    exact fun h' => h' h.1
  have hnetop : analyticOrderAt (LFunction χ) ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have := (LFunction_analyticOnNhd hχ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ) htop
    exact LFunction_two_ne_zero hχ (this (Set.mem_univ 2))
  exact Nat.one_le_iff_ne_zero.mpr (by rw [Ne, ENat.toNat_eq_zero]; tauto)

/-- N(T,χ) as a finite sum over the (finite) zero set. -/
theorem N_eq_sum {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T : ℝ) :
    N χ T = ∑ ρ ∈ (zerosUpTo_finite hχ T).toFinset, mult χ ρ :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- N_s(T,χ) ≤ N(T,χ): the simple zeros are among the zeros, each of which
    counts at least once. -/
theorem Ns_le_N {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T : ℝ) : Ns χ T ≤ N χ T := by
  have hfin := zerosUpTo_finite hχ T
  rw [N_eq_sum hχ T]
  unfold Ns
  calc (simpleZerosUpTo χ T).ncard ≤ (zerosUpTo χ T).ncard :=
        Set.ncard_le_ncard (fun ρ hρ => hρ.1) hfin
    _ = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
    _ = hfin.toFinset.card • 1 := (smul_eq_mul _ _).trans (mul_one _) |>.symm
    _ ≤ ∑ ρ ∈ hfin.toFinset, mult χ ρ := by
        apply Finset.card_nsmul_le_sum
        intro ρ hρ
        rw [Set.Finite.mem_toFinset] at hρ
        exact one_le_mult_of_isZero hχ hρ.1

end ZetaGap.Paper1
