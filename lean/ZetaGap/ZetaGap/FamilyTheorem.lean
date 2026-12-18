/-
  ZetaGap/FamilyTheorem.lean

  ***SPECIFICATION, NOT PROOF.***

  Formal statement of the family-averaged Theorem E (the target of the
  draft `family-theorem-draft.md`), against Mathlib's
  `DirichletCharacter.LFunction` (the analytic continuation of L(s,χ)),
  in the counting-function style of the paper's own Lean repository
  (Zeta23/Statement.lean: zeros as a set, multiplicity via
  `analyticOrderAt`, counts via `∑'`/`ncard`).

  The single `sorry` below is the theorem itself; every analytic engine
  it rests on that has been formalized so far lives in
  `CauchyEnvelope.lean` (Appendix A), `Lemma44.lean` (the arithmetic of
  Lemma 4.4), `Lemma42.lean` (the character sums of Lemma 4.2) and
  `DecouplingLemma.lean` (Lemma A.1, the R2 decoupling identity). The
  remaining distance is the §2–§5 analytic machinery (explicit formula,
  Gabor/Poisson, inertia reading, assembly), which is *not* attempted
  here.
-/
import ZetaGap.DecouplingLemma

open DirichletCharacter Finset

namespace ZetaGap.Family

variable (q : ℕ) [NeZero q]

/-- Nontrivial zero of L(s,χ): a zero of the analytically continued
    L-function in the open critical strip. -/
def IsNontrivialZero (χ : DirichletCharacter ℂ q) (ρ : ℂ) : Prop :=
  LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- Zero multiplicity, via the analytic order (junk value 0 at
    non-isolated points — harmless: L ≢ 0). -/
noncomputable def zeroMult (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  (analyticOrderAt (LFunction χ) ρ).toNat

/-- Zeros with ordinate in `(T₁, T₂]`. -/
def zerosIn (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) : Set ℂ :=
  {ρ | IsNontrivialZero q χ ρ ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}

/-- `N_χ(T₁, T₂)`: zeros counted with multiplicity. -/
noncomputable def Ncount (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) : ℕ :=
  ∑' ρ : zerosIn q χ T₁ T₂, zeroMult q χ ρ

/-- `N⁰ˢ_χ(T₁, T₂)`: simple zeros on the critical line. -/
noncomputable def N0simple (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) : ℕ :=
  (zerosIn q χ T₁ T₂ ∩ {ρ | ρ.re = 1 / 2 ∧ zeroMult q χ ρ = 1}).ncard

/-- The non-principal characters mod q. -/
noncomputable def nonprincipal : Finset (DirichletCharacter ℂ q) :=
  Finset.univ.filter (· ≠ 1)

/-- The height window `T = (log q)^{2+ε₀}` of the draft. -/
noncomputable def height (ε₀ : ℝ) (q : ℕ) : ℝ :=
  Real.log q ^ (2 + ε₀ : ℝ)

/-- The proportion function `H(λ) = 2 − 1/λ − λ/3` of the draft. -/
noncomputable def Hfun (lam : ℝ) : ℝ := 2 - 1 / lam - lam / 3

/-- On the admissible band `0 < λ ≤ 1`: `H(λ) ≤ 2/3`. -/
theorem Hfun_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    Hfun lam ≤ 2 / 3 := by
  unfold Hfun
  have key : 4 * lam ≤ 3 + lam ^ 2 := by nlinarith [sq_nonneg (lam - 1)]
  have h4 : 4 / 3 - lam / 3 ≤ 1 / lam := by
    rw [le_div_iff₀ h0]
    nlinarith
  linarith

/-- The λ → 1⁻ endgame arithmetic: `H(1−δ) ≥ 2/3 − 2δ` for
    `0 ≤ δ ≤ 1/2` — the step that turns the fixed-λ theorem into
    `2/3 − O(loglog q/log q)` with `δ = C·loglog q/log q`. -/
theorem Hfun_endgame {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    2 / 3 - 2 * δ ≤ Hfun (1 - δ) := by
  unfold Hfun
  have hpos : (0 : ℝ) < 1 - δ := by linarith
  have hinv : 1 / (1 - δ) ≤ 1 + 2 * δ := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

/-- Part II arithmetic, left piece: `∫₀¹ (1 − α/2)·α dα = 1/3`
    (the |α|-part of the GUE pair-correlation against the Fejér
    weight at support 2). -/
theorem gue_integral_left :
    (∫ α in (0:ℝ)..1, (1 - α / 2) * α) = 1 / 3 := by
  calc (∫ α in (0:ℝ)..1, (1 - α / 2) * α)
      = ∫ α in (0:ℝ)..1, (α - (1 / 2) * α ^ 2) := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
    _ = (∫ α in (0:ℝ)..1, α) - (1 / 2) * ∫ α in (0:ℝ)..1, α ^ 2 := by
        have h1 : IntervalIntegrable (fun α : ℝ => α)
            MeasureTheory.volume 0 1 :=
          (by continuity : Continuous fun α : ℝ => α).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun α : ℝ => (1 / 2) * α ^ 2)
            MeasureTheory.volume 0 1 :=
          (by continuity :
            Continuous fun α : ℝ => (1 / 2) * α ^ 2).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub h1 h2,
          intervalIntegral.integral_const_mul]
    _ = 1 / 2 - (1 / 2) * (1 / 3) := by
        rw [integral_id, integral_pow]
        norm_num
    _ = 1 / 3 := by norm_num

/-- Part II arithmetic, right piece: `∫₁² (1 − α/2) dα = 1/4`
    (the saturated F ≡ 1 region of GUE). -/
theorem gue_integral_right :
    (∫ α in (1:ℝ)..2, (1 - α / 2)) = 1 / 4 := by
  calc (∫ α in (1:ℝ)..2, (1 - α / 2))
      = ∫ α in (1:ℝ)..2, ((1 : ℝ) - (1 / 2) * α) := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
    _ = (∫ _ in (1:ℝ)..2, (1 : ℝ)) - (1 / 2) * ∫ α in (1:ℝ)..2, α := by
        have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ))
            MeasureTheory.volume 1 2 :=
          (continuous_const).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun α : ℝ => (1 / 2) * α)
            MeasureTheory.volume 1 2 :=
          (by continuity :
            Continuous fun α : ℝ => (1 / 2) * α).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub h1 h2,
          intervalIntegral.integral_const_mul]
    _ = 1 - (1 / 2) * (3 / 2) := by
        rw [intervalIntegral.integral_const, integral_id]
        norm_num
    _ = 1 / 4 := by norm_num

/-- **Part II headline arithmetic**: the rank–trace certificate value at
    bandwidth 2 with the GUE pair correlation F(α) = min(|α|, 1) is

      2 − (1/2 + ∫₀¹(1−α/2)α dα + ∫₁²(1−α/2) dα) = 11/12,

    exactly the Chandee–Lee–Liu–Radziwiłł (GRH-conditional) proportion
    of simple zeros of primitive Dirichlet L-functions — the target the
    unconditional Part II program must reproduce. -/
theorem certificate_support_two :
    (2 : ℝ) - (1 / 2 + ((∫ α in (0:ℝ)..1, (1 - α / 2) * α)
        + ∫ α in (1:ℝ)..2, (1 - α / 2))) = 11 / 12 := by
  rw [gue_integral_left, gue_integral_right]
  norm_num

/-- Conductor is invariant under induction: for `ψ` primitive mod `c`
    and `c ∣ q`, the induced character mod `q` has conductor `c`.

    This is the `IsPrimitive` special case of Mathlib's
    `DirichletCharacter.conductor_changeLevel`, i.e. it is simply
    `by rw [conductor_changeLevel, hψ]`. The hand proof below predates
    our noticing the upstream lemma (see `mathlib-pr/README.md`); it is
    kept only because it is correct and already builds. -/
theorem conductor_changeLevel_of_isPrimitive {c : ℕ}
    (hcq : c ∣ q) (ψ : DirichletCharacter ℂ c) (hψ : ψ.IsPrimitive) :
    (changeLevel hcq ψ).conductor = c := by
  have hc : NeZero c := ⟨fun h0 => (NeZero.ne q) (by
    subst h0; exact Nat.eq_zero_of_zero_dvd hcq)⟩
  have hmem : c ∈ (changeLevel hcq ψ).conductorSet := ⟨hcq, ψ, rfl⟩
  have hle : (changeLevel hcq ψ).conductor ∣ c :=
    conductor_dvd_of_mem_conductorSet _ hmem
  set e := (changeLevel hcq ψ).conductor with he
  have heq : c ∣ e := by
    have hfac := changeLevel_primitiveCharacter (changeLevel hcq ψ)
    have h1 : changeLevel hcq (changeLevel hle
        ((changeLevel hcq ψ).primitiveCharacter))
        = changeLevel hcq ψ := by
      rw [← changeLevel_trans _ hle hcq]
      exact hfac
    have h2 : ψ = changeLevel hle ((changeLevel hcq ψ).primitiveCharacter) :=
      changeLevel_injective hcq h1.symm
    have hmem2 : e ∈ ψ.conductorSet :=
      ⟨hle, (changeLevel hcq ψ).primitiveCharacter, h2⟩
    have := conductor_dvd_of_mem_conductorSet ψ hmem2
    rwa [hψ] at this
  exact Nat.dvd_antisymm hle heq

/-- The fiber of characters mod q with conductor c sums like the
    primitive characters mod c: the induction bijection. -/
theorem sum_conductor_fiber {c : ℕ} (hcq : c ∣ q)
    (a : ZMod q) (ha : IsUnit a) :
    ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ.conductor = c), χ a
      = ∑ ψ ∈ Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ c => ψ.conductor = c),
        ψ (ZMod.castHom hcq (ZMod c) a) := by
  refine (Finset.sum_bij
    (i := fun (ψ : DirichletCharacter ℂ c) (_ : ψ ∈ Finset.univ.filter
      (fun ψ : DirichletCharacter ℂ c => ψ.conductor = c)) =>
      changeLevel hcq ψ) ?_ ?_ ?_ ?_).symm
  · intro ψ hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    exact conductor_changeLevel_of_isPrimitive q hcq ψ hψ
  · intro ψ₁ h₁ ψ₂ h₂ hEq
    exact changeLevel_injective hcq hEq
  · intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    subst hχ
    exact ⟨χ.primitiveCharacter, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact χ.primitiveCharacter_isPrimitive,
      changeLevel_primitiveCharacter χ⟩
  · intro ψ hψ
    obtain ⟨u, rfl⟩ := ha
    rw [ZMod.castHom_apply]
    exact (changeLevel_eq_cast_of_dvd ψ hcq u).symm

/-- ***Composite-q Möbius identity (Appendix D.1) — now proved.***
    Conductor-partition + induction bijection + Möbius inversion on
    the divisor-closed set {d : d ∣ q}. (Formerly the second
    intentional `sorry`; `[NeZero q]` added — for q = 0 the statement
    degenerates.) -/
theorem sum_primitive_characters_nat (n : ℕ)
    (h : Nat.Coprime n q) :
    ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ.conductor = q),
      χ (n : ZMod q)
      = ∑ d ∈ q.divisors,
          ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) * d.totient
            * (if n % d = 1 % d then 1 else 0) := by
  classical
  -- F c := primitive sum at level c; G d := full sum at level d
  set F : ℕ → ℂ := fun c =>
    if hc : NeZero c then
      ∑ ψ ∈ Finset.univ.filter
        (fun ψ : DirichletCharacter ℂ c => ψ.conductor = c), ψ (n : ZMod c)
    else 0 with hF
  set G : ℕ → ℂ := fun d =>
    if hd : NeZero d then
      ∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)
    else 0 with hG
  -- partition: G d = Σ_{c ∣ d} F c for every 0 < d ∣ q
  have hpart : ∀ d : ℕ, 0 < d → d ∣ q →
      G d = ∑ c ∈ d.divisors, F c := by
    intro d hd hdq
    have : NeZero d := ⟨hd.ne'⟩
    have hcop : IsUnit ((n : ZMod d)) := by
      refine (ZMod.isUnit_iff_coprime n d).mpr ?_
      exact Nat.Coprime.coprime_dvd_right hdq h
    rw [hG]
    simp only [this, dif_pos]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun χ : DirichletCharacter ℂ d => χ.conductor)
      (fun χ _ => Nat.mem_divisors.mpr ⟨conductor_dvd_level χ, hd.ne'⟩)]
    refine Finset.sum_congr rfl fun c hcd => ?_
    have hcdvd : c ∣ d := (Nat.mem_divisors.mp hcd).1
    have hc : NeZero c := ⟨fun h0 => hd.ne' (by
      subst h0; exact Nat.eq_zero_of_zero_dvd hcdvd)⟩
    rw [hF]
    simp only [hc, dif_pos]
    rw [sum_conductor_fiber d hcdvd _ hcop]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    congr 1
    exact map_natCast (ZMod.castHom hcdvd (ZMod c)) n
  -- Möbius inversion on the divisor-closed set {d ∣ q}
  have hforward : ∀ d > 0, d ∈ {d : ℕ | d ∣ q} →
      (∑ c ∈ d.divisors, F c) = G d :=
    fun d hd hdq => (hpart d hd hdq).symm
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {d | d ∣ q} (fun m k hmk hk => hmk.trans hk)).mp hforward q
    (Nat.pos_of_ne_zero (NeZero.ne q)) dvd_rfl
  -- unfold F q on the left of hinv, evaluate G on the right
  have hFq : F q = ∑ χ ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ.conductor = q),
      χ (n : ZMod q) := by
    rw [hF]; simp only [(inferInstance : NeZero q), dif_pos]
  rw [← hFq, ← hinv, Nat.sum_divisorsAntidiagonal'
    (f := fun x y => ((ArithmeticFunction.moebius x : ℤ) • G y))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hddvd : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hnzd : NeZero d := ⟨hdpos.ne'⟩
  have hGd : G d = (d.totient : ℂ) * (if n % d = 1 % d then 1 else 0) := by
    rw [hG]
    simp only [hnzd, dif_pos]
    rw [DirichletCharacter.sum_characters_eq]
    have hiff : ((n : ZMod d) = 1) ↔ (n % d = 1 % d) := by
      rw [show (1 : ZMod d) = ((1 : ℕ) : ZMod d) by norm_cast]
      exact ZMod.natCast_eq_natCast_iff' n 1 d
    by_cases hcase : (n : ZMod d) = 1
    · rw [if_pos hcase, if_pos (hiff.mp hcase)]; ring
    · rw [if_neg hcase, if_neg (fun hc => hcase (hiff.mpr hc))]; ring
  rw [hGd, zsmul_eq_mul]
  ring

/-- For prime q the primitive characters are exactly the non-principal
    ones: `conductor χ = q ↔ χ ≠ 1`. -/
theorem conductor_eq_iff_ne_one (hq : Nat.Prime q)
    (χ : DirichletCharacter ℂ q) : χ.conductor = q ↔ χ ≠ 1 := by
  have h2 : 2 ≤ q := hq.two_le
  constructor
  · intro hc h1
    rw [h1, conductor_one] at hc
    omega
  · intro hne
    rcases hq.eq_one_or_self_of_dvd _ (conductor_dvd_level χ) with h1 | h1
    · exact absurd (eq_one_iff_conductor_eq_one.mpr h1) hne
    · exact h1

/-- **The prime-q case of the Möbius identity, proved** (the bridge from
    `sum_nonprincipal_characters`): for q prime and (n, q) = 1,
    `∑_{χ primitive mod q} χ(n) = ∑_{d|q} μ(q/d) φ(d) 1_{n≡1(d)}`. -/
theorem sum_primitive_characters_of_prime (hq : Nat.Prime q)
    (n : ℕ) (h : Nat.Coprime n q) :
    ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ.conductor = q),
      χ (n : ZMod q)
      = ∑ d ∈ q.divisors,
          ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) * d.totient
            * (if n % d = 1 % d then 1 else 0) := by
  have h2 : 2 ≤ q := hq.two_le
  -- LHS: filtret är {χ ≠ 1}; använd c5-satsen
  have hfilt : (Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ.conductor = q))
      = Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := by
    apply Finset.filter_congr
    intro χ _
    exact conductor_eq_iff_ne_one q hq χ
  have hunit : IsUnit ((n : ZMod q)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact h
  have hLHS := ZetaGap.sum_nonprincipal_characters q ((n : ZMod q)) hunit
  -- RHS: divisors = {1, q}
  have hdiv : q.divisors = {1, q} := hq.divisors
  rw [hfilt, hLHS, hdiv]
  have hne : (1 : ℕ) ≠ q := by omega
  rw [Finset.sum_pair hne]
  -- d = 1-termen: μ(q)·φ(1)·1 = −1
  have hμq : (ArithmeticFunction.moebius q : ℤ) = -1 := by
    simpa using ArithmeticFunction.moebius_apply_prime hq
  have hd1 : ((ArithmeticFunction.moebius (q / 1) : ℤ) : ℂ) * (1 : ℕ).totient
      * (if n % 1 = 1 % 1 then 1 else 0) = -1 := by
    rw [Nat.div_one, hμq]
    simp [Nat.mod_one]
  -- d = q-termen: μ(1)·φ(q)·1_{n≡1(q)}
  have hdq : ((ArithmeticFunction.moebius (q / q) : ℤ) : ℂ) * q.totient
      * (if n % q = 1 % q then 1 else 0)
      = (if (n : ZMod q) = 1 then (q.totient : ℂ) else 0) := by
    rw [Nat.div_self (by omega : 0 < q)]
    have hμ1 : (ArithmeticFunction.moebius 1 : ℤ) = 1 :=
      ArithmeticFunction.moebius_apply_one
    rw [hμ1]
    have hcast : ((n : ZMod q) = 1) ↔ (n % q = 1 % q) := by
      rw [show (1 : ZMod q) = ((1 : ℕ) : ZMod q) by norm_num]
      rw [ZMod.natCast_eq_natCast_iff]
      rfl
    by_cases hcase : n % q = 1 % q
    · rw [if_pos hcase, if_pos (hcast.mpr hcase)]
      norm_num
    · rw [if_neg hcase, if_neg (fun hc => hcase (hcast.mp hc))]
      norm_num
  rw [hd1, hdq]
  ring

/-- ***Theorem\* (family-averaged Theorem E), formal statement.***
    For q prime → ∞ and T = (log q)^{2+ε₀}: at least 2/3 − o(1) of the
    zeros of Dirichlet L-functions in (T, 2T], averaged over the
    non-principal characters mod q, are simple and lie on the critical
    line. Corresponds to §1 of `family-theorem-draft.md`; the prose
    proof outline lives there, with Appendices A–D closed and the
    engines formalized in the sibling files. -/
theorem family_averaged_two_thirds (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∀ ε > (0 : ℝ), ∃ Q₀ : ℕ, ∀ q : ℕ, ∀ _ : NeZero q,
      Nat.Prime q → Q₀ ≤ q →
      (2 / 3 - ε) *
          ∑ χ ∈ nonprincipal q,
            (Ncount q χ (height ε₀ q) (2 * height ε₀ q) : ℝ)
        ≤ ∑ χ ∈ nonprincipal q,
            (N0simple q χ (height ε₀ q) (2 * height ε₀ q) : ℝ) := by
  sorry

end ZetaGap.Family
