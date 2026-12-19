/-
  ZetaGap/Paper1/S4DnuDefs.lean -- the objects of Lemma lem:Dnu of paper 1 (Section 4.5,
  lines 1101-1116 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6d), and their
  identification with the Section 4.4 objects at the principal character.

  Definitions (lines 1101-1104 and 1114-1116):
  * `PhiZ h s` = Φ_h(s) := ∏_{p∣h} (1 − p^{−s});
  * `Dser a l k' s` = D(s;l,k') := Σ_{(m,k')=1} a(ml) m^{−s} (m ≥ 1), for a general coefficient
    a; D_ν is `Dser (cplxAF a_ν)`;
  * `BZ P y h e s` = B(s;h;e) := Σ_{(m,h)=1, m ≤ y/e} b(me) m^{−s} (m ≥ 1);
  * `F1z k' l₁ s` = F₁(s;l₁;k'): −(ζ'/ζ)(s) − Σ_{p∣k'} log p/(p^s − 1) for l₁ = 1,
    log p/(1 − p^{−s}) for l₁ = p prime with p ∤ k', and 0 otherwise;
  * `F2z h l₂ s` = F₂(s;h;l₂) := log(l₂) ζ(s)Φ_h(s) − (ζΦ_h)'(s);
  * `D1c l k' s`, `D2c θ P q l k' s`: the right sides of Lemma lem:Dnu,
      D₁ = Σ_{l₁l₂=l} F₁(s;l₁;k')F₂(s;l₁k';l₂),
      D₂ = −Σ_{l₁l₂l₃l₄=l} F₁(s;l₁;k')F₂(s;l₁k';l₂)F₂(s;l₁l₂k';l₃)B(s;l₁l₂l₃k';l₄),
    the fourfold factorisation written as nested divisor antidiagonals as in S4AnuDefs.

  Bridges (proved here): D(s;l,k') is M6b's A(s,ψ,l) at the principal character ψ = 1 modulo k'
  (`Dser_eq_Apsi`); L(s, 1 mod k') = ζ(s)Φ_{k'}(s) for s ≠ 1 (`LFunction_one_eq`); the Section
  4.4 Dirichlet series F₁, F₂, B at ψ = 1 modulo k' are the F₁, F₂, B of this section
  (`F1ser_one_char_eq`, `F2ser_one_char_eq`, `Bsum_one_char_eq`), for squarefree l prime to k'.

  Junk values: `riemannZeta 1` is junk; every statement about `F1z`, `F2z` at a point s is made
  for Re s > 1 here (s ≠ 1, ζ(s) ≠ 0 by `riemannZeta_ne_zero_of_one_lt_re`) and for
  Re s > 1/2, s ≠ 1 under the Riemann hypothesis in S4Dnu.lean. p^s − 1 ≠ 0 and 1 − p^{−s} ≠ 0
  for Re s > 0, p ≥ 2.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Anu
import ZetaGap.Paper1.ZetaRH

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-! ## Definitions (lines 1101-1116) -/

/-- Φ_h(s) := ∏_{p∣h} (1 − p^{−s}) (line 1102). -/
noncomputable def PhiZ (h : ℕ) (s : ℂ) : ℂ := ∏ p ∈ h.primeFactors, (1 - (p : ℂ) ^ (-s))

/-- D(s;l,k') := Σ_{(m,k')=1} a(ml) m^{−s}, m ≥ 1 (line 1102; a(ml) written a(l·m)). -/
noncomputable def Dser (a : ℕ → ℂ) (l k' : ℕ) (s : ℂ) : ℂ :=
  ∑' m : ℕ, if m ≠ 0 ∧ Nat.Coprime m k' then a (l * m) * (m : ℂ) ^ (-s) else 0

/-- B(s;h;e) := Σ_{(m,h)=1, m ≤ y/e} b(me) m^{−s}, m ≥ 1 (lines 1103-1104). -/
noncomputable def BZ (P : Polynomial ℝ) (y : ℝ) (h e : ℕ) (s : ℂ) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 ⌊y / e⌋₊).filter (fun m => Nat.Coprime m h),
    (bY P y (m * e) : ℂ) * (m : ℂ) ^ (-s)

/-- F₁(s;l₁;k') (lines 1114-1116). As in the paper, F₁ = 0 at a prime p ∣ k'; the series value
    there (principal character mod k', so ψ(p) = 0) would be log p. Harmless: D_ν uses F₁(s;l₁;k')
    only for l₁ ∣ l with (l,k') = 1. -/
noncomputable def F1z (k' l1 : ℕ) (s : ℂ) : ℂ :=
  if l1 = 1 then
    -(deriv riemannZeta s / riemannZeta s) -
      ∑ p ∈ k'.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ s - 1)
  else if l1.Prime ∧ ¬ l1 ∣ k' then (Real.log l1 : ℂ) / (1 - (l1 : ℂ) ^ (-s))
  else 0

/-- F₂(s;h;l₂) := log(l₂) ζ(s)Φ_h(s) − (ζΦ_h)'(s) (line 1116). -/
noncomputable def F2z (h l2 : ℕ) (s : ℂ) : ℂ :=
  (Real.log l2 : ℂ) * (riemannZeta s * PhiZ h s) - deriv (fun u => riemannZeta u * PhiZ h u) s

/-- The right side of Lemma lem:Dnu for ν = 1 (line 1110). -/
noncomputable def D1c (l k' : ℕ) (s : ℂ) : ℂ :=
  ∑ x ∈ l.divisorsAntidiagonal, F1z k' x.1 s * F2z (x.1 * k') x.2 s

/-- The right side of Lemma lem:Dnu for ν = 2 (lines 1111-1112). -/
noncomputable def D2c (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (l k' : ℕ) (s : ℂ) : ℂ :=
  -∑ x ∈ l.divisorsAntidiagonal, ∑ x' ∈ x.2.divisorsAntidiagonal,
    ∑ x'' ∈ x'.2.divisorsAntidiagonal,
      F1z k' x.1 s * F2z (x.1 * k') x'.1 s * F2z (x.1 * x'.1 * k') x''.1 s *
        BZ P (ylen θ q) (x.1 * x'.1 * x''.1 * k') x''.2 s

/-! ## The principal character -/

/-- The principal character modulo k' at a natural number: 1 if (m,k') = 1, else 0. -/
theorem one_char_apply_nat (k' m : ℕ) :
    (1 : DirichletCharacter ℂ k') (m : ZMod k') = if Nat.Coprime m k' then 1 else 0 := by
  split_ifs with h
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime m k').mpr h)
  · exact MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime m k').mp hu))

/-- The character modulo 1 is 1 at every natural number. -/
theorem char_modOne_apply_nat (χ : DirichletCharacter ℂ 1) (m : ℕ) : χ (m : ZMod 1) = 1 := by
  have : (m : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [this, map_one]

/-- D(s;l,k') is A(s,ψ,l) at the principal character ψ modulo k'. -/
theorem Dser_eq_Apsi (a : ℕ → ℂ) (l k' : ℕ) (s : ℂ) :
    Dser a l k' s = Apsi a (1 : DirichletCharacter ℂ k') l s := by
  unfold Dser Apsi
  refine tsum_congr fun m => ?_
  rw [one_char_apply_nat]
  by_cases hm : m = 0
  · simp [hm]
  · by_cases hc : Nat.Coprime m k' <;> simp [hm, hc]

/-- Φ_h is M6c's Φ(·,ψ,h) at the character modulo 1. -/
theorem PhiZ_eq_PhiE (h : ℕ) : PhiZ h = PhiE (1 : DirichletCharacter ℂ 1) h := by
  funext s
  unfold PhiZ PhiE
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [char_modOne_apply_nat, one_mul]

/-- Φ(·, 1 mod k', g) = Φ_g for (g,k') = 1. -/
theorem PhiE_one_char_eq {k' g : ℕ} (hg : Nat.Coprime g k') (s : ℂ) :
    PhiE (1 : DirichletCharacter ℂ k') g s = PhiZ g s := by
  unfold PhiZ PhiE
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpk : Nat.Coprime p k' :=
    Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hg
  rw [one_char_apply_nat, ite_eq_left hpk, one_mul]

/-- Φ_a Φ_b = Φ_{ab} for (a,b) = 1. -/
theorem PhiZ_mul {a b : ℕ} (hab : Nat.Coprime a b) (s : ℂ) :
    PhiZ a s * PhiZ b s = PhiZ (a * b) s := by
  unfold PhiZ
  rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union hab.disjoint_primeFactors]

/-- L(s, 1 mod k') = ζ(s)Φ_{k'}(s) for s ≠ 1 (Mathlib's `LFunction_changeLevel`). -/
theorem LFunction_one_eq {k' : ℕ} [NeZero k'] {s : ℂ} (hs : s ≠ 1) :
    LFunction (1 : DirichletCharacter ℂ k') s = riemannZeta s * PhiZ k' s := by
  have h := LFunction_changeLevel (one_dvd k') (1 : DirichletCharacter ℂ 1) (s := s) (Or.inr hs)
  rw [changeLevel_one, LFunction_modOne_eq] at h
  rw [h, PhiZ_eq_PhiE]
  rfl

theorem differentiable_PhiZ (h : ℕ) : Differentiable ℂ (PhiZ h) := by
  rw [PhiZ_eq_PhiE]; exact differentiable_PhiE _ h

/-- L(·, 1 mod k')Φ(·, 1 mod k', g) = ζΦ_{gk'} off s = 1, for (g,k') = 1. -/
theorem LFunction_one_mul_PhiE_eq {k' g : ℕ} [NeZero k'] (hg : Nat.Coprime g k') {s : ℂ}
    (hs : s ≠ 1) :
    LFunction (1 : DirichletCharacter ℂ k') s * PhiE (1 : DirichletCharacter ℂ k') g s =
      riemannZeta s * PhiZ (g * k') s := by
  rw [LFunction_one_eq hs, PhiE_one_char_eq hg, ← PhiZ_mul hg, mul_assoc, mul_comm (PhiZ k' s)]

/-! ## F₁, F₂, B at the principal character (lines 1114-1116) -/

/-- B(s,1 mod k',d,e) of Section 4.4 is B(s;dk';e). -/
theorem Bsum_one_char_eq (P : Polynomial ℝ) (y : ℝ) (k' d e : ℕ) (s : ℂ) :
    Bsum P y (1 : DirichletCharacter ℂ k') d e s = BZ P y (d * k') e s := by
  unfold Bsum BZ
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun m => Nat.Coprime m k')]
  have h2 : ∑ m ∈ ((Finset.Icc 1 ⌊y / e⌋₊).filter (fun m => Nat.Coprime m d)).filter
      (fun m => ¬ Nat.Coprime m k'),
      (bY P y (m * e) : ℂ) * (1 : DirichletCharacter ℂ k') (m : ZMod k') * (m : ℂ) ^ (-s) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [one_char_apply_nat, ite_eq_right (Finset.mem_filter.mp hm).2]; ring
  rw [h2, add_zero, Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun m hm => ?_
  · exact Nat.coprime_mul_iff_right.symm
  · rw [one_char_apply_nat,
      ite_eq_left (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hm).2).2, mul_one]

/-- log-derivative of 1 − p^{−s}: log p/(p^s − 1). -/
theorem logDeriv_one_sub_cpow {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun u : ℂ => 1 - (p : ℂ) ^ (-u)) s = (Real.log p : ℂ) / ((p : ℂ) ^ s - 1) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hd := hasDerivAt_PhiE_factor (1 : DirichletCharacter ℂ 1) (p := p) (by omega) s
  simp only [char_modOne_apply_nat, one_mul] at hd
  have hne : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
    have := one_sub_char_cpow_ne_zero (1 : DirichletCharacter ℂ 1) hp hs
    simpa [char_modOne_apply_nat] using this
  have hps : (p : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hp0 h.1
  have hps1 : (p : ℂ) ^ s - 1 ≠ 0 := by
    intro h
    apply hne
    rw [Complex.cpow_neg, show (p : ℂ) ^ s = 1 by linear_combination h]; simp
  rw [logDeriv_apply, hd.deriv, Complex.natCast_log]
  rw [Complex.cpow_neg] at hne ⊢
  field_simp

/-- Φ_{k'}'/Φ_{k'} = Σ_{p∣k'} log p/(p^s − 1) for Re s > 0. -/
theorem logDeriv_PhiZ (k' : ℕ) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (PhiZ k') s = ∑ p ∈ k'.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ s - 1) := by
  have hfun : PhiZ k' = ∏ p ∈ k'.primeFactors, fun u => (1 - (p : ℂ) ^ (-u)) := by
    funext u; rw [Finset.prod_apply]; rfl
  rw [hfun, logDeriv_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    exact logDeriv_one_sub_cpow (Nat.prime_of_mem_primeFactors hp).two_le hs
  · intro p hp
    have := one_sub_char_cpow_ne_zero (1 : DirichletCharacter ℂ 1)
      (Nat.prime_of_mem_primeFactors hp).two_le hs
    simpa [char_modOne_apply_nat] using this
  · intro p hp
    have hd := hasDerivAt_PhiE_factor (1 : DirichletCharacter ℂ 1)
      (p := p) (Nat.prime_of_mem_primeFactors hp).pos s
    simp only [char_modOne_apply_nat, one_mul] at hd
    exact hd.differentiableAt

/-- ζΦ_h and L(·,1 mod k')Φ(·,1 mod k',g) agree near every s ≠ 1 (h = gk', (g,k') = 1). -/
theorem LPhi_eventuallyEq {k' g : ℕ} [NeZero k'] (hg : Nat.Coprime g k') {s : ℂ} (hs : s ≠ 1) :
    (fun u => LFunction (1 : DirichletCharacter ℂ k') u * PhiE (1 : DirichletCharacter ℂ k') g u)
      =ᶠ[nhds s] (fun u => riemannZeta u * PhiZ (g * k') u) := by
  filter_upwards [isOpen_ne.mem_nhds hs] with u hu
  exact LFunction_one_mul_PhiE_eq hg hu

/-- F₂ of Section 4.4 at ψ = 1 mod k' is F₂(s;gk';l₂) (line 1116), Re s > 1. -/
theorem F2ser_one_char_eq {k' g l2 : ℕ} [NeZero k'] (hg0 : 0 < g) (hl2 : 0 < l2)
    (hg : Nat.Coprime g k') {s : ℂ} (hs : 1 < s.re) :
    F2ser (1 : DirichletCharacter ℂ k') g l2 s = F2z (g * k') l2 s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  rw [F2ser_eq _ hg0 hl2 hs, F2z, LFunction_one_mul_PhiE_eq hg hs1,
    (LPhi_eventuallyEq hg hs1).deriv_eq]

/-- A squarefree prime power is prime. -/
theorem prime_of_isPrimePow_of_squarefree {n : ℕ} (hn : IsPrimePow n) (hsq : Squarefree n) :
    n.Prime := by
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp hn
  have ha1 : a = 1 := by
    by_contra h
    have h2 : p * p ∣ p ^ a := by
      rw [← pow_two]; exact pow_dvd_pow p (by omega)
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p h2))
  rw [ha1, pow_one]; exact hp

/-- F₁ of Section 4.4 at ψ = 1 mod k' is F₁(s;l₁;k') (lines 1114-1116), for l₁ ∣ l with l
    squarefree and (l,k') = 1, Re s > 1. -/
theorem F1ser_one_char_eq {k' l l1 : ℕ} [NeZero k'] (hl : Squarefree l) (hlk : Nat.Coprime l k')
    (hl1 : l1 ∣ l) {s : ℂ} (hs : 1 < s.re) :
    F1ser (1 : DirichletCharacter ℂ k') l1 s = F1z k' l1 s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hs0 : 0 < s.re := by linarith
  have hsq1 : Squarefree l1 := hl.squarefree_of_dvd hl1
  have hc1 : Nat.Coprime l1 k' := Nat.Coprime.coprime_dvd_left hl1 hlk
  unfold F1z
  by_cases h1 : l1 = 1
  · subst h1
    rw [ite_eq_left rfl, F1ser_one _ hs]
    have hev : LFunction (1 : DirichletCharacter ℂ k') =ᶠ[nhds s]
        (fun u => riemannZeta u * PhiZ k' u) := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with u hu
      exact LFunction_one_eq hu
    have hζ := riemannZeta_ne_zero_of_one_lt_re hs
    have hΦ : PhiZ k' s ≠ 0 := by
      unfold PhiZ
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have := one_sub_char_cpow_ne_zero (1 : DirichletCharacter ℂ 1)
        (Nat.prime_of_mem_primeFactors hp).two_le hs0
      simpa [char_modOne_apply_nat] using this
    have hlog : deriv (LFunction (1 : DirichletCharacter ℂ k')) s /
        LFunction (1 : DirichletCharacter ℂ k') s =
        deriv riemannZeta s / riemannZeta s + logDeriv (PhiZ k') s := by
      rw [hev.deriv_eq, LFunction_one_eq hs1, ← logDeriv_apply (fun u => riemannZeta u * PhiZ k' u)]
      show logDeriv (riemannZeta * PhiZ k') s = _
      rw [logDeriv_mul s hζ hΦ (differentiableAt_riemannZeta hs1) (differentiable_PhiZ k' s),
        logDeriv_apply]
    rw [hlog, logDeriv_PhiZ k' hs0]
    ring
  · rw [ite_eq_right h1]
    by_cases hp : l1.Prime
    · have hpk : ¬ l1 ∣ k' := fun h =>
        hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc1 h)
      rw [ite_eq_left ⟨hp, hpk⟩]
      have := F1ser_prime_pow (1 : DirichletCharacter ℂ k') hp (le_refl 1) hs
      rw [pow_one] at this
      rw [this, one_char_apply_nat, ite_eq_left hc1, one_mul]
    · rw [ite_eq_right (fun h => hp h.1)]
      exact F1ser_eq_zero _ h1 (fun hpp => hp (prime_of_isPrimePow_of_squarefree hpp hsq1)) s

/-! ## Lemma lem:Dnu on Re s > 1 -/

/-- **Lemma lem:Dnu, ν = 1, on Re s > 1** (line 1110): D₁(s;l,k') = Σ_{l₁l₂=l} F₁(s;l₁;k')
    F₂(s;l₁k';l₂), for squarefree l ≥ 1 and k' ≥ 1 with (l,k') = 1. -/
theorem Dser_a1_eq {k' l : ℕ} [NeZero k'] (hl0 : 0 < l) (hl : Squarefree l)
    (hlk : Nat.Coprime l k') {s : ℂ} (hs : 1 < s.re) :
    Dser (cplxAF a1) l k' s = D1c l k' s := by
  rw [Dser_eq_Apsi, Apsi_a1_eq _ hl0 hs]
  unfold D1c
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨h1, h2⟩ := pos_of_mem_dA hx
  have hx1 : x.1 ∣ l := Dvd.intro _ (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [F1ser_one_char_eq hl hlk hx1 hs,
    F2ser_one_char_eq h1 h2 (Nat.Coprime.coprime_dvd_left hx1 hlk) hs]

/-- **Lemma lem:Dnu, ν = 2, on Re s > 1** (lines 1111-1112): D₂(s;l,k') = −Σ_{l₁l₂l₃l₄=l}
    F₁(s;l₁;k')F₂(s;l₁k';l₂)F₂(s;l₁l₂k';l₃)B(s;l₁l₂l₃k';l₄). -/
theorem Dser_a2_eq (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {k' l : ℕ} [NeZero k'] (hl0 : 0 < l)
    (hl : Squarefree l) (hlk : Nat.Coprime l k') {s : ℂ} (hs : 1 < s.re) :
    Dser (cplxAF (a2 θ P q)) l k' s = D2c θ P q l k' s := by
  rw [Dser_eq_Apsi, Apsi_a2_eq θ P q _ hl0 hs]
  unfold D2c
  congr 1
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun x' hx' =>
    Finset.sum_congr rfl fun x'' hx'' => ?_
  obtain ⟨h1, -⟩ := pos_of_mem_dA hx
  obtain ⟨h1', -⟩ := pos_of_mem_dA hx'
  obtain ⟨h1'', -⟩ := pos_of_mem_dA hx''
  have e1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have e2 := (Nat.mem_divisorsAntidiagonal.mp hx').1
  have e3 := (Nat.mem_divisorsAntidiagonal.mp hx'').1
  have hd4 : x.1 * x'.1 * x''.1 * x''.2 = l := by rw [← e1, ← e2, ← e3]; ring
  have hx1 : x.1 ∣ l := Dvd.intro _ e1
  have hx12 : x.1 * x'.1 ∣ l := ⟨x''.1 * x''.2, by rw [← hd4]; ring⟩
  rw [F1ser_one_char_eq hl hlk hx1 hs,
    F2ser_one_char_eq h1 h1' (Nat.Coprime.coprime_dvd_left hx1 hlk) hs,
    F2ser_one_char_eq (Nat.mul_pos h1 h1') h1'' (Nat.Coprime.coprime_dvd_left hx12 hlk) hs,
    Bsum_one_char_eq]

end ZetaGap.Paper1
