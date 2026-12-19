/-
  ZetaGap/Paper1/S4Delta.lean -- Lemma lem:delta of paper 1 (Section 4.3, "Principal and
  non-principal characters", lines 849-906; milestone M6b):

    Let k be squarefree with (k,q) = 1 and q q̄ ≡ 1 (mod k). For K ∣ k, a primitive
    character ψ modulo K and d ∣ k put τ(ψ̄) := Σ_{a mod K} ψ̄(a) e(a/K),
      δ(K,k,d,ψ) := ψ(−1) μ(k/dK) ψ̄(k/dK) d/φ(k)  if d ∣ k/K,   := 0 otherwise.
    Then for every n ≥ 1 and each sign
      e(∓ n q̄/k) − μ(K_n)/φ(K_n)
        = Σ_{K∣k, K>1} Σ*_{ψ mod K} τ(ψ̄) ψ̄(±q) Σ_{d∣(n,k)} δ(K,k,d,ψ) ψ(n/d),   (eq:pointwise)
    and |δ(K,k,d,ψ)| ≤ (d, k/K)/φ(k)                                            (eq:delta).

  The paper derives (eq:pointwise) from the decomposition [CGG, (5.6)-(5.11)] and its
  coefficients [CGG, (5.12)], and cites (eq:delta) as [CGG, (5.13)]. Neither citation is used
  here: (eq:pointwise) is proved from scratch (`lemDelta_pointwise`) from the facts of
  S4GaussInduced.lean, along the direct route: with g = (n,k), k = g k', n = g m, expand
  e(∓ m q̄/k') over the characters modulo k', group them by their primitive inducing
  character ψ of conductor K ∣ k', and use τ(χ̄) = μ(k'/K) ψ̄(k'/K) τ(ψ̄) (k' squarefree); the
  term K = 1 is μ(k')/φ(k') = μ(K_n)/φ(K_n); finally the d-sum Σ_{d∣g} δ(K,k,d,ψ) ψ(n/d) is
  [K ∣ k'] ψ(−1) μ(k'/K) ψ̄(k'/K) ψ(m)/φ(k') (`dsum_eq`; the case K ∤ k' vanishes because a
  prime of (K, g) divides n/d), which is the computation of the paper's own proof (lines 891-903)
  written in the other direction. (eq:delta) is `norm_deltaKD_le`, with equality for
  d ∣ k/K (`norm_deltaKD_eq`, lines 904-905).

  Conventions: the sign is ε ∈ {1, −1} (ε = 1 the upper sign); ψ̄ = ψ⁻¹, τ(ψ̄) =
  `gaussSum ψ⁻¹ ZMod.stdAddChar` (= Σ_{a<K} ψ̄(a) e(a/K) by `gaussSum_inv_eq_sum_e`); q is any
  integer `qq` with an inverse `qbar` modulo k (q q̄ ≡ 1 (mod k) implies (k,q) = 1); "primitive
  modulo K" is `ψ.conductor = K`; Σ_{K∣k, K>1} is over `k.divisors.filter (1 < ·)`; μ(K_n)/φ(K_n)
  is S4Split's `muPhi k n`.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Split
import ZetaGap.Paper1.S4GaussInduced

open DirichletCharacter Complex Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ZetaGap.Paper1

/-- δ(K,k,d,ψ) (lines 853-856). It is the paper's δ for K ∣ k (the only case the paper defines,
    line 851); for K ∤ k the natural-number division k/K truncates and the value has no meaning
    in the paper. -/
noncomputable def deltaKD (K k d : ℕ) (ψ : DirichletCharacter ℂ K) : ℂ :=
  if d ∣ k / K then
    ψ (-1) * (μ (k / (d * K)) : ℂ) * ψ⁻¹ ((k / (d * K) : ℕ) : ZMod K) * (d : ℂ) /
      (Nat.totient k : ℂ)
  else 0

theorem sum_moebius_div_mul {g : ℕ} (hg : 0 < g) :
    ∑ d ∈ g.divisors, (μ (g / d) : ℂ) * d = Nat.totient g := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℂ) (f := fun n => (Nat.totient n : ℂ))
    (g := fun n => (n : ℂ))).mp (fun n _ => by exact_mod_cast Nat.sum_totient n) g hg
  rw [← h, Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℂ) * (b : ℂ))]

/-- **The d-sum of (eq:pointwise)**: for k squarefree, n ≥ 1, g = (n,k), k = g k', n = g m,
    and K ∣ k:  Σ_{d ∣ g} δ(K,k,d,ψ) ψ(n/d) = [K ∣ k'] ψ(−1) μ(k'/K) ψ̄(k'/K) ψ(m)/φ(k'). -/
theorem dsum_eq {k n K : ℕ} (hk : 0 < k) (hsq : Squarefree k) (hK : K ∣ k)
    [NeZero K] (ψ : DirichletCharacter ℂ K) :
    ∑ d ∈ (Nat.gcd n k).divisors, deltaKD K k d ψ * ψ ((n / d : ℕ) : ZMod K) =
      if K ∣ k / Nat.gcd n k then
        ψ (-1) * (μ (k / Nat.gcd n k / K) : ℂ) *
          ψ⁻¹ ((k / Nat.gcd n k / K : ℕ) : ZMod K) * ψ ((n / Nat.gcd n k : ℕ) : ZMod K) /
            (Nat.totient (k / Nat.gcd n k) : ℂ)
      else 0 := by
  set g := Nat.gcd n k with hg
  set k' := k / g with hk'
  set m := n / g with hm
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right n hk
  have hgk : g ∣ k := Nat.gcd_dvd_right n k
  have hgn : g ∣ n := Nat.gcd_dvd_left n k
  have hkk : k = g * k' := (Nat.mul_div_cancel' hgk).symm
  have hnn : n = g * m := (Nat.mul_div_cancel' hgn).symm
  have hcop : Nat.Coprime g k' := Nat.coprime_of_squarefree_mul (hkk ▸ hsq)
  have hK0 : K ≠ 0 := NeZero.ne K
  split_ifs with hKk'
  · -- K ∣ k'
    obtain ⟨M, hM⟩ := hKk'
    have hK'M : k' / K = M := by rw [hM, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hK0)]
    rw [hK'M]
    have hφ : (Nat.totient k : ℂ) = Nat.totient g * Nat.totient k' := by
      rw [hkk, Nat.totient_mul hcop]; push_cast; ring
    have hφg : (Nat.totient g : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hg0).ne'
    have hcopgK : Nat.Coprime g K := Nat.Coprime.coprime_dvd_right ⟨M, hM⟩ hcop
    have hcopgM : Nat.Coprime g M := Nat.Coprime.coprime_dvd_right ⟨K, by rw [hM]; ring⟩ hcop
    have hterm : ∀ d ∈ g.divisors, deltaKD K k d ψ * ψ ((n / d : ℕ) : ZMod K) =
        ψ (-1) * (μ M : ℂ) * ψ⁻¹ (M : ZMod K) * ψ (m : ZMod K) / Nat.totient k *
          ((μ (g / d) : ℂ) * d) := by
      intro d hd
      have hdg := Nat.dvd_of_mem_divisors hd
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      obtain ⟨e, he⟩ := hdg
      have hed : g / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
      have hkK : k / K = d * (e * M) := by
        rw [hkk, hM, he, show d * e * (K * M) = K * (d * (e * M)) by ring,
          Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hK0)]
      have hkdK : k / (d * K) = e * M := by
        rw [hkk, hM, he, show d * e * (K * M) = (d * K) * (e * M) by ring,
          Nat.mul_div_cancel_left _ (Nat.mul_pos hd0 (Nat.pos_of_ne_zero hK0))]
      have hnd : n / d = e * m := by
        rw [hnn, he, show d * e * m = d * (e * m) by ring, Nat.mul_div_cancel_left _ hd0]
      have hcopeM : Nat.Coprime e M := Nat.Coprime.coprime_dvd_left ⟨d, by rw [he]; ring⟩ hcopgM
      have hcopeK : Nat.Coprime e K := Nat.Coprime.coprime_dvd_left ⟨d, by rw [he]; ring⟩ hcopgK
      have heU : IsUnit (e : ZMod K) := (ZMod.isUnit_iff_coprime e K).mpr hcopeK
      unfold deltaKD
      rw [ite_eq_left (by rw [hkK]; exact dvd_mul_right _ _), hkdK, hnd, hed,
        isMultiplicative_moebius.map_mul_of_coprime hcopeM]
      push_cast
      rw [map_mul, map_mul ψ]
      have h1 := inv_mul_self_unit ψ heU
      linear_combination (ψ (-1) * (μ e : ℂ) * (μ M : ℂ) * ψ⁻¹ (M : ZMod K) * (d : ℂ) /
        (Nat.totient k : ℂ) * ψ (m : ZMod K)) * h1
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_moebius_div_mul hg0, hφ]
    field_simp
  · -- K ∤ k': every term vanishes
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdg := Nat.dvd_of_mem_divisors hd
    unfold deltaKD
    split_ifs with hdk
    · -- a prime p ∣ (K, g)
      have hKg : ¬ Nat.Coprime K g := by
        intro hc
        exact hKk' (hc.dvd_of_dvd_mul_left (hkk ▸ hK))
      obtain ⟨p, hp, hpK, hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hKg
      have hpd : ¬ p ∣ d := by
        intro hpd
        have h1 : p ∣ k / K := hpd.trans hdk
        have h2 : p * p ∣ k := by
          rw [← Nat.mul_div_cancel' hK]
          exact Nat.mul_dvd_mul hpK h1
        exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p h2))
      have hpgd : p ∣ g / d := by
        have : g = d * (g / d) := (Nat.mul_div_cancel' hdg).symm
        rw [this] at hpg
        exact (hp.dvd_mul.mp hpg).resolve_left hpd
      have hpnd : p ∣ n / d := by
        have : n / d = (g / d) * m := by
          obtain ⟨e, he⟩ := hdg
          have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
          rw [hnn, he, Nat.mul_div_cancel_left _ hd0, mul_assoc, Nat.mul_div_cancel_left _ hd0]
        rw [this]; exact hpgd.mul_right m
      have hnu : ¬ IsUnit ((n / d : ℕ) : ZMod K) := by
        rw [ZMod.isUnit_iff_coprime]
        exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpnd, hpK⟩
      rw [MulChar.map_nonunit _ hnu, mul_zero]
    · rw [zero_mul]


/-- The K-term of the right side of (eq:pointwise) (lines 859-864), for the sign ε (ε = 1 the
    upper sign: e(−n q̄/k) and ψ̄(q); ε = −1 the lower sign: e(n q̄/k) and ψ̄(−q)): the sum over
    the primitive characters ψ modulo K (conductor K) of
    τ(ψ̄) ψ̄(εq) Σ_{d ∣ (n,k)} δ(K,k,d,ψ) ψ(n/d), with τ(ψ̄) = `gaussSum ψ⁻¹ ZMod.stdAddChar`. -/
noncomputable def pwTerm (k : ℕ) (qq ε : ℤ) (n K : ℕ) : ℂ :=
  if h : K ≠ 0 then
    haveI : NeZero K := ⟨h⟩
    ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ K => ψ.conductor = K),
      gaussSum ψ⁻¹ ZMod.stdAddChar * ψ⁻¹ ((ε * qq : ℤ) : ZMod K) *
        ∑ d ∈ (Nat.gcd n k).divisors, deltaKD K k d ψ * ψ ((n / d : ℕ) : ZMod K)
  else 0

/-- The K-term of the expansion of e(a/k') over the primitive characters (internal). -/
noncomputable def expTerm (k' : ℕ) (j : ℤ) (K : ℕ) : ℂ :=
  if h : K ≠ 0 then
    haveI : NeZero K := ⟨h⟩
    (μ (k' / K) : ℂ) * ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ K => ψ.conductor = K),
      ψ (j : ZMod K) * ψ⁻¹ ((k' / K : ℕ) : ZMod K) * gaussSum ψ⁻¹ ZMod.stdAddChar
  else 0

/-- **Lemma lem:delta, (eq:pointwise)** (lines 849-865), proved without [CGG]. Stronger than
    the paper: q is any integer with an inverse q̄ modulo k, and n ≥ 0 (the paper: n ≥ 1). -/
theorem lemDelta_pointwise {k : ℕ} (hk : 0 < k) (hsq : Squarefree k) {qq qbar : ℤ}
    (hqq : qq * qbar ≡ 1 [ZMOD k]) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (n : ℕ) :
    e (-((ε : ℝ) * n * qbar) / k) - muPhi k n =
      ∑ K ∈ k.divisors.filter (1 < ·), pwTerm k qq ε n K := by
  set g := Nat.gcd n k with hg
  set k' := k / g with hk'
  set m := n / g with hm
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right n hk
  have hgk : g ∣ k := Nat.gcd_dvd_right n k
  have hgn : g ∣ n := Nat.gcd_dvd_left n k
  have hkk : k = g * k' := (Nat.mul_div_cancel' hgk).symm
  have hnn : n = g * m := (Nat.mul_div_cancel' hgn).symm
  have hk'0 : 0 < k' := Nat.div_pos (Nat.le_of_dvd hk hgk) hg0
  have hk'k : k' ∣ k := ⟨g, by rw [hkk]; ring⟩
  have hsq' : Squarefree k' := hsq.squarefree_of_dvd hk'k
  have hmk' : Nat.Coprime m k' := Nat.coprime_div_gcd_div_gcd hg0
  have : NeZero k' := ⟨hk'0.ne'⟩
  set j : ℤ := -ε * m * qbar with hj
  -- (1) e(−ε n q̄/k) = e(j/k')
  have hE : e (-((ε : ℝ) * n * qbar) / k) = ZMod.stdAddChar (j : ZMod k') := by
    rw [ZMod.stdAddChar_coe]
    unfold e
    congr 1
    have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hk'' : (k' : ℂ) ≠ 0 := by exact_mod_cast hk'0.ne'
    rw [hj, hkk, hnn]
    push_cast
    field_simp
  -- (2) j is a unit modulo k'
  have hqbar : (qq : ZMod k') * (qbar : ZMod k') = 1 := by
    have := (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hk'k) hqq)
    rw [← ZMod.intCast_eq_intCast_iff] at this
    push_cast at this; exact this
  have hεε : ∀ {R : Type} [CommRing R], ((ε : ℤ) : R) * (ε : R) = 1 := by
    intro R _; rcases hε with h | h <;> subst h <;> simp
  have ha : IsUnit (j : ZMod k') := by
    rw [hj]; push_cast
    refine IsUnit.mul (IsUnit.mul ?_ ?_) (IsUnit.of_mul_eq_one_right _ hqbar)
    · exact IsUnit.of_mul_eq_one (-(ε : ZMod k')) (by rw [neg_mul_neg]; exact hεε)
    · exact (ZMod.isUnit_iff_coprime m k').mpr hmk'
  -- (3) the expansion over characters, by conductor
  have hexp := sum_char_mul_gaussSum_inv k' ha
  rw [sum_by_conductor] at hexp
  have hX : ∀ K ∈ k'.divisors, primSum k' (fun χ => χ (j : ZMod k') *
      gaussSum χ⁻¹ ZMod.stdAddChar) K = expTerm k' j K := by
    intro K hK
    have hKk' := Nat.dvd_of_mem_divisors hK
    have hK0 : K ≠ 0 := (Nat.pos_of_mem_divisors hK).ne'
    have : NeZero K := ⟨hK0⟩
    have hcop : K.Coprime (k' / K) :=
      Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hKk').symm ▸ hsq')
    unfold primSum expTerm
    rw [dite_eq_left ⟨hKk', hK0⟩, dite_eq_left hK0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    beta_reduce
    rw [← map_inv, gaussSum_changeLevel' hKk' hcop,
      show (j : ZMod k') = ((ha.unit : (ZMod k')ˣ) : ZMod k') from ha.unit_spec.symm,
      changeLevel_eq_cast_of_dvd, ha.unit_spec, ZMod.cast_intCast hKk']
    ring
  rw [Finset.sum_congr rfl hX] at hexp
  -- (5) the term K = 1
  have h1 : expTerm k' j 1 = (μ k' : ℂ) := by
    unfold expTerm
    rw [dite_eq_left one_ne_zero, Nat.div_one]
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ 1)]
    · have hu : ∀ x : ZMod 1, IsUnit x := fun x => isUnit_of_subsingleton x
      simp only [inv_one, MulChar.one_apply (hu _)]
      have h0 : ∀ x : ZMod 1, ZMod.stdAddChar x = 1 := fun x => by
        rw [Subsingleton.elim x 0, AddChar.map_zero_eq_one]
      unfold gaussSum
      simp [MulChar.one_apply (hu _), h0]
    · intro ψ _ hψ; exact absurd (level_one ψ) hψ
    · intro h; exfalso; apply h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact conductor_one
  have hsplit : ∑ K ∈ k'.divisors, expTerm k' j K =
      (μ k' : ℂ) + ∑ K ∈ k'.divisors.filter (1 < ·), expTerm k' j K := by
    rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr hk'0.ne'), h1]
    congr 2
    ext K
    simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h2, h3⟩, by
        rcases Nat.lt_or_ge 1 K with h | h
        · exact h
        · interval_cases K
          · simp at h2; omega
          · exact absurd rfl h1⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨by omega, h2, h3⟩
  rw [hsplit] at hexp
  -- (8) the right side, term by term
  have hφ' : (Nat.totient k' : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hk'0).ne'
  have hR : ∀ K ∈ k.divisors.filter (1 < ·), pwTerm k qq ε n K =
      if K ∣ k' then expTerm k' j K / Nat.totient k' else 0 := by
    intro K hK
    have hKk : K ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hK).1
    have hK0 : K ≠ 0 := by have := (Finset.mem_filter.mp hK).2; omega
    have : NeZero K := ⟨hK0⟩
    unfold pwTerm expTerm
    rw [dite_eq_left hK0, dite_eq_left hK0]
    simp_rw [dsum_eq hk hsq hKk]
    simp only [← hg, ← hk', ← hm]
    split_ifs with hKk'
    · rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      have hεq : ψ⁻¹ ((ε * qq : ℤ) : ZMod K) = ψ (ε : ZMod K) * ψ (qbar : ZMod K) := by
        push_cast
        rw [map_mul, inv_apply_of_mul_eq_one ψ hεε]
        have hqK : (qq : ZMod K) * (qbar : ZMod K) = 1 := by
          have := (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hKk) hqq)
          rw [← ZMod.intCast_eq_intCast_iff] at this
          push_cast at this; exact this
        rw [inv_apply_of_mul_eq_one ψ hqK]
      have hjK : ψ (j : ZMod K) = ψ (-1) * ψ (ε : ZMod K) * ψ (m : ZMod K) * ψ (qbar : ZMod K) := by
        rw [hj]; push_cast
        rw [show -(ε : ZMod K) * (m : ZMod K) * (qbar : ZMod K) =
          (-1) * (ε : ZMod K) * (m : ZMod K) * (qbar : ZMod K) by ring, map_mul, map_mul, map_mul]
      rw [hεq, hjK]
      field_simp
    · simp
  rw [Finset.sum_congr rfl hR, ← Finset.sum_filter]
  have hfilt : (k.divisors.filter (1 < ·)).filter (· ∣ k') = k'.divisors.filter (1 < ·) := by
    ext K
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, _⟩, h2⟩, h3⟩; exact ⟨⟨h3, hk'0.ne'⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨⟨h1.trans hk'k, hk.ne'⟩, h2⟩, h1⟩
  rw [hfilt, ← Finset.sum_div, hE]
  have hmuPhi : muPhi k n = (μ k' : ℂ) / Nat.totient k' := by
    unfold muPhi Kn; rfl
  rw [hmuPhi, eq_div_iff hφ', sub_mul, div_mul_cancel₀ _ hφ']
  linear_combination -hexp

/-- **(eq:pointwise), upper sign** (ε = 1), in the form of `Enu`:
    e(−n q̄/k) − μ(K_n)/φ(K_n) = Σ_{K∣k, K>1} Σ*_ψ τ(ψ̄) ψ̄(q) Σ_{d∣(n,k)} δ(K,k,d,ψ) ψ(n/d). -/
theorem lemDelta_pointwise_plus {k : ℕ} (hk : 0 < k) (hsq : Squarefree k) {qq qbar : ℤ}
    (hqq : qq * qbar ≡ 1 [ZMOD k]) (n : ℕ) :
    e (-((n : ℝ) * (qbar : ℝ)) / k) - muPhi k n =
      ∑ K ∈ k.divisors.filter (1 < ·), pwTerm k qq 1 n K := by
  have := lemDelta_pointwise hk hsq hqq (Or.inl rfl) n
  simpa using this

/-- **(eq:pointwise), lower sign** (ε = −1), in the form of `Enu`:
    e(n q̄/k) − μ(K_n)/φ(K_n) = Σ_{K∣k, K>1} Σ*_ψ τ(ψ̄) ψ̄(−q) Σ_{d∣(n,k)} δ(K,k,d,ψ) ψ(n/d). -/
theorem lemDelta_pointwise_minus {k : ℕ} (hk : 0 < k) (hsq : Squarefree k) {qq qbar : ℤ}
    (hqq : qq * qbar ≡ 1 [ZMOD k]) (n : ℕ) :
    e ((n : ℝ) * (qbar : ℝ) / k) - muPhi k n =
      ∑ K ∈ k.divisors.filter (1 < ·), pwTerm k qq (-1) n K := by
  have := lemDelta_pointwise hk hsq hqq (Or.inr rfl) n
  simpa [neg_div] using this

/-- **(eq:delta)** (lines 866-868): |δ(K,k,d,ψ)| ≤ (d, k/K)/φ(k). -/
theorem norm_deltaKD_le {K : ℕ} [NeZero K] (k d : ℕ) (ψ : DirichletCharacter ℂ K) :
    ‖deltaKD K k d ψ‖ ≤ (Nat.gcd d (k / K) : ℝ) / Nat.totient k := by
  unfold deltaKD
  split_ifs with hd
  · rw [Nat.gcd_eq_left hd]
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_intCast]
    have h1 := ψ.norm_le_one (-1)
    have h2 := ψ⁻¹.norm_le_one ((k / (d * K) : ℕ) : ZMod K)
    have h3 : |((μ (k / (d * K)) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    have hφ : (0 : ℝ) ≤ Nat.totient k := Nat.cast_nonneg _
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have : ‖ψ (-1)‖ * |((μ (k / (d * K)) : ℤ) : ℝ)| * ‖ψ⁻¹ ((k / (d * K) : ℕ) : ZMod K)‖ ≤ 1 := by
      exact mul_le_one₀ (mul_le_one₀ h1 (abs_nonneg _) h3) (norm_nonneg _) h2
    calc ‖ψ (-1)‖ * |((μ (k / (d * K)) : ℤ) : ℝ)| * ‖ψ⁻¹ ((k / (d * K) : ℕ) : ZMod K)‖ * (d : ℝ) /
          (Nat.totient k : ℝ) ≤ 1 * (d : ℝ) / Nat.totient k := by gcongr
      _ = _ := by ring
  · rw [norm_zero]; positivity

/-- **(eq:delta) holds with equality for d ∣ k/K** (lines 904-905), k squarefree, K ∣ k. -/
theorem norm_deltaKD_eq {K : ℕ} [NeZero K] {k d : ℕ} (hk : 0 < k) (hsq : Squarefree k)
    (hK : K ∣ k) (hd : d ∣ k / K) (ψ : DirichletCharacter ℂ K) :
    ‖deltaKD K k d ψ‖ = (Nat.gcd d (k / K) : ℝ) / Nat.totient k := by
  unfold deltaKD
  rw [ite_eq_left hd, Nat.gcd_eq_left hd]
  obtain ⟨r, hr⟩ := hd
  have hK0 : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hkK : k = K * (d * r) := by rw [← hr, Nat.mul_div_cancel' hK]
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hkK; omega
    · exact h
  have hkdK : k / (d * K) = r := by
    rw [hkK, show K * (d * r) = (d * K) * r by ring, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hkdK]
  have hsqr : Squarefree r := hsq.squarefree_of_dvd ⟨K * d, by rw [hkK]; ring⟩
  have hcop : Nat.Coprime r K :=
    (Nat.coprime_of_squarefree_mul (hsq.squarefree_of_dvd ⟨d, by rw [hkK]; ring⟩ :
      Squarefree (K * r))).symm
  have hu : IsUnit (r : ZMod K) := (ZMod.isUnit_iff_coprime r K).mpr hcop
  have hm1 : IsUnit (-1 : ZMod K) := isUnit_one.neg
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_intCast, show ψ (-1) = ψ (hm1.unit : ZMod K) by rw [hm1.unit_spec],
    show ψ⁻¹ (r : ZMod K) = ψ⁻¹ (hu.unit : ZMod K) by rw [hu.unit_spec],
    unit_norm_eq_one, unit_norm_eq_one]
  have : |((μ r : ℤ) : ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree hsqr
  rw [this]; ring

/-- τ(ψ̄) as in the paper (line 852): τ(ψ̄) = Σ_{a mod K} ψ̄(a) e(a/K). -/
theorem gaussSum_inv_eq_sum_e {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) :
    gaussSum ψ⁻¹ ZMod.stdAddChar = ∑ a ∈ Finset.range K, ψ⁻¹ (a : ZMod K) * e ((a : ℝ) / K) := by
  unfold gaussSum
  rw [sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have := ZMod.stdAddChar_coe (N := K) (a : ℤ)
  rw [Int.cast_natCast] at this
  rw [this]; unfold e; congr 1; push_cast; ring

end ZetaGap.Paper1
