/-
  ZetaGap/ParityDecoupling.lean

  **Lemma F(ii) — the parity blocks** (formalization-plan.md, week-one W4
  follow-up: "Lemma F(ii)'s parity blocks as a DecouplingLemma-sized
  separate session (parametrize the expansion by the orthogonality
  kernel)").

  The decoupling of `DecouplingLemma.lean` averaged over ALL nonprincipal
  characters; Lemma F(ii) needs the same average restricted to a parity
  block (even: `χ(−1) = 1, χ ≠ χ₀`, count `(q−3)/2`; odd: `χ(−1) = −1`,
  count `(q−1)/2`), with denominators `q − 3` — condition A1 (`q ≥ 5`)
  exists precisely so these denominators are positive.

  Following the plan's instruction, the `|S_χ|²` expansion is proved ONCE,
  parametrized by the character subset (`sum_normSq_expansion`), and each
  block substitutes its own orthogonality kernel from `Lemma42.lean`
  (`sum_even_characters` / `sum_odd_characters`).  Subset monotonicity
  alone (`parity block ⊆ all nonprincipal` + `sum_nonprincipal_normSq_le`)
  would give the constant `(q−1)`, i.e. TWICE the article's parity
  constant; the kernel route gives the honest `(q−1)/2`.

  On the window `2X < q` (exactly `Bbar_sq_le`'s structural regime) the
  `m ≡ −n (mod q)` class is EMPTY (`2 ≤ m + n ≤ 2X < q`), so the parity
  kernels collapse to the diagonal alone and the identities are exact:

  * `sum_even_nonprincipal_normSq` :
      `∑_{χ even ≠ χ₀} |S_χ|² = (q−1)/2·∑|a n|² − |∑ a n|²`
  * `sum_odd_normSq` :
      `∑_{χ odd} |S_χ|² = (q−1)/2·∑|a n|²`  — an exact identity, no
      principal correction and no dropped term (χ₀ is even).
  * `avg_even_le` / `avg_odd_eq` : the `q−3`-denominator averaged forms,
      both bounded by `(q−1)/(q−3)·∑|a n|²` (equality in the odd block).
-/
import ZetaGap.DecouplingLemma

open DirichletCharacter Finset

namespace ZetaGap

open scoped ComplexConjugate

variable (q : ℕ) [NeZero q]

/-! ## 1. The expansion, parametrized by the character subset -/

/-- The `|S_χ|²` double-sum expansion over an arbitrary finite set `F` of
    characters, with the orthogonality kernel `∑_{χ ∈ F} χ(n⁻¹)χ(m)` left
    unevaluated — the parametrized form of `DecouplingLemma.lean`'s
    steps (3.1)–(3.4), from which each parity block follows by
    substituting its own kernel. -/
theorem sum_normSq_expansion (s : Finset ℕ)
    (hunit : ∀ n ∈ s, IsUnit ((n : ZMod q)))
    (F : Finset (DirichletCharacter ℂ q)) (a : ℕ → ℂ) :
    ((∑ χ ∈ F, ‖∑ n ∈ s, a n * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)
      = ∑ m ∈ s, ∑ n ∈ s,
          (a m * conj (a n))
            * ∑ χ ∈ F, χ ((n : ZMod q))⁻¹ * χ (m : ZMod q) := by
  push_cast
  have hchi : ∀ χ ∈ F,
      ((‖∑ n ∈ s, a n * χ (n : ZMod q)‖ : ℝ) : ℂ) ^ 2
        = ∑ m ∈ s, ∑ n ∈ s,
            (a m * conj (a n)) * (χ ((n : ZMod q))⁻¹ * χ (m : ZMod q)) := by
    intro χ _
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => ?_))
    rw [map_mul, conj_char_apply χ (hunit n hn)]
    ring
  rw [Finset.sum_congr rfl hchi, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [← Finset.mul_sum]

/-! ## 2. The kernel collapses -/

/-- Collapse of a diagonal-plus-constant kernel
    (`DecouplingLemma.lean`'s step 2, with the diagonal weight `c`
    abstracted): `∑_{m,n} a_m ā_n ((c·1_{m=n}) − 1) = c∑|a|² − |∑a|²`. -/
theorem kernel_collapse (s : Finset ℕ) (a : ℕ → ℂ) (c : ℂ) :
    ∑ m ∈ s, ∑ n ∈ s,
        (a m * conj (a n)) * ((if n = m then c else 0) - 1)
      = c * (∑ n ∈ s, a n * conj (a n))
        - (∑ n ∈ s, a n) * conj (∑ n ∈ s, a n) := by
  have inner : ∀ m ∈ s, ∑ n ∈ s,
      (a m * conj (a n)) * ((if n = m then c else 0) - 1)
        = c * (a m * conj (a m)) - a m * ∑ n ∈ s, conj (a n) := by
    intro m hm
    have hterm : ∀ n ∈ s,
        (a m * conj (a n)) * ((if n = m then c else 0) - 1)
          = (if n = m then c * (a m * conj (a n)) else 0)
            - a m * conj (a n) := by
      intro n _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' s m (fun n => c * (a m * conj (a n))),
      ite_eq_left hm, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl inner, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, map_sum]

/-- Collapse of a purely diagonal kernel:
    `∑_{m,n} a_m ā_n (c·1_{m=n}) = c∑|a|²` — the odd block's shape, where
    no principal character needs subtracting. -/
theorem kernel_collapse_diag (s : Finset ℕ) (a : ℕ → ℂ) (c : ℂ) :
    ∑ m ∈ s, ∑ n ∈ s, (a m * conj (a n)) * (if n = m then c else 0)
      = c * (∑ n ∈ s, a n * conj (a n)) := by
  have inner : ∀ m ∈ s, ∑ n ∈ s,
      (a m * conj (a n)) * (if n = m then c else 0)
        = c * (a m * conj (a m)) := by
    intro m hm
    have hterm : ∀ n ∈ s,
        (a m * conj (a n)) * (if n = m then c else 0)
          = (if n = m then c * (a m * conj (a n)) else 0) := by
      intro n _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq' s m (fun n => c * (a m * conj (a n))), ite_eq_left hm]
  rw [Finset.sum_congr rfl inner, ← Finset.mul_sum]

/-! ## 3. The parity kernels on the window `2X < q` -/

section blocks

variable (X : ℕ)

omit [NeZero q] in
/-- On `[1, X]` with `2X < q`, `q` prime: every `n` is a unit mod `q`. -/
private theorem window_units (hq : q.Prime) (hX2 : 2 * X < q) :
    ∀ n ∈ Finset.Icc 1 X, IsUnit ((n : ZMod q)) := by
  have : Fact q.Prime := ⟨hq⟩
  intro n hn
  simp only [Finset.mem_Icc] at hn
  rw [isUnit_iff_ne_zero]
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd (by omega) h
  omega

/-- The even-block kernel on the window: for `m, n ∈ [1, X]`, `2X < q`,
    `∑_{χ even, χ ≠ χ₀} χ(n⁻¹)χ(m) = ((q−1)/2)·1_{m=n} − 1` — the
    `m ≡ −n` class is empty since `2 ≤ m + n ≤ 2X < q`. -/
theorem even_kernel (hq : q.Prime) (hX2 : 2 * X < q) :
    ∀ m ∈ Finset.Icc 1 X, ∀ n ∈ Finset.Icc 1 X,
      ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ (-1) = 1 ∧ χ ≠ 1),
        χ ((n : ZMod q))⁻¹ * χ (m : ZMod q)
        = (if n = m then ((q : ℂ) - 1) / 2 else 0) - 1 := by
  intro m hm n hn
  have hmI := hm; have hnI := hn
  simp only [Finset.mem_Icc] at hmI hnI
  have hunit := window_units q X hq hX2
  have hun : IsUnit ((n : ZMod q)) := hunit n hn
  have hum : IsUnit ((m : ZMod q)) := hunit m hm
  -- the full even sum at the point `n⁻¹·m`
  have hfull := sum_even_characters q (((n : ZMod q))⁻¹ * (m : ZMod q))
  -- diagonal collapse: `n⁻¹m = 1 ↔ n = m`
  have hdiag : (((n : ZMod q))⁻¹ * (m : ZMod q) = 1) ↔ n = m := by
    constructor
    · intro h
      have h2 : (m : ZMod q) = (n : ZMod q) := by
        have := congrArg (fun z => (n : ZMod q) * z) h
        simpa [← mul_assoc, ZMod.mul_inv_of_unit _ hun] using this
      have := (ZMod.natCast_eq_natCast_iff' m n q).mp h2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    · rintro rfl
      exact ZMod.inv_mul_of_unit _ hun
  -- the `−` class is empty on the window: `q ∤ m + n`
  have hneg : ¬(-(((n : ZMod q))⁻¹ * (m : ZMod q)) = 1) := by
    intro h
    have h2 : (m : ZMod q) = -(n : ZMod q) := by
      have := congrArg (fun z => (n : ZMod q) * (-z)) h
      simpa [← mul_assoc, ZMod.mul_inv_of_unit _ hun, neg_neg,
        mul_one, mul_neg] using this
    have h3 : ((m + n : ℕ) : ZMod q) = 0 := by
      push_cast
      rw [h2]; ring
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  -- assemble: full even sum = (φ(q)/2)·1_{n=m}, then subtract χ₀
  have htot : ((q.totient : ℂ)) = (q : ℂ) - 1 := by
    have h1 : (1 : ℕ) ≤ q := hq.one_lt.le
    rw [Nat.totient_prime hq]
    push_cast [Nat.cast_sub h1]
    ring
  have heven_sum : ∑ χ ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ (-1) = 1),
        χ ((n : ZMod q))⁻¹ * χ (m : ZMod q)
      = if n = m then ((q : ℂ) - 1) / 2 else 0 := by
    have hrw : ∀ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ (-1) = 1),
        χ ((n : ZMod q))⁻¹ * χ (m : ZMod q)
          = χ (((n : ZMod q))⁻¹ * (m : ZMod q)) := by
      intro χ _
      rw [map_mul]
    rw [Finset.sum_congr rfl hrw]
    have h2 : (2 : ℂ) * ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ (-1) = 1),
          χ (((n : ZMod q))⁻¹ * (m : ZMod q))
        = if n = m then (q : ℂ) - 1 else 0 := by
      rw [hfull, ite_eq_right hneg, add_zero, htot]
      by_cases hnm : n = m
      · rw [ite_eq_left (hdiag.mpr hnm), ite_eq_left hnm]
      · rw [ite_eq_right (fun hc => hnm (hdiag.mp hc)), ite_eq_right hnm]
    by_cases hnm : n = m
    · rw [ite_eq_left hnm] at h2 ⊢
      linear_combination h2 / 2
    · rw [ite_eq_right hnm] at h2 ⊢
      linear_combination h2 / 2
  -- subtract the principal character (which is even)
  have hprin_even : (1 : DirichletCharacter ℂ q) (-1) = 1 :=
    MulChar.one_apply isUnit_one.neg
  have hprin_val : (1 : DirichletCharacter ℂ q) ((n : ZMod q))⁻¹
      * (1 : DirichletCharacter ℂ q) (m : ZMod q) = 1 := by
    have hun' : IsUnit (((n : ZMod q))⁻¹) := by
      obtain ⟨u, hu⟩ := hun
      rw [← hu, ZMod.inv_coe_unit]
      exact (u⁻¹).isUnit
    simp [MulChar.one_apply hun', MulChar.one_apply hum]
  have hsplit : Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ (-1) = 1 ∧ χ ≠ 1)
      = (Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ (-1) = 1)).erase 1 := by
    rw [Finset.erase_eq, Finset.filter_and, Finset.sdiff_eq_filter]
    ext χ
    simp [Finset.mem_filter]
  have hmem : (1 : DirichletCharacter ℂ q) ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ (-1) = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprin_even⟩
  rw [hsplit, Finset.sum_erase_eq_sub hmem, heven_sum, hprin_val]

/-- The odd-block kernel on the window: for `m, n ∈ [1, X]`, `2X < q`,
    `∑_{χ odd} χ(n⁻¹)χ(m) = ((q−1)/2)·1_{m=n}` — no principal correction
    (χ₀ is even) and no `−` class (`2 ≤ m + n ≤ 2X < q`). -/
theorem odd_kernel (hq : q.Prime) (hX2 : 2 * X < q) :
    ∀ m ∈ Finset.Icc 1 X, ∀ n ∈ Finset.Icc 1 X,
      ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ (-1) = -1),
        χ ((n : ZMod q))⁻¹ * χ (m : ZMod q)
        = if n = m then ((q : ℂ) - 1) / 2 else 0 := by
  intro m hm n hn
  have hmI := hm; have hnI := hn
  simp only [Finset.mem_Icc] at hmI hnI
  have hunit := window_units q X hq hX2
  have hun : IsUnit ((n : ZMod q)) := hunit n hn
  have hfull := sum_odd_characters q (((n : ZMod q))⁻¹ * (m : ZMod q))
  have hdiag : (((n : ZMod q))⁻¹ * (m : ZMod q) = 1) ↔ n = m := by
    constructor
    · intro h
      have h2 : (m : ZMod q) = (n : ZMod q) := by
        have := congrArg (fun z => (n : ZMod q) * z) h
        simpa [← mul_assoc, ZMod.mul_inv_of_unit _ hun] using this
      have := (ZMod.natCast_eq_natCast_iff' m n q).mp h2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    · rintro rfl
      exact ZMod.inv_mul_of_unit _ hun
  have hneg : ¬(-(((n : ZMod q))⁻¹ * (m : ZMod q)) = 1) := by
    intro h
    have h2 : (m : ZMod q) = -(n : ZMod q) := by
      have := congrArg (fun z => (n : ZMod q) * (-z)) h
      simpa [← mul_assoc, ZMod.mul_inv_of_unit _ hun, neg_neg,
        mul_one, mul_neg] using this
    have h3 : ((m + n : ℕ) : ZMod q) = 0 := by
      push_cast
      rw [h2]; ring
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  have htot : ((q.totient : ℂ)) = (q : ℂ) - 1 := by
    have h1 : (1 : ℕ) ≤ q := hq.one_lt.le
    rw [Nat.totient_prime hq]
    push_cast [Nat.cast_sub h1]
    ring
  have hrw : ∀ χ ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ (-1) = -1),
      χ ((n : ZMod q))⁻¹ * χ (m : ZMod q)
        = χ (((n : ZMod q))⁻¹ * (m : ZMod q)) := by
    intro χ _
    rw [map_mul]
  rw [Finset.sum_congr rfl hrw]
  have h2 : (2 : ℂ) * ∑ χ ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ (-1) = -1),
        χ (((n : ZMod q))⁻¹ * (m : ZMod q))
      = if n = m then (q : ℂ) - 1 else 0 := by
    rw [hfull, ite_eq_right hneg, sub_zero, htot]
    by_cases hnm : n = m
    · rw [ite_eq_left (hdiag.mpr hnm), ite_eq_left hnm]
    · rw [ite_eq_right (fun hc => hnm (hdiag.mp hc)), ite_eq_right hnm]
  by_cases hnm : n = m
  · rw [ite_eq_left hnm] at h2 ⊢
    linear_combination h2 / 2
  · rw [ite_eq_right hnm] at h2 ⊢
    linear_combination h2 / 2

/-! ## 4. The parity-block decoupling identities -/

/-- **Lemma F(ii), even block, unnormalised**: for `q` prime, `2X < q`,
    `∑_{χ even, χ ≠ χ₀} |S_χ|² = (q−1)/2·∑_{n≤X}|a n|² − |∑_{n≤X} a n|²`
    — exactly `sum_nonprincipal_normSq` with the diagonal weight halved.
    (Subset monotonicity alone would give the full `(q−1)`: twice this.) -/
theorem sum_even_nonprincipal_normSq (hq : q.Prime) (hX2 : 2 * X < q)
    (a : ℕ → ℂ) :
    ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ (-1) = 1 ∧ χ ≠ 1),
        ‖∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod q)‖ ^ 2
      = (((q : ℝ) - 1) / 2) * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2
        - ‖∑ n ∈ Finset.Icc 1 X, a n‖ ^ 2 := by
  have hexp := sum_normSq_expansion q (Finset.Icc 1 X)
    (window_units q X hq hX2)
    (Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ (-1) = 1 ∧ χ ≠ 1)) a
  have hker := even_kernel q X hq hX2
  have final : ((∑ χ ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ (-1) = 1 ∧ χ ≠ 1),
        ‖∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)
      = ((((q : ℝ) - 1) / 2) * (∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2)
          - ‖∑ n ∈ Finset.Icc 1 X, a n‖ ^ 2 : ℝ) := by
    rw [hexp]
    have hsub : ∀ m ∈ Finset.Icc 1 X, ∀ n ∈ Finset.Icc 1 X,
        (a m * conj (a n))
            * ∑ χ ∈ Finset.univ.filter
                (fun χ : DirichletCharacter ℂ q => χ (-1) = 1 ∧ χ ≠ 1),
              χ ((n : ZMod q))⁻¹ * χ (m : ZMod q)
          = (a m * conj (a n))
              * ((if n = m then ((q : ℂ) - 1) / 2 else 0) - 1) := by
      intro m hm n hn
      rw [hker m hm n hn]
    rw [Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (hsub m hm)),
      kernel_collapse, Complex.mul_conj']
    push_cast
    congr 1
    congr 1
    exact Finset.sum_congr rfl (fun n _ => Complex.mul_conj' (a n))
  exact_mod_cast final

/-- **Lemma F(ii), odd block, unnormalised — an exact identity**: for `q`
    prime, `2X < q`,
    `∑_{χ odd} |S_χ|² = (q−1)/2·∑_{n≤X}|a n|²`.
    No principal correction (χ₀ is even) and no dropped term: the odd
    block's second moment is EXACTLY the halved diagonal. -/
theorem sum_odd_normSq (hq : q.Prime) (hX2 : 2 * X < q) (a : ℕ → ℂ) :
    ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ (-1) = -1),
        ‖∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod q)‖ ^ 2
      = (((q : ℝ) - 1) / 2) * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 := by
  have hexp := sum_normSq_expansion q (Finset.Icc 1 X)
    (window_units q X hq hX2)
    (Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ (-1) = -1)) a
  have hker := odd_kernel q X hq hX2
  have final : ((∑ χ ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ (-1) = -1),
        ‖∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)
      = ((((q : ℝ) - 1) / 2) * (∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2) : ℝ) := by
    rw [hexp]
    have hsub : ∀ m ∈ Finset.Icc 1 X, ∀ n ∈ Finset.Icc 1 X,
        (a m * conj (a n))
            * ∑ χ ∈ Finset.univ.filter
                (fun χ : DirichletCharacter ℂ q => χ (-1) = -1),
              χ ((n : ZMod q))⁻¹ * χ (m : ZMod q)
          = (a m * conj (a n))
              * (if n = m then ((q : ℂ) - 1) / 2 else 0) := by
      intro m hm n hn
      rw [hker m hm n hn]
    rw [Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (hsub m hm)),
      kernel_collapse_diag]
    push_cast
    congr 1
    exact Finset.sum_congr rfl (fun n _ => Complex.mul_conj' (a n))
  exact_mod_cast final

/-! ## 5. The `q−3`-denominator averaged forms (Lemma F(ii) proper) -/

/-- **Lemma F(ii), even average** (denominator `q − 3`; A1's `q ≥ 5`
    makes it positive): dropping the nonpositive principal correction,
    `(2/(q−3))·∑_{χ even ≠ χ₀} |S_χ|² ≤ (q−1)/(q−3)·∑_{n≤X}|a n|²`. -/
theorem avg_even_le (hq : q.Prime) (hq5 : 5 ≤ q) (hX2 : 2 * X < q)
    (a : ℕ → ℂ) :
    (2 / ((q : ℝ) - 3)) *
        ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ (-1) = 1 ∧ χ ≠ 1),
          ‖∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod q)‖ ^ 2
      ≤ ((q : ℝ) - 1) / ((q : ℝ) - 3)
          * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 := by
  have hq3 : (0 : ℝ) < (q : ℝ) - 3 := by
    have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
    linarith
  rw [sum_even_nonprincipal_normSq q X hq hX2 a]
  have hnn : (0 : ℝ) ≤ (2 / ((q : ℝ) - 3))
      * ‖∑ n ∈ Finset.Icc 1 X, a n‖ ^ 2 := by positivity
  have heq : (2 / ((q : ℝ) - 3))
      * ((((q : ℝ) - 1) / 2) * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2)
      = ((q : ℝ) - 1) / ((q : ℝ) - 3)
          * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 := by
    field_simp
  nlinarith [hnn, heq]

/-- **Lemma F(ii), odd average** (same `q − 3` denominator, for the
    display's symmetry): here the identity is exact, and relaxing the
    denominator from the block's true count `(q−1)/2` to `(q−3)/2` gives
    the same majorant as the even block:
    `(2/(q−3))·∑_{χ odd} |S_χ|² = (q−1)/(q−3)·∑_{n≤X}|a n|²`. -/
theorem avg_odd_eq (hq : q.Prime) (hq5 : 5 ≤ q) (hX2 : 2 * X < q)
    (a : ℕ → ℂ) :
    (2 / ((q : ℝ) - 3)) *
        ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ (-1) = -1),
          ‖∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod q)‖ ^ 2
      = ((q : ℝ) - 1) / ((q : ℝ) - 3)
          * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 := by
  have hq3 : ((q : ℝ) - 3) ≠ 0 := by
    have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
    linarith
  rw [sum_odd_normSq q X hq hX2 a]
  field_simp

end blocks

end ZetaGap
