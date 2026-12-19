/-
  ZetaGap/PartII.lean

  First engine of Part II (the λ > 1 family program, gevrey-family.md
  §4c): averaging over the modulus q converts the per-q off-diagonal
  m ≡ n (mod q) into a divisor condition q ∣ m − n, and for a FIXED
  pair (m, n) only ω(m − n) ≤ log₂(m − n) prime moduli survive —
  the classical family mechanism, machine-checked:

  * `two_pow_card_primeFactors_le` : 2^ω(d) ≤ d
  * `card_primeFactors_le_log`     : ω(d) ≤ log₂ d
  * `mem_primeFactors_iff_modEq`   : q ∈ (m−n).primeFactors ↔
                                     q prime ∧ m ≡ n (mod q)   (n < m)
  * `congruent_prime_moduli_le`    : #{prime q : m ≡ n (mod q)} ≤ log₂(m−n)
-/
import ZetaGap.FamilyTheorem

open Finset

namespace ZetaGap.PartII

/-- `2^ω(d) ≤ d` for `d ≥ 1`: the product of the distinct prime factors
    divides d, and each factor is ≥ 2. -/
theorem two_pow_card_primeFactors_le (d : ℕ) (hd : 0 < d) :
    2 ^ d.primeFactors.card ≤ d := by
  have h1 : 2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
    apply Finset.pow_card_le_prod
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : (∏ p ∈ d.primeFactors, p) ∣ d := Nat.prod_primeFactors_dvd d
  exact h1.trans (Nat.le_of_dvd hd h2)

/-- `ω(d) ≤ log₂ d`. -/
theorem card_primeFactors_le_log (d : ℕ) (hd : 0 < d) :
    d.primeFactors.card ≤ Nat.log 2 d := by
  exact Nat.le_log_of_pow_le (by norm_num)
    (two_pow_card_primeFactors_le d hd)

/-- The moduli surviving the family average: for `n < m`,
    `q ∈ (m−n).primeFactors ↔ q prime ∧ m ≡ n (mod q)`. -/
theorem mem_primeFactors_iff_modEq (m n q : ℕ) (hmn : n < m) :
    q ∈ (m - n).primeFactors ↔ q.Prime ∧ m % q = n % q := by
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨hp, ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd).symm⟩
  · rintro ⟨hp, hmod⟩
    exact ⟨hp, (Nat.modEq_iff_dvd' (by omega)).mp
      (hmod.symm : Nat.ModEq q n m), by omega⟩

/-- **Part II kernel**: a fixed off-diagonal pair `(m, n)`, `n < m`,
    survives for at most `log₂(m − n)` prime moduli — the reason
    q-averaging kills the λ > 1 obstruction of Lemma G1. -/
theorem congruent_prime_moduli_le (m n : ℕ) (hmn : n < m) :
    ((Finset.range (m + 1)).filter
        (fun q => q.Prime ∧ m % q = n % q)).card
      ≤ Nat.log 2 (m - n) := by
  have hsub : (Finset.range (m + 1)).filter
      (fun q => q.Prime ∧ m % q = n % q) ⊆ (m - n).primeFactors := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    exact (mem_primeFactors_iff_modEq m n q hmn).mpr hq.2
  calc ((Finset.range (m + 1)).filter
        (fun q => q.Prime ∧ m % q = n % q)).card
      ≤ (m - n).primeFactors.card := Finset.card_le_card hsub
    _ ≤ Nat.log 2 (m - n) := card_primeFactors_le_log _ (by omega)

variable (q : ℕ)

/-! ### The M(d) engine (gevrey-family.md §4e)

CLLR's three prime-side GRH sites collapse to bounding
`M(d) = ∑_{Ψ ≠ Ψ₀ mod d} |∑_p a_p Ψ(p)|²` unconditionally. The exact
finite identity behind it: with the arithmetic weights pre-summed into
residue classes `a, b : ZMod d → ℂ` (supported on units), the
non-principal family bilinear form is φ(d)·(diagonal) minus the
χ₀-correction. Positivity of each |·|² then makes the diagonal an
upper bound — orthogonality + the congruence counting of `Lemma44`
closes support α ≤ 1 with no GRH. -/

/-- Family bilinear orthogonality: for `a, b : ZMod q → ℂ` supported on
    units,
    `∑_{χ ≠ χ₀} (∑_x a x·χ x)(∑_y b y·χ y⁻¹)
       = φ(q)·∑_x a x·b x − (∑ a)(∑ b)`.
    Taking `b = conj ∘ a` this is `M(q)`; the first term is the
    diagonal-plus-congruence sum (classes m ≡ n mod q pre-summed into
    x), the second the principal-character correction. -/
theorem family_bilinear_orthogonality [NeZero q] (a b : ZMod q → ℂ)
    (ha : ∀ x, ¬IsUnit x → a x = 0) (hb : ∀ y, ¬IsUnit y → b y = 0) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        (∑ x, a x * χ x) * (∑ y, b y * χ y⁻¹)
      = (q.totient : ℂ) * (∑ x, a x * b x)
        - (∑ x, a x) * (∑ y, b y) := by
  have key : ∀ x y : ZMod q,
      a x * b y * (∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ ≠ 1), χ y⁻¹ * χ x)
        = a x * b y * ((if x = y then (q.totient : ℂ) else 0) - 1) := by
    intro x y
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · rw [ZetaGap.sum_nonprincipal_char_pairs q y hy x hx]
        congr 2
        simp [eq_comm]
      · simp [hb y hy]
    · simp [ha x hx]
  calc ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        (∑ x, a x * χ x) * (∑ y, b y * χ y⁻¹)
      = ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ∑ x, ∑ y, a x * b y * (χ y⁻¹ * χ x) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ y, a x * b y
          * ∑ χ ∈ Finset.univ.filter
              (fun χ : DirichletCharacter ℂ q => χ ≠ 1), χ y⁻¹ * χ x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x, ∑ y, (a x * b y * (if x = y then (q.totient : ℂ) else 0)
          - a x * b y) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [key x y]; ring
    _ = (q.totient : ℂ) * (∑ x, a x * b x) - (∑ x, a x) * (∑ y, b y) := by
        simp only [Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hsplit : ∀ y : ZMod q,
              a x * b y * (if x = y then (q.totient : ℂ) else 0)
                = if x = y then a x * b y * (q.totient : ℂ) else 0 := by
            intro y; split <;> simp
          simp only [hsplit, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          ring
        · rw [Finset.sum_mul_sum]

/-- On units, `χ(y⁻¹)` is the complex conjugate of `χ(y)`:
    `χ(y)·χ(y⁻¹) = χ(1) = 1` and `‖χ(y)‖ = 1`. -/
theorem char_inv_eq_conj [NeZero q] (χ : DirichletCharacter ℂ q)
    (y : ZMod q) (hy : IsUnit y) :
    χ y⁻¹ = (starRingEnd ℂ) (χ y) := by
  have hmul : χ y * χ y⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit y hy, map_one]
  have hnorm : ‖χ y‖ = 1 := by
    have h := χ.unit_norm_eq_one hy.unit
    rwa [hy.unit_spec] at h
  exact (eq_inv_of_mul_eq_one_right hmul).trans (RCLike.inv_eq_conj hnorm)

/-- The `M(q)` mean-square identity (§4e): for weights supported on
    units,
    `∑_{χ ≠ χ₀} |∑ x a x·χ x|² = φ(q)·∑ x |a x|² − |∑ x a x|²`.
    This is the unconditional replacement shape for CLLR's
    GRH-conditional Lemma 4/7/8 use-sites: the left side is the family
    mean square of prime sums, the first right-hand term the
    diagonal-plus-congruence sum. -/
theorem family_mean_square [NeZero q] (a : ZMod q → ℂ)
    (ha : ∀ x, ¬IsUnit x → a x = 0) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        Complex.normSq (∑ x, a x * χ x)
      = q.totient * (∑ x, Complex.normSq (a x))
        - Complex.normSq (∑ x, a x) := by
  have hb : ∀ y, ¬IsUnit y → (starRingEnd ℂ) (a y) = 0 := fun y hy => by
    rw [ha y hy, map_zero]
  have hbil := family_bilinear_orthogonality q a
      (fun y => (starRingEnd ℂ) (a y)) ha hb
  have hconj : ∀ χ : DirichletCharacter ℂ q,
      (∑ y, (starRingEnd ℂ) (a y) * χ y⁻¹)
        = (starRingEnd ℂ) (∑ y, a y * χ y) := by
    intro χ
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : IsUnit y
    · rw [char_inv_eq_conj q χ y hy, map_mul]
    · simp [ha y hy]
  have key : ((∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          Complex.normSq (∑ x, a x * χ x) : ℝ) : ℂ)
      = ((q.totient * (∑ x, Complex.normSq (a x))
          - Complex.normSq (∑ x, a x) : ℝ) : ℂ) := by
    push_cast
    calc ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          (Complex.normSq (∑ x, a x * χ x) : ℂ)
        = ∑ χ ∈ Finset.univ.filter
              (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            (∑ x, a x * χ x) * (starRingEnd ℂ) (∑ x, a x * χ x) := by
          exact Finset.sum_congr rfl fun χ _ => (Complex.mul_conj _).symm
      _ = ∑ χ ∈ Finset.univ.filter
              (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            (∑ x, a x * χ x) * (∑ y, (starRingEnd ℂ) (a y) * χ y⁻¹) := by
          exact Finset.sum_congr rfl fun χ _ => by rw [hconj χ]
      _ = (q.totient : ℂ) * (∑ x, a x * (starRingEnd ℂ) (a x))
            - (∑ x, a x) * (∑ y, (starRingEnd ℂ) (a y)) := hbil
      _ = (q.totient : ℂ) * (∑ x, (Complex.normSq (a x) : ℂ))
            - (Complex.normSq (∑ x, a x) : ℂ) := by
          rw [← map_sum, Complex.mul_conj]
          congr 2
          exact Finset.sum_congr rfl fun x _ => Complex.mul_conj _
  exact_mod_cast key

/-- `M(q) ≤ φ(q)·(diagonal)`: drop the nonnegative χ₀-correction.
    The unconditional upper bound feeding §4e's closure at support
    α ≤ 1. -/
theorem family_mean_square_le [NeZero q] (a : ZMod q → ℂ)
    (ha : ∀ x, ¬IsUnit x → a x = 0) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        Complex.normSq (∑ x, a x * χ x)
      ≤ q.totient * (∑ x, Complex.normSq (a x)) := by
  rw [family_mean_square q a ha]
  have h := Complex.normSq_nonneg (∑ x, a x)
  linarith

/-! ### The Part II certificate function (part2-inertia-port.md §4)

`H₂(λ) = 2 − m_F(λ)` with the saturated pair-correlation input
`F = min(|β|,1)` has the closed form `1 − 1/(3λ²)` on `[1,2]` — exactly
the Özlük–CLLR Lemma 9 function, obtained here from the rank–trace
certificate with no GRH. Endpoints: `H₂(1) = 2/3`, `H₂(2) = 11/12`. -/

/-- `∫₀¹ (λ−β)β dβ = λ/2 − 1/3` — the sub-saturation piece of `m_F`. -/
theorem mF_integral_left (lam : ℝ) :
    ∫ β in (0:ℝ)..1, (lam - β) * β = lam / 2 - 1 / 3 := by
  have h : ∀ β : ℝ, (lam - β) * β = lam * β - β ^ 2 := fun β => by ring
  simp only [h]
  have hi1 : IntervalIntegrable (fun β : ℝ => lam * β)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hi2 : IntervalIntegrable (fun β : ℝ => β ^ 2)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num
  ring

/-- `∫₁^λ (λ−β) dβ = (λ−1)²/2` — the saturated piece of `m_F`. -/
theorem mF_integral_right (lam : ℝ) :
    ∫ β in (1:ℝ)..lam, (lam - β) = (lam - 1) ^ 2 / 2 := by
  have hi1 : IntervalIntegrable (fun _ : ℝ => lam)
      MeasureTheory.volume 1 lam := by
    apply Continuous.intervalIntegrable; fun_prop
  have hi2 : IntervalIntegrable (fun β : ℝ => β)
      MeasureTheory.volume 1 lam := by
    apply Continuous.intervalIntegrable; fun_prop
  have h : (fun β : ℝ => lam - β) = fun β : ℝ => lam - β := rfl
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
    integral_id]
  ring

/-- The certificate closed form: for `λ ≠ 0`,
    `2 − (1/λ + (2/λ²)((λ/2 − 1/3) + (λ−1)²/2)) = 1 − 1/(3λ²)`. -/
theorem certificate_closed_form (lam : ℝ) (h0 : lam ≠ 0) :
    2 - (1 / lam + 2 / lam ^ 2 * ((lam / 2 - 1 / 3) + (lam - 1) ^ 2 / 2))
      = 1 - 1 / (3 * lam ^ 2) := by
  field_simp
  ring

/-- Endpoint `λ = 1`: continuity with Part I — `H₂(1) = 2/3`. -/
theorem certificate_one : (1 : ℝ) - 1 / (3 * 1 ^ 2) = 2 / 3 := by norm_num

/-- Endpoint `λ = 2`: the headline — `H₂(2) = 11/12`. -/
theorem certificate_two : (1 : ℝ) - 1 / (3 * 2 ^ 2) = 11 / 12 := by norm_num

/-- Monotonicity: every increment of provable bandwidth buys
    proportion — for `0 < a ≤ b`, `1 − 1/(3a²) ≤ 1 − 1/(3b²)`. -/
theorem certificate_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    1 - 1 / (3 * a ^ 2) ≤ 1 - 1 / (3 * b ^ 2) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h2 : (0:ℝ) < 3 * a ^ 2 := by positivity
  have h3 : (0:ℝ) < 3 * b ^ 2 := by positivity
  have hle : 3 * a ^ 2 ≤ 3 * b ^ 2 := by nlinarith
  have := one_div_le_one_div_of_le h2 hle
  linarith

/-- **Counting closure of §4e(2)** (the support α ≤ 1 core): the family
    mean square of arithmetic weights on `[1, X]` is at most
    `φ(q)·(⌊X/q⌋ + 1)·∑_{n≤X}|a_n|²` — `family_mean_square_le`
    composed with per-class Cauchy–Schwarz and the AP count
    `ap_count_le`. No GRH anywhere. -/
theorem family_mean_square_counting [NeZero q] (hq : 0 < q) (X : ℕ)
    (a : ℕ → ℂ) (ha : ∀ n : ℕ, ¬IsUnit ((n : ZMod q)) → a n = 0) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        Complex.normSq (∑ n ∈ Finset.Icc 1 X, a n * χ n)
      ≤ (q.totient : ℝ) * (X / q + 1 : ℕ)
          * ∑ n ∈ Finset.Icc 1 X, Complex.normSq (a n) := by
  classical
  set A : ZMod q → ℂ := fun x =>
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = x), a n with hAdef
  have hAsupp : ∀ x, ¬IsUnit x → A x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun n hn => ?_
    have hnx := (Finset.mem_filter.mp hn).2
    exact ha n (by rw [hnx]; exact hx)
  have hrw : ∀ χ : DirichletCharacter ℂ q,
      (∑ n ∈ Finset.Icc 1 X, a n * χ n) = ∑ x : ZMod q, A x * χ x := by
    intro χ
    calc ∑ n ∈ Finset.Icc 1 X, a n * χ n
        = ∑ x : ZMod q, ∑ n ∈ (Finset.Icc 1 X).filter
            (fun n : ℕ => (n : ZMod q) = x), a n * χ n :=
          (Finset.sum_fiberwise_of_maps_to
            (fun n _ => Finset.mem_univ _) _).symm
      _ = ∑ x : ZMod q, ∑ n ∈ (Finset.Icc 1 X).filter
            (fun n : ℕ => (n : ZMod q) = x), a n * χ x := by
          refine Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun n hn => ?_
          rw [(Finset.mem_filter.mp hn).2]
      _ = ∑ x : ZMod q, A x * χ x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hAdef, Finset.sum_mul]
  have hcard : ∀ x : ZMod q,
      (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = x)).card : ℝ)
        ≤ ((X / q + 1 : ℕ) : ℝ) := by
    intro x
    have hpred : ∀ n : ℕ, ((n : ZMod q) = x) ↔ n % q = x.val := by
      intro n
      constructor
      · intro h
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast] at this
      · intro h
        calc (n : ZMod q) = ((n % q : ℕ) : ZMod q) := (ZMod.natCast_mod n q).symm
          _ = ((x.val : ℕ) : ZMod q) := by rw [h]
          _ = x := ZMod.natCast_rightInverse x
    have hfeq : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = x)
        = (Finset.Icc 1 X).filter (fun n : ℕ => n % q = x.val) := by
      apply Finset.filter_congr
      intro n _
      simpa using hpred n
    rw [hfeq]
    exact_mod_cast ZetaGap.ap_count_le q X x.val hq
  have hclass : ∀ x : ZMod q,
      Complex.normSq (A x)
        ≤ ((X / q + 1 : ℕ) : ℝ) * ∑ n ∈ (Finset.Icc 1 X).filter
            (fun n : ℕ => (n : ZMod q) = x), Complex.normSq (a n) := by
    intro x
    have h1 : ‖A x‖ ≤ ∑ n ∈ (Finset.Icc 1 X).filter
        (fun n : ℕ => (n : ZMod q) = x), ‖a n‖ := by
      rw [hAdef]; exact norm_sum_le _ _
    have h2 : (∑ n ∈ (Finset.Icc 1 X).filter
          (fun n : ℕ => (n : ZMod q) = x), ‖a n‖) ^ 2
        ≤ (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = x)).card : ℝ)
          * ∑ n ∈ (Finset.Icc 1 X).filter
              (fun n : ℕ => (n : ZMod q) = x), ‖a n‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h4 : ‖A x‖ ^ 2 ≤ (∑ n ∈ (Finset.Icc 1 X).filter
        (fun n : ℕ => (n : ZMod q) = x), ‖a n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsum_nonneg : (0:ℝ) ≤ ∑ n ∈ (Finset.Icc 1 X).filter
        (fun n : ℕ => (n : ZMod q) = x), ‖a n‖ ^ 2 :=
      Finset.sum_nonneg fun n _ => sq_nonneg _
    calc Complex.normSq (A x) = ‖A x‖ ^ 2 := Complex.normSq_eq_norm_sq _
      _ ≤ (∑ n ∈ (Finset.Icc 1 X).filter
            (fun n : ℕ => (n : ZMod q) = x), ‖a n‖) ^ 2 := h4
      _ ≤ (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = x)).card : ℝ)
            * ∑ n ∈ (Finset.Icc 1 X).filter
                (fun n : ℕ => (n : ZMod q) = x), ‖a n‖ ^ 2 := h2
      _ ≤ ((X / q + 1 : ℕ) : ℝ) * ∑ n ∈ (Finset.Icc 1 X).filter
            (fun n : ℕ => (n : ZMod q) = x), ‖a n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hcard x) hsum_nonneg
      _ = ((X / q + 1 : ℕ) : ℝ) * ∑ n ∈ (Finset.Icc 1 X).filter
            (fun n : ℕ => (n : ZMod q) = x), Complex.normSq (a n) := by
          congr 1
          exact Finset.sum_congr rfl fun n _ =>
            (Complex.normSq_eq_norm_sq _).symm
  calc ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        Complex.normSq (∑ n ∈ Finset.Icc 1 X, a n * χ n)
      = ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          Complex.normSq (∑ x : ZMod q, A x * χ x) :=
        Finset.sum_congr rfl fun χ _ => by rw [hrw χ]
    _ ≤ (q.totient : ℝ) * ∑ x : ZMod q, Complex.normSq (A x) :=
        family_mean_square_le q A hAsupp
    _ ≤ (q.totient : ℝ) * (((X / q + 1 : ℕ) : ℝ)
          * ∑ n ∈ Finset.Icc 1 X, Complex.normSq (a n)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ x : ZMod q, Complex.normSq (A x)
            ≤ ∑ x : ZMod q, ((X / q + 1 : ℕ) : ℝ)
                * ∑ n ∈ (Finset.Icc 1 X).filter
                    (fun n : ℕ => (n : ZMod q) = x), Complex.normSq (a n) :=
              Finset.sum_le_sum fun x _ => hclass x
          _ = ((X / q + 1 : ℕ) : ℝ) * ∑ x : ZMod q,
                ∑ n ∈ (Finset.Icc 1 X).filter
                    (fun n : ℕ => (n : ZMod q) = x), Complex.normSq (a n) :=
              (Finset.mul_sum _ _ _).symm
          _ = ((X / q + 1 : ℕ) : ℝ)
                * ∑ n ∈ Finset.Icc 1 X, Complex.normSq (a n) := by
              rw [Finset.sum_fiberwise_of_maps_to
                (fun n _ => Finset.mem_univ _)]
    _ = (q.totient : ℝ) * (X / q + 1 : ℕ)
          * ∑ n ∈ Finset.Icc 1 X, Complex.normSq (a n) := by ring

end ZetaGap.PartII
