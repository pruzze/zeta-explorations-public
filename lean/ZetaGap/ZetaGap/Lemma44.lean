/-
  ZetaGap/Lemma44.lean

  The Λ-weighted layer of Lemma 4.4 (family-averaged Theorem E draft):

  * `ap_vonMangoldt_sum_le` :
      ∑_{n ≤ X, n ≡ a (q)} Λ(n)/√n ≤ log X · (2√X/q + 1)
    — the AP bound quoted in Lemma 3.1 and Lemma 4.4(i).

  * `vonMangoldt_sum_le` :  the q = 1 case, ∑_{n ≤ X} Λ(n)/√n ≤ log X (2√X + 1).

  * `far_pairs_sum_le` :
      ∑_{n ≤ X} ∑_{m ≤ X, m ≡ n (q), m ≥ 2n} Λ(m)Λ(n)/(√m √n)
        ≤ (log X)² (2√X/q + 1)(2√X + 1)
    — case (i) of Lemma 4.4 with the O(1) window weight factored out
    (the weight min(T, 2/log(m/n)) ≤ 2/log 2 there, since m ≥ 2n).

  * `vonMangoldt_div_self_sum_le` / `vonMangoldt_sq_div_self_sum_le` :
      ∑_{n ≤ X} Λ(n)/n ≤ log X + (log 4 + 4),
      ∑_{m ≤ X} Λ(m)²/m ≤ log X (log X + (log 4 + 4))
    — the elementary Mertens–Chebyshev layer, and the ingredient the
    stress test (`case-iv-stress.md` §D2) asked for.

  * `same_sign_pairs_sum_le_sharper` :  case (iv) with the spurious
    √(1 + log X) removed, i.e. the certified rate now matching the
    article's prose (D2 repair).
-/
import ZetaGap.CauchyEnvelope

open ArithmeticFunction Finset

namespace ZetaGap

/-- `∑_{n ≤ X, n ≡ a (q)} Λ(n)/√n ≤ log X · (2√X/q + 1)`. -/
theorem ap_vonMangoldt_sum_le (q X a : ℕ) (hq : 0 < q) (ha : 0 < a)
    (hX : 1 ≤ X) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q),
        Λ n * (Real.sqrt n)⁻¹
      ≤ Real.log X * (2 * Real.sqrt X / q + 1) := by
  have hlogX : (0 : ℝ) ≤ Real.log X :=
    Real.log_nonneg (by exact_mod_cast hX)
  have hdom : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q),
      Λ n * (Real.sqrt n)⁻¹ ≤ Real.log X * (Real.sqrt n)⁻¹ := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have h1 : Λ n ≤ Real.log n := vonMangoldt_le_log
    have h2 : Real.log n ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast hn.1.1) (by exact_mod_cast hn.1.2)
    have h3 : (0 : ℝ) ≤ (Real.sqrt n)⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_right (h1.trans h2) h3
  calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q),
        Λ n * (Real.sqrt n)⁻¹
      ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q),
          Real.log X * (Real.sqrt n)⁻¹ := Finset.sum_le_sum hdom
    _ = Real.log X * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q),
          (Real.sqrt n)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ Real.log X * (2 * Real.sqrt X / q + 1) := by
        exact mul_le_mul_of_nonneg_left (ap_rsqrt_sum_le q X a hq ha) hlogX

/-- The `q = 1` case: `∑_{n ≤ X} Λ(n)/√n ≤ log X · (2√X + 1)`. -/
theorem vonMangoldt_sum_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, Λ n * (Real.sqrt n)⁻¹
      ≤ Real.log X * (2 * Real.sqrt X + 1) := by
  have h := ap_vonMangoldt_sum_le 1 X 1 one_pos one_pos hX
  have hfilter : (Finset.Icc 1 X).filter (fun n => n % 1 = 1 % 1)
      = Finset.Icc 1 X := by
    apply Finset.filter_true_of_mem
    intro n _
    omega
  rw [hfilter] at h
  calc ∑ n ∈ Finset.Icc 1 X, Λ n * (Real.sqrt n)⁻¹
      ≤ Real.log X * (2 * Real.sqrt X / 1 + 1) := by exact_mod_cast h
    _ = Real.log X * (2 * Real.sqrt X + 1) := by norm_num

/-- Case (i) of Lemma 4.4, Λ-weighted, window weight factored out:
    the far-pair double sum is at most `(log X)²(2√X/q + 1)(2√X + 1)`. -/
theorem far_pairs_sum_le (q X : ℕ) (hq : 0 < q) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X,
      ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
        Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
      ≤ Real.log X ^ 2 * (2 * Real.sqrt X / q + 1) * (2 * Real.sqrt X + 1) := by
  have hlogX : (0 : ℝ) ≤ Real.log X :=
    Real.log_nonneg (by exact_mod_cast hX)
  have hC : (0 : ℝ) ≤ Real.log X * (2 * Real.sqrt X / q + 1) := by positivity
  -- inner sum: pull out Λ n / √n, enlarge the filter, apply the AP bound
  have hinner : ∀ n ∈ Finset.Icc 1 X,
      ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
        Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
      ≤ (Λ n * (Real.sqrt n)⁻¹) * (Real.log X * (2 * Real.sqrt X / q + 1)) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hrw : ∀ m, Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
        = (Λ n * (Real.sqrt n)⁻¹) * (Λ m * (Real.sqrt m)⁻¹) := by
      intro m; ring
    calc ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
          Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
        = (Λ n * (Real.sqrt n)⁻¹)
            * ∑ m ∈ (Finset.Icc 1 X).filter
                (fun m => m % q = n % q ∧ 2 * n ≤ m),
              Λ m * (Real.sqrt m)⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun m _ => hrw m)
      _ ≤ (Λ n * (Real.sqrt n)⁻¹)
            * ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q),
              Λ m * (Real.sqrt m)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            simp only [Finset.mem_filter] at hm ⊢
            exact ⟨hm.1, hm.2.1⟩
          · intro m _ _
            have := vonMangoldt_nonneg (n := m)
            positivity
      _ ≤ (Λ n * (Real.sqrt n)⁻¹) * (Real.log X * (2 * Real.sqrt X / q + 1)) := by
          apply mul_le_mul_of_nonneg_left
            (ap_vonMangoldt_sum_le q X n hq hn.1 hX)
          have := vonMangoldt_nonneg (n := n)
          positivity
  calc ∑ n ∈ Finset.Icc 1 X,
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
          Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
      ≤ ∑ n ∈ Finset.Icc 1 X,
          (Λ n * (Real.sqrt n)⁻¹) * (Real.log X * (2 * Real.sqrt X / q + 1)) :=
        Finset.sum_le_sum hinner
    _ = (∑ n ∈ Finset.Icc 1 X, Λ n * (Real.sqrt n)⁻¹)
          * (Real.log X * (2 * Real.sqrt X / q + 1)) := by
        rw [← Finset.sum_mul]
    _ ≤ (Real.log X * (2 * Real.sqrt X + 1))
          * (Real.log X * (2 * Real.sqrt X / q + 1)) := by
        exact mul_le_mul_of_nonneg_right (vonMangoldt_sum_le X hX) hC
    _ = Real.log X ^ 2 * (2 * Real.sqrt X / q + 1) * (2 * Real.sqrt X + 1) := by
        ring

/-- The k-sum engine of Lemma 4.4(ii) (near pairs): with the window
    weight reduced to `(kq)⁻¹`-scale (via `log(1+u) ≥ u/2`), the double
    sum is controlled by `ψ(X)·(1 + log X)/q`, where `ψ(X) = ∑ Λ(n)`. -/
theorem near_pairs_assembly (q X : ℕ) (hq : 0 < q) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, Λ n * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ) * q)⁻¹
      ≤ (∑ n ∈ Finset.Icc 1 X, Λ n) * ((1 + Real.log X) / q) := by
  have hlogX : (0 : ℝ) ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hharm : ∀ J : ℕ, J ≤ X →
      ∑ k ∈ Finset.Icc 1 J, ((k : ℝ))⁻¹ ≤ 1 + Real.log X := by
    intro J hJ
    have h1 : ((harmonic J : ℚ) : ℝ) = ∑ k ∈ Finset.Icc 1 J, ((k : ℝ))⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    rw [← h1]
    calc ((harmonic J : ℚ) : ℝ) ≤ 1 + Real.log J := harmonic_le_one_add_log J
      _ ≤ 1 + Real.log X := by
          rcases Nat.eq_zero_or_pos J with h | h
          · subst h
            simp only [Nat.cast_zero, Real.log_zero]
            linarith
          · have h2 : ((J : ℝ)) ≤ ((X : ℝ)) := by exact_mod_cast hJ
            have := Real.log_le_log
              (show (0 : ℝ) < (J : ℝ) by exact_mod_cast h) h2
            linarith
  have hinner : ∀ n ∈ Finset.Icc 1 X,
      Λ n * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ) * q)⁻¹
        ≤ Λ n * ((1 + Real.log X) / q) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
    calc ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ) * q)⁻¹
        = (∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ))⁻¹) * ((q : ℝ))⁻¹ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun k _ => by rw [mul_inv])
      _ ≤ (1 + Real.log X) * ((q : ℝ))⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hharm (n / q) (le_trans (Nat.div_le_self n q) hn.2)
      _ = (1 + Real.log X) / q := by rw [div_eq_mul_inv]
  calc ∑ n ∈ Finset.Icc 1 X, Λ n * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ) * q)⁻¹
      ≤ ∑ n ∈ Finset.Icc 1 X, Λ n * ((1 + Real.log X) / q) :=
        Finset.sum_le_sum hinner
    _ = (∑ n ∈ Finset.Icc 1 X, Λ n) * ((1 + Real.log X) / q) := by
        rw [← Finset.sum_mul]

open Chebyshev in
/-- `∑_{1 ≤ n ≤ X} Λ n = ψ(X) ≤ (log 4 + 4)·X` (Chebyshev's bound,
    from Mathlib's `Chebyshev.psi_le_const_mul_self`). -/
theorem sum_vonMangoldt_le (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, Λ n ≤ (Real.log 4 + 4) * X := by
  have h1 : ∑ n ∈ Finset.Icc 1 X, Λ n = ψ (X : ℝ) := by
    rw [psi_eq_sum_Icc, Nat.floor_natCast]
    symm
    apply (Finset.sum_subset ?_ ?_).symm
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro n hn hn'
      simp only [Finset.mem_Icc] at hn hn'
      have hn0 : n = 0 := by omega
      subst hn0
      simp
  rw [h1]
  exact psi_le_const_mul_self (by positivity)

/-- **Mertens–Chebyshev**: `∑_{n ≤ X} Λ(n)/n ≤ log X + (log 4 + 4)`.

    Elementary route (no analytic input): `Λ ⋆ 1 = log` gives the exact
    divisor swap `∑_{m ≤ X} log m = ∑_{d ≤ X} Λ(d)⌊X/d⌋`; then
    `⌊X/d⌋ > X/d − 1` turns the left side into `X·∑_{d ≤ X} Λ(d)/d` at the
    cost of `ψ(X)`, and `∑_{m ≤ X} log m ≤ X log X` together with
    Chebyshev's `ψ(X) ≤ (log 4 + 4)X` closes it.  (The true constant is
    `−γ = −0.577…`; `log 4 + 4 = 5.386…` is a safe cushion, and only the
    `O(1)` matters downstream.) -/
theorem vonMangoldt_div_self_sum_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, Λ n / n ≤ Real.log X + (Real.log 4 + 4) := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  -- the divisor swap `∑_{m ≤ X} log m = ∑_{d ≤ X} Λ(d)·⌊X/d⌋`
  have hswap : ∑ m ∈ Finset.Icc 1 X, Real.log m
      = ∑ d ∈ Finset.Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) := by
    have h1 : ∑ m ∈ Finset.Icc 1 X, Real.log m
        = ∑ m ∈ Finset.Icc 1 X, ∑ d ∈ m.divisors, Λ d :=
      Finset.sum_congr rfl (fun m _ => vonMangoldt_sum.symm)
    have hcomm : ∑ m ∈ Finset.Icc 1 X, ∑ d ∈ m.divisors, Λ d
        = ∑ d ∈ Finset.Icc 1 X,
            ∑ _m ∈ (Finset.Icc 1 X).filter (fun m => d ∣ m), Λ d := by
      refine Finset.sum_comm' ?_
      intro m d
      simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hm1, hmX⟩, hdvd, -⟩
        exact ⟨⟨⟨hm1, hmX⟩, hdvd⟩,
          Nat.pos_of_dvd_of_pos hdvd (by omega),
          le_trans (Nat.le_of_dvd (by omega) hdvd) hmX⟩
      · rintro ⟨⟨⟨hm1, hmX⟩, hdvd⟩, -⟩
        exact ⟨⟨hm1, hmX⟩, hdvd, by omega⟩
    rw [h1, hcomm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hIoc : (Finset.Icc 1 X).filter (fun m => d ∣ m)
        = (Finset.Ioc 0 X).filter (fun m => d ∣ m) := rfl
    rw [hIoc, Nat.Ioc_filter_dvd_card_eq_div]
  -- `∑_{m ≤ X} log m ≤ X log X`
  have hlogsum : ∑ m ∈ Finset.Icc 1 X, Real.log m ≤ (X : ℝ) * Real.log X := by
    calc ∑ m ∈ Finset.Icc 1 X, Real.log m
        ≤ ∑ _m ∈ Finset.Icc 1 X, Real.log X := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          simp only [Finset.mem_Icc] at hm
          exact Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)
      _ = (X : ℝ) * Real.log X := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          norm_num
  -- `X·∑ Λ(d)/d ≤ ∑ Λ(d)⌊X/d⌋ + ψ(X)`
  have hlower : (X : ℝ) * ∑ n ∈ Finset.Icc 1 X, Λ n / n
      ≤ ∑ d ∈ Finset.Icc 1 X, Λ d * ((X / d : ℕ) : ℝ)
        + ∑ d ∈ Finset.Icc 1 X, Λ d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun d hd => ?_)
    simp only [Finset.mem_Icc] at hd
    have hd0 : 0 < d := hd.1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hfloor : (X : ℝ) / d ≤ ((X / d : ℕ) : ℝ) + 1 := by
      have h1 : d * (X / d) + X % d = X := Nat.div_add_mod X d
      have h2 : X % d < d := Nat.mod_lt _ hd0
      have h3 : X ≤ d * (X / d) + d := by omega
      have h4 : (X : ℝ) ≤ (d : ℝ) * ((X / d : ℕ) : ℝ) + d := by exact_mod_cast h3
      rw [div_le_iff₀ hdR]
      nlinarith
    calc (X : ℝ) * (Λ d / d) = Λ d * ((X : ℝ) / d) := by ring
      _ ≤ Λ d * (((X / d : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hfloor vonMangoldt_nonneg
      _ = Λ d * ((X / d : ℕ) : ℝ) + Λ d := by ring
  have hmain : (X : ℝ) * ∑ n ∈ Finset.Icc 1 X, Λ n / n
      ≤ (X : ℝ) * (Real.log X + (Real.log 4 + 4)) := by
    calc (X : ℝ) * ∑ n ∈ Finset.Icc 1 X, Λ n / n
        ≤ ∑ d ∈ Finset.Icc 1 X, Λ d * ((X / d : ℕ) : ℝ)
            + ∑ d ∈ Finset.Icc 1 X, Λ d := hlower
      _ = ∑ m ∈ Finset.Icc 1 X, Real.log m + ∑ d ∈ Finset.Icc 1 X, Λ d := by
          rw [hswap]
      _ ≤ (X : ℝ) * Real.log X + (Real.log 4 + 4) * X :=
          add_le_add hlogsum (sum_vonMangoldt_le X)
      _ = (X : ℝ) * (Real.log X + (Real.log 4 + 4)) := by ring
  exact le_of_mul_le_mul_left hmain hX0

/-- **The D2 ingredient** (`case-iv-stress.md` §D2):
    `∑_{m ≤ X} Λ(m)²/m ≤ log X · (log X + (log 4 + 4))`.
    Immediate from `Λ(m) ≤ log m ≤ log X` and `vonMangoldt_div_self_sum_le`.
    This is the `(log X)² + O(log X)` that the article's prose uses, and it
    replaces the wasteful `Λ(m)² ≤ (log X)²` + harmonic-sum route (which
    only gives `(log X)²(1 + log X)`). -/
theorem vonMangoldt_sq_div_self_sum_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ m ∈ Finset.Icc 1 X, Λ m ^ 2 / m
      ≤ Real.log X * (Real.log X + (Real.log 4 + 4)) := by
  have hlogX : (0 : ℝ) ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hdom : ∀ m ∈ Finset.Icc 1 X, Λ m ^ 2 / m ≤ Real.log X * (Λ m / m) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
    have hΛ : Λ m ≤ Real.log X :=
      le_trans ArithmeticFunction.vonMangoldt_le_log
        (Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm.2))
    have hnum : Λ m ^ 2 ≤ Real.log X * Λ m := by
      nlinarith [vonMangoldt_nonneg (n := m)]
    calc Λ m ^ 2 / m ≤ Real.log X * Λ m / m := by
          exact div_le_div_of_nonneg_right hnum hm0.le
      _ = Real.log X * (Λ m / m) := by ring
  calc ∑ m ∈ Finset.Icc 1 X, Λ m ^ 2 / m
      ≤ ∑ m ∈ Finset.Icc 1 X, Real.log X * (Λ m / m) := Finset.sum_le_sum hdom
    _ = Real.log X * ∑ m ∈ Finset.Icc 1 X, Λ m / m := by rw [Finset.mul_sum]
    _ ≤ Real.log X * (Real.log X + (Real.log 4 + 4)) :=
        mul_le_mul_of_nonneg_left (vonMangoldt_div_self_sum_le X hX) hlogX

/-- Lemma 4.4(ii) end-to-end with explicit Chebyshev constant:
    the near-pair engine is at most `(log 4 + 4)·X·(1 + log X)/q`. -/
theorem near_pairs_bound (q X : ℕ) (hq : 0 < q) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, Λ n * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ) * q)⁻¹
      ≤ (Real.log 4 + 4) * X * (1 + Real.log X) / q := by
  have hlogX : (0 : ℝ) ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hw : (0 : ℝ) ≤ (1 + Real.log X) / q := by positivity
  calc ∑ n ∈ Finset.Icc 1 X, Λ n * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ) * q)⁻¹
      ≤ (∑ n ∈ Finset.Icc 1 X, Λ n) * ((1 + Real.log X) / q) :=
        near_pairs_assembly q X hq hX
    _ ≤ ((Real.log 4 + 4) * X) * ((1 + Real.log X) / q) :=
        mul_le_mul_of_nonneg_right (sum_vonMangoldt_le X) hw
    _ = (Real.log 4 + 4) * X * (1 + Real.log X) / q := by ring

/-- Weight reduction: `log(1+u) ≥ u/2` for `0 ≤ u ≤ 1`
    (via `log x ≥ 1 − 1/x`). Program item 3 of the night shift. -/
theorem half_le_log_one_add {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  have hpos : (0 : ℝ) < 1 + u := by linarith
  have hlog : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) :=
    Real.one_sub_inv_le_log_of_pos hpos
  have hkey : (1 + u)⁻¹ ≤ 1 - u / 2 := by
    rw [← one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

/-- Case (iii) weight bound: for a near-diagonal pair `(n + j, n)` with
    `1 ≤ j ≤ n`, the window weight satisfies
    `min T (2/log((n+j)/n)) ≤ 4n/j` — uniformly, with no T-cap region
    needed (a simplification over the prose draft, found in
    formalization). -/
theorem near_diag_weight_le (n j : ℕ) (T : ℝ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    min T (2 / Real.log ((n + j : ℝ) / n)) ≤ 4 * n / j := by
  have hn : 0 < n := lt_of_lt_of_le hj hjn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hu0 : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
  have hu1 : (j : ℝ) / n ≤ 1 := by
    rw [div_le_one hn']; exact hjn'
  have hrw : ((n + j : ℝ)) / n = 1 + (j : ℝ) / n := by
    field_simp
  have hlog : (j : ℝ) / n / 2 ≤ Real.log ((n + j : ℝ) / n) := by
    rw [hrw]
    exact half_le_log_one_add hu0 hu1
  have hlogpos : (0 : ℝ) < (j : ℝ) / n / 2 := by positivity
  calc min T (2 / Real.log ((n + j : ℝ) / n))
      ≤ 2 / Real.log ((n + j : ℝ) / n) := min_le_right _ _
    _ ≤ 2 / ((j : ℝ) / n / 2) := by gcongr
    _ = 4 * n / j := by field_simp; ring

/-- Case (iii) engine: the near-diagonal `j`-sum converges without any
    T-cap split:
    `∑_{j ≤ n} min(T, 2/log((n+j)/n))·n⁻¹ ≤ 4(1 + log n)`. -/
theorem near_diag_sum_le (n : ℕ) (T : ℝ) (hn : 0 < n) :
    ∑ j ∈ Finset.Icc 1 n,
        min T (2 / Real.log ((n + j : ℝ) / n)) * ((n : ℝ))⁻¹
      ≤ 4 * (1 + Real.log n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hdom : ∀ j ∈ Finset.Icc 1 n,
      min T (2 / Real.log ((n + j : ℝ) / n)) * ((n : ℝ))⁻¹
        ≤ 4 * ((j : ℝ))⁻¹ := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj.1
    calc min T (2 / Real.log ((n + j : ℝ) / n)) * ((n : ℝ))⁻¹
        ≤ (4 * n / j) * ((n : ℝ))⁻¹ := by
          apply mul_le_mul_of_nonneg_right
            (near_diag_weight_le n j T hj.1 hj.2) (by positivity)
      _ = 4 * ((j : ℝ))⁻¹ := by field_simp
  have hharm : ∑ j ∈ Finset.Icc 1 n, ((j : ℝ))⁻¹ ≤ 1 + Real.log n := by
    have h1 : ((harmonic n : ℚ) : ℝ) = ∑ j ∈ Finset.Icc 1 n, ((j : ℝ))⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    rw [← h1]
    exact harmonic_le_one_add_log n
  calc ∑ j ∈ Finset.Icc 1 n,
        min T (2 / Real.log ((n + j : ℝ) / n)) * ((n : ℝ))⁻¹
      ≤ ∑ j ∈ Finset.Icc 1 n, 4 * ((j : ℝ))⁻¹ := Finset.sum_le_sum hdom
    _ = 4 * ∑ j ∈ Finset.Icc 1 n, ((j : ℝ))⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 4 * (1 + Real.log n) := by
        have := hharm
        linarith

/-- Case (iv): same-sign classes `mn ≡ ±1 (mod q)`. For each `m` the
    admissible `n` form a single residue class `a(m) mod q` (the class of
    `±m⁻¹`); with the `O(L)` window weight factored out, the double sum
    obeys the case-(i) bound. Stated for an arbitrary residue-choice
    function `a`, covering both signs at once. -/
theorem same_sign_pairs_sum_le (q X : ℕ) (hq : 0 < q) (hX : 1 ≤ X)
    (a : ℕ → ℕ) (ha : ∀ m, 0 < a m) :
    ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
            Λ n * (Real.sqrt n)⁻¹
      ≤ Real.log X ^ 2 * (2 * Real.sqrt X / q + 1) * (2 * Real.sqrt X + 1) := by
  have hlogX : (0 : ℝ) ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hC : (0 : ℝ) ≤ Real.log X * (2 * Real.sqrt X / q + 1) := by positivity
  have hinner : ∀ m ∈ Finset.Icc 1 X,
      Λ m * (Real.sqrt m)⁻¹
          * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
              Λ n * (Real.sqrt n)⁻¹
        ≤ (Λ m * (Real.sqrt m)⁻¹)
            * (Real.log X * (2 * Real.sqrt X / q + 1)) := by
    intro m _
    apply mul_le_mul_of_nonneg_left
      (ap_vonMangoldt_sum_le q X (a m) hq (ha m) hX)
    have := vonMangoldt_nonneg (n := m)
    positivity
  calc ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
            Λ n * (Real.sqrt n)⁻¹
      ≤ ∑ m ∈ Finset.Icc 1 X,
          (Λ m * (Real.sqrt m)⁻¹)
            * (Real.log X * (2 * Real.sqrt X / q + 1)) :=
        Finset.sum_le_sum hinner
    _ = (∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹)
          * (Real.log X * (2 * Real.sqrt X / q + 1)) := by
        rw [← Finset.sum_mul]
    _ ≤ (Real.log X * (2 * Real.sqrt X + 1))
          * (Real.log X * (2 * Real.sqrt X / q + 1)) :=
        mul_le_mul_of_nonneg_right (vonMangoldt_sum_le X hX) hC
    _ = Real.log X ^ 2 * (2 * Real.sqrt X / q + 1) * (2 * Real.sqrt X + 1) := by
        ring

/-- Refinement of `ap_rsqrt_sum_le` with a class lower bound: if every
    element of the class in `[1, X]` is ≥ n₀, then
    `∑ n^{−1/2} ≤ 2√X/q + n₀^{−1/2}`. This supplies the q^{−1/2}-term of
    Lemma 4.4(i)/(iv) in the draft (far-class elements are ≥ q/3),
    which the crude `+1` of `ap_rsqrt_sum_le` does not. -/
theorem ap_rsqrt_sum_le_of_lb (q X a n₀ : ℕ) (hq : 0 < q) (hn₀ : 0 < n₀)
    (hlb : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q), n₀ ≤ n) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q),
        (Real.sqrt n)⁻¹
      ≤ 2 * Real.sqrt X / q + (Real.sqrt n₀)⁻¹ := by
  set S := (Finset.Icc 1 X).filter (fun n => n % q = a % q) with hS
  set g : ℕ → ℝ := fun j => if j = 0 then (Real.sqrt n₀)⁻¹
    else (Real.sqrt (q * j))⁻¹ with hg
  have hg0 : ∀ j, 0 ≤ g j := by
    intro j
    rw [hg]
    dsimp only
    split <;> positivity
  have hdom : ∀ n ∈ S, (Real.sqrt n)⁻¹ ≤ g (n / q) := by
    intro n hn
    have hn' := hn
    rw [hS] at hn'
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn'
    rw [hg]
    dsimp only
    split
    · have hlbn : n₀ ≤ n := hlb n hn
      have hpos : (0 : ℝ) < Real.sqrt n₀ :=
        Real.sqrt_pos.mpr (by exact_mod_cast hn₀)
      have : Real.sqrt n₀ ≤ Real.sqrt n :=
        Real.sqrt_le_sqrt (by exact_mod_cast hlbn)
      exact by gcongr
    · have hle : (q * (n / q) : ℕ) ≤ n := Nat.mul_div_le n q
      have hjpos : 0 < n / q := Nat.pos_of_ne_zero (by assumption)
      have hqj : (0 : ℝ) < Real.sqrt (q * (n / q) : ℕ) := by
        apply Real.sqrt_pos.mpr
        exact_mod_cast Nat.mul_pos hq hjpos
      have : Real.sqrt (q * (n / q) : ℕ) ≤ Real.sqrt n :=
        Real.sqrt_le_sqrt (by exact_mod_cast hle)
      calc (Real.sqrt n)⁻¹ ≤ (Real.sqrt (q * (n / q) : ℕ))⁻¹ := by gcongr
        _ = (Real.sqrt ((q : ℝ) * (n / q : ℕ)))⁻¹ := by push_cast; ring_nf
  have hinj : ∀ m ∈ S, ∀ n ∈ S, m / q = n / q → m = n := by
    intro m hm n hn hmn
    rw [hS] at hm hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm hn
    have h1 := Nat.div_add_mod m q
    have h2 := Nat.div_add_mod n q
    rw [hmn] at h1
    omega
  have hsub : S.image (· / q) ⊆ Finset.range (X / q + 1) := by
    intro j hj
    simp only [Finset.mem_image] at hj
    obtain ⟨n, hn, rfl⟩ := hj
    rw [hS] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_range]
    have : n / q ≤ X / q := Nat.div_le_div_right hn.1.2
    omega
  have step4 : ∑ j ∈ Finset.range (X / q + 1), g j
      ≤ (Real.sqrt n₀)⁻¹ + 2 * Real.sqrt X / q := by
    rw [Finset.sum_range_succ']
    have hpeel : g 0 = (Real.sqrt n₀)⁻¹ := by simp [hg]
    rw [hpeel]
    have hterm : ∀ i : ℕ, g (i + 1)
        = (Real.sqrt q)⁻¹ * (Real.sqrt (i + 1))⁻¹ := by
      intro i
      rw [hg]
      dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero i)]
      rw [show ((q : ℝ) * ((i : ℕ) + 1 : ℕ)) = (q : ℝ) * ((i : ℝ) + 1) by
        push_cast; ring]
      rw [Real.sqrt_mul (by positivity), mul_inv]
    have hsum : ∑ i ∈ Finset.range (X / q), g (i + 1)
        ≤ (Real.sqrt q)⁻¹ * (2 * Real.sqrt (X / q : ℕ)) := by
      calc ∑ i ∈ Finset.range (X / q), g (i + 1)
          = (Real.sqrt q)⁻¹ * ∑ i ∈ Finset.range (X / q),
              (Real.sqrt (i + 1))⁻¹ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => hterm i)
        _ ≤ (Real.sqrt q)⁻¹ * (2 * Real.sqrt (X / q : ℕ)) := by
            apply mul_le_mul_of_nonneg_left (sum_inv_sqrt_le _)
            positivity
    have hfinal : (Real.sqrt q)⁻¹ * (2 * Real.sqrt (X / q : ℕ))
        ≤ 2 * Real.sqrt X / q := by
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have hsq : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hq'
      have hcast : ((X / q : ℕ) : ℝ) ≤ (X : ℝ) / q := Nat.cast_div_le
      have h1 : Real.sqrt ((X / q : ℕ) : ℝ) ≤ Real.sqrt ((X : ℝ) / q) :=
        Real.sqrt_le_sqrt hcast
      have h2 : Real.sqrt ((X : ℝ) / q) = Real.sqrt X / Real.sqrt q :=
        Real.sqrt_div (by positivity) q
      calc (Real.sqrt q)⁻¹ * (2 * Real.sqrt (X / q : ℕ))
          ≤ (Real.sqrt q)⁻¹ * (2 * (Real.sqrt X / Real.sqrt q)) := by
            rw [← h2]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * Real.sqrt X / (Real.sqrt q * Real.sqrt q) := by
            field_simp
        _ = 2 * Real.sqrt X / q := by
            rw [Real.mul_self_sqrt hq'.le]
    linarith [hsum, hfinal]
  calc ∑ n ∈ S, (Real.sqrt n)⁻¹
      ≤ ∑ n ∈ S, g (n / q) := Finset.sum_le_sum hdom
    _ = ∑ j ∈ S.image (· / q), g j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ Finset.range (X / q + 1), g j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hg0 j)
    _ ≤ (Real.sqrt n₀)⁻¹ + 2 * Real.sqrt X / q := step4
    _ = 2 * Real.sqrt X / q + (Real.sqrt n₀)⁻¹ := by ring

/-- Far-class arithmetic: `m ≡ n (mod q)` and `m ≥ 2n ≥ 2` force
    `m ≥ q + 1` (divisibility: `q ∣ m − n` and `m − n ≥ n ≥ 1`).
    Sharper than the draft's `q/3` (which covered the −class too). -/
theorem far_class_lower (q m n : ℕ) (hq : 0 < q) (hn : 1 ≤ n)
    (hmn : m % q = n % q) (h2 : 2 * n ≤ m) : q + 1 ≤ m := by
  have hnm : n ≤ m := by omega
  have hdvd : q ∣ (m - n) :=
    (Nat.modEq_iff_dvd' hnm).mp (hmn.symm : Nat.ModEq q n m)
  have hpos : 0 < m - n := by omega
  have hge : q ≤ m - n := Nat.le_of_dvd hpos hdvd
  omega

/-- `ap_rsqrt_sum_le_of_lb` with the lower bound in the filter:
    `∑_{n ≤ X, n ≡ a (q), n ≥ n₀} n^{−1/2} ≤ 2√X/q + n₀^{−1/2}`. -/
theorem ap_rsqrt_sum_mem_le (q X a n₀ : ℕ) (hq : 0 < q) (hn₀ : 0 < n₀) :
    ∑ n ∈ (Finset.Icc 1 X).filter
        (fun n => n % q = a % q ∧ n₀ ≤ n), (Real.sqrt n)⁻¹
      ≤ 2 * Real.sqrt X / q + (Real.sqrt n₀)⁻¹ := by
  -- samma skelett som ap_rsqrt_sum_le_of_lb; n₀-bounden läses ur medlemskapet
  set T := (Finset.Icc 1 X).filter (fun n => n % q = a % q ∧ n₀ ≤ n) with hT
  set g : ℕ → ℝ := fun j => if j = 0 then (Real.sqrt n₀)⁻¹
    else (Real.sqrt (q * j))⁻¹ with hg
  have hg0 : ∀ j, 0 ≤ g j := by
    intro j
    rw [hg]
    dsimp only
    split <;> positivity
  have hdom : ∀ n ∈ T, (Real.sqrt n)⁻¹ ≤ g (n / q) := by
    intro n hn
    rw [hT] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [hg]
    dsimp only
    split
    · have hpos : (0 : ℝ) < Real.sqrt n₀ :=
        Real.sqrt_pos.mpr (by exact_mod_cast hn₀)
      have : Real.sqrt n₀ ≤ Real.sqrt n :=
        Real.sqrt_le_sqrt (by exact_mod_cast hn.2.2)
      exact by gcongr
    · have hle : (q * (n / q) : ℕ) ≤ n := Nat.mul_div_le n q
      have hjpos : 0 < n / q := Nat.pos_of_ne_zero (by assumption)
      have hqj : (0 : ℝ) < Real.sqrt (q * (n / q) : ℕ) := by
        apply Real.sqrt_pos.mpr
        exact_mod_cast Nat.mul_pos hq hjpos
      have : Real.sqrt (q * (n / q) : ℕ) ≤ Real.sqrt n :=
        Real.sqrt_le_sqrt (by exact_mod_cast hle)
      calc (Real.sqrt n)⁻¹ ≤ (Real.sqrt (q * (n / q) : ℕ))⁻¹ := by gcongr
        _ = (Real.sqrt ((q : ℝ) * (n / q : ℕ)))⁻¹ := by push_cast; ring_nf
  have hinj : ∀ m ∈ T, ∀ n ∈ T, m / q = n / q → m = n := by
    intro m hm n hn hmn
    rw [hT] at hm hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm hn
    have h1 := Nat.div_add_mod m q
    have h2 := Nat.div_add_mod n q
    have hmq : m % q = n % q := by
      rw [hm.2.1, hn.2.1]
    rw [hmn] at h1
    omega
  have hsub : T.image (· / q) ⊆ Finset.range (X / q + 1) := by
    intro j hj
    simp only [Finset.mem_image] at hj
    obtain ⟨n, hn, rfl⟩ := hj
    rw [hT] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_range]
    have : n / q ≤ X / q := Nat.div_le_div_right hn.1.2
    omega
  have step4 : ∑ j ∈ Finset.range (X / q + 1), g j
      ≤ (Real.sqrt n₀)⁻¹ + 2 * Real.sqrt X / q := by
    rw [Finset.sum_range_succ']
    have hpeel : g 0 = (Real.sqrt n₀)⁻¹ := by simp [hg]
    rw [hpeel]
    have hterm : ∀ i : ℕ, g (i + 1)
        = (Real.sqrt q)⁻¹ * (Real.sqrt (i + 1))⁻¹ := by
      intro i
      rw [hg]
      dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero i)]
      rw [show ((q : ℝ) * ((i : ℕ) + 1 : ℕ)) = (q : ℝ) * ((i : ℝ) + 1) by
        push_cast; ring]
      rw [Real.sqrt_mul (by positivity), mul_inv]
    have hsum : ∑ i ∈ Finset.range (X / q), g (i + 1)
        ≤ (Real.sqrt q)⁻¹ * (2 * Real.sqrt (X / q : ℕ)) := by
      calc ∑ i ∈ Finset.range (X / q), g (i + 1)
          = (Real.sqrt q)⁻¹ * ∑ i ∈ Finset.range (X / q),
              (Real.sqrt (i + 1))⁻¹ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => hterm i)
        _ ≤ (Real.sqrt q)⁻¹ * (2 * Real.sqrt (X / q : ℕ)) := by
            apply mul_le_mul_of_nonneg_left (sum_inv_sqrt_le _)
            positivity
    have hfinal : (Real.sqrt q)⁻¹ * (2 * Real.sqrt (X / q : ℕ))
        ≤ 2 * Real.sqrt X / q := by
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have hsq : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hq'
      have hcast : ((X / q : ℕ) : ℝ) ≤ (X : ℝ) / q := Nat.cast_div_le
      have h1 : Real.sqrt ((X / q : ℕ) : ℝ) ≤ Real.sqrt ((X : ℝ) / q) :=
        Real.sqrt_le_sqrt hcast
      have h2 : Real.sqrt ((X : ℝ) / q) = Real.sqrt X / Real.sqrt q :=
        Real.sqrt_div (by positivity) q
      calc (Real.sqrt q)⁻¹ * (2 * Real.sqrt (X / q : ℕ))
          ≤ (Real.sqrt q)⁻¹ * (2 * (Real.sqrt X / Real.sqrt q)) := by
            rw [← h2]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * Real.sqrt X / (Real.sqrt q * Real.sqrt q) := by
            field_simp
        _ = 2 * Real.sqrt X / q := by
            rw [Real.mul_self_sqrt hq'.le]
    linarith [hsum, hfinal]
  calc ∑ n ∈ T, (Real.sqrt n)⁻¹
      ≤ ∑ n ∈ T, g (n / q) := Finset.sum_le_sum hdom
    _ = ∑ j ∈ T.image (· / q), g j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ Finset.range (X / q + 1), g j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hg0 j)
    _ ≤ (Real.sqrt n₀)⁻¹ + 2 * Real.sqrt X / q := step4
    _ = 2 * Real.sqrt X / q + (Real.sqrt n₀)⁻¹ := by ring

/-- Sharp far-pairs bound: with `far_class_lower` feeding `n₀ = q + 1`,
    the far-pair double sum obeys
    `≤ (log X)²(2√X/q + (q+1)^{−1/2})(2√X + 1)` — the q^{−1/2}-term of
    the draft's case (i), machine-checked. -/
theorem far_pairs_sum_le_sharp (q X : ℕ) (hq : 0 < q) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X,
      ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
        Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
      ≤ Real.log X ^ 2 * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)
          * (2 * Real.sqrt X + 1) := by
  have hlogX : (0 : ℝ) ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hC : (0 : ℝ) ≤ Real.log X * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹) := by
    positivity
  have hinner : ∀ n ∈ Finset.Icc 1 X,
      ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
        Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
      ≤ (Λ n * (Real.sqrt n)⁻¹)
          * (Real.log X * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    calc ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
          Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
        = (Λ n * (Real.sqrt n)⁻¹)
            * ∑ m ∈ (Finset.Icc 1 X).filter
                (fun m => m % q = n % q ∧ 2 * n ≤ m),
              Λ m * (Real.sqrt m)⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun m _ => by ring)
      _ ≤ (Λ n * (Real.sqrt n)⁻¹)
            * ∑ m ∈ (Finset.Icc 1 X).filter
                (fun m => m % q = n % q ∧ q + 1 ≤ m),
              Λ m * (Real.sqrt m)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by
            have := vonMangoldt_nonneg (n := n); positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
            exact ⟨hm.1, hm.2.1,
              far_class_lower q m n hq hn.1 hm.2.1 hm.2.2⟩
          · intro m _ _
            have := vonMangoldt_nonneg (n := m)
            positivity
      _ ≤ (Λ n * (Real.sqrt n)⁻¹)
            * (Real.log X * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)) := by
          apply mul_le_mul_of_nonneg_left _ (by
            have := vonMangoldt_nonneg (n := n); positivity)
          -- Λ-viktad version av ap_rsqrt_sum_mem_le
          have hdomL : ∀ m ∈ (Finset.Icc 1 X).filter
              (fun m => m % q = n % q ∧ q + 1 ≤ m),
              Λ m * (Real.sqrt m)⁻¹ ≤ Real.log X * (Real.sqrt m)⁻¹ := by
            intro m hm
            simp only [Finset.mem_filter, Finset.mem_Icc] at hm
            have h1 : Λ m ≤ Real.log m := vonMangoldt_le_log
            have h2 : Real.log m ≤ Real.log X :=
              Real.log_le_log (by exact_mod_cast hm.1.1)
                (by exact_mod_cast hm.1.2)
            exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
          calc ∑ m ∈ (Finset.Icc 1 X).filter
                (fun m => m % q = n % q ∧ q + 1 ≤ m),
                Λ m * (Real.sqrt m)⁻¹
              ≤ ∑ m ∈ (Finset.Icc 1 X).filter
                  (fun m => m % q = n % q ∧ q + 1 ≤ m),
                  Real.log X * (Real.sqrt m)⁻¹ := Finset.sum_le_sum hdomL
            _ = Real.log X * ∑ m ∈ (Finset.Icc 1 X).filter
                  (fun m => m % q = n % q ∧ q + 1 ≤ m),
                  (Real.sqrt m)⁻¹ := by rw [Finset.mul_sum]
            _ ≤ Real.log X * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹) := by
                have hAP := ap_rsqrt_sum_mem_le q X n (q + 1) hq (by omega)
                rw [show (((q + 1 : ℕ)) : ℝ) = (q : ℝ) + 1 by push_cast; ring]
                  at hAP
                exact mul_le_mul_of_nonneg_left hAP hlogX
  calc ∑ n ∈ Finset.Icc 1 X,
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
          Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹)
      ≤ ∑ n ∈ Finset.Icc 1 X,
          (Λ n * (Real.sqrt n)⁻¹)
            * (Real.log X * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)) :=
        Finset.sum_le_sum hinner
    _ = (∑ n ∈ Finset.Icc 1 X, Λ n * (Real.sqrt n)⁻¹)
          * (Real.log X * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)) := by
        rw [← Finset.sum_mul]
    _ ≤ (Real.log X * (2 * Real.sqrt X + 1))
          * (Real.log X * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)) :=
        mul_le_mul_of_nonneg_right (vonMangoldt_sum_le X hX) hC
    _ = Real.log X ^ 2 * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)
          * (2 * Real.sqrt X + 1) := by ring

/-- Standalone harmonic bound on `Icc`:
    `∑_{1 ≤ k ≤ J} k⁻¹ ≤ 1 + log X` for `J ≤ X`, `X ≥ 1`. -/
theorem harmonic_Icc_le (J X : ℕ) (hJ : J ≤ X) (hX : 1 ≤ X) :
    ∑ k ∈ Finset.Icc 1 J, ((k : ℝ))⁻¹ ≤ 1 + Real.log X := by
  have h1 : ((harmonic J : ℚ) : ℝ) = ∑ k ∈ Finset.Icc 1 J, ((k : ℝ))⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [← h1]
  calc ((harmonic J : ℚ) : ℝ) ≤ 1 + Real.log J := harmonic_le_one_add_log J
    _ ≤ 1 + Real.log X := by
        rcases Nat.eq_zero_or_pos J with h | h
        · subst h
          simp only [Nat.cast_zero, Real.log_zero]
          have : (0 : ℝ) ≤ Real.log X :=
            Real.log_nonneg (by exact_mod_cast hX)
          linarith
        · have h2 : ((J : ℝ)) ≤ ((X : ℝ)) := by exact_mod_cast hJ
          have := Real.log_le_log
            (show (0 : ℝ) < (J : ℝ) by exact_mod_cast h) h2
          linarith

/-- AP-harmonic bound (engine for the congruence version of case (iii)):
    `∑_{1 ≤ j ≤ n, j ≡ r (q)} j⁻¹ ≤ 1 + (1 + log n)/q` for `n ≥ 1`. -/
theorem ap_inv_sum_le (q n r : ℕ) (hq : 0 < q) (hn : 1 ≤ n) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => j % q = r % q), ((j : ℝ))⁻¹
      ≤ 1 + (1 + Real.log n) / q := by
  set S := (Finset.Icc 1 n).filter (fun j => j % q = r % q) with hS
  set g : ℕ → ℝ := fun i => if i = 0 then 1 else ((q : ℝ) * i)⁻¹ with hg
  have hg0 : ∀ i, 0 ≤ g i := by
    intro i
    rw [hg]
    dsimp only
    split <;> positivity
  have hdom : ∀ j ∈ S, ((j : ℝ))⁻¹ ≤ g (j / q) := by
    intro j hj
    rw [hS] at hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    rw [hg]
    dsimp only
    split
    · have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1.1
      calc ((j : ℝ))⁻¹ ≤ (1 : ℝ)⁻¹ := by gcongr
        _ = 1 := by norm_num
    · have hle : (q * (j / q) : ℕ) ≤ j := Nat.mul_div_le j q
      have hipos : 0 < j / q := Nat.pos_of_ne_zero (by assumption)
      have hqi : (0 : ℝ) < ((q * (j / q) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hq hipos
      calc ((j : ℝ))⁻¹ ≤ (((q * (j / q) : ℕ) : ℝ))⁻¹ := by
            gcongr
        _ = ((q : ℝ) * (j / q : ℕ))⁻¹ := by push_cast; ring_nf
  have hinj : ∀ i ∈ S, ∀ j ∈ S, i / q = j / q → i = j := by
    intro i hi j hj hij
    rw [hS] at hi hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi hj
    have h1 := Nat.div_add_mod i q
    have h2 := Nat.div_add_mod j q
    rw [hij] at h1
    omega
  have hsub : S.image (· / q) ⊆ Finset.range (n / q + 1) := by
    intro i hi
    simp only [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [hS] at hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    have : j / q ≤ n / q := Nat.div_le_div_right hj.1.2
    omega
  have step4 : ∑ i ∈ Finset.range (n / q + 1), g i
      ≤ 1 + (1 + Real.log n) / q := by
    rw [Finset.sum_range_succ']
    have hpeel : g 0 = 1 := by simp [hg]
    rw [hpeel]
    have hterm : ∀ i : ℕ, g (i + 1) = ((q : ℝ))⁻¹ * ((i : ℝ) + 1)⁻¹ := by
      intro i
      rw [hg]
      dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero i)]
      rw [mul_inv]
      congr 1
      push_cast
      ring
    have hIcc : ∑ i ∈ Finset.range (n / q), ((i : ℝ) + 1)⁻¹
        = ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ))⁻¹ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      push_cast
      ring
    have hsum : ∑ i ∈ Finset.range (n / q), g (i + 1)
        ≤ ((q : ℝ))⁻¹ * (1 + Real.log n) := by
      calc ∑ i ∈ Finset.range (n / q), g (i + 1)
          = ((q : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / q), ((i : ℝ) + 1)⁻¹ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => hterm i)
        _ = ((q : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ))⁻¹ := by
            rw [hIcc]
        _ ≤ ((q : ℝ))⁻¹ * (1 + Real.log n) := by
            apply mul_le_mul_of_nonneg_left
              (harmonic_Icc_le (n / q) n (Nat.div_le_self n q) hn)
            positivity
    have : ((q : ℝ))⁻¹ * (1 + Real.log n) = (1 + Real.log n) / q := by
      rw [div_eq_mul_inv]; ring
    linarith [hsum]
  calc ∑ j ∈ S, ((j : ℝ))⁻¹
      ≤ ∑ j ∈ S, g (j / q) := Finset.sum_le_sum hdom
    _ = ∑ i ∈ S.image (· / q), g i := (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ Finset.range (n / q + 1), g i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hg0 i)
    _ ≤ 1 + (1 + Real.log n) / q := step4

/-- The j₀-cycling engine for case (iii)'s Λ-assembly: as `n` runs over
    `[1, X]`, the least positive representative of `(c·n) mod q` cycles
    through the residues (coprimality), so
    `∑_{n ≤ X} 1/max(1, (c·n) mod q) ≤ (X/q + 1)(2 + log q)`. -/
theorem cycle_inv_sum_le (q X c : ℕ) (hq : 0 < q) (hc : Nat.Coprime c q)
    (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, ((max 1 ((c * n) % q) : ℕ) : ℝ)⁻¹
      ≤ ((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q) := by
  have hlogq : (0 : ℝ) ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast hq)
  have hf0 : ∀ r : ℕ, (0 : ℝ) ≤ ((max 1 r : ℕ) : ℝ)⁻¹ := by
    intro r; positivity
  -- fiberpartition
  rw [Finset.sum_comp (fun r : ℕ => ((max 1 r : ℕ) : ℝ)⁻¹)
    (fun n => (c * n) % q)]
  -- fiberkardinalitet ≤ X/q + 1 via koprimalitet + kvotinjektion
  have hfib : ∀ r : ℕ,
      ({n ∈ Finset.Icc 1 X | (c * n) % q = r}).card ≤ X / q + 1 := by
    intro r
    have hinj : Set.InjOn (fun n => n / q)
        ((Finset.Icc 1 X).filter (fun n => (c * n) % q = r)) := by
      intro m hm n hn hmn
      simp only [Finset.coe_filter, Set.mem_ofPred_eq,
        Finset.mem_Icc] at hm hn
      have hcm : c * m ≡ c * n [MOD q] := by
        unfold Nat.ModEq
        rw [hm.2, hn.2]
      have hmn' : m ≡ n [MOD q] :=
        Nat.ModEq.cancel_left_of_coprime (hc.symm) hcm
      have h1 := Nat.div_add_mod m q
      have h2 := Nat.div_add_mod n q
      have hmod : m % q = n % q := hmn'
      dsimp only at hmn
      rw [hmn] at h1
      omega
    have hmaps : ∀ n ∈ {n ∈ Finset.Icc 1 X | (c * n) % q = r},
        n / q ∈ Finset.range (X / q + 1) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_range]
      have : n / q ≤ X / q := Nat.div_le_div_right hn.1.2
      omega
    calc ({n ∈ Finset.Icc 1 X | (c * n) % q = r}).card
        ≤ (Finset.range (X / q + 1)).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = X / q + 1 := Finset.card_range _
  -- bilden ligger i range q
  have hsub : (Finset.Icc 1 X).image (fun n => (c * n) % q)
      ⊆ Finset.range q := by
    intro r hr
    simp only [Finset.mem_image] at hr
    obtain ⟨n, _, rfl⟩ := hr
    simp only [Finset.mem_range]
    exact Nat.mod_lt _ hq
  -- range-summan av f
  have hrange : ∑ r ∈ Finset.range q, ((max 1 r : ℕ) : ℝ)⁻¹
      ≤ 2 + Real.log q := by
    obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hpeel : ((max 1 0 : ℕ) : ℝ)⁻¹ = 1 := by norm_num
    rw [hpeel]
    have hterm : ∀ i : ℕ, ((max 1 (i + 1) : ℕ) : ℝ)⁻¹ = ((i : ℝ) + 1)⁻¹ := by
      intro i
      have : max 1 (i + 1) = i + 1 := by omega
      rw [this]
      push_cast
      ring_nf
    have hIcc : ∑ i ∈ Finset.range Q, ((i : ℝ) + 1)⁻¹
        = ∑ k ∈ Finset.Icc 1 Q, ((k : ℝ))⁻¹ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      push_cast
      ring
    have hharm : ∑ k ∈ Finset.Icc 1 Q, ((k : ℝ))⁻¹
        ≤ 1 + Real.log (Q + 1) := by
      calc ∑ k ∈ Finset.Icc 1 Q, ((k : ℝ))⁻¹
          ≤ 1 + Real.log ((max 1 Q : ℕ) : ℝ) :=
            harmonic_Icc_le Q (max 1 Q) (le_max_right 1 Q) (le_max_left 1 Q)
        _ ≤ 1 + Real.log (Q + 1) := by
            have h1 : ((max 1 Q : ℕ) : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : max 1 Q ≤ Q + 1)
            have := Real.log_le_log
              (show (0 : ℝ) < ((max 1 Q : ℕ) : ℝ) by
                exact_mod_cast (by omega : 0 < max 1 Q)) h1
            push_cast at this ⊢
            linarith
    calc ∑ i ∈ Finset.range Q, ((max 1 (i + 1) : ℕ) : ℝ)⁻¹ + 1
        = ∑ i ∈ Finset.range Q, ((i : ℝ) + 1)⁻¹ + 1 := by
          rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      _ = ∑ k ∈ Finset.Icc 1 Q, ((k : ℝ))⁻¹ + 1 := by rw [hIcc]
      _ ≤ (1 + Real.log (Q + 1)) + 1 := by linarith [hharm]
      _ = 2 + Real.log (Q + 1) := by ring
      _ = 2 + Real.log ((Q + 1 : ℕ) : ℝ) := by push_cast; ring_nf
  -- montera
  calc ∑ r ∈ (Finset.Icc 1 X).image (fun n => (c * n) % q),
        ({n ∈ Finset.Icc 1 X | (c * n) % q = r}).card
          • ((max 1 r : ℕ) : ℝ)⁻¹
      ≤ ∑ r ∈ (Finset.Icc 1 X).image (fun n => (c * n) % q),
          ((X / q + 1 : ℕ) : ℝ) * ((max 1 r : ℕ) : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro r _
        rw [nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hf0 r)
        exact_mod_cast hfib r
    _ ≤ ∑ r ∈ Finset.range q, ((X / q + 1 : ℕ) : ℝ) * ((max 1 r : ℕ) : ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro r _ _
        have := hf0 r
        positivity
    _ = ((X / q + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range q, ((max 1 r : ℕ) : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ ((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q) := by
        apply mul_le_mul_of_nonneg_left hrange
        positivity

/-- Split refinement of `ap_inv_sum_le`: the first class element
    (below q) separated from the q-spaced tail:
    `∑_{j ≤ n, j ≡ r (q)} 1/j ≤ 1/max(1, r % q) + (1 + log n)/q`. -/
theorem ap_inv_sum_split (q n r : ℕ) (hq : 0 < q) (hn : 1 ≤ n) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => j % q = r % q), ((j : ℝ))⁻¹
      ≤ ((max 1 (r % q) : ℕ) : ℝ)⁻¹ + (1 + Real.log n) / q := by
  set S := (Finset.Icc 1 n).filter (fun j => j % q = r % q) with hS
  set g : ℕ → ℝ := fun i =>
    if i = 0 then ((max 1 (r % q) : ℕ) : ℝ)⁻¹ else ((q : ℝ) * i)⁻¹ with hg
  have hg0 : ∀ i, 0 ≤ g i := by
    intro i
    rw [hg]
    dsimp only
    split <;> positivity
  have hdom : ∀ j ∈ S, ((j : ℝ))⁻¹ ≤ g (j / q) := by
    intro j hj
    rw [hS] at hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    rw [hg]
    dsimp only
    split
    · rename_i hj0
      have hjlt : j < q := Nat.lt_of_div_eq_zero hq hj0
      have hjeq : j = r % q := by
        have h2 := hj.2
        have h3 := Nat.mod_eq_of_lt hjlt
        omega
      have hjge : (max 1 (r % q) : ℕ) ≤ j := by omega
      have hmpos : (0 : ℝ) < ((max 1 (r % q) : ℕ) : ℝ) := by
        have h4 : (1 : ℕ) ≤ max 1 (r % q) := le_max_left _ _
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h4
      have hjge' : ((max 1 (r % q) : ℕ) : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast hjge
      have hres := one_div_le_one_div_of_le hmpos hjge'
      simpa [one_div] using hres
    · have hle : (q * (j / q) : ℕ) ≤ j := Nat.mul_div_le j q
      have hipos : 0 < j / q := Nat.pos_of_ne_zero (by assumption)
      have hqi : (0 : ℝ) < ((q * (j / q) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hq hipos
      calc ((j : ℝ))⁻¹ ≤ (((q * (j / q) : ℕ) : ℝ))⁻¹ := by
            gcongr
        _ = ((q : ℝ) * (j / q : ℕ))⁻¹ := by push_cast; ring_nf
  have hinj : ∀ i ∈ S, ∀ j ∈ S, i / q = j / q → i = j := by
    intro i hi j hj hij
    rw [hS] at hi hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi hj
    have h1 := Nat.div_add_mod i q
    have h2 := Nat.div_add_mod j q
    rw [hij] at h1
    omega
  have hsub : S.image (· / q) ⊆ Finset.range (n / q + 1) := by
    intro i hi
    simp only [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [hS] at hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    have : j / q ≤ n / q := Nat.div_le_div_right hj.1.2
    omega
  have step4 : ∑ i ∈ Finset.range (n / q + 1), g i
      ≤ ((max 1 (r % q) : ℕ) : ℝ)⁻¹ + (1 + Real.log n) / q := by
    rw [Finset.sum_range_succ']
    have hpeel : g 0 = ((max 1 (r % q) : ℕ) : ℝ)⁻¹ := by simp [hg]
    rw [hpeel]
    have hterm : ∀ i : ℕ, g (i + 1) = ((q : ℝ))⁻¹ * ((i : ℝ) + 1)⁻¹ := by
      intro i
      rw [hg]
      dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero i)]
      rw [mul_inv]
      congr 1
      push_cast
      ring
    have hIcc : ∑ i ∈ Finset.range (n / q), ((i : ℝ) + 1)⁻¹
        = ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ))⁻¹ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      push_cast
      ring
    have hsum : ∑ i ∈ Finset.range (n / q), g (i + 1)
        ≤ ((q : ℝ))⁻¹ * (1 + Real.log n) := by
      calc ∑ i ∈ Finset.range (n / q), g (i + 1)
          = ((q : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / q), ((i : ℝ) + 1)⁻¹ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => hterm i)
        _ = ((q : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ))⁻¹ := by
            rw [hIcc]
        _ ≤ ((q : ℝ))⁻¹ * (1 + Real.log n) := by
            apply mul_le_mul_of_nonneg_left
              (harmonic_Icc_le (n / q) n (Nat.div_le_self n q) hn)
            positivity
    have heq : ((q : ℝ))⁻¹ * (1 + Real.log n) = (1 + Real.log n) / q := by
      rw [div_eq_mul_inv]; ring
    linarith [hsum]
  calc ∑ j ∈ S, ((j : ℝ))⁻¹
      ≤ ∑ j ∈ S, g (j / q) := Finset.sum_le_sum hdom
    _ = ∑ i ∈ S.image (· / q), g i := (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ Finset.range (n / q + 1), g i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hg0 i)
    _ ≤ ((max 1 (r % q) : ℕ) : ℝ)⁻¹ + (1 + Real.log n) / q := step4

/-- Congruence pin for case (iii): `2n + j ≡ 0 (mod q)` iff
    `j ≡ (q−2)·n (mod q)` (for `2 ≤ q`), via the ZMod bridge. -/
theorem case3_class_eq (q n : ℕ) (hq : 2 ≤ q) (j : ℕ) :
    (2 * n + j) % q = 0 ↔ j % q = ((q - 2) * n) % q := by
  have hqz : NeZero q := ⟨by omega⟩
  have h1 : ((2 * n + j) % q = 0) ↔ ((2 * n + j : ℕ) : ZMod q) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero.symm
  have h2 : (j % q = ((q - 2) * n) % q)
      ↔ ((j : ℕ) : ZMod q) = (((q - 2) * n : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff' j ((q - 2) * n) q).symm
  rw [h1, h2]
  have hsub : (((q - 2 : ℕ)) : ZMod q) = - 2 := by
    have hcast : ((q - 2 : ℕ) : ZMod q) = (q : ZMod q) - ((2 : ℕ) : ZMod q) := by
      rw [← Nat.cast_sub hq]
    have htwo : ((2 : ℕ) : ZMod q) = (2 : ZMod q) := by norm_cast
    rw [hcast, ZMod.natCast_self, zero_sub, htwo]
  constructor
  · intro h
    push_cast
    push_cast at h
    rw [hsub]
    linear_combination h
  · intro h
    push_cast
    push_cast at h
    rw [hsub] at h
    linear_combination h

/-- **Case (iii) assembled** — the opposite-sign near-diagonal class
    `m + n ≡ 0 (mod q)`, `m = n + j`, `1 ≤ j ≤ n`: the Λ-assembly runs
    the first class element through the j₀-cycling engine
    (`cycle_inv_sum_le`, c = q − 2 coprime to q for odd q) and the
    tail through the split AP-harmonic bound (`ap_inv_sum_split`). -/
theorem opp_sign_near_pairs_le (q X : ℕ) (T : ℝ) (hq : 3 ≤ q)
    (hc : Nat.Coprime (q - 2) q) (hX : 1 ≤ X) (hT : 0 ≤ T) :
    ∑ n ∈ Finset.Icc 1 X,
      ∑ j ∈ (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0),
        Λ (n + j) * Λ n * (Real.sqrt ((n : ℝ) * (n + j)))⁻¹
          * min T (2 / Real.log ((n + j : ℝ) / n))
      ≤ 4 * Real.log (2 * X)
          * (Real.log X * (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))
             + (1 + Real.log X) * ((Real.log 4 + 4) * X) / q) := by
  have hq0 : 0 < q := by omega
  have hlog2X : (0 : ℝ) ≤ Real.log (2 * X) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    push_cast
    linarith
  have hlogX : (0 : ℝ) ≤ Real.log X :=
    Real.log_nonneg (by exact_mod_cast hX)
  -- step 1: per (n, j): dominate by 4·log(2X)·Λ(n)/j
  have hstep1 : ∀ n ∈ Finset.Icc 1 X,
      ∀ j ∈ (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0),
      Λ (n + j) * Λ n * (Real.sqrt ((n : ℝ) * (n + j)))⁻¹
          * min T (2 / Real.log ((n + j : ℝ) / n))
        ≤ 4 * Real.log (2 * X) * Λ n * ((j : ℝ))⁻¹ := by
    intro n hn j hj
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    have hn1 : 1 ≤ n := hn.1
    have hnX : n ≤ X := hn.2
    have hj1 : 1 ≤ j := hj.1.1
    have hjn : j ≤ n := hj.1.2
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hΛnj : Λ (n + j) ≤ Real.log (2 * X) := by
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hnj0 : (0 : ℝ) < ((n + j : ℕ) : ℝ) := by
        push_cast
        linarith
      have hle : ((n + j : ℕ) : ℝ) ≤ 2 * X := by
        push_cast
        have hxr : (n : ℝ) ≤ X := by exact_mod_cast hnX
        have hjr : (j : ℝ) ≤ n := by exact_mod_cast hjn
        linarith
      calc Λ (n + j) ≤ Real.log ((n + j : ℕ) : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (2 * X) := Real.log_le_log hnj0 hle
    have hsqrt : (Real.sqrt ((n : ℝ) * (n + j)))⁻¹ ≤ ((n : ℝ))⁻¹ := by
      have h1 : (n : ℝ) ≤ Real.sqrt ((n : ℝ) * (n + j)) := by
        have hnn : (n : ℝ) * n ≤ (n : ℝ) * (n + j) := by
          push_cast
          nlinarith
        have hs := Real.sqrt_le_sqrt hnn
        rwa [Real.sqrt_mul_self hnpos.le] at hs
      have hres := one_div_le_one_div_of_le hnpos h1
      simpa [one_div] using hres
    have hmin := near_diag_weight_le n j T hj1 hjn
    have hΛn : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
    have hΛnj0 : (0 : ℝ) ≤ Λ (n + j) := vonMangoldt_nonneg
    have hlogpos : (0 : ℝ) < Real.log ((n + j : ℝ) / n) := by
      apply Real.log_pos
      rw [lt_div_iff₀ hnpos]
      push_cast
      linarith
    have hminpos : (0 : ℝ) ≤ min T (2 / Real.log ((n + j : ℝ) / n)) :=
      le_min hT (by positivity)
    calc Λ (n + j) * Λ n * (Real.sqrt ((n : ℝ) * (n + j)))⁻¹
          * min T (2 / Real.log ((n + j : ℝ) / n))
        ≤ Real.log (2 * X) * Λ n * ((n : ℝ))⁻¹ * (4 * n / j) := by
          apply mul_le_mul
          · apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right hΛnj hΛn
            · exact hsqrt
            · positivity
            · positivity
          · exact hmin
          · exact hminpos
          · positivity
      _ = 4 * Real.log (2 * X) * Λ n * ((j : ℝ))⁻¹ := by
          field_simp
  -- steg 2: den inre j-summan via splitlemmat
  have hstep2 : ∀ n ∈ Finset.Icc 1 X,
      ∑ j ∈ (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0),
        ((j : ℝ))⁻¹
        ≤ ((max 1 (((q - 2) * n) % q) : ℕ) : ℝ)⁻¹
          + (1 + Real.log X) / q := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hfe : (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0)
        = (Finset.Icc 1 n).filter
            (fun j => j % q = ((q - 2) * n) % q) := by
      apply Finset.filter_congr
      intro j _
      exact case3_class_eq q n (by omega) j
    rw [hfe]
    have h1 := ap_inv_sum_split q n ((q - 2) * n) hq0 hn.1
    have h2 : (1 + Real.log n) / q ≤ (1 + Real.log X) / q := by
      apply div_le_div_of_nonneg_right ?_ (by positivity)
      have : Real.log n ≤ Real.log X := by
        apply Real.log_le_log (by exact_mod_cast hn.1)
        exact_mod_cast hn.2
      linarith
    calc ∑ j ∈ (Finset.Icc 1 n).filter
          (fun j => j % q = ((q - 2) * n) % q), ((j : ℝ))⁻¹
        ≤ ((max 1 (((q - 2) * n) % q) : ℕ) : ℝ)⁻¹
            + (1 + Real.log n) / q := h1
      _ ≤ ((max 1 (((q - 2) * n) % q) : ℕ) : ℝ)⁻¹
            + (1 + Real.log X) / q := by linarith
  -- steg 3: slutmontering
  have hΛle : ∀ n ∈ Finset.Icc 1 X, Λ n ≤ Real.log X := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    calc Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log X := by
          apply Real.log_le_log (by exact_mod_cast hn.1)
          exact_mod_cast hn.2
  calc ∑ n ∈ Finset.Icc 1 X,
        ∑ j ∈ (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0),
          Λ (n + j) * Λ n * (Real.sqrt ((n : ℝ) * (n + j)))⁻¹
            * min T (2 / Real.log ((n + j : ℝ) / n))
      ≤ ∑ n ∈ Finset.Icc 1 X,
          ∑ j ∈ (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0),
            4 * Real.log (2 * X) * Λ n * ((j : ℝ))⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        apply Finset.sum_le_sum
        intro j hj
        exact hstep1 n hn j hj
    _ = ∑ n ∈ Finset.Icc 1 X, 4 * Real.log (2 * X) * Λ n
          * ∑ j ∈ (Finset.Icc 1 n).filter
              (fun j => (2 * n + j) % q = 0), ((j : ℝ))⁻¹ := by
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.mul_sum]
    _ ≤ ∑ n ∈ Finset.Icc 1 X, 4 * Real.log (2 * X) * Λ n
          * (((max 1 (((q - 2) * n) % q) : ℕ) : ℝ)⁻¹
             + (1 + Real.log X) / q) := by
        apply Finset.sum_le_sum
        intro n hn
        apply mul_le_mul_of_nonneg_left (hstep2 n hn)
        have := vonMangoldt_nonneg (n := n)
        positivity
    _ = 4 * Real.log (2 * X)
          * (∑ n ∈ Finset.Icc 1 X,
               Λ n * ((max 1 (((q - 2) * n) % q) : ℕ) : ℝ)⁻¹
             + (1 + Real.log X) / q * ∑ n ∈ Finset.Icc 1 X, Λ n) := by
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
    _ ≤ 4 * Real.log (2 * X)
          * (Real.log X * (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))
             + (1 + Real.log X) * ((Real.log 4 + 4) * X) / q) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hA : ∑ n ∈ Finset.Icc 1 X,
            Λ n * ((max 1 (((q - 2) * n) % q) : ℕ) : ℝ)⁻¹
            ≤ Real.log X * (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q)) := by
          calc ∑ n ∈ Finset.Icc 1 X,
              Λ n * ((max 1 (((q - 2) * n) % q) : ℕ) : ℝ)⁻¹
              ≤ ∑ n ∈ Finset.Icc 1 X,
                  Real.log X * ((max 1 (((q - 2) * n) % q) : ℕ) : ℝ)⁻¹ := by
                apply Finset.sum_le_sum
                intro n hn
                apply mul_le_mul_of_nonneg_right (hΛle n hn) (by positivity)
            _ = Real.log X * ∑ n ∈ Finset.Icc 1 X,
                  ((max 1 (((q - 2) * n) % q) : ℕ) : ℝ)⁻¹ := by
                rw [Finset.mul_sum]
            _ ≤ Real.log X * (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q)) := by
                apply mul_le_mul_of_nonneg_left ?_ hlogX
                exact cycle_inv_sum_le q X (q - 2) hq0 hc hX
        have hB : (1 + Real.log X) / q * ∑ n ∈ Finset.Icc 1 X, Λ n
            ≤ (1 + Real.log X) * ((Real.log 4 + 4) * X) / q := by
          have hpsi := sum_vonMangoldt_le X
          have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
          calc (1 + Real.log X) / q * ∑ n ∈ Finset.Icc 1 X, Λ n
              ≤ (1 + Real.log X) / q * ((Real.log 4 + 4) * X) := by
                apply mul_le_mul_of_nonneg_left hpsi
                positivity
            _ = (1 + Real.log X) * ((Real.log 4 + 4) * X) / q := by
                ring
        linarith

/-- Fiber-partition engine for an arbitrary residue choice `a`: if every
    residue fiber of `m ↦ a m % q` over `[1, X]` has at most `X/q + 1`
    elements, then
    `∑_{m ≤ X} 1/max(1, a m % q) ≤ (X/q + 1)(2 + log q)`.
    Generalizes `cycle_inv_sum_le` (whose fiber bound came from
    coprimality) to a hypothesized fiber bound. -/
theorem choice_inv_sum_le (q X : ℕ) (hq : 0 < q) (hX : 1 ≤ X)
    (a : ℕ → ℕ)
    (hfib : ∀ v : ℕ, v < q →
      ((Finset.Icc 1 X).filter (fun m => a m % q = v)).card ≤ X / q + 1) :
    ∑ m ∈ Finset.Icc 1 X, ((max 1 (a m % q) : ℕ) : ℝ)⁻¹
      ≤ ((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q) := by
  have hlogq : (0 : ℝ) ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast hq)
  have hf0 : ∀ r : ℕ, (0 : ℝ) ≤ ((max 1 r : ℕ) : ℝ)⁻¹ := by
    intro r; positivity
  -- fiberpartition
  rw [Finset.sum_comp (fun r : ℕ => ((max 1 r : ℕ) : ℝ)⁻¹)
    (fun m => a m % q)]
  -- bilden ligger i range q
  have hsub : (Finset.Icc 1 X).image (fun m => a m % q)
      ⊆ Finset.range q := by
    intro r hr
    simp only [Finset.mem_image] at hr
    obtain ⟨m, _, rfl⟩ := hr
    simp only [Finset.mem_range]
    exact Nat.mod_lt _ hq
  -- range-summan av f
  have hrange : ∑ r ∈ Finset.range q, ((max 1 r : ℕ) : ℝ)⁻¹
      ≤ 2 + Real.log q := by
    obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hpeel : ((max 1 0 : ℕ) : ℝ)⁻¹ = 1 := by norm_num
    rw [hpeel]
    have hterm : ∀ i : ℕ, ((max 1 (i + 1) : ℕ) : ℝ)⁻¹ = ((i : ℝ) + 1)⁻¹ := by
      intro i
      have : max 1 (i + 1) = i + 1 := by omega
      rw [this]
      push_cast
      ring_nf
    have hIcc : ∑ i ∈ Finset.range Q, ((i : ℝ) + 1)⁻¹
        = ∑ k ∈ Finset.Icc 1 Q, ((k : ℝ))⁻¹ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      push_cast
      ring
    have hharm : ∑ k ∈ Finset.Icc 1 Q, ((k : ℝ))⁻¹
        ≤ 1 + Real.log (Q + 1) := by
      calc ∑ k ∈ Finset.Icc 1 Q, ((k : ℝ))⁻¹
          ≤ 1 + Real.log ((max 1 Q : ℕ) : ℝ) :=
            harmonic_Icc_le Q (max 1 Q) (le_max_right 1 Q) (le_max_left 1 Q)
        _ ≤ 1 + Real.log (Q + 1) := by
            have h1 : ((max 1 Q : ℕ) : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : max 1 Q ≤ Q + 1)
            have := Real.log_le_log
              (show (0 : ℝ) < ((max 1 Q : ℕ) : ℝ) by
                exact_mod_cast (by omega : 0 < max 1 Q)) h1
            push_cast at this ⊢
            linarith
    calc ∑ i ∈ Finset.range Q, ((max 1 (i + 1) : ℕ) : ℝ)⁻¹ + 1
        = ∑ i ∈ Finset.range Q, ((i : ℝ) + 1)⁻¹ + 1 := by
          rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      _ = ∑ k ∈ Finset.Icc 1 Q, ((k : ℝ))⁻¹ + 1 := by rw [hIcc]
      _ ≤ (1 + Real.log (Q + 1)) + 1 := by linarith [hharm]
      _ = 2 + Real.log (Q + 1) := by ring
      _ = 2 + Real.log ((Q + 1 : ℕ) : ℝ) := by push_cast; ring_nf
  -- montera
  calc ∑ r ∈ (Finset.Icc 1 X).image (fun m => a m % q),
        ({m ∈ Finset.Icc 1 X | a m % q = r}).card
          • ((max 1 r : ℕ) : ℝ)⁻¹
      ≤ ∑ r ∈ (Finset.Icc 1 X).image (fun m => a m % q),
          ((X / q + 1 : ℕ) : ℝ) * ((max 1 r : ℕ) : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro r hr
        rw [nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hf0 r)
        have hrq : r < q := by
          have h := hsub hr
          simpa using h
        exact_mod_cast hfib r hrq
    _ ≤ ∑ r ∈ Finset.range q, ((X / q + 1 : ℕ) : ℝ) * ((max 1 r : ℕ) : ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro r _ _
        have := hf0 r
        positivity
    _ = ((X / q + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range q, ((max 1 r : ℕ) : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ ((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q) := by
        apply mul_le_mul_of_nonneg_left hrange
        positivity

/-- **Case (iv), sharp** (referee B critical repair, machine side):
    same-sign classes `mn ≡ ±1 (mod q)`, replacing the crude
    `same_sign_pairs_sum_le` whose `+1`-term loses a power of `q`.
    Under the fiber hypothesis on the residue choice `a` (each fiber of
    `m ↦ a m % q` in `[1, X]` has ≤ `X/q + 1` elements), the double sum
    satisfies
    `≤ (log X)²(2√X/q)(2√X + 1)
       + (log X)²·√(1 + log X)·√((X/q + 1)(2 + log q))`
    — no standalone √X-term: the first term carries `1/q`, the second is
    polylog · √(X/q + 1).

    Deviation from the drafted target: the drafted second factor was
    `log X · √(log X · (1 + log X))`; Cauchy–Schwarz on
    `∑ Λ(m)²/m ≤ (log X)²(1 + log X)` actually delivers
    `(log X)² √(1 + log X)` (the draft's algebra dropped half a power of
    `log X`, and its form is not derivable for small `X`). -/
theorem same_sign_pairs_sum_le_sharp (q X : ℕ) (hq : 0 < q) (hX : 1 ≤ X)
    (a : ℕ → ℕ)
    (hfib : ∀ v : ℕ, v < q →
      ((Finset.Icc 1 X).filter (fun m => a m % q = v)).card ≤ X / q + 1) :
    ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
            Λ n * (Real.sqrt n)⁻¹
      ≤ Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1)
        + Real.log X ^ 2 * Real.sqrt (1 + Real.log X)
            * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q)) := by
  have hlogX : (0 : ℝ) ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hΛle : ∀ m ∈ Finset.Icc 1 X, Λ m ≤ Real.log X := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    calc Λ m ≤ Real.log m := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log X :=
          Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)
  -- inner sum via the lower-bounded AP engine, n₀ = max 1 (a m % q)
  have hinner : ∀ m ∈ Finset.Icc 1 X,
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
          Λ n * (Real.sqrt n)⁻¹
        ≤ Real.log X * (2 * Real.sqrt X / q
            + (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹) := by
    intro m _
    have hn₀ : 0 < max 1 (a m % q) :=
      lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    have hlb : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
        max 1 (a m % q) ≤ n := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      have h1 : n % q ≤ n := Nat.mod_le n q
      refine max_le hn.1.1 ?_
      rw [← hn.2]
      exact h1
    have hAP := ap_rsqrt_sum_le_of_lb q X (a m) (max 1 (a m % q)) hq hn₀ hlb
    have hdomL : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
        Λ n * (Real.sqrt n)⁻¹ ≤ Real.log X * (Real.sqrt n)⁻¹ := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      exact mul_le_mul_of_nonneg_right (hΛle n hn.1) (by positivity)
    calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
          Λ n * (Real.sqrt n)⁻¹
        ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
            Real.log X * (Real.sqrt n)⁻¹ := Finset.sum_le_sum hdomL
      _ = Real.log X * ∑ n ∈ (Finset.Icc 1 X).filter
            (fun n => n % q = a m % q), (Real.sqrt n)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ Real.log X * (2 * Real.sqrt X / q
            + (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hAP hlogX
  -- split av yttre summan i A-delen (2√X/q) och B-delen (r(m)^{-1/2})
  have hsplit : ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
            Λ n * (Real.sqrt n)⁻¹
      ≤ Real.log X * (2 * Real.sqrt X / q)
          * ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        + Real.log X * ∑ m ∈ Finset.Icc 1 X,
            Λ m * (Real.sqrt m)⁻¹
              * (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹ := by
    calc ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
          * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
              Λ n * (Real.sqrt n)⁻¹
        ≤ ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
            * (Real.log X * (2 * Real.sqrt X / q
                + (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹)) := by
          apply Finset.sum_le_sum
          intro m hm
          apply mul_le_mul_of_nonneg_left (hinner m hm)
          have := vonMangoldt_nonneg (n := m)
          positivity
      _ = Real.log X * (2 * Real.sqrt X / q)
            * ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
          + Real.log X * ∑ m ∈ Finset.Icc 1 X,
              Λ m * (Real.sqrt m)⁻¹
                * (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro m _
          ring
  -- A-delen: faktor ut, vonMangoldt_sum_le
  have hA : Real.log X * (2 * Real.sqrt X / q)
        * ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
      ≤ Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1) := by
    calc Real.log X * (2 * Real.sqrt X / q)
          * ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        ≤ Real.log X * (2 * Real.sqrt X / q)
            * (Real.log X * (2 * Real.sqrt X + 1)) := by
          apply mul_le_mul_of_nonneg_left (vonMangoldt_sum_le X hX)
          positivity
      _ = Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1) := by
          ring
  -- B-delen: Cauchy–Schwarz + choice_inv_sum_le
  have hB : Real.log X * ∑ m ∈ Finset.Icc 1 X,
        Λ m * (Real.sqrt m)⁻¹ * (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹
      ≤ Real.log X ^ 2 * Real.sqrt (1 + Real.log X)
          * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q)) := by
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc 1 X)
      (fun m : ℕ => Λ m * (Real.sqrt m)⁻¹)
      (fun m : ℕ => (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹)
    -- ∑ Λ(m)²/m ≤ (log X)²(1 + log X)
    have hf2 : ∑ m ∈ Finset.Icc 1 X, (Λ m * (Real.sqrt m)⁻¹) ^ 2
        ≤ Real.log X ^ 2 * (1 + Real.log X) := by
      have hdom : ∀ m ∈ Finset.Icc 1 X,
          (Λ m * (Real.sqrt m)⁻¹) ^ 2 ≤ Real.log X ^ 2 * ((m : ℝ))⁻¹ := by
        intro m hm
        have hΛ2 : Λ m ^ 2 ≤ Real.log X ^ 2 :=
          pow_le_pow_left₀ vonMangoldt_nonneg (hΛle m hm) 2
        have hsq : ((Real.sqrt m)⁻¹) ^ 2 = ((m : ℝ))⁻¹ := by
          rw [inv_pow, Real.sq_sqrt (by positivity)]
        calc (Λ m * (Real.sqrt m)⁻¹) ^ 2
            = Λ m ^ 2 * ((Real.sqrt m)⁻¹) ^ 2 := by rw [mul_pow]
          _ = Λ m ^ 2 * ((m : ℝ))⁻¹ := by rw [hsq]
          _ ≤ Real.log X ^ 2 * ((m : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hΛ2 (by positivity)
      calc ∑ m ∈ Finset.Icc 1 X, (Λ m * (Real.sqrt m)⁻¹) ^ 2
          ≤ ∑ m ∈ Finset.Icc 1 X, Real.log X ^ 2 * ((m : ℝ))⁻¹ :=
            Finset.sum_le_sum hdom
        _ = Real.log X ^ 2 * ∑ m ∈ Finset.Icc 1 X, ((m : ℝ))⁻¹ := by
            rw [Finset.mul_sum]
        _ ≤ Real.log X ^ 2 * (1 + Real.log X) := by
            apply mul_le_mul_of_nonneg_left
              (harmonic_Icc_le X X le_rfl hX)
            positivity
    -- ∑ 1/r(m) ≤ (X/q + 1)(2 + log q) via THEOREM 1
    have hg2 : ∑ m ∈ Finset.Icc 1 X,
          ((Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹) ^ 2
        ≤ ((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q) := by
      have hsq : ∀ m : ℕ,
          ((Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹) ^ 2
            = ((max 1 (a m % q) : ℕ) : ℝ)⁻¹ := by
        intro m
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      calc ∑ m ∈ Finset.Icc 1 X,
            ((Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹) ^ 2
          = ∑ m ∈ Finset.Icc 1 X, ((max 1 (a m % q) : ℕ) : ℝ)⁻¹ :=
            Finset.sum_congr rfl (fun m _ => hsq m)
        _ ≤ ((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q) :=
            choice_inv_sum_le q X hq hX a hfib
    calc Real.log X * ∑ m ∈ Finset.Icc 1 X,
          Λ m * (Real.sqrt m)⁻¹ * (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹
        ≤ Real.log X
            * (Real.sqrt (∑ m ∈ Finset.Icc 1 X, (Λ m * (Real.sqrt m)⁻¹) ^ 2)
               * Real.sqrt (∑ m ∈ Finset.Icc 1 X,
                   ((Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹) ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS hlogX
      _ ≤ Real.log X
            * (Real.sqrt (Real.log X ^ 2 * (1 + Real.log X))
               * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))) := by
          apply mul_le_mul_of_nonneg_left _ hlogX
          exact mul_le_mul (Real.sqrt_le_sqrt hf2) (Real.sqrt_le_sqrt hg2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.log X ^ 2 * Real.sqrt (1 + Real.log X)
            * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlogX]
          ring
  calc ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
            Λ n * (Real.sqrt n)⁻¹
      ≤ Real.log X * (2 * Real.sqrt X / q)
          * ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        + Real.log X * ∑ m ∈ Finset.Icc 1 X,
            Λ m * (Real.sqrt m)⁻¹
              * (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹ := hsplit
    _ ≤ Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1)
        + Real.log X ^ 2 * Real.sqrt (1 + Real.log X)
            * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q)) :=
      add_le_add hA hB

/-- **Case (iv), sharpened — the D2 repair** (`case-iv-stress.md` §D2).

    Same statement as `same_sign_pairs_sum_le_sharp`, but the second term
    is `log X·(log X + (log 4 + 4)/2)·√((X/q+1)(2+log q))` instead of
    `(log X)²·√(1 + log X)·√((X/q+1)(2+log q))`: the spurious factor
    `√(1 + log X)` is gone, so the certified rate matches the article's
    prose `(log X)²·((X/q+1)(2+log q))^{1/2}` up to the explicit additive
    `(log 4 + 4)/2 = 2.693…` inside the second factor.

    The only change in the proof is the Cauchy–Schwarz input: instead of
    `Λ(m)² ≤ (log X)²` plus `∑_{m ≤ X} 1/m ≤ 1 + log X` (which wastes a
    factor `log X`), we use `Λ(m)² ≤ log X · Λ(m)` plus the
    Mertens–Chebyshev bound `∑_{m ≤ X} Λ(m)/m ≤ log X + (log 4 + 4)`
    (`vonMangoldt_sq_div_self_sum_le`), and then
    `√(a(a+c)) ≤ a + c/2`.

    `same_sign_pairs_sum_le_sharp` is retained verbatim: for very small
    `X` (`log X ≲ 2.83`, i.e. `X ≲ 17`) its bound is the numerically
    smaller one; from `X ≈ 20` on this one wins, by a factor
    `→ √(1 + log X)`. -/
theorem same_sign_pairs_sum_le_sharper (q X : ℕ) (hq : 0 < q) (hX : 1 ≤ X)
    (a : ℕ → ℕ)
    (hfib : ∀ v : ℕ, v < q →
      ((Finset.Icc 1 X).filter (fun m => a m % q = v)).card ≤ X / q + 1) :
    ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
            Λ n * (Real.sqrt n)⁻¹
      ≤ Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1)
        + Real.log X * (Real.log X + (Real.log 4 + 4) / 2)
            * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q)) := by
  have hlogX : (0 : ℝ) ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hΛle : ∀ m ∈ Finset.Icc 1 X, Λ m ≤ Real.log X := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    calc Λ m ≤ Real.log m := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log X :=
          Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)
  -- inner sum via the lower-bounded AP engine, n₀ = max 1 (a m % q)
  have hinner : ∀ m ∈ Finset.Icc 1 X,
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
          Λ n * (Real.sqrt n)⁻¹
        ≤ Real.log X * (2 * Real.sqrt X / q
            + (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹) := by
    intro m _
    have hn₀ : 0 < max 1 (a m % q) :=
      lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    have hlb : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
        max 1 (a m % q) ≤ n := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      have h1 : n % q ≤ n := Nat.mod_le n q
      refine max_le hn.1.1 ?_
      rw [← hn.2]
      exact h1
    have hAP := ap_rsqrt_sum_le_of_lb q X (a m) (max 1 (a m % q)) hq hn₀ hlb
    have hdomL : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
        Λ n * (Real.sqrt n)⁻¹ ≤ Real.log X * (Real.sqrt n)⁻¹ := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      exact mul_le_mul_of_nonneg_right (hΛle n hn.1) (by positivity)
    calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
          Λ n * (Real.sqrt n)⁻¹
        ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
            Real.log X * (Real.sqrt n)⁻¹ := Finset.sum_le_sum hdomL
      _ = Real.log X * ∑ n ∈ (Finset.Icc 1 X).filter
            (fun n => n % q = a m % q), (Real.sqrt n)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ Real.log X * (2 * Real.sqrt X / q
            + (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hAP hlogX
  -- split of the outer sum into the A-part (2√X/q) and the B-part r(m)^{-1/2}
  have hsplit : ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
            Λ n * (Real.sqrt n)⁻¹
      ≤ Real.log X * (2 * Real.sqrt X / q)
          * ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        + Real.log X * ∑ m ∈ Finset.Icc 1 X,
            Λ m * (Real.sqrt m)⁻¹
              * (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹ := by
    calc ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
          * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
              Λ n * (Real.sqrt n)⁻¹
        ≤ ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
            * (Real.log X * (2 * Real.sqrt X / q
                + (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹)) := by
          apply Finset.sum_le_sum
          intro m hm
          apply mul_le_mul_of_nonneg_left (hinner m hm)
          have := vonMangoldt_nonneg (n := m)
          positivity
      _ = Real.log X * (2 * Real.sqrt X / q)
            * ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
          + Real.log X * ∑ m ∈ Finset.Icc 1 X,
              Λ m * (Real.sqrt m)⁻¹
                * (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro m _
          ring
  -- A-part: unchanged
  have hA : Real.log X * (2 * Real.sqrt X / q)
        * ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
      ≤ Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1) := by
    calc Real.log X * (2 * Real.sqrt X / q)
          * ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        ≤ Real.log X * (2 * Real.sqrt X / q)
            * (Real.log X * (2 * Real.sqrt X + 1)) := by
          apply mul_le_mul_of_nonneg_left (vonMangoldt_sum_le X hX)
          positivity
      _ = Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1) := by
          ring
  -- B-part: Cauchy–Schwarz with the SHARP Λ²-sum
  have hB : Real.log X * ∑ m ∈ Finset.Icc 1 X,
        Λ m * (Real.sqrt m)⁻¹ * (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹
      ≤ Real.log X * (Real.log X + (Real.log 4 + 4) / 2)
          * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q)) := by
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc 1 X)
      (fun m : ℕ => Λ m * (Real.sqrt m)⁻¹)
      (fun m : ℕ => (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹)
    -- ∑ Λ(m)²/m ≤ log X (log X + (log 4 + 4))   ← the D2 ingredient
    have hf2 : ∑ m ∈ Finset.Icc 1 X, (Λ m * (Real.sqrt m)⁻¹) ^ 2
        ≤ Real.log X * (Real.log X + (Real.log 4 + 4)) := by
      have hEq : ∀ m ∈ Finset.Icc 1 X,
          (Λ m * (Real.sqrt m)⁻¹) ^ 2 = Λ m ^ 2 / m := by
        intro m _
        rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
      rw [Finset.sum_congr rfl hEq]
      exact vonMangoldt_sq_div_self_sum_le X hX
    -- ∑ 1/r(m) ≤ (X/q + 1)(2 + log q)
    have hg2 : ∑ m ∈ Finset.Icc 1 X,
          ((Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹) ^ 2
        ≤ ((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q) := by
      have hsq : ∀ m : ℕ,
          ((Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹) ^ 2
            = ((max 1 (a m % q) : ℕ) : ℝ)⁻¹ := by
        intro m
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      calc ∑ m ∈ Finset.Icc 1 X,
            ((Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹) ^ 2
          = ∑ m ∈ Finset.Icc 1 X, ((max 1 (a m % q) : ℕ) : ℝ)⁻¹ :=
            Finset.sum_congr rfl (fun m _ => hsq m)
        _ ≤ ((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q) :=
            choice_inv_sum_le q X hq hX a hfib
    -- √(a(a + c)) ≤ a + c/2
    have hc : (0 : ℝ) < Real.log 4 + 4 := by
      have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
      linarith
    have hroot : Real.sqrt (Real.log X * (Real.log X + (Real.log 4 + 4)))
        ≤ Real.log X + (Real.log 4 + 4) / 2 := by
      calc Real.sqrt (Real.log X * (Real.log X + (Real.log 4 + 4)))
          ≤ Real.sqrt ((Real.log X + (Real.log 4 + 4) / 2) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith
        _ = Real.log X + (Real.log 4 + 4) / 2 :=
            Real.sqrt_sq (by linarith)
    calc Real.log X * ∑ m ∈ Finset.Icc 1 X,
          Λ m * (Real.sqrt m)⁻¹ * (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹
        ≤ Real.log X
            * (Real.sqrt (∑ m ∈ Finset.Icc 1 X, (Λ m * (Real.sqrt m)⁻¹) ^ 2)
               * Real.sqrt (∑ m ∈ Finset.Icc 1 X,
                   ((Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹) ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS hlogX
      _ ≤ Real.log X
            * (Real.sqrt (Real.log X * (Real.log X + (Real.log 4 + 4)))
               * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))) := by
          apply mul_le_mul_of_nonneg_left _ hlogX
          exact mul_le_mul (Real.sqrt_le_sqrt hf2) (Real.sqrt_le_sqrt hg2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ Real.log X
            * ((Real.log X + (Real.log 4 + 4) / 2)
               * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))) := by
          apply mul_le_mul_of_nonneg_left _ hlogX
          exact mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
      _ = Real.log X * (Real.log X + (Real.log 4 + 4) / 2)
            * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q)) := by
          ring
  calc ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
            Λ n * (Real.sqrt n)⁻¹
      ≤ Real.log X * (2 * Real.sqrt X / q)
          * ∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
        + Real.log X * ∑ m ∈ Finset.Icc 1 X,
            Λ m * (Real.sqrt m)⁻¹
              * (Real.sqrt ((max 1 (a m % q) : ℕ) : ℝ))⁻¹ := hsplit
    _ ≤ Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1)
        + Real.log X * (Real.log X + (Real.log 4 + 4) / 2)
            * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q)) :=
      add_le_add hA hB

/-- Discharge of the fiber hypothesis for class-type choice
    functions: if every fiber of `m ↦ a m % q` lies in a single
    residue class `b v mod q` (as for `a(m) = ±m̄`, where
    `a m % q = v ⟺ m ≡ ±v̄`), then each fiber has at most `X/q + 1`
    elements — the `hfib` input of `choice_inv_sum_le` and
    `same_sign_pairs_sum_le_sharp`. -/
theorem fib_of_class_choice (q X : ℕ) (hq : 0 < q) (a b : ℕ → ℕ)
    (h : ∀ m ∈ Finset.Icc 1 X, ∀ v : ℕ, a m % q = v → m % q = b v % q) :
    ∀ v : ℕ, v < q →
      ((Finset.Icc 1 X).filter (fun m => a m % q = v)).card ≤ X / q + 1 := by
  intro v _
  have hsub : (Finset.Icc 1 X).filter (fun m => a m % q = v)
      ⊆ (Finset.Icc 1 X).filter (fun m => m % q = b v % q) := by
    intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, h m hm.1 v hm.2⟩
  calc ((Finset.Icc 1 X).filter (fun m => a m % q = v)).card
      ≤ ((Finset.Icc 1 X).filter (fun m => m % q = b v % q)).card :=
        Finset.card_le_card hsub
    _ ≤ X / q + 1 := ZetaGap.ap_count_le q X (b v % q) hq

/-- **Lemma 4.4, collected**: three of the four congruence classes —
    far pairs (i, sharp), near pairs (ii, with Chebyshev), same-sign
    (iv) — in one display. Case (iii) is now ALSO fully assembled,
    as the standalone `opp_sign_near_pairs_le` (its weight shape
    differs: the min(T, ·)-window appears explicitly). Together the
    four theorems machine-prove Lemma 4.4's engines (per-class
    instantiations as in the sharp edition's docstring). NOTE: this total
    collects the CRUDE case (iv) (`same_sign_pairs_sum_le`, which
    loses a power of `q` in its `+1`-term); the article's endgame uses
    the sharp collection `lemma44_total_sharp` below. -/
theorem lemma44_total (q X : ℕ) (hq : 0 < q) (hX : 1 ≤ X)
    (a : ℕ → ℕ) (ha : ∀ m, 0 < a m) :
    (∑ n ∈ Finset.Icc 1 X,
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
          Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹))
      + (∑ n ∈ Finset.Icc 1 X,
          Λ n * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ) * q)⁻¹)
      + (∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
          * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
              Λ n * (Real.sqrt n)⁻¹)
      ≤ Real.log X ^ 2 * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)
            * (2 * Real.sqrt X + 1)
        + (Real.log 4 + 4) * X * (1 + Real.log X) / q
        + Real.log X ^ 2 * (2 * Real.sqrt X / q + 1) * (2 * Real.sqrt X + 1) :=
  add_le_add
    (add_le_add (far_pairs_sum_le_sharp q X hq hX)
      (near_pairs_bound q X hq hX))
    (same_sign_pairs_sum_le q X hq hX a ha)

/-- **Lemma 4.4, collected — sharp edition**: the four congruence-class
    engines in one display, with the SHARP case (iv). (One same-sign
    instantiation is shown; the ±-classes and case (iii)'s far pairs
    are further instantiations of the arbitrary-`a` engine, and
    case (ii) is machine-proved at engine level — the machinery covers
    all of Lemma 4.4, this display shows one assembled instance.) Sums the
    per-case bounds
    `far_pairs_sum_le_sharp` (i, sharp), `near_pairs_bound` (ii),
    `opp_sign_near_pairs_le` (iii, with its explicit min(T, ·)-window
    weight), and `same_sign_pairs_sum_le_sharp` (iv, sharp: the
    `q^{-1/2}`-type term, no standalone √X-term). The fiber hypothesis
    `hfib` on the residue choice `a` is discharged for class-type
    choices (e.g. `a(m) = ±m̄`) by `fib_of_class_choice`. This sharp
    collection — not the crude `lemma44_total`, whose case (iv) loses
    a power of `q` — is what the article's endgame restatement
    (repository: experiment-height-axis/, 23 Aug) uses. -/
theorem lemma44_total_sharp (q X : ℕ) (T : ℝ) (hq : 3 ≤ q)
    (hc : Nat.Coprime (q - 2) q) (hX : 1 ≤ X) (hT : 0 ≤ T)
    (a : ℕ → ℕ)
    (hfib : ∀ v : ℕ, v < q →
      ((Finset.Icc 1 X).filter (fun m => a m % q = v)).card ≤ X / q + 1) :
    (∑ n ∈ Finset.Icc 1 X,
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m % q = n % q ∧ 2 * n ≤ m),
          Λ m * Λ n * ((Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹))
      + (∑ n ∈ Finset.Icc 1 X,
          Λ n * ∑ k ∈ Finset.Icc 1 (n / q), ((k : ℝ) * q)⁻¹)
      + (∑ n ∈ Finset.Icc 1 X,
          ∑ j ∈ (Finset.Icc 1 n).filter (fun j => (2 * n + j) % q = 0),
            Λ (n + j) * Λ n * (Real.sqrt ((n : ℝ) * (n + j)))⁻¹
              * min T (2 / Real.log ((n + j : ℝ) / n)))
      + (∑ m ∈ Finset.Icc 1 X, Λ m * (Real.sqrt m)⁻¹
          * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a m % q),
              Λ n * (Real.sqrt n)⁻¹)
      ≤ Real.log X ^ 2 * (2 * Real.sqrt X / q + (Real.sqrt (q + 1))⁻¹)
            * (2 * Real.sqrt X + 1)
        + (Real.log 4 + 4) * X * (1 + Real.log X) / q
        + 4 * Real.log (2 * X)
            * (Real.log X * (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))
               + (1 + Real.log X) * ((Real.log 4 + 4) * X) / q)
        + (Real.log X ^ 2 * (2 * Real.sqrt X / q) * (2 * Real.sqrt X + 1)
            + Real.log X ^ 2 * Real.sqrt (1 + Real.log X)
                * Real.sqrt (((X / q + 1 : ℕ) : ℝ) * (2 + Real.log q))) := by
  have hq0 : 0 < q := by omega
  exact add_le_add
    (add_le_add
      (add_le_add (far_pairs_sum_le_sharp q X hq0 hX)
        (near_pairs_bound q X hq0 hX))
      (opp_sign_near_pairs_le q X T hq hc hX hT))
    (same_sign_pairs_sum_le_sharp q X hq0 hX a hfib)

end ZetaGap
