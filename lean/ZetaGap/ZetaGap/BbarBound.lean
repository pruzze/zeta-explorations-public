/-
  ZetaGap/BbarBound.lean

  **Lemma F(iii)–(iv)** — the (R2) majorant bound (`latex/family-theorem.tex`
  Appendix B.2/B.3; plan node W4/R2): from the machine-proved decoupling
  identity of `DecouplingLemma.lean` and the Chebyshev–Mertens layer of
  `Lemma44.lean`, the family-averaged prime density admits a `τ`-uniform
  RMS majorant, culminating in the article's

      B̄(τ)² := avg_χ ν_χ(τ)²  ≤  (0.478·l)²  ≤  0.229·l²   on |τ| ≤ 2T.

  Contents:

  * `coeff_normSq`     : `‖Λ(n)·n^{−1/2−iτ}‖² = Λ(n)²/n` — the diagonal
      weight of Lemma F is `τ`-free.
  * `sum_S_normSq_le` / `avg_S_normSq_le` : **Lemma F(iii)**,
      `avg_χ |S_χ(τ)|² ≤ (1 + 1/(q−2))·log X·(log X + log 4 + 4)`,
      uniformly in `τ` (the article's `L(L+2)` carries Lemma44's explicit
      Chebyshev cushion `log 4 + 4 = 5.386…` in place of the sharp `2`;
      only the `O(L)` differs and it is absorbed by the threshold below).
  * `sum_sq_le_of_rms_close` : the finite-family Minkowski/RMS step —
      Cauchy–Schwarz turns the cross term `∑|P|` into `c·A`.
  * `card_nonprincipal` : `#{χ ≠ χ₀ mod q} = q − 2` for `q` prime.
  * `avg_nu_sq_le`     : **Lemma F(iv), structural form** — for any
      per-character densities `ν_χ` within `M` of the prime part
      `P_{X,χ}(τ) = −(1/π)·Re S_χ(τ)`,
      `avg_χ ν_χ² ≤ (M + (1 + 1/(2(q−2)))·(log X + (log 4 + 4)/2)/π)²`.
  * `arch_log_le`      : the `|τ| ≤ 2T` window step,
      `log(q(2+|τ|)/2π) ≤ log(qT/2π) + log 4`.
  * `Bbar_rms_le` / `Bbar_sq_le` : the numeric endgame,
      `avg_χ ν_χ(τ)² ≤ (0.478·l)² ≤ 0.229·l²` for `q ≥ 5000`, `l ≥ 4000`.

  The article's `o(1)` in `B̄ ≤ (3/(2π) + o(1))·l ≤ 0.478·l` is made an
  explicit hypothesis threshold (`5000 ≤ q`, `4000 ≤ l`).  The margin is
  structural: `3/(2π) = 0.47746…` leaves `0.478 − 3/(2π) ≈ 5.3·10⁻⁴` of
  headroom per unit `l`, against an additive `O(1)` of ≈ 1.88, so *any*
  faithful explicit version of the article's constant needs `l ≳ 3.6·10³`.

  The single analytic input not proved in this repository is the Stirling
  bound `M(τ) ≤ (1/(2π))·(log(q(2+|τ|)/2π) + 5)` on the archimedean density
  `μ_κ` (Lemma F(iv), first display; Γ'/Γ estimates are wired nowhere in
  the repo yet).  It is carried as the explicit hypothesis `hstirling` of
  `Bbar_rms_le`/`Bbar_sq_le`, quantified per character through the
  abstract density family `ν`.
-/
import ZetaGap.DecouplingLemma

open ArithmeticFunction DirichletCharacter Finset

namespace ZetaGap

/-- `‖Λ(n)·n^{−1/2−iτ}‖² = Λ(n)²/n` for `n ≥ 1`: the diagonal weight of
    the family second moment does not depend on `τ`. -/
theorem coeff_normSq (τ : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(Λ n : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - (τ : ℂ) * Complex.I)‖ ^ 2
      = Λ n ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hre : (-(1/2 : ℂ) - (τ : ℂ) * Complex.I).re = -(1/2 : ℝ) := by
    simp
  have hΛ : ‖((Λ n : ℝ) : ℂ)‖ = Λ n := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn, hre, hΛ, mul_pow]
  have hpow : ((n : ℝ) ^ (-(1/2 : ℝ))) ^ 2 = ((n : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1/2 : ℝ))) 2, ← Real.rpow_mul hn0.le]
    norm_num
    rw [Real.rpow_neg_one]
  rw [hpow, div_eq_mul_inv]

variable (q : ℕ) [NeZero q]

/-- **Lemma F(iii), unnormalised.**  For `q` prime and `X < q`,
    `∑_{χ ≠ χ₀} |S_χ(τ)|² ≤ (q − 1)·log X·(log X + log 4 + 4)`,
    uniformly in `τ ∈ ℝ`.  Assembled from `sum_nonprincipal_normSq_le`
    (the decoupling corollary) and `vonMangoldt_sq_div_self_sum_le`
    (the Chebyshev–Mertens diagonal). -/
theorem sum_S_normSq_le (X : ℕ) (hq : q.Prime) (hX : 1 ≤ X) (hXq : X < q)
    (τ : ℝ) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ‖∑ n ∈ Finset.Icc 1 X,
            (Λ n : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - (τ : ℂ) * Complex.I)
              * χ (n : ZMod q)‖ ^ 2
      ≤ ((q : ℝ) - 1) * (Real.log X * (Real.log X + (Real.log 4 + 4))) := by
  have h := sum_nonprincipal_normSq_le q X hq hXq
    (fun n => (Λ n : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - (τ : ℂ) * Complex.I))
  have hdiag : ∑ n ∈ Finset.Icc 1 X,
      ‖(Λ n : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - (τ : ℂ) * Complex.I)‖ ^ 2
        = ∑ n ∈ Finset.Icc 1 X, Λ n ^ 2 / n := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    simp only [Finset.mem_Icc] at hn
    exact coeff_normSq τ (by omega)
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_lt.le
    linarith
  calc ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ‖∑ n ∈ Finset.Icc 1 X,
            (Λ n : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - (τ : ℂ) * Complex.I)
              * χ (n : ZMod q)‖ ^ 2
      ≤ ((q : ℝ) - 1) * ∑ n ∈ Finset.Icc 1 X, Λ n ^ 2 / n := by
        rw [← hdiag]; exact h
    _ ≤ ((q : ℝ) - 1) * (Real.log X * (Real.log X + (Real.log 4 + 4))) :=
        mul_le_mul_of_nonneg_left (vonMangoldt_sq_div_self_sum_le X hX) hq1

/-- **Lemma F(iii), averaged form**:
    `avg_χ |S_χ(τ)|² ≤ (1 + 1/(q−2))·log X·(log X + log 4 + 4)`,
    uniformly in `τ` — the bound does not depend on `τ` at all. -/
theorem avg_S_normSq_le (X : ℕ) (hq : q.Prime) (hq2 : 2 < q) (hX : 1 ≤ X)
    (hXq : X < q) (τ : ℝ) :
    (1 / ((q : ℝ) - 2)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ‖∑ n ∈ Finset.Icc 1 X,
              (Λ n : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - (τ : ℂ) * Complex.I)
                * χ (n : ZMod q)‖ ^ 2
      ≤ (1 + 1 / ((q : ℝ) - 2))
          * (Real.log X * (Real.log X + (Real.log 4 + 4))) := by
  have h2q : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
    linarith
  rw [one_div, inv_mul_le_iff₀ h2q]
  calc ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ‖∑ n ∈ Finset.Icc 1 X,
            (Λ n : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - (τ : ℂ) * Complex.I)
              * χ (n : ZMod q)‖ ^ 2
      ≤ ((q : ℝ) - 1) * (Real.log X * (Real.log X + (Real.log 4 + 4))) :=
        sum_S_normSq_le q X hq hX hXq τ
    _ = ((q : ℝ) - 2) * ((1 + ((q : ℝ) - 2)⁻¹)
          * (Real.log X * (Real.log X + (Real.log 4 + 4)))) := by
        field_simp
        ring

/-- The finite-family Minkowski/RMS step: if `|ν i − p i| ≤ M` termwise,
    `∑ p² ≤ c·A²`, and `#F ≤ c`, then `∑ ν² ≤ c·(M + A)²`.  Cauchy–Schwarz
    (`sq_sum_le_card_mul_sum_sq`) turns the cross term `∑|p|` into `c·A`. -/
theorem sum_sq_le_of_rms_close {ι : Type*} {F : Finset ι} {ν p : ι → ℝ}
    {M A c : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hcard : (F.card : ℝ) ≤ c)
    (hclose : ∀ i ∈ F, |ν i - p i| ≤ M)
    (hp : ∑ i ∈ F, p i ^ 2 ≤ c * A ^ 2) :
    ∑ i ∈ F, ν i ^ 2 ≤ c * (M + A) ^ 2 := by
  have hc0 : (0 : ℝ) ≤ c := le_trans (Nat.cast_nonneg _) hcard
  have habs : ∑ i ∈ F, |p i| ≤ c * A := by
    have h1 : (∑ i ∈ F, |p i|) ^ 2 ≤ (F.card : ℝ) * ∑ i ∈ F, |p i| ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h2 : ∑ i ∈ F, |p i| ^ 2 = ∑ i ∈ F, p i ^ 2 :=
      Finset.sum_congr rfl (fun i _ => sq_abs (p i))
    have h3 : (∑ i ∈ F, |p i|) ^ 2 ≤ (c * A) ^ 2 := by
      calc (∑ i ∈ F, |p i|) ^ 2
          ≤ (F.card : ℝ) * ∑ i ∈ F, p i ^ 2 := by rw [← h2]; exact h1
        _ ≤ c * (c * A ^ 2) :=
            mul_le_mul hcard hp
              (Finset.sum_nonneg fun i _ => sq_nonneg _) hc0
        _ = (c * A) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hc0 hA) h3
  have hterm : ∀ i ∈ F, ν i ^ 2 ≤ p i ^ 2 + 2 * M * |p i| + M ^ 2 := by
    intro i hi
    have h1 := hclose i hi
    have hex : ν i ^ 2
        = (ν i - p i) ^ 2 + 2 * (p i * (ν i - p i)) + p i ^ 2 := by ring
    have h2 : (ν i - p i) ^ 2 ≤ M ^ 2 := by
      nlinarith [abs_nonneg (ν i - p i), sq_abs (ν i - p i)]
    have h3 : p i * (ν i - p i) ≤ |p i| * M :=
      calc p i * (ν i - p i) ≤ |p i * (ν i - p i)| := le_abs_self _
        _ = |p i| * |ν i - p i| := abs_mul _ _
        _ ≤ |p i| * M := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    nlinarith [hex, h2, h3]
  calc ∑ i ∈ F, ν i ^ 2
      ≤ ∑ i ∈ F, (p i ^ 2 + 2 * M * |p i| + M ^ 2) := Finset.sum_le_sum hterm
    _ = ∑ i ∈ F, p i ^ 2 + 2 * M * ∑ i ∈ F, |p i| + (F.card : ℝ) * M ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ c * A ^ 2 + 2 * M * (c * A) + c * M ^ 2 := by
        have hcross : 2 * M * ∑ i ∈ F, |p i| ≤ 2 * M * (c * A) :=
          mul_le_mul_of_nonneg_left habs (by linarith)
        have hlast : (F.card : ℝ) * M ^ 2 ≤ c * M ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg M)
        linarith [hp]
    _ = c * (M + A) ^ 2 := by ring

/-- `#{χ ≠ χ₀ mod q} = q − 2` for `q` prime (characters over ℂ):
    the normalisation `avg_χ = (q−2)⁻¹ ∑_{χ ≠ χ₀}` is an honest average. -/
theorem card_nonprincipal (hq : q.Prime) :
    ((Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ)
      = (q : ℝ) - 2 := by
  have hcardχ : Fintype.card (DirichletCharacter ℂ q) = q - 1 := by
    have h1 : Nat.card (DirichletCharacter ℂ q) = q.totient :=
      card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at h1
    rw [h1, Nat.totient_prime hq]
  have hfilter : (Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card = q - 2 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcardχ]
    omega
  rw [hfilter, Nat.cast_sub hq.two_le]
  norm_num

/-- **Lemma F(iv), structural form.**  If every non-principal per-character
    density `ν χ` differs from the prime part
    `P_{X,χ}(τ) = −(1/π)·Re S_χ(τ)` by at most `M ≥ 0` (the archimedean
    majorant), then

    `avg_χ ν_χ² ≤ (M + (1 + 1/(2(q−2)))·(log X + (log 4 + 4)/2)/π)²`,

    the square-root-free form of
    `B̄(τ) ≤ M(τ) + (1/π)·(avg_χ |S_χ(τ)|²)^{1/2}` — using
    `√((1+ε)·L(L+c)) ≤ (1+ε/2)(L+c/2)`. -/
theorem avg_nu_sq_le (X : ℕ) (hq : q.Prime) (hq2 : 2 < q) (hX : 1 ≤ X)
    (hXq : X < q) (τ : ℝ) (M : ℝ) (hM : 0 ≤ M)
    (ν : DirichletCharacter ℂ q → ℝ)
    (hν : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      |ν χ + (1 / Real.pi) * (∑ n ∈ Finset.Icc 1 X,
          (Λ n : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - (τ : ℂ) * Complex.I)
            * χ (n : ZMod q)).re| ≤ M) :
    (1 / ((q : ℝ) - 2)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ν χ ^ 2
      ≤ (M + (1 + 1 / (2 * ((q : ℝ) - 2)))
            * (Real.log X + (Real.log 4 + 4) / 2) / Real.pi) ^ 2 := by
  have h2q : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hL0 : (0 : ℝ) ≤ Real.log X :=
    Real.log_nonneg (by exact_mod_cast hX)
  have hlog40 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hε0 : (0 : ℝ) ≤ 1 / (2 * ((q : ℝ) - 2)) := by positivity
  set S : DirichletCharacter ℂ q → ℂ := fun χ => ∑ n ∈ Finset.Icc 1 X,
      (Λ n : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - (τ : ℂ) * Complex.I)
        * χ (n : ZMod q) with hS
  set A : ℝ := (1 + 1 / (2 * ((q : ℝ) - 2)))
      * (Real.log X + (Real.log 4 + 4) / 2) / Real.pi with hA
  have hA0 : 0 ≤ A := by
    rw [hA]
    apply div_nonneg (mul_nonneg (by linarith) (by linarith)) hπ.le
  -- prime-side ℓ²-bound: `∑ P_χ² ≤ (q−2)·A²`
  have hp : ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        (-((1 / Real.pi) * (S χ).re)) ^ 2 ≤ ((q : ℝ) - 2) * A ^ 2 := by
    have hstep : ∀ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        (-((1 / Real.pi) * (S χ).re)) ^ 2
          ≤ (1 / Real.pi) ^ 2 * ‖S χ‖ ^ 2 := by
      intro χ _
      have h1 : |(S χ).re| ≤ ‖S χ‖ := Complex.abs_re_le_norm _
      have h2 : (S χ).re ^ 2 ≤ ‖S χ‖ ^ 2 := by
        nlinarith [abs_nonneg (S χ).re, sq_abs (S χ).re]
      calc (-((1 / Real.pi) * (S χ).re)) ^ 2
          = (1 / Real.pi) ^ 2 * (S χ).re ^ 2 := by ring
        _ ≤ (1 / Real.pi) ^ 2 * ‖S χ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    calc ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          (-((1 / Real.pi) * (S χ).re)) ^ 2
        ≤ ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            (1 / Real.pi) ^ 2 * ‖S χ‖ ^ 2 := Finset.sum_le_sum hstep
      _ = (1 / Real.pi) ^ 2 * ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ ≠ 1), ‖S χ‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / Real.pi) ^ 2 * (((q : ℝ) - 1)
            * (Real.log X * (Real.log X + (Real.log 4 + 4)))) :=
          mul_le_mul_of_nonneg_left (sum_S_normSq_le q X hq hX hXq τ)
            (sq_nonneg _)
      _ ≤ ((q : ℝ) - 2) * A ^ 2 := by
          rw [hA]
          have key1 : Real.log X * (Real.log X + (Real.log 4 + 4))
              ≤ (Real.log X + (Real.log 4 + 4) / 2) ^ 2 := by
            nlinarith [sq_nonneg (Real.log 4 + 4)]
          have key2 : (q : ℝ) - 1
              ≤ ((q : ℝ) - 2) * (1 + 1 / (2 * ((q : ℝ) - 2))) ^ 2 := by
            have hexp : ((q : ℝ) - 2) * (1 + 1 / (2 * ((q : ℝ) - 2))) ^ 2
                = (q : ℝ) - 1 + 1 / (4 * ((q : ℝ) - 2)) := by
              field_simp
              ring
            have hpos : (0 : ℝ) < 1 / (4 * ((q : ℝ) - 2)) := by positivity
            linarith
          have hq10 : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
          have h5 : ((q : ℝ) - 1)
                * (Real.log X * (Real.log X + (Real.log 4 + 4)))
              ≤ (((q : ℝ) - 2) * (1 + 1 / (2 * ((q : ℝ) - 2))) ^ 2)
                * ((Real.log X + (Real.log 4 + 4) / 2) ^ 2) := by
            have hb : ((q : ℝ) - 1)
                  * (Real.log X * (Real.log X + (Real.log 4 + 4)))
                ≤ ((q : ℝ) - 1) * ((Real.log X + (Real.log 4 + 4) / 2) ^ 2) :=
              mul_le_mul_of_nonneg_left key1 hq10
            have hb2 : ((q : ℝ) - 1)
                  * ((Real.log X + (Real.log 4 + 4) / 2) ^ 2)
                ≤ (((q : ℝ) - 2) * (1 + 1 / (2 * ((q : ℝ) - 2))) ^ 2)
                  * ((Real.log X + (Real.log 4 + 4) / 2) ^ 2) :=
              mul_le_mul_of_nonneg_right key2 (sq_nonneg _)
            linarith
          calc (1 / Real.pi) ^ 2 * (((q : ℝ) - 1)
                * (Real.log X * (Real.log X + (Real.log 4 + 4))))
              ≤ (1 / Real.pi) ^ 2
                  * ((((q : ℝ) - 2) * (1 + 1 / (2 * ((q : ℝ) - 2))) ^ 2)
                    * ((Real.log X + (Real.log 4 + 4) / 2) ^ 2)) :=
                mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
            _ = ((q : ℝ) - 2) * ((1 + 1 / (2 * ((q : ℝ) - 2)))
                  * (Real.log X + (Real.log 4 + 4) / 2) / Real.pi) ^ 2 := by
                field_simp
  -- Minkowski/RMS assembly over the family
  have hclose : ∀ χ ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
      |ν χ - (-((1 / Real.pi) * (S χ).re))| ≤ M := by
    intro χ hχ
    rw [Finset.mem_filter] at hχ
    rw [sub_neg_eq_add]
    exact hν χ hχ.2
  have hcard : ((Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ)
      ≤ (q : ℝ) - 2 := le_of_eq (card_nonprincipal q hq)
  have hsum := sum_sq_le_of_rms_close hM hA0 hcard hclose hp
  rw [one_div, inv_mul_le_iff₀ h2q]
  exact hsum

/-- On the window `|τ| ≤ 2T` (with `T ≥ 1`), the archimedean logarithm is
    within `log 4` of the family density scale:
    `log(q(2+|τ|)/2π) ≤ log(qT/2π) + log 4`. -/
theorem arch_log_le {n : ℕ} {T τ : ℝ} (hn : 1 ≤ (n : ℝ)) (hT : 1 ≤ T)
    (hτ : |τ| ≤ 2 * T) :
    Real.log ((n : ℝ) * (2 + |τ|) / (2 * Real.pi))
      ≤ Real.log ((n : ℝ) * T / (2 * Real.pi)) + Real.log 4 := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have habs : (0 : ℝ) ≤ |τ| := abs_nonneg τ
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have harg1 : (0 : ℝ) < (n : ℝ) * (2 + |τ|) / (2 * Real.pi) :=
    div_pos (mul_pos hn0 (by linarith)) (by linarith)
  have harg2 : (0 : ℝ) < (n : ℝ) * T / (2 * Real.pi) :=
    div_pos (mul_pos hn0 (by linarith)) (by linarith)
  rw [← Real.log_mul (ne_of_gt harg2) (by norm_num : (4 : ℝ) ≠ 0)]
  apply Real.log_le_log harg1
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
  have h1 : 2 + |τ| ≤ 4 * T := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hn0.le]

/-- **Lemma F(iv), numeric window form.**  On `|τ| ≤ 2T`, with the Stirling
    bound on the archimedean density carried as the explicit hypothesis
    `hstirling`, the family RMS majorant satisfies

    `avg_χ ν_χ(τ)² ≤ (0.478·l)²`  —  i.e. `B̄(τ) ≤ 0.478·l`  —

    once `q ≥ 5000` and `l ≥ 4000`: the article's `(3/(2π) + o(1))·l`
    with the `o(1)` made an explicit threshold. -/
theorem Bbar_rms_le (X : ℕ) (hq : q.Prime) (hq0 : 5000 ≤ q) (hX : 1 ≤ X)
    (hXq : 2 * X < q) (T l τ : ℝ) (hT : 1 ≤ T) (hτ : |τ| ≤ 2 * T)
    (hl : Real.log ((q : ℝ) * T / (2 * Real.pi)) ≤ l)
    (hL : Real.log X ≤ l) (hl0 : 4000 ≤ l)
    (ν : DirichletCharacter ℂ q → ℝ)
    (hstirling : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      |ν χ + (1 / Real.pi) * (∑ n ∈ Finset.Icc 1 X,
          (Λ n : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - (τ : ℂ) * Complex.I)
            * χ (n : ZMod q)).re|
        ≤ (1 / (2 * Real.pi))
            * (Real.log ((q : ℝ) * (2 + |τ|) / (2 * Real.pi)) + 5)) :
    (1 / ((q : ℝ) - 2)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ν χ ^ 2
      ≤ (0.478 * l) ^ 2 := by
  have hqR : (5000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  have hq2 : 2 < q := by omega
  have hXq' : X < q := by omega
  have h2q : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hπ6 : 3.141592 < Real.pi := Real.pi_gt_d6
  have habs : (0 : ℝ) ≤ |τ| := abs_nonneg τ
  have hLX0 : (0 : ℝ) ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  -- `log 4` bounds
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hlog4u : Real.log 4 ≤ 1.3862944 := by
    rw [hlog4]; linarith [Real.log_two_lt_d9]
  have hlog40 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  -- the archimedean majorant value
  set M : ℝ := (1 / (2 * Real.pi))
      * (Real.log ((q : ℝ) * (2 + |τ|) / (2 * Real.pi)) + 5) with hMdef
  have hlogM : Real.log ((q : ℝ) * (2 + |τ|) / (2 * Real.pi))
      ≤ l + Real.log 4 := by
    have h := arch_log_le (n := q) (by linarith) hT hτ
    linarith
  have hlogM0 : (0 : ℝ) ≤ Real.log ((q : ℝ) * (2 + |τ|) / (2 * Real.pi)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * Real.pi)]
    have h1 : (5000 : ℝ) * 2 ≤ (q : ℝ) * (2 + |τ|) :=
      mul_le_mul hqR (by linarith) (by norm_num) (by linarith)
    nlinarith [Real.pi_lt_d6]
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    exact mul_nonneg (by positivity) (by linarith)
  -- the structural F(iv) bound
  have hmain := avg_nu_sq_le q X hq hq2 hX hXq' τ M hM0 ν hstirling
  refine le_trans hmain ?_
  set A : ℝ := (1 + 1 / (2 * ((q : ℝ) - 2)))
      * (Real.log X + (Real.log 4 + 4) / 2) / Real.pi with hAdef
  -- numeric crunch: `M + A ≤ 0.478·l`
  have hinv : 1 / Real.pi ≤ 0.31831 := by
    rw [div_le_iff₀ hπ]
    nlinarith [hπ6]
  have hMlin : M ≤ 0.159155 * (l + 6.3862944) := by
    have h1 : Real.log ((q : ℝ) * (2 + |τ|) / (2 * Real.pi)) + 5
        ≤ l + 6.3862944 := by linarith
    have hs : (0 : ℝ) ≤ l + 6.3862944 := by linarith
    calc M ≤ (1 / (2 * Real.pi)) * (l + 6.3862944) := by
          rw [hMdef]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (l + 6.3862944) * (0.5 * (1 / Real.pi)) := by ring
      _ ≤ (l + 6.3862944) * (0.5 * 0.31831) := by
          apply mul_le_mul_of_nonneg_left _ hs
          linarith
      _ = 0.159155 * (l + 6.3862944) := by ring
  have hε : 1 / (2 * ((q : ℝ) - 2)) ≤ 0.00011 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ((q : ℝ) - 2))]
    nlinarith
  have hε0 : (0 : ℝ) ≤ 1 / (2 * ((q : ℝ) - 2)) := by positivity
  have hfac : Real.log X + (Real.log 4 + 4) / 2 ≤ l + 2.7 := by linarith
  have hfac0 : (0 : ℝ) ≤ Real.log X + (Real.log 4 + 4) / 2 := by linarith
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    exact div_nonneg (mul_nonneg (by linarith) hfac0) hπ.le
  have hAlin : A ≤ 0.31835 * (l + 2.7) := by
    have hnum : (1 + 1 / (2 * ((q : ℝ) - 2)))
        * (Real.log X + (Real.log 4 + 4) / 2) ≤ 1.00011 * (l + 2.7) :=
      mul_le_mul (by linarith) hfac hfac0 (by norm_num)
    have hl27 : (0 : ℝ) ≤ l + 2.7 := by linarith
    calc A ≤ 1.00011 * (l + 2.7) / Real.pi := by
          rw [hAdef]
          exact div_le_div_of_nonneg_right hnum hπ.le
      _ = (1.00011 * (l + 2.7)) * (1 / Real.pi) := by ring
      _ ≤ (1.00011 * (l + 2.7)) * 0.31831 := by
          apply mul_le_mul_of_nonneg_left hinv
          nlinarith
      _ ≤ 0.31835 * (l + 2.7) := by nlinarith
  have key : M + A ≤ 0.478 * l := by linarith
  have hMA0 : 0 ≤ M + A := by linarith
  calc (M + A) ^ 2 ≤ (0.478 * l) ^ 2 := by
        apply pow_le_pow_left₀ hMA0 key
    _ = (0.478 * l) ^ 2 := rfl

/-- **Lemma F(iv), the W4 target** (`family-theorem.tex` Appendix B.2 (iv);
    plan node R2): the family RMS majorant obeys `B̄(τ)² ≤ 0.229·l²` on
    `|τ| ≤ 2T` — the value cited by §7's (G1) closure record and Table 4.
    The article's `o(1)` is the explicit threshold `q ≥ 5000`, `l ≥ 4000`;
    the archimedean Stirling bound is the hypothesis `hstirling`. -/
theorem Bbar_sq_le (X : ℕ) (hq : q.Prime) (hq0 : 5000 ≤ q) (hX : 1 ≤ X)
    (hXq : 2 * X < q) (T l τ : ℝ) (hT : 1 ≤ T) (hτ : |τ| ≤ 2 * T)
    (hl : Real.log ((q : ℝ) * T / (2 * Real.pi)) ≤ l)
    (hL : Real.log X ≤ l) (hl0 : 4000 ≤ l)
    (ν : DirichletCharacter ℂ q → ℝ)
    (hstirling : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      |ν χ + (1 / Real.pi) * (∑ n ∈ Finset.Icc 1 X,
          (Λ n : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - (τ : ℂ) * Complex.I)
            * χ (n : ZMod q)).re|
        ≤ (1 / (2 * Real.pi))
            * (Real.log ((q : ℝ) * (2 + |τ|) / (2 * Real.pi)) + 5)) :
    (1 / ((q : ℝ) - 2)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ν χ ^ 2
      ≤ 0.229 * l ^ 2 := by
  have h := Bbar_rms_le q X hq hq0 hX hXq T l τ hT hτ hl hL hl0 ν hstirling
  have hl' : (0 : ℝ) ≤ l := by linarith
  nlinarith [h, sq_nonneg l]

end ZetaGap
