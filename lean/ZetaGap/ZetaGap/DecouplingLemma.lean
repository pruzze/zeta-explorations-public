/-
  ZetaGap/DecouplingLemma.lean

  **Lemma A.1** — the R2 decoupling identity (`freestanding-l2-lemma.md` §2,
  `latex/review-package.tex` Appendix A, `\label{app:decouple}`).

  For `q` prime, complex coefficients `a` supported on `1 ≤ n ≤ X` with
  `X < q`, and `S_χ := ∑_{n ≤ X} a n · χ(n)`:

  * `sum_nonprincipal_normSq` :
      ∑_{χ ≠ χ₀} |S_χ|²  =  (q−1)·∑_{n ≤ X} |a n|²  −  |∑_{n ≤ X} a n|²
  * `decoupling_identity` : the averaged form,
      (q−2)⁻¹ ∑_{χ ≠ χ₀} |S_χ|²
        = (q−1)/(q−2)·∑ |a n|²  −  (q−2)⁻¹·|∑ a n|²
  * `decoupling_le` / `sum_nonprincipal_normSq_le` : the corollary obtained
      by dropping the (nonpositive) subtracted term.

  The proof is exactly the paper's: expand `|S_χ|²` as a finite double sum,
  apply the subtracted-χ₀ orthogonality of `Lemma42.lean`
  (`sum_nonprincipal_char_pairs`), and use that for `m, n ∈ [1, X]` with
  `X < q` and `q` prime every `n` is a unit mod `q` and `m ≡ n (mod q)`
  forces `m = n`.  No analytic input whatsoever; in particular nothing from
  the article's §4/§5 machinery, which is the entire point of the lemma
  (it removes step R2 from the cycle flagged in `proof-audit.md` §C5).
-/
import ZetaGap.Lemma42

open DirichletCharacter Finset

namespace ZetaGap

open scoped ComplexConjugate

/-- For a unit `x` mod `q`, complex conjugation of a Dirichlet character
    value is inversion of the argument: `conj (χ x) = χ x⁻¹`.  (Both sides
    are the inverse of `χ x`, which lies on the unit circle.) -/
theorem conj_char_apply {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ZMod q}
    (hx : IsUnit x) : conj (χ x) = χ x⁻¹ := by
  obtain ⟨u, rfl⟩ := hx
  have hnorm : ‖χ (u : ZMod q)‖ = 1 := χ.unit_norm_eq_one u
  have hmul : χ ((u : ZMod q))⁻¹ * χ (u : ZMod q) = 1 := by
    rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit u.isUnit (u : ZMod q)).mpr rfl,
      map_one]
  rw [← Complex.inv_eq_conj hnorm]
  exact (eq_inv_of_mul_eq_one_left hmul).symm

variable (q : ℕ) [NeZero q]

/-- **Lemma A.1, unnormalised form.**  `q` prime, `X < q`, `a : ℕ → ℂ`
    arbitrary.  Then
    `∑_{χ ≠ χ₀ mod q} |∑_{n ≤ X} a n χ(n)|²
       = (q − 1) ∑_{n ≤ X} |a n|² − |∑_{n ≤ X} a n|²`,
    an exact identity (the `−|∑ a|²` term is the principal-character
    correction). -/
theorem sum_nonprincipal_normSq (X : ℕ) (hq : q.Prime) (hX : X < q)
    (a : ℕ → ℂ) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ‖∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod q)‖ ^ 2
      = ((q : ℝ) - 1) * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2
        - ‖∑ n ∈ Finset.Icc 1 X, a n‖ ^ 2 := by
  have : Fact q.Prime := ⟨hq⟩
  set s : Finset ℕ := Finset.Icc 1 X with hs
  set F : Finset (DirichletCharacter ℂ q) :=
    Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1) with hF
  -- (3.1): every `n ∈ [1, X]` is a unit mod the prime `q`, since `n < q`.
  have hunit : ∀ n ∈ s, IsUnit ((n : ZMod q)) := by
    intro n hn
    simp only [hs, Finset.mem_Icc] at hn
    rw [isUnit_iff_ne_zero]
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  -- (3.5): `X < q` collapses `m ≡ n (mod q)` to `m = n`.
  have hdiag : ∀ m ∈ s, ∀ n ∈ s, ((n : ZMod q) = (m : ZMod q) ↔ n = m) := by
    intro m hm n hn
    simp only [hs, Finset.mem_Icc] at hm hn
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  -- (3.2): the subtracted-χ₀ orthogonality, with `φ(q) = q − 1`.
  have horth : ∀ m ∈ s, ∀ n ∈ s,
      ∑ χ ∈ F, (χ ((n : ZMod q))⁻¹ * χ (m : ZMod q))
        = (if n = m then ((q : ℂ) - 1) else 0) - 1 := by
    intro m hm n hn
    have h := sum_nonprincipal_char_pairs q (n : ZMod q) (hunit n hn)
      (m : ZMod q) (hunit m hm)
    have htot : ((q.totient : ℂ)) = (q : ℂ) - 1 := by
      have h1 : (1 : ℕ) ≤ q := hq.one_lt.le
      rw [Nat.totient_prime hq]
      push_cast [Nat.cast_sub h1]
      ring
    rw [hF, h, htot]
    by_cases hnm : n = m
    · rw [ite_eq_left hnm, ite_eq_left (congrArg (fun k : ℕ => (k : ZMod q)) hnm)]
    · rw [ite_eq_right hnm, ite_eq_right (fun hc => hnm ((hdiag m hm n hn).mp hc))]
  -- per-character expansion of `|S_χ|²` as a finite double sum
  have hchi : ∀ χ ∈ F,
      ((‖∑ n ∈ s, a n * χ (n : ZMod q)‖ : ℝ) : ℂ) ^ 2
        = ∑ m ∈ s, ∑ n ∈ s,
            (a m * conj (a n)) * (χ ((n : ZMod q))⁻¹ * χ (m : ZMod q)) := by
    intro χ _
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => ?_))
    rw [map_mul, conj_char_apply χ (hunit n hn)]
    ring
  -- Step 1: swap the (finite) sums and apply orthogonality
  have step1 : ∑ χ ∈ F, ((‖∑ n ∈ s, a n * χ (n : ZMod q)‖ : ℝ) : ℂ) ^ 2
      = ∑ m ∈ s, ∑ n ∈ s,
          (a m * conj (a n)) * ((if n = m then ((q : ℂ) - 1) else 0) - 1) := by
    rw [Finset.sum_congr rfl hchi, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [← Finset.mul_sum, horth m hm n hn]
  -- Step 2: the diagonal survives, the `−1` assembles into `−|∑ a|²`
  have step2 : ∑ m ∈ s, ∑ n ∈ s,
        (a m * conj (a n)) * ((if n = m then ((q : ℂ) - 1) else 0) - 1)
      = ((q : ℂ) - 1) * (∑ n ∈ s, a n * conj (a n))
        - (∑ n ∈ s, a n) * conj (∑ n ∈ s, a n) := by
    have inner : ∀ m ∈ s, ∑ n ∈ s,
        (a m * conj (a n)) * ((if n = m then ((q : ℂ) - 1) else 0) - 1)
          = ((q : ℂ) - 1) * (a m * conj (a m)) - a m * ∑ n ∈ s, conj (a n) := by
      intro m hm
      have hterm : ∀ n ∈ s,
          (a m * conj (a n)) * ((if n = m then ((q : ℂ) - 1) else 0) - 1)
            = (if n = m then ((q : ℂ) - 1) * (a m * conj (a n)) else 0)
              - a m * conj (a n) := by
        intro n _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' s m (fun n => ((q : ℂ) - 1) * (a m * conj (a n))),
        ite_eq_left hm, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl inner, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, map_sum]
  -- assemble over ℂ, then descend to ℝ
  have final : ((∑ χ ∈ F, ‖∑ n ∈ s, a n * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)
      = (((q : ℝ) - 1) * (∑ n ∈ s, ‖a n‖ ^ 2) - ‖∑ n ∈ s, a n‖ ^ 2 : ℝ) := by
    push_cast
    rw [step1, step2, Complex.mul_conj']
    congr 1
    · congr 1
      exact Finset.sum_congr rfl (fun n _ => Complex.mul_conj' (a n))
  exact_mod_cast final

/-- **Lemma A.1, averaged form** (the display of `review-package.tex`
    Appendix A):
    `(q−2)⁻¹ ∑_{χ ≠ χ₀} |S_χ|²
       = (q−1)/(q−2) ∑_{n ≤ X} |a n|² − (q−2)⁻¹ |∑_{n ≤ X} a n|²`. -/
theorem decoupling_identity (X : ℕ) (hq : q.Prime) (hX : X < q) (a : ℕ → ℂ) :
    (1 / ((q : ℝ) - 2)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ‖∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod q)‖ ^ 2
      = ((q : ℝ) - 1) / ((q : ℝ) - 2) * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2
        - (1 / ((q : ℝ) - 2)) * ‖∑ n ∈ Finset.Icc 1 X, a n‖ ^ 2 := by
  rw [sum_nonprincipal_normSq q X hq hX a]
  ring

/-- Dropping the nonpositive principal-character correction:
    `∑_{χ ≠ χ₀} |S_χ|² ≤ (q−1) ∑_{n ≤ X} |a n|²`. -/
theorem sum_nonprincipal_normSq_le (X : ℕ) (hq : q.Prime) (hX : X < q)
    (a : ℕ → ℂ) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ‖∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod q)‖ ^ 2
      ≤ ((q : ℝ) - 1) * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 := by
  rw [sum_nonprincipal_normSq q X hq hX a]
  exact sub_le_self _ (by positivity)

/-- **Lemma A.1(iii)**, the bound actually used in R2:
    `(q−2)⁻¹ ∑_{χ ≠ χ₀} |S_χ|² ≤ (q−1)/(q−2) ∑_{n ≤ X} |a n|²`
    (for `q > 2`, which holds for every prime carrying a non-principal
    character). -/
theorem decoupling_le (X : ℕ) (hq : q.Prime) (hq2 : 2 < q) (hX : X < q)
    (a : ℕ → ℂ) :
    (1 / ((q : ℝ) - 2)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ‖∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod q)‖ ^ 2
      ≤ ((q : ℝ) - 1) / ((q : ℝ) - 2) * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 := by
  have hq2' : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
    linarith
  rw [decoupling_identity q X hq hX a]
  have hnn : 0 ≤ (1 / ((q : ℝ) - 2)) * ‖∑ n ∈ Finset.Icc 1 X, a n‖ ^ 2 := by
    positivity
  linarith

end ZetaGap
