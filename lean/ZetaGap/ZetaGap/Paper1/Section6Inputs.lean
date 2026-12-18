/-
  ZetaGap/Paper1/Section6Inputs.lean -- the analytic inputs of Section 6
  of paper 1 that milestone M2 does not prove (the debt of M2).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv
  edition); line numbers refer to that file.

  PRINCIPLE (as for `Paper1Inputs`, Inputs.lean): no Lean `axiom`. The
  theorems `tail_holds` and `count_upper_holds` (ZeroCounts.lean) take
  `(H6 : Section6Inputs)` explicitly. Every field quotes its source and is
  no stronger than that source; both fields are strictly weaker (marked).
  The second clauses of Corollary 6.3(a) and (b) (the masses 𝔪(W_in),
  𝔪(W_out), Section6Mass.lean) and the comparison "w ≤ W_out off [−T,T]"
  of lines 2214-2223 (Section6Compare.lean) are theorems, not fields.

  What the fields are. Corollary 6.3 (lines 1961-1981) evaluates the
  family sums Σ_χ Σ_ρ W̃(ρ) for the two comparison weights W_in and W_out
  through the explicit formula (Proposition 6.1, proved in Appendix B)
  averaged over the family (Proposition 6.2). The proof of Theorem 7.6
  uses the corollary only when every zero is 1/2 + iγ with γ real, where
  W̃(ρ) = W(γ) (lines 2199-2202); the fields `win_sum` and `wout_sum`
  state the corollary in that case only, as sums of W(γ) with
  multiplicity over the zeros in the strip (`zeroSum`, Section6Defs.lean).
  The constant b' of W_out is factored out (W_out here is the paper's
  W_out/b'); the paper's bounds are linear in b'.

  The deep content behind the two fields is the explicit formula for
  Dirichlet L-functions with a smooth test function (Iwaniec–Kowalski,
  Analytic Number Theory, Theorem 5.12; Hughes–Rudnick (2.1); the paper's
  Proposition 6.1), its family average (Proposition 6.2), the
  Stirling-type bound |ℓ_κ(1/2+it) − log q| ≤ log(|t|+2) + 6 (Lemma
  5.2(c)), and the Fourier transforms of W_in, W_out in the proof of
  Corollary 6.3 ((H), (H'), lines 1986-2016). None of this is in Mathlib
  at our pin; the vendored layer has the conductor-uniform local zero
  count and Stirling for Re ψ on vertical lines, which a later milestone
  can use to discharge these fields.
-/
import ZetaGap.Paper1.Section6Defs
import ZetaGap.Paper1.GRHBridge

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-- **The inputs of Section 6 consumed by the proofs of (7.4) and (7.5).** -/
structure Section6Inputs : Prop where
  /-- **Corollary 6.3(a), first clause** (lines 1969-1974): "For q ≥ q₀,
      without hypothesis on the zeros, Σ_{χ≠χ₀} Σ_ρ W̃_in(ρ) =
      (q−2) 𝔪(W_in) L (1 + O(log(T+2)/L)) + O((1+T) q^{1/(4ω²)} L²)",
      the series Σ_ρ W̃_in(ρ) converging absolutely (Proposition 6.1,
      line 1890). Stated under the standing assumptions (lines 346-361:
      σ = σ(q), T₀ ≤ T ≤ L^A, implied constants and q₀ depending on A, T₀).
      WEAKER than the paper: only for moduli q with every zero on the
      line (`ZerosOnLineMod q`), where W̃_in(ρ) = W_in(γ) (lines
      2199-2202), so that the sum is `zeroSum χ (Win σ T δ_σ)`. The
      O(log(T+2)/L) relative error is written as an absolute error
      C (q−2) 𝔪(W_in) log(T+2). -/
  win_sum : ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∃ C : ℝ, 0 ≤ C ∧ ∃ Q₀ : ℕ,
    ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ZerosOnLineMod q →
      ∀ T : ℝ, InWindow A T₀ q T →
        (∀ χ ∈ nonprincipal q, Summable (fun ρ : zerosStrip χ =>
            (mult χ ρ : ℝ) * Win (sigma q) T (deltaSigma (sigma q)) ρ.1.im)) ∧
        |(∑ χ ∈ nonprincipal q, zeroSum χ (Win (sigma q) T (deltaSigma (sigma q))))
            - ((q : ℝ) - 2) * mWin (sigma q) T (deltaSigma (sigma q)) * Lq q|
          ≤ C * (((q : ℝ) - 2) * mWin (sigma q) T (deltaSigma (sigma q)) * Real.log (T + 2)
              + (1 + T) * (q : ℝ) ^ (1 / (4 * omega q ^ 2)) * Lq q ^ 2)
  /-- **Corollary 6.3(b), first clause** (lines 1976-1978): "Σ_{χ≠χ₀} Σ_ρ
      W̃_out(ρ) ≤ (q−2) 𝔪(W_out) (L + log(T+3) + 8) + O(σ q^{1/(16ω²)} L²)",
      the series converging absolutely, under the standing assumptions,
      for q ≥ q₀. Here with b' = 1 (both sides of the paper's bound are
      b' times these, since W_out, 𝔪(W_out) and β_w = b'σ/π are linear in
      b'). WEAKER than the paper: only under `ZerosOnLineMod q`, where
      W̃_out(ρ) = W_out(γ) (lines 2199-2202). -/
  wout_sum : ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∃ C : ℝ, 0 ≤ C ∧ ∃ Q₀ : ℕ,
    ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ZerosOnLineMod q →
      ∀ T : ℝ, InWindow A T₀ q T →
        (∀ χ ∈ nonprincipal q, Summable (fun ρ : zerosStrip χ =>
            (mult χ ρ : ℝ) * Wout (sigma q) T ρ.1.im)) ∧
        ∑ χ ∈ nonprincipal q, zeroSum χ (Wout (sigma q) T)
          ≤ ((q : ℝ) - 2) * mWout (sigma q) T * (Lq q + Real.log (T + 3) + 8)
            + C * (sigma q * (q : ℝ) ^ (1 / (16 * omega q ^ 2)) * Lq q ^ 2)

end ZetaGap.Paper1
