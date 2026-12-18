/-
  ZetaGap/RankTraceCertificate.lean

  **Lemma 3.2 (rank–trace), Step 3** — the certificate inequality of
  `latex/family-theorem.tex` §3 (`lem:ranktrace`), in the per-character form
  the §5 assembly consumes (formalization-plan.md, nodes Z9/Z10, week-one
  item W5):

  * `ranktrace_certificate` :
      s₁(χ)  ≥  4·tr Â_χ − 2·N_χ(I′) − ‖Â_χ‖²_F
  * `ranktrace_certificate_distinct` :  the distinct-zero branch,
      s₁(χ) + s₂(χ) + p(χ)  ≥  ½·(4·tr Â_χ − N_χ(I′) − ‖Â_χ‖²_F)
  * `ranktrace_certificate_add` :  the article's "a fortiori" reading for
      s₁(χ) + s₂(χ).

  Both are purely arithmetic over the vendored matrix inequality
  `RHLinalg.rank_trace_ineq_two` (upstream `Zeta23/LinAlg/RankTrace.lean`,
  the `c = 2` case of `rank_trace_ineq`): given the Step-2 regrouping data
  `Â_χ = P₁ + Q′` — `P₁` the rank-one sum over the *simple* on-line zeros,
  `Q′` the rest — the counting inequality follows by `linarith` from the
  regrouping arithmetic `3s₁ + 4s₂ + 4p ≤ s₁ + 2N` (main branch) resp.
  `3s₁ + 4s₂ + 4p = 2(s₁+s₂+p) + (s₁+2s₂+2p)` (distinct branch).

  **Normalization** (article §3, Step 1, final remark): the inequality is
  *not* scale-invariant and must be applied in the units
  `Ĝ_χ = G_χ/(aL²)`, in which an on-line zero of multiplicity `m_ρ`
  contributes eigenvalue `m_ρ`.  In this abstract form the normalization
  enters through the hypotheses: `htr` (`tr P₁ ≤ s₁`) is the full-grid
  Poisson identity `∑_{k∈ℤ} φ̂(τ−τ_k)² = aL²` truncated to `0 ≤ k < d`
  with each `m_ρ = 1` on `S₁(χ)` (node Z7), `hrank` is `P₁` a sum of
  `s₁(χ)` rank-one matrices, `hpos` is Sylvester's law applied to the
  `s₂(χ)` positive forms `m_ρ|x|²` and `p(χ)` hyperbolic blocks (node Z8),
  and `hN` is counting the buffered window `I′` with multiplicity,
  `N_χ(I′) ≥ s₁ + 2s₂ + 2p` (each `ρ ∈ S₂` has `m_ρ ≥ 2`, each off-line
  pair contributes `2m_ρ ≥ 2`).  Discharging those hypotheses at the
  Gram matrix of §1 is nodes Z3/Z7/Z8, not this file.

  Matrix inequality input: vendored, `RHLinalg.rank_trace_ineq_two`
  (`ZetaGap/Upstream/LinAlg/RankTrace.lean`, Apache-2.0, Anthropic PBC) —
  this file doubles as the acceptance test of the §4 vendoring decision.
-/
import ZetaGap.Upstream.LinAlg.RankTrace

open RHLinalg
open scoped ComplexOrder

namespace ZetaGap

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **§3 `lem:ranktrace`, Step 3, main branch.**  Given the Step-2
    regrouping `Â = P₁ + Q′` with `P₁ ⪰ 0` carrying the simple on-line
    zeros (`rank P₁ ≤ s₁`, `tr P₁ ≤ s₁` from the full-grid identity),
    `n₊(Q′) ≤ s₂ + p` from Sylvester, and the multiplicity count
    `s₁ + 2s₂ + 2p ≤ N` on the buffered window, the certificate
    `s₁ ≥ 4·tr Â − 2N − ‖Â‖²_F` follows.  The charges are `3 = 2²−(2−1)²`
    per simple on-line zero and `4 = 2²` per other site — the eigenvalue
    form of `(m−1)(m−2) ≥ 0`. -/
theorem ranktrace_certificate {Ahat P₁ Q' : Matrix n n ℂ}
    (hsplit : Ahat = P₁ + Q')
    (hP₁ : P₁.PosSemidef) (hQ' : Q'.IsHermitian)
    {s₁ s₂ p N : ℕ}
    (hrank : P₁.rank ≤ s₁) (htr : rtrace P₁ ≤ (s₁ : ℝ))
    (hpos : posIndex hQ' ≤ s₂ + p)
    (hN : s₁ + 2 * s₂ + 2 * p ≤ N) :
    4 * rtrace Ahat - 2 * (N : ℝ) - frobSq Ahat ≤ (s₁ : ℝ) := by
  have h := rank_trace_ineq_two hP₁ hQ' hrank hpos
  have htrace : rtrace Ahat = rtrace P₁ + rtrace Q' := by
    rw [hsplit, rtrace_add]
  have hfrob : frobSq Ahat = frobSq (P₁ + Q') := by rw [hsplit]
  have hNcast : (s₁ : ℝ) + 2 * s₂ + 2 * p ≤ (N : ℝ) := by exact_mod_cast hN
  have hbcast : ((s₂ + p : ℕ) : ℝ) = (s₂ : ℝ) + (p : ℝ) := by push_cast; ring
  rw [hbcast] at h
  linarith

/-- **§3 `lem:ranktrace`, Step 3, distinct-zero branch** (source:
    [AF26, §6, proof of Thm. A(ii)]): regrouping the charges instead as
    `3s₁ + 4s₂ + 4p = 2(s₁+s₂+p) + (s₁+2s₂+2p)` gives
    `s₁ + s₂ + p ≥ ½·(4·tr Â − N − ‖Â‖²_F)`, the variant giving `5/6`
    at `λ → 1`, used in §5. -/
theorem ranktrace_certificate_distinct {Ahat P₁ Q' : Matrix n n ℂ}
    (hsplit : Ahat = P₁ + Q')
    (hP₁ : P₁.PosSemidef) (hQ' : Q'.IsHermitian)
    {s₁ s₂ p N : ℕ}
    (hrank : P₁.rank ≤ s₁) (htr : rtrace P₁ ≤ (s₁ : ℝ))
    (hpos : posIndex hQ' ≤ s₂ + p)
    (hN : s₁ + 2 * s₂ + 2 * p ≤ N) :
    (4 * rtrace Ahat - (N : ℝ) - frobSq Ahat) / 2 ≤ (s₁ + s₂ + p : ℝ) := by
  have h := rank_trace_ineq_two hP₁ hQ' hrank hpos
  have htrace : rtrace Ahat = rtrace P₁ + rtrace Q' := by
    rw [hsplit, rtrace_add]
  have hfrob : frobSq Ahat = frobSq (P₁ + Q') := by rw [hsplit]
  have hNcast : (s₁ : ℝ) + 2 * s₂ + 2 * p ≤ (N : ℝ) := by exact_mod_cast hN
  have hbcast : ((s₂ + p : ℕ) : ℝ) = (s₂ : ℝ) + (p : ℝ) := by push_cast; ring
  rw [hbcast] at h
  linarith

/-- The article's "a fortiori" reading of the main branch: the same lower
    bound holds for `s₁ + s₂` (and indeed for any count dominating `s₁`). -/
theorem ranktrace_certificate_add {Ahat P₁ Q' : Matrix n n ℂ}
    (hsplit : Ahat = P₁ + Q')
    (hP₁ : P₁.PosSemidef) (hQ' : Q'.IsHermitian)
    {s₁ s₂ p N : ℕ}
    (hrank : P₁.rank ≤ s₁) (htr : rtrace P₁ ≤ (s₁ : ℝ))
    (hpos : posIndex hQ' ≤ s₂ + p)
    (hN : s₁ + 2 * s₂ + 2 * p ≤ N) :
    4 * rtrace Ahat - 2 * (N : ℝ) - frobSq Ahat ≤ (s₁ + s₂ : ℝ) := by
  have h := ranktrace_certificate hsplit hP₁ hQ' hrank htr hpos hN
  have : (0 : ℝ) ≤ (s₂ : ℝ) := Nat.cast_nonneg s₂
  push_cast
  push_cast at h
  linarith

end ZetaGap
