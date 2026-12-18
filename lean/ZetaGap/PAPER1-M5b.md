Status: 2026-12-12 08:20 CET, by Claude (Opus subagent) for Fredrik. Milestone M5b of the Lean formalization of paper 1, the second Section 5 milestone, as planned in PAPER1-M5a.md ("Plan for M5b"). Worked in the git worktree `wt-m5a` (branch `lean-m5a`, which contains M5a and all of M6a), in parallel with the M6b prover in the main tree. Not committed; not yet reviewed by anyone. No statement of an existing file was changed. The new definitions and theorem statements are candidates until a separate hostile statement review. (Update 17 December 2026: committed in adcb2f0; reviewed in the statement reviews of group D, no FAIL; see the last section.)

# Paper 1 in Lean 4, milestone M5b (partial): Lemma lem:zetaRH as hypotheses, Lemma lem:G, and the first steps of Lemma lem:Ssum

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition); line numbers refer to it and were checked in this session with `grep -n` and `sed -n`. Previous records: `PAPER1-M1.md` ... `PAPER1-M5a.md`. Code: five new files under `lean/ZetaGap/ZetaGap/Paper1/` (1,091 lines) and the umbrella `ZetaGap/Paper1.lean` (five import lines and an M5b header paragraph after the M5a one; `git diff --stat`: 13 insertions, 0 deletions).

| File | Lines | Theorems | Definitions | Content |
| --- | --- | --- | --- | --- |
| `ZetaRH.lean` | 121 | 1 | 1 | Lemma lem:zetaRH as the hypothesis structure `ZetaRHBounds` (section-neutral: imports only `GRHBridge`); the nonvanishing ζ(s) ≠ 0 on Re s > 1/2, s ≠ 1, that it contains |
| `S5Divisor.lean` | 174 | 8 | 1 | τ_j = ζ^j (Dirichlet power), τ_2 = τ, τ_j ≤ τ^{j−1}, the divisor bound τ(n) ≤ C(ε)n^ε, τ_j(n) ≤ C(j,ε)n^ε |
| `S5LemG.lean` | 478 | 20 | 7 | Lemma lem:G, both clauses |
| `S5Perron.lean` | 207 | 12 | 2 | the Perron integral of line 1577 |
| `S5BMellin.lean` | 111 | 3 | 1 | P̂ (line 1560) and b(h) = μ(h)(2πi)^{−1}∫_{(c)}(y/h)^z P̂(z)dz |
| total | 1,091 | 44 | 12 | |

Of the task list (lem:G, lem:Ssum, thm:twisted, lem:Mstar, lem:trivial, thm:cont), Lemma lem:G is complete; Lemma lem:Ssum is started (its first two analytic ingredients); the rest is not started. See "What is left".

## Summary: paper results and their Lean statements

"Exact" means the Lean statement is the paper's statement under the paper's standing assumptions; "stronger" means fewer hypotheses or more uniformity; "weaker" is explained in the row.

| Paper (lines) | Lean | Relation |
| --- | --- | --- |
| **Lemma lem:zetaRH** (1082-1091) | **`ZetaRHBounds`** (structure, five fields; hypothesis, not proved) | exact as a statement (each clause one field, constants C(ε) existential per ε ∈ (0, 1/16]); the clause "1/ζ bounded on {σ ≥ 1/2+ε, |t| ≤ 2}" is stated off s = 1 (see Deviation 1); every field that bounds 1/ζ or ζ'/ζ also asserts ζ(s) ≠ 0 |
| (consequence) | `ZetaRHBounds.riemannZeta_ne_zero`: ζ(s) ≠ 0 for Re s > 1/2, s ≠ 1 | sanity check: the structure contains RH on the half-plane |
| "τ_j(a)τ_j(b) ≪ Z^ε" (1546), the divisor bound | `tauJ j n` := (ζ^j)(n); `tauJ_two` (τ_2 = number of divisors); `exists_card_divisors_le` (τ(n) ≤ C n^ε, n ≥ 1); `exists_tauJ_le` (τ_j(n) ≤ C n^ε, j ≥ 1, n ≥ 1) | standard fact, not in Mathlib at this pin; proved |
| **Lemma lem:G**, first clause (1536-1540) | **`lemG_first j hj ε hε`**: ∃ C ≥ 0, ∀ q ≥ 1, ∀ Z ≥ 1, Σ over the pairs (a,b) ∈ [1,⌊Z⌋]² with ab ≤ Z and `GCond q a b` of τ_j(a)τ_j(b)(ab)^{−1/2} ≤ C Z^{1/2+ε}/q | exact, and stronger in q (any q ≥ 1, not only prime); `GCond q a b` := (a ≡ b [MOD q] ∧ a ≠ b) ∨ q ∣ a + b; C depends on j, ε only |
| **Lemma lem:G**, second clause (1540-1543) | **`lemG_second ε hε c₀`**: ∃ C ≥ 0, ∀ q ≥ 1, W ≥ 1, B ≥ 2, 0 ≤ c ≤ c₀ with c ≤ log 2W: `Summable (lemGTerm q W B c)` and Σ' over ℕ × ℕ of `lemGTerm` ≤ C W^{1/2+ε}/q, where `lemGTerm` is τ(a)τ(b)(ab)^{−1/2+c/log 2W}(1+ab/W)^{−B} on the pairs a, b ≥ 1 with `GCond q a b` and 0 elsewhere | exact, and stronger: uniform in c ∈ [0, c₀] (the paper's ≪_{c,ε}; the sum is increasing in c), any q ≥ 1; absolute convergence proved, so the tsum is not a junk 0 |
| Perron integral (1577): (2πi)^{−1}∫_{(1)} x^z z^{−j−1}dz = 1_{x>1}(log x)^j/j!, j ≥ 1 | **`perron_lineInt`**: for j ≥ 1, c > 0, x > 0, `lineInt (perronKer j x) c` = 1_{x>1}(log x)^j/j!, `perronKer j x z = x^z (z^{j+1})⁻¹`; `integrable_perronKer` (the line integrand is integrable) | exact, stronger (every line Re z = c > 0) |
| P̂(z) := Σ_{j=1}^J p_j j!/(log y)^j z^{−j−1} (1560) | `Phat P Ly z` (Ly = log y; p_j = `P.coeff j`, J = `P.natDegree`) | exact (definition) |
| b(h) as a Mellin integral (implicit in 1577-1580: "Since ... and P(0) = 0, S(ξ,η) = (2πi)^{−2}∫∫ ...") | **`bcoef_eq_lineInt`**: for θ > 0, q ≥ 2, P(0) = 0, h ≥ 1, c > 0, b(h) = μ(h)(2πi)^{−1}∫_{(c)}(y/h)^z P̂(z)dz with y = q^θ; **`lineInt_cpow_mul_Phat`**: (2πi)^{−1}∫_{(c)} x^z P̂(z)dz = 1_{x>1}P(log x/Ly) (in coefficient form) | the single-variable step of the paper's double Mellin representation; the double integral itself is not yet formalised |

Supporting results: `sum_pairW_le` (the core bound below), `sum_classA`, `sum_classB`, `sum_half`, `sum_le_of_injOn` (reindexing of a finite sum by a map injective on it), `weight_le_rankin`, `rpow_le_one_add` (S5LemG); `mellin_perronF` (the Mellin transform of f_j(t) = max(log t,0)^j/j! is ((−s)^{j+1})^{−1} on Re s < 0), `mellinConvergent_perronF`, `norm_inv_pow_le`, `integrable_inv_pow_line` (S5Perron); `eval_eq_sum_Icc` (S5BMellin).

## The hypothesis structure ZetaRHBounds

Verbatim (`ZetaRH.lean`; docstrings shortened):

```lean
structure ZetaRHBounds : Prop where
  zeta_pm : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ C : ℝ, ∀ s : ℂ,
    1 / 2 + ε ≤ s.re → 2 ≤ |s.im| →
      riemannZeta s ≠ 0 ∧
      ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ ε ∧
      ‖(riemannZeta s)⁻¹‖ ≤ C * (|s.im| + 3) ^ ε
  deriv_bounds : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ C : ℝ, ∀ s : ℂ,
    1 / 2 + 2 * ε ≤ s.re → 2 ≤ |s.im| → ∀ j : ℕ, j ≤ 3 →
      ‖iteratedDeriv j riemannZeta s‖ ≤ C * (|s.im| + 3) ^ ε ∧
      ‖iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s‖ ≤ C * (|s.im| + 3) ^ ε
  logDeriv_bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ C : ℝ, ∀ s : ℂ,
    1 / 2 + 2 * ε ≤ s.re → 2 ≤ |s.im| →
      riemannZeta s ≠ 0 ∧
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * (|s.im| + 3) ^ (2 * ε)
  compact_bounds : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ C : ℝ, ∀ s : ℂ,
    1 / 2 + 2 * ε ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 → 1 / 4 ≤ ‖s - 1‖ →
      riemannZeta s ≠ 0 ∧
      (∀ j : ℕ, j ≤ 3 →
        ‖iteratedDeriv j riemannZeta s‖ ≤ C ∧
        ‖iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s‖ ≤ C) ∧
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C
  inv_bounded_low : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ C : ℝ, ∀ s : ℂ,
    1 / 2 + ε ≤ s.re → |s.im| ≤ 2 → s ≠ 1 →
      riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ C
```

Field by clause: `zeta_pm` is "for σ ≥ 1/2+ε and |t| ≥ 2, |ζ(s)|^{±1} ≤ C(ε)(|t|+3)^ε" (1084-1085); `deriv_bounds` is the clause on ζ^{(j)}, (1/ζ)^{(j)}, j ≤ 3 (1085-1087); `logDeriv_bound` the clause on ζ'/ζ (1087-1088); `compact_bounds` "the same functions are bounded by C(ε) on {1/2+2ε ≤ σ ≤ 2, |t| ≤ 2, |s−1| ≥ 1/4}" (1088-1090), read as ζ^{(j)}, (1/ζ)^{(j)} (j ≤ 3) and ζ'/ζ; `inv_bounded_low` "1/ζ is bounded on {σ ≥ 1/2+ε, |t| ≤ 2}" (1090-1091).

How RH enters. The paper's lemma assumes the Riemann hypothesis and cites Titchmarsh §14.2 (Theorem 14.2, (14.2.5)-(14.2.6)) with Cauchy's formula for the derivatives (1093-1098). In Lean the hypothesis is Mathlib's `RiemannHypothesis` (grh-lean proves it as `riemannHypothesis`; for the zeros in the open strip the project's `RiemannHypothesisStrip` follows from `DirichletLZerosOnLine` by `riemannHypothesisStrip_of_grh`, GRHBridge.lean). The implication RH ⇒ `ZetaRHBounds` is Titchmarsh's theorem and is not formalised; it was not attempted (the optional task). Consumers take `(hZ : ZetaRHBounds)` as an explicit hypothesis. The structure is not vacuous: each field is true under RH (Titchmarsh §14.2 gives |ζ(s)|^{±1} = exp(o(log t)) uniformly on σ ≥ 1/2+ε; Cauchy's formula on discs of radius ε; continuity on compact subsets of {Re s > 1/2} ∖ {1}, where ζ has no zero under RH; |1/ζ| ≤ ζ(2) on Re s ≥ 2). `ZetaRHBounds.riemannZeta_ne_zero` derives from it the nonvanishing that RH gives on Re s > 1/2.

The consumers of Lemma lem:zetaRH in the paper: Section 4, lines 1129, 1131 (proof of lem:Dnu), 1328 and 1343 (proof of lem:scaling); Section 5, line 1602 (lem:Ssum(a)), and through "1/ζ ≪ (1+|Im|)^ε there by the Riemann hypothesis", line 1592 (lem:Ssum(b)). The file imports no Section 4 or 5 file, so the Section 4 prover can import it.

## Proofs in brief

* Divisor bound (`S5Divisor.lean`): τ(n) = ∏_{p^a∥n}(a+1) (Mathlib's `Nat.card_divisors`), n^ε = ∏ p^{aε} (`Nat.prod_factorization_pow_eq_self`); for p ≥ N := ⌈2^{1/ε}⌉, p^ε ≥ 2 and a+1 ≤ 2^a ≤ p^{aε}; for p < N, a+1 ≤ K(1 + aε log 2) ≤ K·2^{aε} ≤ K p^{aε} with K = max(1, 1/(ε log 2)); so τ(n) ≤ K^N n^ε. τ_{j+1}(n) = Σ_{d|n} τ_j(d) (`coe_mul_zeta_apply`) and τ(d) ≤ τ(n) give τ_{j+1} ≤ τ^j; then ε/j in place of ε.
* Lemma lem:G (`S5LemG.lean`). Core bound `sum_pairW_le`: for δ > 0, q ≥ 1 and every finite set of pairs a, b ≥ 1 with `GCond q a b`, Σ(ab)^{−1−δ} ≤ K(δ)/q, K(δ) = 2(1+2^{1+δ})ζ(1+δ)². By symmetry (a ↔ b) it suffices to treat b ≤ a; then either a ≡ b, a > b, reindexed by (b, r), a = b + rq, a ≥ rq (`sum_classA`), or q ∣ a+b, reindexed by (b, r), a + b = rq, a ≥ rq/2 (`sum_classB`); both maps are injective and the sums are bounded by q^{−1}Σ_{b,r}b^{−1−δ}r^{−1−δ}. First clause: τ_j(a)τ_j(b) ≤ C²(ab)^{ε/2} and, for ab ≤ Z, (ab)^{−1/2} ≤ Z^{1/2+ε}(ab)^{−1−ε} (Rankin), so the sum is ≤ C²Z^{1/2+ε}K(ε/2)/q. Second clause: with e = c/log 2W ∈ [0,1], n^e = e^c(n/2W)^e ≤ e^c(1+n/W), (1+n/W)^{−B} ≤ (1+n/W)^{−2} and (1+n/W)^{−1} ≤ (W/n)^σ for σ = 1/2+ε' ∈ [0,1] (`weight_le_rankin`), so each term is ≤ C²e^{c₀}W^{1/2+ε}(ab)^{−1−ε'/2} with ε' = min(ε, 1/4); summability and the bound follow from the finite-sum bound (`summable_of_sum_le`, `Real.tsum_le_of_sum_le`).
* Perron integral (`S5Perron.lean`): Mathlib's `mellinInv_mellin_eq` at σ = −c for f_j(t) = max(log t, 0)^j/j!, which is continuous on (0,∞) since j ≥ 1. Its Mellin transform: f_j = 0 on (0,1]; on (1,∞) the substitution t = e^u (`integral_comp_exp_Ioi`) gives ∫_0^∞ u^j e^{su}du/j! = Γ(j+1)(−s)^{−j−1}/j! (M4b's `integral_cpow_mul_exp_neg_mul_Ioi_complex`). Vertical integrability: |c+iy|^{−j−1} ≤ c^{−(j−1)}max(1,c^{−2})(1+y²)^{−1}. Finally y ↦ −y (`integral_neg_eq_self`).
* b(h) (`S5BMellin.lean`): P(x) = Σ_{j=1}^J p_j x^j (P(0) = 0); the finite sum of Perron integrals with weights p_j j!/(log y)^j gives 1_{y/h>1}P(log(y/h)/log y); for h = y both sides are 0 (b(y) = μ(y)P(0) = 0, and the Perron integral vanishes at x = 1), and for h > y both sides vanish.

## Deviations

1. **`inv_bounded_low` is stated for s ≠ 1.** The paper's region {σ ≥ 1/2+ε, |t| ≤ 2} contains s = 1, where 1/ζ is the holomorphic function with value 0; Mathlib's `(riemannZeta 1)⁻¹` is the inverse of a junk finite value. A bound at that single point would be a statement about the junk value. Consumers integrate over lines or evaluate off s = 1; a consumer that needs the value of 1/ζ at s = 1 must use a separate argument (continuity). Consumer checked: lem:Ssum(b) uses 1/ζ(1+ξ+z) on Re z = ε (line 1592), where 1 + ξ + z = 1 only at the single point z = −ξ of the line (a null set).
2. **Nonvanishing is part of the fields.** Each field that bounds (ζ(s))^{−1} or ζ'/ζ also asserts ζ(s) ≠ 0, so the bounds cannot be satisfied by Lean's x^{−1} = 0 at x = 0. This is implicit in the paper ("|ζ(s)|^{±1}", "1/ζ is bounded").
3. **Lemma lem:G is proved by Rankin's trick, not by the paper's harmonic sums and dyadic blocks** (lines 1546-1555). The statements are the paper's; the proof bounds both sums by one estimate Σ(ab)^{−1−δ} ≪_δ 1/q over the two classes of pairs, proved by the paper's own reindexing (a = b + rq; a + b = rq). The constant in the first clause depends on j, ε; in the second on c₀, ε (uniform for c ∈ [0, c₀]).
4. **"a ≡ −b (mod q)"** is `q ∣ a + b`, as in M5a's `orth_nat`; q ≥ 1 arbitrary (the paper's q is prime; Lemma lem:G does not use primality).
5. **The first sum of lem:G as a Finset sum** over [1, ⌊Z⌋]² filtered by ab ≤ Z and `GCond`: every pair a, b ≥ 1 with ab ≤ Z lies in [1, ⌊Z⌋]², so this is the paper's sum.
6. **The Perron integral** is stated with `lineInt` (M4a's (2π)^{−1}∫ f(c+iy)dy = (2πi)^{−1}∫_{(c)} f(z)dz), z^{−j−1} written `(z ^ (j + 1))⁻¹` (no branch of cpow), for every c > 0 instead of c = 1.

## Junk-value audit

* `riemannZeta 1` (junk): excluded from every region of `ZetaRHBounds` (|t| ≥ 2; |s−1| ≥ 1/4; s ≠ 1).
* x^{−1} = 0 at 0: every bounded (ζ(s))^{−1} or ζ'/ζ is paired with ζ(s) ≠ 0. `iteratedDeriv` is evaluated only on open sets where ζ, and under RH 1/ζ, are holomorphic.
* `Real.rpow` at 0: `pairW δ (a,b)` and `prodW` vanish (0^{−(1+δ)} = 0) when a or b is 0; they are used only on pairs with a, b ≥ 1, and `prodW`'s zero terms only help (the bound Σ prodW = ζ(1+δ)² is exact because the n = 0 term of `zsum` is 0).
* tsum: `lemG_second` proves `Summable (lemGTerm …)` together with the bound; `zsum` and `tsum_prodW` use `summable_rpow_neg` (exponent < −1).
* Integrals: `perron_lineInt` comes with `integrable_perronKer`; `mellinInv_mellin_eq` is applied with its integrability and continuity hypotheses proved (`mellinConvergent_perronF`, vertical integrability, `continuousAt_perronF`). The `lineInt` in `bcoef_eq_lineInt` is a finite sum of integrable terms (`integral_finsetSum` with `integrable_perronKer`).
* cpow: base x > 0 (y/h > 0) in `perronKer`; (z^{j+1})^{−1} on Re z = c > 0, where z ≠ 0 (`continuous_inv_pow_line`).
* Division: log y > 0 (y = q^θ > 1 for q ≥ 2, θ > 0) in `bcoef_eq_lineInt`; log 2W > 0 in `lemG_second`; q ≥ 1 in the bounds C/q.
* Parenthesisation checked with `set_option pp.parens true` on `lemG_second` and `perron_lineInt` (scratch files in the session scratchpad): the bound is (C · W^{1/2+ε})/q; the exponent of W is 1/2 + ε; the right side of `perron_lineInt` is the cast of the whole `if`.

## Verification output

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged), 08:10 CET:

```
Build completed successfully (8893 jobs).
```

`lake env lean` on each of the five files: no warnings.

Greps over the five files: `grep -nE "sorry|admit|native_decide|^axiom" ZetaGap/Paper1/{ZetaRH,S5Divisor,S5LemG,S5Perron,S5BMellin}.lean` — no output (exit 1).

Axioms: `#print axioms` on each of the 44 theorems of the five files and on `theorem11_of_moments` (scratch file importing `ZetaGap.Paper1`, names generated by `perl -ne 'print … if /^(@\[[^\]]*\]\s*)?(protected\s+|private\s+)?(?:theorem|lemma)\s+([^\s(`]+)/'`, run with `lake env lean`), summarised with `sort | uniq -c`:

```
  44 [propext, Classical.choice, Quot.sound]
   1 [propext]
```

(the one with `[propext]` only is `GCond_comm`). Among them, verbatim:

```
'ZetaGap.Paper1.ZetaRHBounds.riemannZeta_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.exists_card_divisors_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.exists_tauJ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.GCond_comm' depends on axioms: [propext]
'ZetaGap.Paper1.sum_pairW_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemG_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemG_second' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.mellin_perronF' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.integrable_perronKer' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.perron_lineInt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lineInt_cpow_mul_Phat' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.bcoef_eq_lineInt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Name clashes: the 55 declaration names of the five files were grepped (as `theorem|lemma|def|structure|abbrev <name>`) over `ZetaGap/` of this worktree and, read-only, over the main tree's `lean/ZetaGap/ZetaGap/` (which at 08:15 CET contains the M6b files `S4ColumnMellin`, `S4Decomp`, `S4Delta`, `S4GaussInduced`, `S4Split`): no clash; no file of the main tree mentions `ZetaRH`, `zetaRH`, `tauJ` or `Phat`. Merge note: if M6b introduces its own τ_4 or a zeta-RH structure before this branch is merged, it should use `tauJ 4` and `ZetaRHBounds` from these files instead.

Files changed outside the new files: `ZetaGap/Paper1.lean` only. Not changed: toolchain, Mathlib pin, lakefile, manifest, every other `Paper1/*.lean` file, the vendored `Upstream/`.

## Findings about the paper

No error found in the statements formalised (lem:G both clauses, the Perron integral of line 1577, the definition of P̂); each held as written. The paper's proof of lem:G (lines 1546-1555) was checked step by step against the Lean proof's needs: the bounds 2Z^{1/2}q^{−1}Σ_{b≤Z/q}b^{−1} and 4Z^{1/2}q^{−1}Σ_{r≤2Z/q}r^{−1}, and (ab)^{c/log 2W} ≤ e^c2^i on 2^iW ≤ ab < 2^{i+1}W (which uses c ≤ log 2W), are correct; the case a < b is the symmetric one and is left implicit.

1. Remark (not an error), lines 1090-1091: "1/ζ is bounded on {σ ≥ 1/2+ε, |t| ≤ 2}" includes s = 1, where 1/ζ means the holomorphic continuation (value 0). Formalised off s = 1 (Deviation 1).
2. Remark (not an error), lines 1093-1096: the derivative bounds for |t| ≥ 2 come from Cauchy's formula on discs of radius ε, which reach |t| ≥ 2 − ε, slightly outside the range |t| ≥ 2 of the first clause; this is covered by continuity on the compact part (as the proof says for the last statements) and does not affect the lemma.
3. Planning remark (not about correctness): Theorem thm:twisted uses only Lemma lem:Ssum(b) (line 1723) and Lemma lem:Mstar uses lem:Ssum(a) (line 1780); lem:trivial uses only the trivial bound |S| ≪ L³ (line 1805). So thm:twisted and lem:trivial can be formalised once lem:Ssum(b) is done, before the residue calculus of lem:Ssum(a).
4. Planning remark: the statement of thm:twisted (lines 1649-1659) says that 𝓜_κ "extends holomorphically to α + β = 0"; 𝓜_κ is defined only for α + β ≠ 0 (lines 1643-1647), where ζ(1+α+β) is finite. In Lean, 𝓜_κ must be stated as "there is a function holomorphic on the polydisc that equals the defining formula off α + β = 0", since Mathlib's `riemannZeta 1` is a junk value and the defining formula at α + β = 0 would use it.

## What is left (M5b continued)

1. **Lemma lem:Ssum** (lines 1563-1647), from `ZetaRHBounds`. Done: the Perron integral and b(h) as a Mellin integral. Remaining, in order:
   a. The double Mellin representation S(ξ,η) = (2πi)^{−2}∫_{(1)}∫_{(1)} y^{z+w}F(z,w)P̂(z)P̂(w)dz dw (line 1578), with F as the double Dirichlet series Σ_{h,k}μ(h)μ(k)(h,k)^{1+ξ+η}h^{−1−ξ−z}k^{−1−η−w}: insert `bcoef_eq_lineInt` for b(h) and b(k), extend the finite sum over h, k ≤ y to all h, k ≥ 1 (the integrals vanish for h > y), and interchange sum and double integral (absolute convergence on Re z = Re w = 1 for Re ξ, Re η ≥ −1/4 − C/L).
   b. The Euler product F = ζ(1+z+w)/(ζ(1+ξ+z)ζ(1+η+w))·A (lines 1580-1586) and A holomorphic and bounded where the three real parts are ≥ 1/2 + δ, A(0,0,0,0) = 1. This needs an Euler product for a double Dirichlet series with multiplicative coefficients in pairs; Mathlib has Euler products for single series only.
   c. Part (b): move both lines to Re z = Re w = ε (no pole crossed), with 1/ζ ≪ (1+|Im|)^ε from `ZetaRHBounds.zeta_pm`/`inv_bounded_low` and |ζ(1+z+w)| ≤ ζ(1+2ε); horizontal segments → 0 by |P̂(z)| ≪ |z|^{−2}. M3b's `lineIntegral_shift` applies in each variable separately.
   d. Part (a): the residue calculus of lines 1592-1646 (shifts to Re = −1/4+ε, the poles z = 0, w = 0, w = −z, 𝒵(s) = sζ(1+s), the double residue at (0,0) via circles, the integral 1/(z+w) = log y∫_0^1 y^{−(z+w)x}dx + …). The largest item; residues of order j + 1 appear, which `S5PoleShift.lean` (simple poles) does not cover; the circle integrals can use Mathlib's Cauchy integral formula.
2. **Theorem thm:twisted** (1649-1730) from prop:afe (`afe`), lem:orth (`orth_nat`), lem:stirling (`exists_norm_VK_le` at B = 3, `exists_norm_XK_le`), lem:G (`lemG_second`), lem:Ssum(b), and ζ(1/2+it) ≪ (1+|t|)^{1/2} (line 1722, convexity, not from RH: a separate input or a proof from Mathlib's functional equation). The statement needs the holomorphic extension of 𝓜_κ (finding 4).
3. **Lemma lem:trivial** (1792-1814) from thm:twisted and partial summation; **Lemma lem:Mstar** (1752-1790) from thm:twisted and lem:Ssum(a); **Theorem thm:cont** (1816-1866) from both, lem:stirling(c) (`ellHalf_sub_Lq_le`, M2b; "real and even" is used at line 1845 only through |ℓ_κ − L| ≤ L/2, i.e. the first inequality) and the weight lemmas (M3a).

Estimate for the remainder: lem:Ssum 2,000-3,000 lines (b of 1.a-1.c about 1,000), thm:twisted 800-1,200, the other three 800-1,200.

## Where the time went

`ZetaRH.lean` built at the first attempt. `S5Divisor.lean`: two rounds (deprecated names, an implicit argument of `prod_congr`). `S5LemG.lean`: the core reindexing and both clauses built at the first attempt each. `S5Perron.lean`: two rounds (a false auxiliary lemma for t ≤ 0, since log of a negative real is log of its absolute value, corrected to 0 < t ≤ 1; `IntegrableOn.congr_fun` syntax; a real-valued majorant for `Integrable.mono'`). `S5BMellin.lean`: three short rounds (the cast of (2π)^{−1} in `lineInt`, `Finset.Ico`/`Icc`, a `div_pow`). The decision to stop at this point: lem:Ssum's remaining steps 1.a-1.d are each larger than everything done in this session, and nothing unfinished may enter the tree.

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group D (`PAPER1-D-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-D-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) found no FAIL. Changes (documentation only; no Lean statement changed):

* Line numbers (Opus): P̂ is defined on TeX line 1560, cited as 1561 here (Files table and statement table) and in S5BMellin.lean (header and the docstring of `Phat`); corrected. Fable's spot check had accepted 1561.
* Optional docstring note applied: the field `compact_bounds` of `ZetaRHBounds` (ZetaRH.lean) now says that j = 0 includes ζ and 1/ζ themselves (Opus). The step RH ⇒ `ZetaRHBounds`, not formalised at the reviewed commit, is proved in M8 (`zetaRHBounds_of_GRH`, M8Zeta.lean); the header of ZetaRH.lean was updated accordingly (group G reviews).
* Not applied (optional cleanups that would change statements, or new lemmas): `exists_norm_XK_le` carries ‖α‖, ‖β‖ ≤ 1/8 beside the C₀/L bound (both reviews; harmless); a named integrability lemma for `Dker` on Re u = 1 (both reviews).
