Status: 2026-12-10 22:51 CET, hostile statement-fidelity review of commit 107e808 (paper 1, Lean milestone M2b), by Claude (Fable subagent) for Fredrik. Read-only: no file of the milestone was changed. Proofs were not re-verified (kernel-checked; axioms re-confirmed in a scratch file: `theorem11_of_rest6` depends on [propext, Classical.choice, Quot.sound] only). This review compares the one new trusted statement (`ExplicitFormulaInputs.explicit_formula`) and the new definitions with the TeX of `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition; line numbers refer to it), re-derives the explicit formula independently of the paper to decide whether the field is a true theorem, and checks the trust boundary. Two scratch files (`Check1.lean`, `Check2.lean`, outside the repo) were used for `#check` with `pp.parens`, `#print`, `#print axioms` and small parse/junk-value tests.

# Paper 1, M2b: hostile review of statement fidelity and trust boundary

## Verdicts

| Item | Verdict |
| --- | --- |
| 1. `explicit_formula` clause by clause against Proposition 6.1 | HOLDS WITH MINOR POINTS (documentation only) |
| 2. Truth of the field for every F it quantifies over | HOLDS |
| 3. Not stronger than the source; more elementary than the fields it replaces | HOLDS |
| 4. The new definitions (`kappa`, `ellHalf`, `fourierHat`, `CondH`, `EntireEvenReal`, `smooth`, `smoothC`, `gTerm`) | HOLDS WITH MINOR POINTS (documentation only) |
| 5. Types of `win_sum_holds`/`wout_sum_holds`, `theorem11_of_rest6`; existing statements unchanged | HOLDS |
| 6. Satisfiability of `ExplicitFormulaInputs` jointly with `Paper1InputsRest` | HOLDS |
| 7. `#print axioms theorem11_of_rest6` | HOLDS |

No FAIL. Nothing found makes `theorem11_of_rest6` vacuous: the one new field is the classical explicit formula with exactly the paper's hypotheses, it is a true theorem for every F admitted by the hypotheses (item 2), and it carries no family average, no comparison weight and no standing assumption. The minor points are three line references in comments.

## 1. `explicit_formula` (ExplicitFormula.lean:63-90) against Proposition 6.1 (lines 1869-1891)

The `#check` with `set_option pp.parens true` (scratch) prints the field as

```
∀ (q : ℕ) [NeZero q], Nat.Prime q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
  ∀ (F : ℂ → ℂ), EntireEvenReal F → CondH F →
    (Summable fun ρ => ↑(mult χ ↑ρ) * F ((↑ρ - 1/2) / I)) ∧
    (Summable fun n => ↑(Λ n) / ↑√↑n * (χ ↑n + (starRingEnd ℂ) (χ ↑n)) * fourierHat F (Real.log ↑n)) ∧
    (∑' (ρ : ↑(zerosStrip χ)), ↑(mult χ ↑ρ) * F ((↑ρ - 1/2) / I))
      = (↑(2 * Real.pi)⁻¹ * (∫ (t : ℝ), ↑(ellHalf (kappa χ) q t) * F ↑t))
        - (∑' (n : ℕ), ↑(Λ n) / ↑√↑n * (χ ↑n + (starRingEnd ℂ) (χ ↑n)) * fourierHat F (Real.log ↑n))
```

* Hypotheses. `q.Prime` is the standing "Let q ≥ 3 be a prime" (line 66); it is what makes every non-principal χ primitive (line 67-68), without which the formula is false (imprimitive χ would need log(q*/π) and extra Euler-factor terms). q = 2 is admitted by the Lean field but the hypothesis χ ≠ 1 is then unsatisfiable (one character mod 2), so no claim is made beyond the paper. `χ ≠ 1` is "non-principal". `EntireEvenReal F` is lines 1869-1870 ("entire function, even and real on ℝ"): `Differentiable ℂ F`, `∀ z, F (−z) = F z`, `∀ t : ℝ, (F t).im = 0`. Evenness is asked on all of ℂ, which for an entire function is equivalent to evenness on ℝ (identity theorem); not stronger. `CondH F` is (H), lines 1872-1875, with the four parameters existentially quantified in the same order and with the same constraints: `0 ≤ h`, `0 < c`, `0 ≤ X`, `0 < σ₁ ∧ σ₁ ≤ 1`, and the bound `∀ x y, |y| ≤ 3/2 → ‖F(x + yI)‖ ≤ c (1+|x|)^h exp(−(max(|x|−X) 0)² / σ₁²)`. The `#print CondH` output shows the parenthesization `(-((max (|x| - X) 0) ^ 2)) / (σ₁ ^ 2)`, i.e. −(|x|−X)₊²/σ₁² and not (−(|x|−X)₊)²/σ₁²; also confirmed by `example (a s : ℝ) : (-(max a 0) ^ 2 / s ^ 2) = (-((max a 0) ^ 2)) / s ^ 2 := rfl`. h is a real number; the paper writes "h ≥ 0" without integrality and uses it only through ≪_h, so this is the paper's reading, and in any case Appendix B's proof is insensitive to h ∈ ℝ (see item 2). Parity κ is not a hypothesis but `kappa χ` (item 4).
* The zero set and multiplicity. `zerosStrip χ = {ρ | IsZero χ ρ}` with `IsZero χ ρ := LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1` (Defs.lean:24-25, 149) is "the zeros of L(s,χ) in 0 < Re s < 1" (line 1883-1884) for Mathlib's analytically continued `DirichletCharacter.LFunction`, reviewed in M1. `mult χ ρ = analyticOrderNatAt (LFunction χ) ρ` (Defs.lean:35-36) is the multiplicity; for χ ≠ 1 it is ≥ 1 at every zero (`one_le_mult_of_isZero`, M1). The paper's Σ_ρ "with multiplicity" is the Lean Σ over distinct ρ of m_ρ · w̃(ρ). Exact.
* w̃(ρ). `F ((ρ.1 − 1/2) / I)` is w((s − 1/2)/i) at s = ρ (line 1870). Exact.
* ŵ. `fourierHat F u = (2π)⁻¹ * ∫ τ : ℝ, F τ * exp(−(I τ u))` (ExplicitFormula.lean:50-51) is ŵ(u) := (2π)⁻¹∫_ℝ w(τ)e^{−iτu}dτ of Lemma 2.3(e), line 266, with w = F|_ℝ; the statement of Section 6 says "define ŵ as in Lemma 2.3(e)" (line 1871). The sign in the exponent and the factor (2π)⁻¹ are the paper's. Exact.
* ℓ_κ. `ellHalf κ q t = Real.log (q/π) + (Complex.digamma (1/4 + κ/2 + I t/2)).re`. Line 191-192: ℓ_κ(s) = log(q/π) + ½ψ((1−s+κ)/2) + ½ψ((s+κ)/2). At s = 1/2 + it the two arguments are 1/4 + κ/2 ∓ it/2, complex conjugates; ψ(z̄) = conj ψ(z), so the sum is Re ψ(1/4 + κ/2 + it/2). This is the form Appendix B itself writes (lines 2534-2538). `Complex.digamma = logDeriv Gamma` (checked by `#print`), which is Γ'/Γ = ψ wherever Γ is differentiable and non-zero, in particular at Re z = 1/4, 3/4. Exact; the identity between the two-term and the real form is not proved in Lean and need not be (nothing uses the two-term form), see item 4.
* The n-sum. The paper sums over n ≥ 2; Lean over all of ℕ. n = 0: `vonMangoldt 0 = 0` (checked by `simp`), and `Real.sqrt 0 = 0`, `Real.log 0 = 0` only make 0/0 = 0 in Lean, so the term is 0 either way; n = 1: `vonMangoldt 1 = 0` (checked). `χ n + starRingEnd ℂ (χ n)` is χ(n) + χ̄(n). `Λ(n)/√n` is `↑(Λ n) / ↑√↑n` in ℂ. Exact.
* The integral. `(2π)⁻¹ * (∫ t : ℝ, ↑(ellHalf (kappa χ) q t) * F ↑t)` is parenthesised; the `pp.parens` print confirms the tsum is subtracted from the product, not swallowed by the integral body (the misparse of the record's first draft is not in the committed field). The integrand ℓ_κ(1/2+it) w(t) is real-valued in the paper and `↑(real) * F ↑t` with `(F t).im = 0` here; same value. Integrability (so that the Bochner integral is the integral): F is continuous, `ellHalf` is continuous (`continuous_ellHalf`), |ℓ_κ(1/2+it)| ≤ L + log(|t|+2) + 6 (Lemma 5.2(c)) and |F(t)| ≤ c(1+|t|)^h e^{−(|t|−X)₊²/σ₁²} by (H) at y = 0, so the integrand is integrable for every admissible F. The statement is therefore neither accidentally false nor strengthened through the junk value 0.
* Summability. The field asserts `Summable` of both families in ℂ; by `summable_norm_iff` (finite-dimensional, checked in scratch) this is absolute convergence, which is exactly "both sides converging absolutely" (line 1890). It is asserted, not assumed, so the junk value tsum = 0 cannot make the identity easier. Both are true (item 2).
* Binders. There is no constant and no threshold: the field is an identity for every q, χ, F. Nothing to misplace.

Minor points (documentation):

* M2b-D1. ExplicitFormula.lean:14 lists "lines 179-194, 311, 1869-1877" as the sources of the objects defined. Line 311 is inside the proof of Lemma 2.3(d) (the decomposition of w − 1_S) and defines none of them; ŵ is defined at line 266. Fix: "lines 180-193, 266, 1869-1877".
* M2b-D2. The docstring of `ellHalf` (ExplicitFormula.lean:45) and the header say "lines 190-193"; the definition of ℓ_κ is at lines 189-192 (`\ell_\kappa(s):=` is line 191). Harmless; fix to "lines 189-192" if the file is touched.
* M2b-D3. PAPER1-M2b.md says "ExplicitFormula.lean:58-91" for the field; the structure is lines 63-90 (docstring 64-80, field 81-90). Harmless.

## 2. Truth of the field

The question is whether, for every prime q, every χ ≠ 1 mod q and every F with `EntireEvenReal F ∧ CondH F`, the three conjuncts hold. I re-derived the formula from the completed L-function rather than from the paper's proof, and compared it with Hughes–Rudnick (2.1) and Iwaniec–Kowalski Theorem 5.12 from memory (the two papers were not downloaded; the paper's own footnote at lines 1893-1899 records the misprint in HR's Gamma term, so the comparison with HR is on the structure: sign, (2π)⁻¹, n^{−1/2}, χ(n)+χ̄(n), Fourier normalisation).

* Setting. Λ(s,χ) := (q/π)^{s/2} Γ((s+κ)/2) L(s,χ) is entire for primitive χ ≠ 1 (q prime), its zeros are the zeros of L in 0 < Re s < 1 with the same multiplicities (the trivial zeros at s = −κ−2k, including s = 0 for even χ, are cancelled by the Gamma poles; Λ(0) = ε Λ(1,χ̄) ≠ 0), and Λ'/Λ(s,χ) = ½log(q/π) + ½ψ((s+κ)/2) + L'/L(s,χ), which is the paper's Ξ'/Ξ (lines 2506-2508). Λ(s,χ) = ε Λ(1−s,χ̄) gives Λ'/Λ(s,χ) = −Λ'/Λ(1−s,χ̄).
* Contour. The residue theorem on the rectangles −1 ± iU, 2 ± iU with U between zeros, and w̃ decaying like a Gaussian in U on the horizontal sides (this is where (H) with |y| ≤ 3/2 enters: w̃(x+iU) = w(U − i(x−1/2)) and |x − 1/2| ≤ 3/2 for x ∈ [−1,2]), gives Σ_ρ m_ρ w̃(ρ) = (2πi)⁻¹[∫_{(2)} − ∫_{(−1)}] Λ'/Λ(s,χ) w̃(s) ds. The sum converges absolutely because |w̃(ρ)| ≤ c(1+|γ|)^h e^{−(|γ|−X)₊²/σ₁²} (|β − 1/2| < 1/2 ≤ 3/2) and N(t+1,χ) − N(t,χ) ≪ log(q(|t|+2)); this is the first conjunct.
* Reflection. Substituting s ↦ 1−s on the line Re s = −1 reverses the orientation, and w̃(1−s) = w(−(s−1/2)/i) = w̃(s) by evenness, so −∫_{(−1)} Λ'/Λ(s,χ) w̃(s) ds = ∫_{(2)} Λ'/Λ(s,χ̄) w̃(s) ds. Hence Σ_ρ w̃(ρ) = (2πi)⁻¹∫_{(2)} [log(q/π) + ψ((s+κ)/2) + L'/L(s,χ) + L'/L(s,χ̄)] w̃(s) ds (κ is the same for χ and χ̄). This is the paper's display at lines 2524-2527.
* Archimedean term. log(q/π) + ψ((s+κ)/2) is holomorphic on Re s > −κ ⊇ Re s > 0 and grows like log|s|; the line moves from 2 to 1/2 (Gaussian decay of w̃ on horizontal segments inside |Im(s − 1/2)| ≤ 3/2 again). On s = 1/2 + it, ds = i dt, giving (2π)⁻¹∫ [log(q/π) + ψ(1/4 + κ/2 + it/2)] w(t) dt. Since w is even and real on ℝ and Im ψ(1/4 + κ/2 + it/2) is odd in t, the imaginary part integrates to 0 and the term is (2π)⁻¹∫ [log(q/π) + Re ψ(1/4 + κ/2 + it/2)] w(t) dt = (2π)⁻¹∫ ℓ_κ(1/2+it) w(t) dt = the Lean `(2π)⁻¹ * ∫ ellHalf (kappa χ) q t * F t`.
* Dirichlet term. On Re s = 2, L'/L(s,χ) + L'/L(s,χ̄) = −Σ_n Λ(n)(χ(n)+χ̄(n)) n^{−s}, and Σ_n Λ(n) n^{−2} ∫|w̃(2+it)| dt < ∞ by (H) at |y| = 3/2 (the boundary value is included in `|y| ≤ 3/2`), so the sum and the integral commute. For each n the line of (2πi)⁻¹∫ n^{−s} w̃(s) ds moves to Re s = 1/2 (w̃ entire, same decay), where it equals n^{−1/2}(2π)⁻¹∫ w(t) e^{−it log n} dt = n^{−1/2} ŵ(log n) with ŵ as in `fourierHat`. The sign is minus. This is the Lean tsum, including its summability: shifting the Fourier integral to Im τ = −3/2 (allowed by (H) with |y| = 3/2 and the entire F) gives |ŵ(u)| ≤ e^{−3u/2}(2π)⁻¹∫|w(τ − 3i/2)| dτ for u ≥ 0, so the n-th term is ≪ Λ(n) n^{−2}, summable; this is the second conjunct.
* Comparison with the literature. HR (2.1), in the paper's normalisation, is Σ_γ h(γ) = (2π)⁻¹∫ h(r)[log q + G_χ(r)] dr − Σ_n Λ(n) n^{−1/2}(χ(n)+χ̄(n)) ĥ(log n) with ĥ(u) = (2π)⁻¹∫ h(r)e^{−iru} dr (HR's ĥ(ξ) = ∫ h e^{−2πixξ} evaluated at ξ = log n/2π, times their 1/2π): same sign, same factor, same Fourier normalisation; the archimedean term is the paper's ℓ_κ(1/2+it) once HR's misprinted G_χ is corrected (footnote, lines 1893-1899). IK Theorem 5.12 is the same identity written with the gamma factor's logarithmic derivative integrated against the test function and with the Dirichlet coefficients Λ_f(n) = Λ(n)χ(n); the χ̄ term is the dual. No factor 2 or 2π and no sign is missing; there is no pole term (χ ≠ 1) and no trivial-zero term (the sum is over the strip, the Gamma factor accounts for the trivial zeros).
* Real h. Every step above uses h only through the integrability of (1+|x|)^h e^{−(|x|−X)₊²/σ₁²} and the decay of (1+U)^h e^{−(U−X)²/σ₁²}; both hold for any real h ≥ 0. The field is true for the whole class it quantifies over.

Counter-readings tried and rejected: (i) the imprimitive case making the formula false — excluded by `q.Prime`; (ii) a convergence failure of the n-sum for ŵ without compact support — excluded by the shift to Im τ = ∓3/2, which is why (H) is stated for |y| ≤ 3/2 and not only on ℝ; (iii) the integral being the junk 0 — excluded by integrability (item 1); (iv) a missing s = 0 term for even χ — the trivial zero at 0 is outside the open strip and cancelled in Λ; (v) the pole of ψ((s+1)/2) at s = −1 lying on the contour for odd χ — it cancels against the trivial zero of L at −1 in Ξ'/Ξ (Ξ(−1) ≠ 0), and in any case the paper's proof only uses holomorphy of ψ((s+κ)/2) on Re s > −κ after reflection.

Verdict: HOLDS.

## 3. Not stronger than the source; more elementary than what it replaces

* Same hypotheses as Proposition 6.1 (item 1), same conclusion including the absolute convergence clause. Equal, not stronger. Not restricted to zeros on the line: this is correct for Proposition 6.1 (it has no such restriction), and the restriction that M1 required for `tail`/`count_upper` is now made one level further down, in `zeroSum_of_onLine` (FamilyAverage.lean:84-93), which is a theorem, not a field.
* Relative to the two fields it replaces (`Section6Inputs.win_sum`, `wout_sum`, Corollary 6.3(a),(b) under `ZerosOnLineMod q`): Corollary 6.3 is derived in the paper from Proposition 6.1 plus Proposition 6.2, Lemma 5.2(c) and the verification of (H), (H') for W_in, W_out (lines 1983-2024); every one of those additional steps is now a Lean theorem (`family_explicit_formula`, `ellHalf_sub_Lq_le`, `condH_smoothC`, `fourierHat_smoothC`, `Win_main_bound`, `Wout_main_bound`). What remains as a field is a statement about one L-function and one test function with no reference to the standing assumptions (σ, ω, L, the window), no family, no comparison weights and no implied constants. It is a textbook theorem (IK 5.12 / HR 2.1 extended to Gaussian-type ŵ).
* The field is not the conclusion in disguise: it says nothing about simple zeros, about the paper's weight w, or about any family average; it is consumed only through `family_explicit_formula` (FamilyAverage.lean:101), which sums it over the non-principal characters.

Verdict: HOLDS.

## 4. The new definitions

* `kappa χ := if χ(−1) = 1 then 0 else 1` (ExplicitFormula.lean:36-37). Lines 180-181: κ ∈ {0,1} with χ(−1) = (−1)^κ. χ(−1)² = χ(1) = 1 so χ(−1) ∈ {1, −1}; the two branches give κ = 0 for even and κ = 1 for odd χ (checked: `kappa χ = 1` from `χ(−1) = −1` and `kappa χ = 0` from `χ(−1) = 1` in scratch). Exact.
* `ellHalf κ q t` (line 46-47): see item 1; the real form of ℓ_κ(1/2+it) (lines 189-192; Appendix B lines 2534-2538). The record (PAPER1-M2b.md, difference 6) states correctly that the equality with the two-digamma form is not proved in Lean and is not needed. Exact.
* `fourierHat F u` (line 50-51): Lemma 2.3(e), line 266, applied to F|_ℝ. Exact. (The definition takes F : ℂ → ℂ and integrates over the real line; `fourierHat_smoothC` and `norm_fourierHat_smoothC_le` are the (H') computations of lines 1991-1995, 2011-2014.)
* `CondH F` (line 56-59): (H), lines 1872-1875, see item 1. Exact.
* `EntireEvenReal F` (line 62-63): lines 1869-1870. Exact (evenness on ℂ equivalent to evenness on ℝ for an entire function).
* `smooth s a b t := ∫ u in a..b, gaussR s (t − u)` and `smoothC s a b z := ∫ u in a..b, Gauss s (z − u)` (Smoothed.lean:29, 32): the smoothed indicators of lines 1964-1967 (interval integrals of G_s(t − u)); `Win_eq_smooth` and `Wout_eq_smooth` are `rfl`, so the M2 definitions `Win`, `Wout` (reviewed in PAPER1-M2-HOSTILE.md §2) are literally these. `smoothC` is the entire extension of the proof of Lemma 2.3(a) (line 284, "the integrand is entire in z"), restricting to `smooth` on ℝ (`smoothC_ofReal`). Both are internal to proofs; no trust impact.
* `gTerm s n := Λ(n)/√n · exp(−s²(log n)²/4)` (LambdaSums.lean:29-30): the function g of line 1928 with h = 0 and Λ(n) in place of log n (Λ(n) ≤ log n, used as the paper does), as the docstring says. Internal to proofs; no trust impact.

Minor points: M2b-D1 and M2b-D2 of item 1 (line references). No definition deviates from its source.

## 5. Types and unchanged statements

* `#check @win_sum_holds` and `#check @Section6Inputs.win_sum` print identical types after the structure argument (`ExplicitFormulaInputs →` resp. `Section6Inputs →`); the same for `wout_sum_holds` / `Section6Inputs.wout_sum` (scratch output, 23 lines each, compared line by line). The anonymous constructor `⟨win_sum_holds HEF, wout_sum_holds HEF⟩ : Section6Inputs` elaborates (this is `section6Inputs_of_EF`, Section6Proofs.lean:406-407, and was re-elaborated in scratch), which is a kernel-level confirmation of definitional equality.
* `#check @theorem11_of_rest6 : ExplicitFormulaInputs → Paper1InputsRest → Theorem11`, with `theorem11_of_rest : Section6Inputs → Paper1InputsRest → Theorem11` as before.
* `git diff 1458968 107e808 --stat`: the commit adds eight new files under `Paper1/`, 19 lines to `ZetaGap/Paper1.lean`, the record and a WORKLOG entry; it touches no existing `.lean` file. In particular `Statement.lean`, `Inputs.lean`, `Rest.lean`, `Section6Inputs.lean`, `Section6Defs.lean`, `ZeroCounts.lean`, `Defs.lean`, `GRHBridge.lean`, `GRHStatements.lean`, `Assembly.lean`, `Standing.lean` are byte-identical to 1458968 (explicit `git diff` on these paths is empty). `Theorem11`, `Paper1InputsRest` and `Section6Inputs` are unchanged.
* Trust boundary after M2b: 1 + 5 = 6 named Prop fields, as the record says.

Verdict: HOLDS.

## 6. Satisfiability

`ExplicitFormulaInputs` has one field, and that field is a true theorem (item 2). The five fields of `Paper1InputsRest` are the fields `weight_le`, `mw_asymp`, `moments_summable`, `moments`, `simple_form` of M1, found true (given the paper's results and the GRH forms that the capstone supplies) in PAPER1-M1-HOSTILE.md §3 and left unchanged since (item 5). A conjunction of true statements is satisfiable, so `theorem11_of_rest6` is not vacuous; and `Theorem11` itself is unchanged, so the capstone is still Theorem 1.1 under the hypothesis `DirichletLZerosOnLine`.

Verdict: HOLDS.

## 7. Axioms

Scratch file importing `ZetaGap.Paper1`: `#print axioms theorem11_of_rest6` prints `[propext, Classical.choice, Quot.sound]`. Greps of the record re-run implicitly by the build: the eight new files contain no `sorry`, `admit`, `native_decide` or `axiom` declaration (the word "axiom" occurs only in the header comment of ExplicitFormula.lean).

Verdict: HOLDS.

## What was not checked

* The proofs of the 111 new theorems were not re-read; they are kernel-checked and the field types they produce were compared (item 5).
* Hughes–Rudnick and Iwaniec–Kowalski were not downloaded; the comparison in item 2 is from memory and from an independent re-derivation, which is what the brief asked for.
* The record's claims about constants inside proofs (C = 58 + 2/T₀, b₂ = 1600, etc.) are internal to proved theorems and not part of the trust boundary; not re-verified.

## Summary of proposed changes (all optional, documentation only)

1. ExplicitFormula.lean:14: "lines 179-194, 311, 1869-1877" → "lines 180-193, 266, 1869-1877" (M2b-D1).
2. ExplicitFormula.lean:45 and header: "lines 190-193" → "lines 189-192" (M2b-D2).
3. PAPER1-M2b.md: "ExplicitFormula.lean:58-91" → "ExplicitFormula.lean:63-90" (M2b-D3).

## Overall verdict

The one new trusted statement, `ExplicitFormulaInputs.explicit_formula`, is Proposition 6.1 of the paper clause for clause: the same hypotheses ((H) with its four parameters, entire/even/real, χ non-principal, q prime), the same zero set with multiplicity, the same w̃, the same ŵ normalisation, the same archimedean term ℓ_κ(1/2+it) in the real form Appendix B uses, the same Dirichlet term with the same sign, and the same absolute-convergence clause; its scope (integral versus tsum) parses as intended. Re-deriving the formula from the completed L-function confirms that it is a true theorem for every F the field admits, including the summability of both sides and the integrability of the archimedean integrand, so the capstone `theorem11_of_rest6 : ExplicitFormulaInputs → Paper1InputsRest → Theorem11` is not vacuous and rests on six named true inputs, one of them a textbook explicit formula and five of them unchanged from M1. The two Section 6 fields it replaces were the paper's own Corollary 6.3; everything between the explicit formula and that corollary is now proved. The only findings are three line references in comments. HOLDS; nothing in the Lean statements needs to change.
