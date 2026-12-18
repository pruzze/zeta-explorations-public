Status: 2026-12-11 12:51 CET, hostile statement-fidelity review of commit 2c55a2f (paper 1, Lean milestone M3b), by Claude (Fable subagent) for Fredrik. Read-only: no file of the milestone was changed. Proofs were not re-verified (kernel-checked; axioms re-confirmed in a scratch file). This review compares the new capstone `theorem11_of_rest3'`, the closed field `explicit_formula`, the 20 new definitions and the proved standalone statements of the ten new files with the TeX of `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition; line numbers refer to it, re-counted with `awk` for this review), with the classical sources named in the record (Davenport ch. 16; Titchmarsh 3.9 / Montgomery–Vaughan Lemma 6.1, from memory, not re-read), and with the vendored statements the Lean text rests on (`#check`/`#print` of each). One scratch file (`CheckM3b.lean`, outside the repo, importing `ZetaGap.Paper1`, run with `lake env lean`, 404 lines of output, no error) was used for `#print axioms`, `#check`/`#print` with `pp.parens`, the type-identity tests, the vendored statements and small parse and junk-value tests; its output is quoted where it carries evidence.

# Paper 1, M3b: hostile review of statement fidelity and trust boundary

## Verdicts

| Item | Verdict |
| --- | --- |
| 1. Capstone `theorem11_of_rest3'`; `explicit_formula_holds` has the field's type; nothing existing changed; no shadowed definition | HOLDS |
| 2a. `landau_logDeriv` against Titchmarsh 3.9 / Montgomery–Vaughan Lemma 6.1 | HOLDS (two redundant hypotheses, taste) |
| 2b. `logDeriv_partial_fractions`, `sum_mult_nearZeros_le` against lines 432-434 (Davenport ch. 16); `nearZeros` as a disc | HOLDS WITH MINOR POINTS (a different, honestly described formulation; one imprecise sentence in the record) |
| 2c. `norm_digamma_le`, `norm_digamma_le'`, `norm_ell_le` against lines 437-439 and 2513 | HOLDS |
| 2d. `exists_good_height` against lines 434-437 and 2512 (quantifier order, the six conclusions, the range of x) | HOLDS (narrower x-range, documented) |
| 2e. `lineIntegral_shift`, `fourier_shift`, `rect_identity_Xi`, `integral_Ft_cpow_eq`, `zeroSum_eq_lines`, the EF lemmas | HOLDS |
| 3. The documented differences from the paper (rectangle, Fourier line, Ξ, real form, (H) clauses) | HOLDS (harmless; the Ξ constant made precise below) |
| 4. The agent's paper remarks | HOLDS (all four are remarks; none is a correction the paper needs) |
| 5. `#print axioms` | HOLDS |

No FAIL. The trust boundary of Theorem 1.1 is now the three M1 fields of `Paper1InputsRest3`, and the field closed by this milestone is closed by a theorem whose type is character-identical to the field's. The minor points are documentation (line references off by one to four in the ten new files and the record, one imprecise sentence about `nearZeros`) and taste (redundant hypotheses, an unexported integrability).

## 1. The capstone

* `theorem11_of_rest3' : Paper1InputsRest3 → Theorem11` (ExplicitFormulaProof.lean:325-326). `#print` gives the proof term `fun H => theorem11_of_rest3 explicitFormulaInputs_holds H`, and `#print explicitFormulaInputs_holds` gives `{ explicit_formula := explicit_formula_holds }`. `theorem11_of_rest3` is the M3a-reviewed capstone (Rest3.lean:72-73); `Paper1InputsRest3`, `Theorem11`, `ExplicitFormulaInputs` are untouched (below). So the only input is `H`.
* Field identity. The `pp.parens` prints of `@ExplicitFormulaInputs.explicit_formula` and `@explicit_formula_holds` (scratch output lines 64-96) were diffed after stripping the `ExplicitFormulaInputs →` prefix: identical except for the one closing parenthesis of that prefix. The integral `(∫ (t : ℝ), (↑(ellHalf (kappa χ) q t) * (F ↑t)))` is closed before `−` in both (the M2b misparse point). Kernel-level: `example : ExplicitFormulaInputs := ⟨explicit_formula_holds⟩` elaborates, a direct `example : <field type copied from ExplicitFormula.lean:81-91> := explicit_formula_holds` elaborates, and the converse `example (H : ExplicitFormulaInputs) : <field type> := H.explicit_formula` elaborates.
* Nothing existing changed. `git diff 1b2c236 2c55a2f --stat`: 13 files, 3,393 insertions, 0 deletions; the `.lean` files are the ten new ones plus `ZetaGap/Paper1.lean` (ten `import` lines and a header paragraph, 21 insertions), the others are `WORKLOG.md` (+4) and `PAPER1-M3b.md` (new). `git diff 709c190 2c55a2f -- ZetaGap/Paper1/ExplicitFormula.lean` is empty, so `ExplicitFormulaInputs`, `CondH`, `EntireEvenReal`, `fourierHat`, `ellHalf`, `kappa` are the M2b-reviewed text. Greps over the ten new files for `sorry`, `admit`, `native_decide`, `axiom`, `notation`, `macro`, `syntax`, `local`, `@[simp]`: nothing except `open scoped LSeries.notation` (EFSeries.lean:13, Mathlib's `↗` for arithmetic-function coercion).
* No shadowing. `#print` of `fourierHat`, `ellHalf`, `CondH`, `EntireEvenReal`, `zerosStrip`, `mult`, `kappa` inside `namespace ZetaGap.Paper1` after `import ZetaGap.Paper1` resolves each to the original definition with its original body (scratch output lines 17-38). The new `Ft F s := F ((s - 1/2)/I)` is definitionally the field's `F ((ρ.1 - 1/2)/I)` (`example … := rfl` passes), and `efTerm χ F n` is definitionally the field's Dirichlet summand (`rfl` passes). `Xi` is a reducible `abbrev` for the vendored `completedLSym`.
* Use of the hypotheses (record point 2). `explicit_formula_holds` destructs `EntireEvenReal F` as `⟨hFd, hFe, -⟩` and `CondH F` as `⟨h, c, X, σ₁, hh, hc, hX, hσ, -, hH⟩` (ExplicitFormulaProof.lean:263-264): the reality of F on ℝ and σ₁ ≤ 1 are discarded, nothing else is assumed. Since the theorem's type is the field's, this is a weaker use of the same hypotheses, not a different statement.
* Non-vacuity. The trust boundary shrank from 1 + 3 to 3 fields by closing one field with no change to the others; joint satisfiability is the M3a situation minus one field.

Verdict: HOLDS.

## 2. The standalone statements of goal 1 and the EF lemmas

All `pp.parens` prints are in the scratch output (lines 97-284).

### 2a. `landau_logDeriv`

Statement (LandauLemma.lean:154-161): f analytic on a neighbourhood of the closed unit disc, f(0) = 1, `(SetOfZeros 1 f).Finite`, 1 < B, |f| ≤ B on |z| ≤ R; for 0 < r₀ < r < R < 1, |z| ≤ r₀, f(z) ≠ 0: ‖logDeriv f z − Σ_{ρ ∈ zeros, |ρ| ≤ r} m_ρ/(z−ρ)‖ ≤ landauC(r₀,r,R)·log B, with `SetOfZeros R f = {ρ | ‖ρ‖ ≤ R ∧ f ρ = 0}` (vendored, `#print`) and `analyticOrderNatAt f ρ` as multiplicity. Montgomery–Vaughan Lemma 6.1 (Titchmarsh 3.9 Lemma α) has the same shape with the radii R/4 < R/2 < R and an absolute constant; the Lean version is the same lemma with general radii, the normalisation f(0) = 1 in place of dividing by f(z₀), and the explicit constant `landauC = 16r²/(r−r₀)³ + r/((R²−r²)·log(R/r))`, whose two terms are the vendored `BorelCaratheodoryDeriv` bound `16·M·R²/(R−r)³` (scratch line 343, applied with (r₀, r) in the roles (r, R)) and the Blaschke-factor bound times Jensen's `ZerosBound` (line 335: Σ m_ρ ≤ log B / log(R/r)). I re-derived the assembly from `logDeriv_BlaschkeB_eq` (LandauLemma.lean:74-82: B'/B = f'/f − Σ m/(z−ρ) − Σ m ρ̄/(R² − zρ̄) at a non-zero of f, with |ρ̄/R / (R − zρ̄/R)| ≤ (r/R)/((R²−r²)/R) = r/(R²−r²)); it is correct. Junk values: `logDeriv` is 0 at a zero of f, and the identity is false there, so `hfz : f z ≠ 0` is necessary and carried. Non-vacuous (f = 1, B = 2 satisfies all hypotheses).

Taste (M3b-A1): two hypotheses are redundant. `hfin` follows from `hf` and `hf0` by the identity theorem (the vendored `Zeta23.RvM.finite_zeros_closedBall` is exactly this, used in `Gt_finite`), and `AnalyticOnNhd ℂ f (closedBall 0 1)` is stronger than the classical "regular in |z| ≤ R" (the bound disc). Both are discharged by the one consumer and cost nothing; recording them as the vendored machinery's normalisation (as the file header does, lines 19-20) is enough.

Verdict: HOLDS.

### 2b. `logDeriv_partial_fractions`, `sum_mult_nearZeros_le`, `nearZeros`

* `nearZeros χ t = {ρ | LFunction χ ρ = 0 ∧ ‖ρ − (2 + t·I)‖ ≤ 1.596}` (LogDerivL.lean:33-34). This is a disc about 2 + it, not the paper's horizontal set {|γ − t| ≤ 1} of lines 432-433. The two index sets are incomparable: a strip zero with |γ − t| ≤ 1 is in the disc iff Re ρ ≥ 2 − √(1.596² − (γ−t)²), e.g. for |γ − t| = 1 iff Re ρ ≥ 0.756, and no zero with Re ρ < 0.404 is ever in the disc (`example : (1.596 : ℝ) < 1.7` for the point 0.3 + it); conversely the disc holds zeros with |γ − t| up to 1.596. Both are correct partial-fraction decompositions (Landau's lemma gives one for every disc); the omitted zeros are at distance ≥ 0.096 from every s in the inner disc and are absorbed in the O(log) term.
* `logDeriv_partial_fractions (hq : 1 < q) (hprim : χ.IsPrimitive) (t : ℝ) (hs : ‖s − (2 + t·I)‖ ≤ 3/2) (hLs : L(s,χ) ≠ 0) : ‖(L'/L)(s) − Σ_{nearZeros χ t} m_ρ/(s−ρ)‖ ≤ pfC·log(q(|t|+3))` (print line 111-116: the sum is closed before `‖`, the right side is `pfC * (Real.log (↑q * (|t| + 3)))`). Against the paper's lines 432-433 ("for −1 ≤ Re s ≤ 2 and |t| ≥ 2, (L'/L)(s,χ) = Σ_{|γ−t|≤1}(s−ρ)^{-1} + O(log q|t|)"): the Lean statement covers the disc |s − (2+it)| ≤ 3/2 (1/2 ≤ Re s ≤ 7/2, |Im s − t| ≤ 3/2) with the disc-sum, for every t (no |t| ≥ 2), with the explicit absolute constant `pfC = 4·landauC(0.79, 0.84, 0.95)/1.9 > 0` (`pfC_pos`). The numerics of the rescaling were re-checked (`norm_num`): 1.9·0.79 = 1.501 ≥ 1.5 (inner disc covers the statement's disc), 1.9·0.84 = 1.596 (the zero disc), 2 − 1.9·0.95 = 0.195 ≥ 0.15 (the outer disc stays where the vendored `LFunction_growth_right_uniform` applies, scratch line 318-319, and the bound B = 24q(|t|+5) > 1 for q ≥ 2). The left half −1 ≤ Re s < 1/2 of the paper's range is not covered by this theorem; `GoodHeights.lean` reaches −1/2 ≤ x < 1/2 through (eq:FEdiff) (`logDeriv_eq_neg_logDeriv_one_sub`, GoodHeights.lean:294-296, re-derived: (L'/L)(s,χ) = −(L'/L)(1−s,χ̄) − ℓ_κ(s), the second identity of lines 197-200 with χ, χ̄ exchanged). Honestly described: LogDerivL.lean:2-8 and the record (difference 6) say "disc", "1.596", "not a horizontal strip".
* Is it what the contour arguments need? Yes. The only use of lines 432-434 in the paper is the good heights (lines 434-437); for them one needs (i) every zero in the sum has |γ − t| bounded (here ≤ 1.596 < 3, so it lies in `ordSet` and is avoided), (ii) the number of terms is ≪ log (here `sum_mult_nearZeros_le`), (iii) the remainder is ≪ log. All three hold for the disc formulation.
* `sum_mult_nearZeros_le`: Σ_{nearZeros} m_ρ ≤ countC·log(q(|t|+3)), countC = 4/log(0.95/0.84) > 0 (`countC_pos`); Jensen through the vendored `ZerosBound`. Correct; it is the local count "N(t+1) − N(t) ≪ log" of lines 375-376 in disc form.
* Taste (M3b-A2): `hprim : χ.IsPrimitive` is used only through `ne_one_of_primitive` (LogDerivL.lean:225, 283); `χ ≠ 1` would do. Harmless under the paper's standing "q prime" (every non-principal χ is primitive, `isPrimitive_of_prime`).
* Documentation (M3b-A3, record line 47): the clause "the zeros within distance 1.596 of 2 + it, which contains the paper's |γ − t| ≤ 1 for the zeros near the line and more" is imprecise: the disc contains the paper's set only for Re ρ ≥ 0.756 (at |γ − t| = 1) and misses every zero with Re ρ < 0.404. Suggested wording: "a disc, which neither contains nor is contained in the paper's set {|γ − t| ≤ 1}; both are valid partial-fraction decompositions and the contour arguments need only that the indexed zeros have |γ − t| ≤ 3 and number ≪ log".

Verdict: HOLDS WITH MINOR POINTS (documentation).

### 2c. The digamma bound and `norm_ell_le`

* `norm_digamma_le (hw : 0 < Re w) (ht : 1/2 ≤ |Im w|) : ‖digamma w‖ ≤ log(1 + ‖w‖) + 14` and `norm_digamma_le' (hw : −1 < Re w) (ht : 1/2 ≤ |Im w|) : ‖digamma w‖ ≤ log(2 + ‖w‖) + 16` (prints lines 119-120). `Complex.digamma = logDeriv Gamma` (`#print`), so it is ψ off the poles. Junk: Mathlib's `Gamma 0 = 0` and hence `digamma 0 = 0` (both checked in the scratch file); the hypothesis |Im w| ≥ 1/2 keeps every use off the real axis, so no pole and no junk value enters. Source: the vendored exact formula `digamma_eq` (scratch lines 366-371, Re w > 0, |Im w| ≥ 1/2) plus one step of `digamma_apply_add_one`. The constant 14 = π + 2 + 1/2 + 4 + 8/3 rounded up (re-added by hand: 13.2). Correct.
* `norm_ell_le (hκ : κ ≤ 1) (hq : 1 ≤ q) (hre1 : −1 ≤ Re s) (hre2 : Re s ≤ 2) (him : 1 ≤ |Im s|) : ‖ell κ q s‖ ≤ log q + log(|Im s| + 4) + 18` (print line 121-126, right side `((Real.log ↑q) + (Real.log (|s.im| + 4))) + 18`). `ell` is M3a's (ContourDefs.lean:216-218, reviewed in M3a-2b). The two digamma arguments (1 − s + κ)/2 and (s + κ)/2 have real parts in [−1/2, 3/2] ⊂ (−1, ∞) and imaginary parts ∓Im s/2 with |·| ≥ 1/2 on the hypotheses, so `norm_digamma_le'` applies to both; the paper's sentence "ℓ is bounded by polynomials in q and |t|+2" (lines 437-439) is the weaker claim. Line 2513 ("ψ((x ± iU_j + κ)/2) ≪ log(j+2)") for −1 ≤ x ≤ 2 is `norm_digamma_le'` with Re w ≥ −1/2 and |Im w| = U_j/2 ≥ 1. Correct.

Verdict: HOLDS.

### 2d. `exists_good_height`

Print (lines 127-147):

    ∃ C, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q.Prime → χ ≠ 1 →
      ∀ (j : ℝ), 2 ≤ j → ∃ U, j ≤ U ∧ U ≤ j + 1 ∧
        GoodHeight χ U ∧ GoodHeight χ (-U) ∧ GoodHeight χ⁻¹ U ∧ GoodHeight χ⁻¹ (-U) ∧
        ∀ (x : ℝ), (-1)/2 ≤ x → x ≤ 3/2 →
          ‖logDeriv (LFunction χ) (↑x + ↑U * I)‖ ≤ C * ((Real.log (↑q * (j + 6))) ^ 2) ∧
          ‖logDeriv (LFunction χ) (↑x - ↑U * I)‖ ≤ C * ((Real.log (↑q * (j + 6))) ^ 2)

* Quantifier order: C is chosen before q, χ, j, so it is absolute (C = 2·pfC + 200·A₀·countC + 40, GoodHeights.lean:348, with `A0 := Classical.choose localCountChi_uniform_proof`, the vendored q-uniform constant of `∃ A₀ ≥ 1, ∀ q χ, 1 < q → primitive → N(t,t+1;χ) ≤ A₀ log(q(|t|+3))`, scratch lines 285-288; A₀ is existential, not numeric, as the record says).
* Against lines 434-437: "for each j ≥ 2 there is U_j ∈ [j, j+1] at distance ≫ 1/log(qj) from every ordinate of a zero of L(s,χ) or of L(s,χ̄), and (L'/L)(x ± iU_j, χ) ≪ log²(qj) for −1 ≤ x ≤ 2". Lean: j real ≥ 2 (more general), U ∈ [j, j+1], ±U good heights for χ and for χ̄ = χ⁻¹ (`GoodHeight` is M3a's "U ≠ 0 and no zero of L(·,ψ), trivial ones included, has ordinate U"; the trivial zeros are real and U > 0), the bound for L'/L at x ± iU for −1/2 ≤ x ≤ 3/2 with C·log²(q(j+6)); the paper's log²(qj) is equivalent up to the constant since j + 6 ≤ 4j for j ≥ 2. Two deviations, both documented: (i) the range −1/2 ≤ x ≤ 3/2 instead of −1 ≤ x ≤ 2 (record differences 1, 7; GoodHeights.lean:16-18; sufficient for the rectangle of Proposition 2.4 and of the formal Appendix B, which is the only consumer); (ii) the quantitative distance ≫ 1/log(qj) is internal to the proof (δ = 1/(4(|S|+1)) ≥ 1/(100 A₀ L), GoodHeights.lean:371-376) and not exported; the consumer needs only the L'/L bound, which is exported. The exported statement is therefore weaker than the paper's sentence in (ii) and narrower in (i), and stronger in "j real" and in the explicit shape of the constant.
* Junk: on the two segments L(x ± iU, χ) ≠ 0 is guaranteed by the `GoodHeight` conjuncts (every zero of L(·,χ) with ordinate ±U is excluded), so `logDeriv` is the true L'/L there, and the bound is not a bound on a junk value. The avoidance set covers the near zeros: a zero in `nearZeros χ (±U)` has |γ ∓ U| ≤ 1.596 < 3, so γ ∈ (±j − 3, ±j + 3] = the range of `ordSet` (GoodHeights.lean:443-470). The reflected case x < 1/2 lands at 1 − s = (1 − x) ∓ iU with |(1 − s) − (2 ∓ iU)| = 1 + x ≤ 3/2, inside the disc of 2b for χ⁻¹ at height ∓U, and uses `norm_ell_le` with |Im s| = U ≥ 2 ≥ 1 and −1 ≤ Re s ≤ 2. Correct.
* Parse: `C * ((Real.log …) ^ 2)` is C times the square of the log (print line 145), and `((-1) / 2) ≤ x` is −1/2 ≤ x (line 142); `example : C * L ^ 2 = C * (L ^ 2) := rfl` passes.

Verdict: HOLDS.

### 2e. The line shifts and the EF lemmas

* `lineIntegral_shift` (print lines 148-158): G differentiable on U ⊇ closed strip a ≤ Re s ≤ b, ‖G(x+iy)‖ ≤ B(y) on the strip, B integrable, B → 0 at ±∞ ⇒ `∫ y, G(a + y·I) = ∫ y, G(b + y·I)` (Bochner integrals over ℝ, no 1/(2πi)). The vendored `HolomorphicOn.vanishesOnRectangle` wants `DifferentiableOn ℂ G U` and rectangle ⊆ U, which is what is passed; U need not be open (both uses pass `Set.univ` and `{Re s > 0}`, open anyway). Correct and non-vacuous (a Gaussian satisfies it). Taste (M3b-A4): the proof establishes integrability on each line (`hint`, LineShift.lean:133-136) but the statement does not export it; the M3b consumers prove integrability separately (`integrable_Ft_archim`, `integrable_F_mul_digamma`), so nothing rests on a junk integral. Fine for now; a future consumer may want the integrability as a conjunct.
* `fourier_shift` (lines 159-173): for F entire with the strip bound of (H) (h ≥ 0, c > 0, X ≥ 0, σ₁ > 0; σ₁ ≤ 1 not needed), u real, |y| ≤ 3/2: `∫ t, F(t + y·I) · exp(−(I·(t + y·I)·u)) = ∫ t, F t · exp(−(I·t·u))`. The exponent is e^{−iτu} with τ = t + iy, the kernel of `fourierHat` (which prints `cexp (-(I * ↑τ * ↑u))`). The (H)-bound prints `(c * ((1 + |x|) ^ h)) * (Real.exp ((-((max (|x| - X) 0) ^ 2)) / (σ₁ ^ 2)))`, i.e. −(m²)/σ₁², the same parse as `CondH` (`example … := rfl` on the two spellings passes). This is lines 2542-2544 ("moving the line of the Fourier integral to Im τ = ∓3/2") as a general lemma for every |y| ≤ 3/2. Correct.
* `rect_identity_Xi (hq : q.Prime) (hχ : χ ≠ 1) (hF : Differentiable ℂ F) (hU : 0 < U) (h₁ : GoodHeight χ (−U)) (h₂ : GoodHeight χ U) : RectangleIntegral' (fun s => Ft F s * logDeriv (Xi χ) s) (cornerL (−U)) (cornerR U) = Σ_{ρ ∈ zerosRect χ (−U) U} m_ρ · Ft F ρ` (lines 174-183). Same corners, orientation and normalisation as M3a's `rect_identity_G1` (reviewed there: counter-clockwise, (1/2πi)·[i∫_right − i∫_left + horizontals]); f = `Xi χ`, g = `Ft F` in the vendored `rectangleIntegral'_mul_logDeriv` (lines 356-365: Σ_{Z} analyticOrderNatAt f ρ · g ρ with Z the zero finset of f in the rectangle), `analyticOrderNatAt (Xi χ) ρ = mult χ ρ` for Re ρ > 0 (vendored `analyticOrderNatAt_completedLSym`, since `zeroMultL χ ρ = (analyticOrderAt (LFunction χ) ρ).toNat` is `mult`). `Xi_eq_zero_iff : Xi χ s = 0 ↔ IsZero χ s` (vendored `completedLSym_eq_zero_iff`), so the even-χ trivial zero s = 0 of L is not a zero of Ξ and does not appear, and the border is zero-free by the good heights plus Re s ∉ (0, 1) on the vertical sides. Correct.
* `logDeriv_Xi_eq` (Ξ'/Ξ = archim + L'/L where Γ_ℝ(s+κ) ≠ 0 and L(s) ≠ 0, lines 227-233) and `logDeriv_Xi_one_sub` ((Ξ'/Ξ)(1−s,χ) = −(Ξ'/Ξ)(s,χ̄) for all s, lines 223-226, from the vendored `completedLSym_one_sub : Λ_sym(1−w, χ) = ε(χ)·Λ_sym(w, χ⁻¹)`, line 299-300). The Gamma hypothesis is the M3a-2c situation (necessary: Lean's Γ_ℝ vanishes at the poles) and is discharged on Re s = 3/2 (`Gammaℝ_three_half_ne_zero`) and on the horizontal segments (|Im| ≥ 1). The functional-equation identity holds without hypotheses because Lean's `logDeriv` is 0 on both sides at a zero. Correct.
* `archim χ s = log(q/π)/2 + (1/2)·digamma((s + κ)/2)` (`#print`, line 41-42): ½log(q/π) + ½ψ((s+κ)/2), lines 2509-2510. `two_archim_half` and `ellHalf_eq_C` tie 2·archim(1/2 + iy) = log(q/π) + ψ(1/4 + κ/2 + iy/2) to the M2b `ellHalf = log(q/π) + Re ψ(1/4 + κ/2 + iy/2)`; `integral_odd_part` (lines 279-284) is ∫ F(y)(ψ(w_y) − Re ψ(w_y)) dy = 0 for F even. I re-derived the oddness: ψ(w̄) = conj ψ(w) (vendored `digamma_conj`), so at −y the factor is conj ψ − Re ψ = −(ψ − Re ψ), and F(−y) = F(y). Reality of F is indeed not used (record difference 4).
* `integral_Ft_cpow_eq` (lines 184-198): (2π)^{-1}∫ Ft F(3/2 + iy)·n^{−(3/2 + iy)} dy = (1/√n)·fourierHat F (log n) for n ≥ 1. Re-derived: Ft F(3/2 + iy) = F(y − i) (`Ft_three_half`), n^{−(3/2+iy)} = n^{−3/2}e^{−iy log n}, and `fourier_shift` at y = −1 with e^{−i(t−i)u} = e^{−itu}e^{−u} gives ∫F(t − i)e^{−itu}dt = e^{u}∫F(t)e^{−itu}dt = n·2π·ŵ(log n); so the left side is n^{−3/2}·n·ŵ(log n) = n^{−1/2}ŵ(log n). Correct; this is line 2540-2541 with the Fourier line at Im τ = −1 (record difference 2). The n = 0 term: `natCast_cpow_neg_three_half` carries 0 < n, and `integral_Ft_dterm_eq` treats n = 0 separately (Λ(0) = 0, both sides 0).
* `summable_zeroSum`, `dirichlet_integral_eq`, `zeroSum_eq_lines`, `archim_integral_eq` (lines 199-278): the shapes are the ones the record describes; signs re-checked by hand along the chain Σ_ρ m_ρ w̃(ρ) = (2π)^{-1}[∫_{(3/2)} − ∫_{(−1/2)}] w̃ Ξ'/Ξ(χ) = (2π)^{-1}[∫_{(3/2)} w̃ Ξ'/Ξ(χ) + ∫_{(3/2)} w̃ Ξ'/Ξ(χ̄)] (`integral_left_eq`: at s = −1/2 + iy, 1 − s = 3/2 − iy, w̃(s) = w̃(1−s), (Ξ'/Ξ)(s,χ) = −(Ξ'/Ξ)(1−s,χ̄), then y ↦ −y) = (2π)^{-1}[∫ w̃·2archim + ∫ w̃((L'/L)(χ) + (L'/L)(χ̄))] = (2π)^{-1}∫ ℓ_κ(1/2+iy)F(y)dy − Σ_n efTerm(n). This is (eq:EF), lines 1886-1888.

Verdict: HOLDS.

## 3. The documented differences

1. Rectangle −1/2 ≤ Re s ≤ 3/2 (paper: −1 ≤ Re s ≤ 2, line 2515-2516). Harmless for the statement proved: the proved statement is the field's, which mentions no rectangle; the route needs only Re s > 1 for the Dirichlet series (3/2 > 1), (H) for w̃(x + iy) = F(y + (1/2 − x)i) with |1/2 − x| ≤ 1 < 3/2, and good heights on the narrower range, which 2d supplies. The paper's own choice is consistent (its good heights at line 437 are stated for −1 ≤ x ≤ 2).
2. Fourier line Im τ = −1 (paper: ∓3/2, lines 2542-2544). Harmless: the paper uses ∓3/2 only for ŵ(u) ≪ e^{−3|u|/2} and hence the n-th term ≪ Λ(n)n^{-2}; the field asserts `Summable (efTerm χ F)`, which Lean gets from Σ Λ(n)n^{-3/2}·∫|w̃(3/2+iy)|dy < ∞ (`integrable_Ft_cpow`, `dirichlet_integral_eq`). I re-derived the paper's bound as well: with τ = x ∓ 3i/2, e^{−iτu} = e^{−ixu}e^{∓3u/2}, sign chosen by the sign of u, so |ŵ(u)| ≤ e^{−3|u|/2}(2π)^{-1}∫|w(x ∓ 3i/2)|dx; the paper is right and the Lean route is merely different.
3. Ξ = Λ_sym = q^{s/2}Λ(s,χ), with Mathlib's Λ(s,χ) = Γ_ℝ(s+κ)L(s,χ) and Γ_ℝ(z) = π^{−z/2}Γ(z/2); the paper's Ξ(s,χ) := (q/π)^{s/2}Γ((s+κ)/2)L(s,χ) (line 1450-1451). So `Xi χ = π^{−κ/2} · Ξ_paper`: the "constant factor" of the record's difference 3 is exactly π^{−κ/2}, and Ξ'/Ξ agree. Harmless; worth writing the constant into the record (M3b-A5).
4. Real form of the archimedean term without the reality of w: verified in 2e. Harmless (weaker use of the hypothesis).
5. σ₁ ≤ 1 unused: all majorants (`hmaj_mul_exp_le`, `hmaj_le_geom`, `Bmaj`) are stated for σ₁ > 0 and the constants carry σ₁ explicitly. Harmless.
6. Landau's lemma on discs, `nearZeros` a disc: see 2a, 2b.
7. Good heights at j + 2 with C log²(q(j+8)): `exists_good_height` applied to the real j + 2 ≥ 2 (ExplicitFormulaProof.lean:168-169); the bound j + 2 ≤ U_j ≤ j + 3 is what `tendsto_HIntegral_zero` consumes (hV1, hV2), and U_j ≥ j is what `tendsto_sum_zerosRect` needs. Consistent.
8. The local count `A0` vs the Jensen count: two different counts for two different purposes (summability over ℤ-fibres; the partial-fraction sum). Both correct.

Verdict: HOLDS.

## 4. The agent's paper remarks

* "Reality of w not needed for Proposition 6.1." True (2e). The paper's sentence at lines 2533-2535 invokes "w is even and real" where evenness alone suffices for the complex identity; the standing hypothesis "real on ℝ" of line 1869 is harmless and used elsewhere in Section 6. A remark, not a correction; at most "and real" could be dropped from line 2534 (taste).
* "σ₁ ≤ 1 not needed for Proposition 6.1." True; (H)'s σ₁ ∈ (0,1] is a normalisation for the uniformity statements of Section 6, not for the explicit formula. Remark only.
* "ŵ ≪ e^{−3|u|/2} sharper than needed." True (item 3.2); the paper's bound and its derivation are correct, and the sharper bound costs nothing. Remark only.
* "The ψ pole at 0 kept away on the horizontal segments." At the heights ±U_j the argument (x ± iU_j + κ)/2 has imaginary part ±U_j/2 with U_j ≥ 2, so it is at distance ≥ 1 from the real axis and from every pole of ψ; the paper's "there ψ(…) ≪ log(j+2)" (line 2512-2513) is correct as stated. Remark only; no change to the paper is needed.
* The other remarks of the record ("Findings", lines 70-76: Mathlib's `LSeries_twist_vonMangoldt_eq` for line 2538; the consistency of the rectangle of lines 2515-2516 with Proposition 2.4's) are correct and not corrections.

Verdict: HOLDS (none of the remarks is a correction the paper needs).

## 5. Axioms

Scratch file importing `ZetaGap.Paper1`, run with `lake env lean`:

    'ZetaGap.Paper1.theorem11_of_rest3'' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ZetaGap.Paper1.explicitFormulaInputs_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ZetaGap.Paper1.explicit_formula_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ZetaGap.Paper1.exists_good_height' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ZetaGap.Paper1.logDeriv_partial_fractions' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ZetaGap.Paper1.landau_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ZetaGap.Paper1.sum_mult_nearZeros_le' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ZetaGap.Paper1.norm_ell_le' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ZetaGap.Paper1.lineIntegral_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ZetaGap.Paper1.fourier_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ZetaGap.Paper1.rect_identity_Xi' depends on axioms: [propext, Classical.choice, Quot.sound]

No `sorryAx`, no custom axiom. Verdict: HOLDS.

## Documentation points (line references; none affects a statement)

The paper line numbers in the ten new files and in the record are off by one to four in the same direction as M3a-D5/D6. Re-counted with `awk 'NR>=… {print NR": "$0}'`:

* M3b-D1. Good heights: the sentence is lines 434-437 (U_j at 435, the L'/L bound at 437). GoodHeights.lean:3, :336 and PAPER1-M3b.md lines 16, 49 say "lines 434-436"; fix: "lines 434-437". "Appendix B line 2511" (GoodHeights.lean:5, :336; record lines 16, 49) is the `\]` closing the Ξ'/Ξ display; "Choose U_j …" is line 2512. Fix: "line 2512".
* M3b-D2. Digamma/ℓ: "ψ((x ± iU_j + κ)/2) ≪ log(j+2)" is line 2513, not 2512 (DigammaBound.lean:4, :133; record lines 15, 48, 72). "ℓ is bounded by polynomials in q and |t|+2" is lines 437-439 (ℓ is named at 438), not "line 437" (DigammaBound.lean:5, :132; record lines 15, 48).
* M3b-D3. Appendix B structure: the functional equation (Ξ'/Ξ)(s,χ) = −(Ξ'/Ξ)(1−s,χ̄) is lines 2522-2523, not "line 2521" (EFSetup.lean:6, :140; record lines 18, 51, 61); the absolute convergence "by (H) and N(t+1,χ) − N(t,χ) ≪ …" is lines 2521-2522, not "2519-2520" (EFSummable.lean:3, :181; record lines 20, 53, 66); the reflection of Re s = −1 is lines 2522-2525, not "2521-2523" (EFLines.lean:5, :213; record line 54); the horizontal-segment bound is lines 2512-2515, not "2510-2513" (EFLines.lean:247); the archimedean term is lines 2531-2537, not "2528-2537"/"2528-2529"/"2532-2535" (EFLines.lean:7, :276, :345; record lines 17, 50, 54, 62); the Dirichlet-series term is lines 2537-2544, not "2538-2546" (EFLines.lean:8, :465, :501; EFSeries.lean:3; record lines 19, 52, 54), with the expansion at line 2538 (EFSeries.lean:65 says "2539-2540"), the one-term identity at lines 2540-2541 (EFSeries.lean:140 says "2541-2543"), and the Fourier line shift at lines 2542-2544 (LineShift.lean:4 "2528-2546", :220 "2543-2546"; record lines 17, 50, 60, 75). The whole proof is lines 2505-2545 ("2503-2546" in EFSetup.lean:3, ExplicitFormulaProof.lean:3 and the record is harmless, 2503 being the section heading).
* M3b-D4. The paper's Σ_{|γ−t|≤1} formula is lines 432-433 with the citation at 434; "lines 433-434" (LogDerivL.lean:3, :214; LandauLemma.lean:7; record lines 14, 47) is acceptable.

## What was not checked

* Titchmarsh 3.9 and Montgomery–Vaughan Lemma 6.1 were compared from memory (shape: radii R/4, R/2, R; sum over the zeros of the middle disc; O(log M / R)), not re-read; the Lean lemma is kernel-checked and its agreement with the shape is what matters.
* Proofs were not re-read for correctness beyond the sign and orientation re-derivations recorded above; the vendored statements were read at the `#check`/`#print` level only (scratch output lines 285-404).
* The record's pace data and re-estimates (lines 95-101) are not reviewable claims.
* Goal 3 (`ContourIdentityProp`) was not attempted by the milestone and is not reviewed; the M3a points C1, C2 stand.
* `README.md` counts are stale (the record says so, line 33); not checked.

## Overall verdict

HOLDS WITH MINOR POINTS. The capstone `theorem11_of_rest3' : Paper1InputsRest3 → Theorem11` is sound and non-vacuous: it is `theorem11_of_rest3` applied to `⟨explicit_formula_holds⟩`, where `explicit_formula_holds` has the field's type character for character (and both directions of the type identity elaborate), no existing statement changed, no definition the field rests on is shadowed, and the proof consumes a subset of the field's hypotheses. The standalone statements are correct and non-vacuous, with the junk values of `logDeriv`, `digamma`, `cpow`, `tsum` and the Bochner integral each guarded where they could bite (f z ≠ 0, |Im w| ≥ 1/2, 0 < n, `Summable` conjuncts in the field, integrability proved separately). `landau_logDeriv` is Landau's lemma with general radii and an explicit constant; `logDeriv_partial_fractions` is an honestly described disc formulation of lines 432-434 that is not the paper's set but is what the good heights need; `exists_good_height` is the paper's lines 434-437 with an absolute C, on the narrower range −1/2 ≤ x ≤ 3/2 that the formal Appendix B uses, without exporting the quantitative distance. The documented differences are harmless (and `Xi χ = π^{−κ/2}·Ξ_paper` exactly). The paper remarks are remarks, not corrections. The minor points are the line references M3b-D1 to D4, the imprecise sentence M3b-A3 in the record, and the taste points M3b-A1 (redundant hypotheses of Landau's lemma), A2 (`IsPrimitive` where `χ ≠ 1` suffices), A4 (integrability not exported by the shift lemmas), A5 (write π^{−κ/2} into difference 3). No rule violation.
