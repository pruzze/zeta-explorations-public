# Review G: statement fidelity of milestone M8 (paper 1 in Lean 4)

Status. Hostile statement review of group G (record `lean/ZetaGap/PAPER1-M8.md`) at commit 01a2cb1, in the detached worktree `scratchpad/wt-review-g` (clean before and after; nothing in the worktree or the main repository was modified). Read: the record PAPER1-M8.md in full; the five new files `ZetaGap/Paper1/M8Core.lean`, `M8Dirichlet.lean`, `M8Lindelof.lean`, `M8Zeta.lean`, `M8Final.lean` in full; the committed structures they discharge, `ZetaRH.lean` (`ZetaRHBounds`) and `S4Lindelof.lean` (`LindelofBounds`, `lemLindelof`), in full; `GRHStatements.lean`, `GRHBridge.lean`, `Statement.lean` lines 1-70, `M7Final.lean`, the `MomentsInput` structure as printed; the diff of commit 01a2cb1 on `ZetaRH.lean`, `S4Lindelof.lean`, `Paper1.lean`, `WORKLOG.md`. In the paper `after-grh/paper1-arxiv/cgg-family-arxiv.tex`: lines 60-100 (Theorem 1.1 and the three forms of the hypothesis), 920-960 (Section 4.4 preamble, Lemma lem:lindelof 932-942, proof 944-952), 1070-1105 (Lemma lem:zetaRH 1082-1091, proof 1093-1098), 2065-2115 (Theorem thm:moments and its proof). Run (PATH with `~/.elan/bin`, from `lean/ZetaGap`): `lake build --no-build ZetaGap.Paper1.M8Final` (all targets up to date, so the oleans match the sources by trace); `lake env lean ZetaGap/Paper1/M8{Core,Dirichlet,Lindelof,Zeta,Final}.lean` (all five recompile from source with no error or warning); scratch file `review-scratch-G/ax.lean` (`#print axioms` on 21 M8 theorems, `set_option pp.parens true` with `#print`/`#check` of every main statement and structure); scratch file `review-scratch-G/consumer.lean` (consumer and vacuity tests T1-T8 below, all compile, no `sorry`, axioms of T2, T5, T6 = `[propext, Classical.choice, Quot.sound]`). Greps for `sorry|admit|native_decide|^axiom|implemented_by|extern|unsafe|opaque` over the five M8 files: no output. Theorem count: 33 `theorem`s in the five files, as the record says.

## Verdicts

| # | Item | Verdict |
| --- | --- | --- |
| 1 | `LindelofBounds` (committed, M6c) against lem:lindelof, and its truth | HOLDS |
| 2 | `ZetaRHBounds` (committed, M5b) against lem:zetaRH, and its truth | HOLDS |
| 3 | `dirS_M8` (definition) | HOLDS |
| 4 | `exists_log_ball_M8` | HOLDS |
| 5 | `borelCaratheodory_ball_M8` | HOLDS |
| 6 | `threeCircles_M8` | HOLDS |
| 7 | `lindelof_core_M8` | HOLDS |
| 8 | `LFunction_dirS_bounds_M8` | HOLDS |
| 9 | `norm_LFunction_le_poly_M8` | HOLDS |
| 10 | `lindelofBounds_holds` | HOLDS |
| 11 | `riemannHypothesisStrip_of_riemannHypothesis_M8` | HOLDS |
| 12 | `zeta_pm_M8` | HOLDS |
| 13 | `cauchy_le_M8`, `disc_bounds_M8`, `deriv_bounds_M8` | HOLDS |
| 14 | `compactRegion_M8`, `compact_bounds_M8` | HOLDS |
| 15 | `inv_bounded_low_M8` | HOLDS |
| 16 | `zetaRHBounds_of_RHStrip_M8`, `zetaRHBounds_of_GRH`, `zetaRHBounds_of_riemannHypothesis_M8` | HOLDS WITH MINOR POINTS |
| 17 | `theorem11_M8` | HOLDS |
| 18 | `momentsInput_of_GRH_M8` | HOLDS WITH MINOR POINTS |
| 19 | The hypothesis `DirichletLZerosOnLine` in the intended use (vacuity) | HOLDS |
| 20 | The record's five declared deviations | HOLDS |
| 21 | The record's paper remarks ("no paper error") and line numbers | HOLDS WITH MINOR POINTS |
| 22 | `#print axioms` | HOLDS |
| 23 | Parenthesisation and coercions | HOLDS |

No FAIL. No rule violation found (see "Documentation points" for the separation of rule and taste).

## 1. `LindelofBounds` (S4Lindelof.lean:55-61)

Paper (932-942): ψ non-principal modulo K ≥ 2 with L(s,ψ) ≠ 0 for Re s > 1/2, X = K(|t|+3), 0 < ε ≤ 1/16; C_L(ε) depending only on ε; |L(s,ψ)| ≤ C_L X^ε and |L(s,ψ)|^{-1} ≤ C_L X^ε for σ ≥ 1/2+ε. Lean (pp.parens output): `∀ ε, 0 < ε → ε ≤ 1/16 → ∃ C, ∀ K [NeZero K] ψ, 2 ≤ K → ψ ≠ 1 → (∀ s, 1/2 < s.re → LFunction ψ s ≠ 0) → ∀ s, 1/2 + ε ≤ s.re → ‖LFunction ψ s‖ ≤ C * ((↑K * (|s.im| + 3)) ^ ε) ∧ ‖(LFunction ψ s)⁻¹‖ ≤ C * ((↑K * (|s.im| + 3)) ^ ε)`.

* Quantifier order: ∃ C before ∀ K ψ s, so C depends on ε only, as "depending only on ε" and "uniformly in K" (944-945) require.
* "Non-principal": `ψ ≠ 1`, and `1 : DirichletCharacter ℂ K` is the principal character modulo K. Imprimitive ψ are included, as in the paper (the lemma does not ask for primitivity).
* Junk values: the inverse is evaluated only at Re s ≥ 1/2+ε, where the per-ψ hypothesis gives L(s,ψ) ≠ 0; ψ ≠ 1 makes `LFunction ψ` entire, so no pole junk; the rpow base is ≥ 6 > 0.
* Truth: `lindelofBounds_holds` proves it unconditionally (item 10), so it is not a false hypothesis. It is unconditional only because the nonvanishing is a per-ψ hypothesis, exactly as in the paper's statement. That this is not vacuity in the intended use is test T1 (`consumer.lean`): from `DirichletLZerosOnLine`, every ψ ≠ 1 modulo any K satisfies `∀ s, 1/2 < s.re → LFunction ψ s ≠ 0` (zeros with Re s < 1 lie on the line; Re s ≥ 1 by Mathlib's `LFunction_ne_zero_of_one_le_re`). Test T2 composes `lemLindelof lindelofBounds_holds` with T1 into the GRH form of the bound with one constant for all K ≥ 2 and all ψ ≠ 1.

The structure is unchanged since M6c except for a comment (diff of 01a2cb1, header line 18-19).

## 2. `ZetaRHBounds` (ZetaRH.lean:70-104)

The five fields were compared with lem:zetaRH (1082-1091): `zeta_pm` (σ ≥ 1/2+ε, |t| ≥ 2, ζ ≠ 0 and both bounds), `deriv_bounds` (σ ≥ 1/2+2ε, |t| ≥ 2, j ≤ 3, ζ^{(j)} and (1/ζ)^{(j)}, exponent ε), `logDeriv_bound` (exponent 2ε), `compact_bounds` ({1/2+2ε ≤ σ ≤ 2, |t| ≤ 2, ‖s−1‖ ≥ 1/4}, "the same functions" = ζ^{(j)}, (1/ζ)^{(j)} for j ≤ 3 including j = 0, and ζ'/ζ), `inv_bounded_low` (σ ≥ 1/2+ε, |t| ≤ 2). Each field asserts ζ(s) ≠ 0 where an inverse or ζ'/ζ is bounded, so no bound is met by the junk `0⁻¹ = 0`. `inv_bounded_low` is stated off s = 1 (the paper's region contains s = 1, where 1/ζ is the holomorphic extension with value 0; Mathlib's `riemannZeta 1` is a junk nonzero value, T7). The restriction is the committed M5b formulation; M8 discharges the field as committed (built with `where`, so each field has exactly the committed type).

Truth: `zetaRHBounds_of_RHStrip_M8` proves it from `RiemannHypothesisStrip`. Conversely, test T6 (`consumer.lean`) proves `ZetaRHBounds → RiemannHypothesisStrip` (the zeros with Re s > 1/2 by `ZetaRHBounds.riemannZeta_ne_zero`, those with Re s < 1/2 reflected by Mathlib's `riemannZeta_one_sub`). So `ZetaRHBounds` is equivalent to RH in the strip: it is not false unless RH is, and it carries no more than RH. Uniformity in the modulus does not arise (ζ only).

## 3. `dirS_M8` (M8Dirichlet.lean:21)

`∑' n : ℕ, ‖LSeries.term (fun _ => 1) (5/4) n‖`. `LSeries.term f s 0 = 0`, so this is Σ_{n≥1} n^{-5/4} = ζ(5/4). The family is summable (`summable_dirS_M8`), so the `tsum` is not the junk 0; `one_le_dirS_M8` confirms S ≥ 1. HOLDS.

## 4. `exists_log_ball_M8` (M8Core.lean:37)

f holomorphic and zero-free on the open ball B(c,R), R > 0 ⇒ ∃ F holomorphic on B(c,R), `F c = Complex.log (f c)`, `cexp (F z) = f z` on B(c,R). A true and standard statement. `Complex.log` appears only at the centre to fix the constant; the only consumer (`lindelof_core_M8`) uses `exp ∘ F = f` (so Re F = log ‖f‖) and ‖F c‖ ≤ |log ‖f c‖| + π (`norm_log_le_M8`), which holds for the principal branch at any nonzero point. No branch property is used downstream. HOLDS.

## 5. `borelCaratheodory_ball_M8` (M8Core.lean:77)

M > 0, F holomorphic on B(c,R) with Re F ≤ M there, 0 ≤ r < R, ‖z−c‖ ≤ r ⇒ ‖F z‖ ≤ 2Mr/(R−r) + ‖F c‖(R+r)/(R−r). This is the Borel–Carathéodory inequality with |F(c)| retained (the classical form), translated to centre c. pp.parens: `((((2 * M) * r) / (R - r)) + ((‖(F c)‖ * (R + r)) / (R - r)))`, as intended. HOLDS.

## 6. `threeCircles_M8` (M8Core.lean:107)

0 < r₁ < r₃ < R, F holomorphic on B(c,R), ‖F‖ ≤ M₁ on the closed ball of radius r₁, ‖F‖ ≤ M₃ on the closed ball of radius r₃, r₁ ≤ ‖z−c‖ ≤ r₃ ⇒ ‖F z‖ ≤ M₁^{1−θ} M₃^{θ}, θ = (log‖z−c‖ − log r₁)/(log r₃ − log r₁). This is Hadamard's three-circles theorem with the usual exponent. Real `rpow` at base 0 is a junk value only if M₁ = 0 or M₃ = 0; the only consumer passes M₁ = 4B + 5(B+π) > 0 and M₃ ≥ M₁. HOLDS.

## 7. `lindelof_core_M8` (M8Core.lean:208)

pp.parens: `∀ {ε η B}, 0 < ε → ε ≤ 1 → 0 < η → 0 < B → ∃ C, ∀ f c A, 0 < A → DifferentiableOn ℂ f (ball c (3/2 − ε/4)) → (∀ z ∈ ball c (3/2 − ε/4), f z ≠ 0) → (∀ z ∈ ball c (3/2 − ε/4), ‖f z‖ ≤ exp A) → (∀ z ∈ ball c (3/4), ‖f z‖ ≤ exp B) → exp (−B) ≤ ‖f c‖ → ∀ z, ‖z − c‖ ≤ 3/2 − ε → |log ‖f z‖| ≤ η * A + C`.

* Quantifiers: C depends on (ε, η, B) only, not on f, c, A. This is what makes the downstream constant uniform in K and t.
* The conclusion region (closed ball of radius 3/2−ε) lies inside the open ball of radius 3/2−ε/4 where f ≠ 0, so `Real.log ‖f z‖` is never `Real.log 0`.
* The lower bound is required only at the centre; that suffices for Borel–Carathéodory (only |F(c)| enters). The statement is the abstract Titchmarsh §14.2 core. HOLDS.

## 8. `LFunction_dirS_bounds_M8` (M8Dirichlet.lean:54)

Any χ modulo N (principal included), Re s ≥ 5/4 ⇒ L(s,χ) ≠ 0, ‖L‖ ≤ S, ‖L⁻¹‖ ≤ S. True (absolute convergence of Σχ(n)n^{-s} and Σμ(n)χ(n)n^{-s}); at Re s > 1 Mathlib's `LFunction` equals the L-series (`LFunction_eq_LSeries`), so no junk; nonvanishing is asserted alongside the inverse bound. HOLDS.

## 9. `norm_LFunction_le_poly_M8` (M8Dirichlet.lean:82)

χ ≠ 1 modulo q, Re s > 0 ⇒ ‖L(s,χ)‖ ≤ 1 + ‖s‖·(2q/Re s). True: by partial summation from n = 2 with partial sums bounded by 2q (the constant is generous). The hypothesis χ ≠ 1 excludes the pole; Re s > 0 keeps the division meaningful. Used with Re z > 1/2 + ε/4 > 0. HOLDS.

## 10. `lindelofBounds_holds` (M8Lindelof.lean:98)

`theorem lindelofBounds_holds : LindelofBounds`, no hypothesis. See item 1 for the statement and why being unconditional is not vacuity. Uniformity checked in the proof term: the constant is `dirS_M8 + exp (ε * log 6 + C0)` with C0 from `lindelof_core_M8 (ε := ε) (η := ε) (B := log dirS_M8 + 1)`. It is chosen before `intro K _ ψ hK hψ hnz s hs` and depends on ε only. K enters only through A = log(1 + 4K(|t|+4)) ≤ log 6 + log X (X ≥ 6 because K ≥ 2). The record's point 3 is confirmed. HOLDS.

## 11. `riemannHypothesisStrip_of_riemannHypothesis_M8` (M8Zeta.lean:42)

Mathlib's `RiemannHypothesis` (printed): `∀ s, riemannZeta s = 0 → ¬∃ n, s = −2(n+1) → s ≠ 1 → s.re = 1/2`. A zero with 0 < Re s < 1 is neither a trivial zero (real part −2(n+1) < 0) nor s = 1. The implication is correct and the target `RiemannHypothesisStrip` (GRHBridge.lean) is the paper's form (3) (lines 93-94). HOLDS.

## 12. `zeta_pm_M8` (M8Zeta.lean:101)

Under `RiemannHypothesisStrip`, for 0 < ε ≤ 1/16: ∃ C ≥ 0, ∀ s, 1/2+ε ≤ Re s → 3/2 ≤ |Im s| → ζ(s) ≠ 0 ∧ ‖ζ(s)‖ ≤ C(|t|+3)^ε ∧ ‖ζ(s)⁻¹‖ ≤ C(|t|+3)^ε. It is stronger than the `zeta_pm` field (|t| ≥ 2) on the field's domain (declared deviation 4). Junk: the disc B(2+it, 3/2−ε/4) satisfies |Im z| > ε/4 > 0, so it misses s = 1 and `riemannZeta` is the genuine holomorphic function there; ζ ≠ 0 is asserted. HOLDS.

## 13. `cauchy_le_M8`, `disc_bounds_M8`, `deriv_bounds_M8` (M8Zeta.lean:55, 191, 217)

`cauchy_le_M8`: f differentiable at every point of the closed ball of radius ε ≤ 1 about s, ‖f‖ ≤ M there, j ≤ 3 ⇒ ‖f^{(j)}(s)‖ ≤ 6M/ε³. True (j! ≤ 6, ε^{-j} ≤ ε^{-3}). Differentiability on a neighbourhood of the closed disc makes `iteratedDeriv` the genuine derivative at s. `disc_bounds_M8`: on the closed ε-disc about s with Re s ≥ 1/2+2ε, |t| ≥ 2, z ≠ 1, ζ(z) ≠ 0 and both bounds with 2C(|t|+3)^ε. `deriv_bounds_M8` has exactly the `deriv_bounds` field's shape, with `(fun z => (riemannZeta z)⁻¹)` differentiable on the disc because ζ ≠ 0 there. HOLDS.

## 14. `compactRegion_M8`, `compact_bounds_M8` (M8Zeta.lean:236, 256)

`compactRegion_M8 ε = {1/2+ε ≤ Re z ≤ 3, |Im z| ≤ 3, 1/8 ≤ ‖z−1‖}`: closed and bounded (proved), excludes s = 1, lies in Re z > 1/2 where ζ ≠ 0 under RH. `compact_bounds_M8` has exactly the type of the `compact_bounds` field (pp.parens output compared token by token). The ε-disc about a point of the field's region (Re s ≥ 1/2+2ε, ≤ 2, |t| ≤ 2, ‖s−1‖ ≥ 1/4) lies in the compact set (1/4 − ε ≥ 1/8 since ε ≤ 1/16). HOLDS.

## 15. `inv_bounded_low_M8` (M8Zeta.lean:323)

Exactly the `inv_bounded_low` field: σ ≥ 1/2+ε, |t| ≤ 2, s ≠ 1 ⇒ ζ(s) ≠ 0 ∧ ‖ζ(s)⁻¹‖ ≤ C. The bound near s = 1 goes through (s−1)/zetaReg(s), with `zetaReg = Function.update ((s−1)ζ(s)) 1 1` (S4Dnu.lean:41). That is the genuine entire function (value 1 at s = 1 is the limit). The rewriting is used only for s ≠ 1. The bound is genuine and does not rest on a junk value. HOLDS.

## 16. `zetaRHBounds_of_RHStrip_M8`, `zetaRHBounds_of_GRH`, `zetaRHBounds_of_riemannHypothesis_M8` (M8Zeta.lean:365, 398, 402)

Types (printed): `RiemannHypothesisStrip → ZetaRHBounds`, `DirichletLZerosOnLine → ZetaRHBounds`, `RiemannHypothesis → ZetaRHBounds`. The first is built with `where`, so each field has the committed type; `logDeriv_bound` is assembled from `deriv_bounds_M8` (j = 1) and `zeta_pm_M8` with constant C₁C₂ and (|t|+3)^{2ε} = ((|t|+3)^ε)², correct for (|t|+3) > 0. `zetaRHBounds_of_GRH` goes through `riemannHypothesisStrip_of_grh` (the character modulo 1, `LFunction_modOne_eq`). With item 2 (T6), these say: `ZetaRHBounds` ⇔ RH in the strip. HOLDS. The minor point is documentation only: the header of ZetaRH.lean (lines 27-31) still says that "the step RH ⇒ `ZetaRHBounds` is Titchmarsh's theorem and is not formalised" and that "a capstone discharging `ZetaRHBounds` would have to prove Titchmarsh §14.2", which M8 has now done; the pointer added at lines 20-21 contradicts these lines without replacing them.

## 17. `theorem11_M8` (M8Final.lean:18)

`theorem11_M8 : Theorem11` with proof term (printed) `fun h => theorem11_of_RHbounds (zetaRHBounds_of_GRH h) lindelofBounds_holds h`. `Theorem11` is `DirichletLZerosOnLine → Theorem11Conclusion` (Statement.lean:63), unchanged since fc773a1 (`git diff --stat fc773a1 HEAD` on Statement.lean, Defs.lean, GRHStatements.lean, GRHBridge.lean: empty). The GRH hypothesis is used twice, for ζ via the modulus-1 character and inside `theorem11_of_RHbounds`. Both uses are legitimate instances of the same hypothesis. With the hypothesis structures discharged, Theorem 1.1 (lines 73-82) is now a closed Lean theorem from the GRH statement alone. HOLDS. Whether `Theorem11Conclusion` renders Theorem 1.1 faithfully is outside group G (it was reviewed at M1).

## 18. `momentsInput_of_GRH_M8` (M8Final.lean:22)

`DirichletLZerosOnLine → MomentsInput`. True and usable by its consumer (Theorem 1.1 assumes GRH). Two minor points (taste, not rule):
* The paper's Theorem 7.2 (thm:moments, lines 2069-2071) assumes only RH and the nonvanishing for primitive ψ of conductor 1 < K ≤ q^θ, and `MomentsInput` already carries both inside each clause. The outer GRH hypothesis is stronger than the paper's. Test T4: `RiemannHypothesisStrip → MomentsInput` is the one-liner `momentsInput_of_RHbounds (zetaRHBounds_of_RHStrip_M8 h) lindelofBounds_holds`.
* Stronger still, test T5: `MomentsInput` is now provable with no hypothesis at all. By cases on `RiemannHypothesisStrip`: if it holds, use the line above; if not, every clause of `MomentsInput` is vacuous, because its inner hypothesis `RiemannHypothesisStrip` is false (take Q₀ = 0). So after M8 the M3c "trust-boundary structure" is a theorem, and the outer hypothesis of `momentsInput_of_GRH_M8` is superfluous. The statement is not wrong, but the name and docstring ("from GRH") suggest a dependence that is not there. Worth one sentence in the record.

## 19. `DirichletLZerosOnLine` in the intended use (vacuity)

`∀ N [NeZero N] χ s, 0 < s.re → s.re < 1 → LFunction χ s = 0 → s.re = 1/2` (GRHStatements.lean). Mathlib's `LFunction` is the analytic continuation on ℂ ∖ {1}, so no junk value enters in the open strip. For an imprimitive or principal χ the extra Euler-factor zeros lie on Re s = 0, which is excluded by 0 < Re s. So the hypothesis is the genuine GRH and is not refutable by a junk value. In the use, T1 derives from it the per-ψ hypothesis of `LindelofBounds` for every ψ ≠ 1, and `riemannHypothesisStrip_of_grh` derives RH. The hypotheses of all M8 results are therefore satisfiable whenever GRH is true. HOLDS. (That GRH itself is a theorem of the grh-lean development, Remark 9.1, was not checked here.)

## 20. The record's declared deviations

1. Polynomial bound 1 + 2K‖s‖/σ in place of 10(K(|t|+1))^{1/2}: proof-internal; any polynomial bound in K(|t|+3) gives A = O(log X), and the three-circles/Young step makes the coefficient of A equal to η = ε. Statement unaffected. HOLDS.
2. No identification of the holomorphic log with Σ Λψ/(n^s log n): proof-internal; replaced by ‖L‖ ≤ S on Re ≥ 5/4, ‖L(c)‖ ≥ 1/S and a second Borel–Carathéodory. Statement unaffected. HOLDS.
3. Geometry (centre 2+it, radii 1/2, 3/2−ε/2, 3/2−ε/4): proof-internal; the region ‖s−c‖ ≤ 3/2−ε covers 1/2+ε ≤ σ ≤ 2 at height t (`norm_sub_center_M8`), and σ ≥ 5/4 is covered by the Dirichlet series, so together all σ ≥ 1/2+ε. HOLDS.
4. |t| ≥ 3/2 in `zeta_pm_M8`: stronger on the field's domain; needed for the derivative discs. HOLDS.
5. No primitive reduction: correct, because `LindelofBounds` assumes the nonvanishing for ψ itself and the bounds used (items 8, 9) hold for every character. HOLDS.

## 21. The record's paper remarks and line numbers

Line numbers verified with `sed -n`: lem:lindelof 932-942, proof 944-952 (polynomial bound 948-950, Cauchy 951-952); lem:zetaRH 1082-1091, proof 1093-1098. All correct.

"No paper error": checked by hand against the TeX.
* The constant in |L(s,ψ)| ≤ 10(K(|t|+1))^{1/2} for 1/2 ≤ σ ≤ 4 (lines 948-950). Write L = Σ_{n≤N} ψ(n)n^{-s} + s∫_N^∞ (S(u)−S(N))u^{-s-1}du with |S(u)−S(N)| ≤ K. For σ ≥ 1/2 this gives |L| < 2√N + 2|s|K/√N. With N = K(|t|+1) (real; ≥ 2) and |s| ≤ |t|+4, so that (|t|+4)/√(|t|+1) ≤ 4√(|t|+1), the total is ≤ 2√N + 8√N = 10√(K(|t|+1)). The paper's constant is right.
* |log L(s,ψ)| ≤ log ζ(1+η) on σ ≥ 1+η (line 947): standard, from the series Σ Λ(n)ψ(n)/(n^s log n).
* "The discs used in that proof do not contain s = 1" (1094-1095) is a claim about Titchmarsh's proof. It was not checked against the book (see "What was not checked"). The lemma itself is now proved in Lean, so its truth no longer depends on that citation.

I agree with "none against the paper". Minor point (documentation): the record's status paragraph says that "the only committed file touched is the umbrella", and its "Paper findings" bullet says that the headers of ZetaRH.lean and S4Lindelof.lean "were not edited". At commit 01a2cb1 both headers carry comment-only pointers to M8, added by the coordinator (WORKLOG entry 2026-12-12 12:30). The diff confirms comment-only changes, so this is no rule breach, but the record is out of date on this point.

## 22. Axioms

`#print axioms` (scratch `ax.lean`) on `theorem11_M8`, `lindelofBounds_holds`, `zetaRHBounds_of_GRH`, `zetaRHBounds_of_riemannHypothesis_M8`, `zetaRHBounds_of_RHStrip_M8`, `momentsInput_of_GRH_M8`, `lindelof_core_M8`, `exists_log_ball_M8`, `borelCaratheodory_ball_M8`, `threeCircles_M8`, `LFunction_dirS_bounds_M8`, `norm_LFunction_le_poly_M8`, `zeta_pm_M8`, `riemannHypothesisStrip_of_riemannHypothesis_M8`, `compact_bounds_M8`, `inv_bounded_low_M8`, `deriv_bounds_M8`, `disc_bounds_M8`, `dirS_exp_bounds_M8`, `norm_and_inv_le_of_abs_log_le_M8`, `cauchy_le_M8`: every one is `[propext, Classical.choice, Quot.sound]`. HOLDS.

## 23. Parenthesisation and coercions

With `set_option pp.parens true`: the conclusion of `lindelof_core_M8` is `(|(Real.log ‖(f z)‖)| ≤ ((η * A) + C))`. In `LindelofBounds` the base of the power is `(↑K * (|s.im| + 3))` and the whole power is multiplied by C. In `ZetaRHBounds` the bounds are `(C * ((|s.im| + 3) ^ ε))` and, in `logDeriv_bound`, `^ (2 * ε)`. `norm_LFunction_le_poly_M8` reads `(1 + (‖s‖ * ((2 * ↑q) / s.re)))`, with the cast ℕ → ℝ of the modulus. `dirS_M8` is the norm inside the tsum, not the norm of the tsum. No misparse. HOLDS.

## Documentation points

Rule violations: none found. No `sorry`, `admit` or `native_decide`, and no new axiom or hypothesis structure. No committed statement or definition was changed: the only changes to committed files in 01a2cb1 are comment lines in ZetaRH.lean and S4Lindelof.lean and import and header lines in Paper1.lean. The records do not overclaim on the mathematics.

Taste and documentation (none affects a verdict):
1. ZetaRH.lean, header lines 27-31: the sentences "The step RH ⇒ `ZetaRHBounds` is Titchmarsh's theorem and is not formalised: every consumer ... takes `(hZ : ZetaRHBounds)` as an explicit hypothesis. A capstone discharging `ZetaRHBounds` would have to prove Titchmarsh §14.2 from `RiemannHypothesis`" are now false, and they sit next to the new pointer (lines 20-21) that contradicts them. The "Truth of the fields" paragraph (line 53 on) can now cite `zetaRHBounds_of_RHStrip_M8`.
2. S4Lindelof.lean, docstring of `LindelofBounds` (lines 50-54): "Carried as a hypothesis (Titchmarsh §14.2 for L(s,ψ))" could add "proved unconditionally in M8 (`lindelofBounds_holds`)".
3. PAPER1-M8.md: the status paragraph and the "Paper findings" bullet predate the coordinator's comment edits to ZetaRH.lean and S4Lindelof.lean (item 21).
4. `momentsInput_of_GRH_M8`: its hypothesis is superfluous (`MomentsInput` is provable outright, T5), and a version with the paper's Theorem 7.2 hypothesis, `RiemannHypothesisStrip → MomentsInput`, is a one-liner (T4). Consider recording that `MomentsInput` is now a theorem, since it changes the meaning of "trust boundary" in M3c.
5. Useful for the record: `ZetaRHBounds` is equivalent to `RiemannHypothesisStrip` (T6 together with `zetaRHBounds_of_RHStrip_M8`). This settles any future doubt about whether the structure is too strong or too weak.

Scratch tests (`review-scratch-G/consumer.lean`; all compile with no `sorry`):
* T1: `DirichletLZerosOnLine` ⇒ `∀ s, 1/2 < s.re → LFunction ψ s ≠ 0` for every ψ ≠ 1 modulo every K.
* T2: GRH ⇒ the two bounds of lem:lindelof with one constant for all K ≥ 2 and ψ ≠ 1, via `lemLindelof lindelofBounds_holds`.
* T3: the primitive form of Section 4.4 from `nonvanishingRightOfHalfPrimitive_of_grh`.
* T4: `RiemannHypothesisStrip → MomentsInput`.
* T5: `MomentsInput` with no hypothesis.
* T6: `ZetaRHBounds → RiemannHypothesisStrip`.
* T7: `riemannZeta 1 ≠ 0` (Mathlib junk value).
* T8: `theorem11_M8 h : Theorem11Conclusion`.

## What was not checked

* Titchmarsh, The Theory of the Riemann Zeta-Function, §14.2 (Theorem 14.2, (14.2.5)-(14.2.6)) was not consulted. The paper's remark that the discs of that proof avoid s = 1 for |t| ≥ 2 (lines 1094-1095) is unverified against the book; the lemma itself is now kernel-checked, so this affects only the citation.
* Whether `Theorem11Conclusion` (Statement.lean:45) and the earlier milestones' statements render Theorem 1.1 and its inputs faithfully (groups A-F); only the fact that the definitions are unchanged since fc773a1 was checked.
* That `DirichletLZerosOnLine` is a theorem of the grh-lean development (Remark 9.1), and the byte-identity of GRHStatements.lean with Alpöge's `Statements.lean`.
* The proofs themselves beyond what the statements need (they are kernel-checked); the vendored `Zeta23.RvM.norm_riemannZeta_le_of_re_pos` and S4Dnu's `zetaReg` were checked only for their statements.
* A full `lake build` was not re-run, so that nothing in the worktree was written. `lake build --no-build` reported all targets up to date, and the five M8 files were recompiled from source with `lake env lean`.
