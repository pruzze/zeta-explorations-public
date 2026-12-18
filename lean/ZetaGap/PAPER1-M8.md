Status: 2026-12-12 12:24 CET, by Claude (Opus subagent, the M8 prover, no helper subagents) for the coordinator. Worked in the main tree (`main` at 2fce1c4). Not committed (the coordinator commits); not yet reviewed by anyone. No statement or definition of a committed file was changed; the only committed file touched is the umbrella `ZetaGap/Paper1.lean` (five import lines and an M8 header paragraph). The new statements are candidates until a separate hostile statement review. (Update 17 December 2026: committed in 01a2cb1, where the coordinator also added pointers to M8 in the headers of ZetaRH.lean and S4Lindelof.lean; reviewed in the statement reviews of group G and the top-level review, no FAIL; see the last section.)

# Paper 1 in Lean 4, milestone M8: the two hypothesis structures discharged

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition); line numbers refer to it and were checked with `sed -n` for this record (Lemma lem:lindelof 932-942, proof 944-952; Lemma lem:zetaRH 1082-1091, proof 1093-1098). Previous records: `PAPER1-M5b.md` (ZetaRHBounds), `PAPER1-M6c.md` (LindelofBounds, `lemLindelof`), `PAPER1-M7.md` (`theorem11_of_RHbounds`).

Result:

```lean
theorem lindelofBounds_holds : LindelofBounds
theorem zetaRHBounds_of_GRH : DirichletLZerosOnLine → ZetaRHBounds
theorem zetaRHBounds_of_riemannHypothesis_M8 : RiemannHypothesis → ZetaRHBounds
theorem theorem11_M8 : Theorem11
```

`Theorem11` is `DirichletLZerosOnLine → Theorem11Conclusion` (Statement.lean), so `theorem11_M8` is "GRH implies the conclusion of Theorem 1.1" with no hypothesis structure. `#print axioms theorem11_M8` is `[propext, Classical.choice, Quot.sound]`: the whole chain from M1 to M8 is free of `sorry` and of project axioms. `lindelofBounds_holds` is unconditional: `LindelofBounds` carries the nonvanishing of L(s,ψ) on Re s > 1/2 inside each clause, and the proof uses exactly that. `theorem11_M8` is `fun h => theorem11_of_RHbounds (zetaRHBounds_of_GRH h) lindelofBounds_holds h`.

## The proof map (paper → Lean)

| Paper | Lean |
| --- | --- |
| "the analyticity of log L(s,ψ) on σ > 1/2" (946-947) | `exists_log_ball_M8` (M8Core): on each disc B(2+it, 3/2−ε/4) ⊂ {Re s > 1/2 + ε/4}, a holomorphic F with e^F = L, built as a primitive of L'/L (Mathlib `DifferentiableOn.isExactOn_ball`), F(c) = Log L(c). Only discs are used, never a global logarithm on the half-plane |
| Titchmarsh §14.2, Theorem 14.2: Borel–Carathéodory | Mathlib `Complex.borelCaratheodory`, translated in `borelCaratheodory_ball_M8` |
| Titchmarsh §14.2: Hadamard three circles | `threeCircles_M8`, from Mathlib's three-lines theorem `norm_le_interp_of_mem_verticalClosedStrip'` applied to w ↦ F(c + e^w) |
| the resulting bound \|log L\| ≤ ε log X + O_ε(1) | `lindelof_core_M8` (abstract: f, c, A, B), with Young's inequality (`young_M8`) and interpolation monotonicity (`interp_mono_M8`) |
| \|L(s,ψ)\| ≤ 10(K(\|t\|+1))^{1/2} on 1/2 ≤ σ ≤ 4, partial summation (948-950) | `norm_LFunction_le_poly_M8`: ‖L(s,χ)‖ ≤ 1 + ‖s‖·2q/Re s for Re s > 0 (M5e's head/tail formula at N = 1). Deviation 1 |
| \|log L(s,ψ)\| ≤ log ζ(1+η) on σ ≥ 1+η (947) | replaced: ‖L‖ ≤ S = Σ n^{−5/4} on Re s ≥ 5/4 and ‖L(2+it)‖ ≥ 1/S (from 1/L = Σ μχ n^{−s}), `LFunction_dirS_bounds_M8`, `dirS_exp_bounds_M8`; then Borel–Carathéodory on B(c, 3/4) bounds F on B(c, 1/2). Deviation 2 |
| "uniformly in K" | the constants of `lindelof_core_M8` depend on ε, η, B only; K enters only through A = log(1 + 4K(\|t\|+4)) ≤ log 6 + log X |
| "the derivatives follow from Cauchy's formula on circles of radius ε" (951-952) | already proved in M6c (`lemLindelof`) from `LindelofBounds`; for ζ: `cauchy_le_M8`, `deriv_bounds_M8` |
| lem:zetaRH for \|t\| ≥ 2: Titchmarsh §14.2 and (14.2.5)-(14.2.6); "the discs used in that proof do not contain s = 1" (1094-1096) | `zeta_pm_M8`, for \|t\| ≥ 3/2: the same core on B(2+it, 3/2−ε/4), which misses s = 1 (\|Im z\| > ε/4 on it), with the vendored unconditional ‖ζ(z)‖ ≤ 1/2 + 1/‖1−z‖ + ‖z‖/Re z |
| "the last statements follow by continuity, since ζ has no zero with σ > 1/2" (1097-1098) | `compact_bounds_M8` (compact set {1/2+ε ≤ Re ≤ 3, \|Im\| ≤ 3, ‖z−1‖ ≥ 1/8} and Cauchy), `inv_bounded_low_M8` (1/ζ = (s−1)/zetaReg(s), zetaReg entire and zero-free on Re s > 1/2) |
| RH for ζ | `riemannHypothesisStrip_of_grh` (GRHBridge, character mod 1), or Mathlib's `RiemannHypothesis` via `riemannHypothesisStrip_of_riemannHypothesis_M8`; then `riemannZeta_ne_zero_of_half_lt_re` |

## Files

| File | Lines | Contents |
| --- | --- | --- |
| `ZetaGap/Paper1/M8Core.lean` | 333 | holomorphic log on a disc, Borel–Carathéodory on B(c,R), three circles, `lindelof_core_M8`; imports Mathlib only |
| `ZetaGap/Paper1/M8Dirichlet.lean` | 119 | `dirS_M8`, Dirichlet-series bounds for L and 1/L on Re s ≥ 5/4 (any character), polynomial bound for χ ≠ 1 |
| `ZetaGap/Paper1/M8Lindelof.lean` | 163 | geometry helpers, `dirS_exp_bounds_M8`, `norm_and_inv_le_of_abs_log_le_M8`, **`lindelofBounds_holds`** |
| `ZetaGap/Paper1/M8Zeta.lean` | 405 | `zeta_pm_M8`, `disc_bounds_M8`, `deriv_bounds_M8`, `compact_bounds_M8`, `inv_bounded_low_M8`, **`zetaRHBounds_of_RHStrip_M8`**, **`zetaRHBounds_of_GRH`**, `zetaRHBounds_of_riemannHypothesis_M8` |
| `ZetaGap/Paper1/M8Final.lean` | 25 | **`theorem11_M8`**, `momentsInput_of_GRH_M8` |

## Statement table

| Lean | Hypotheses | Conclusion |
| --- | --- | --- |
| `exists_log_ball_M8` | f holomorphic and zero-free on B(c,R), R > 0 | ∃ F holomorphic on B(c,R), F c = Log f(c), exp (F z) = f z on B(c,R) |
| `borelCaratheodory_ball_M8` | M > 0, F holomorphic on B(c,R), Re F ≤ M there, 0 ≤ r < R, ‖z−c‖ ≤ r | ‖F z‖ ≤ 2Mr/(R−r) + ‖F c‖(R+r)/(R−r) |
| `threeCircles_M8` | 0 < r₁ < r₃ < R, F holomorphic on B(c,R), ‖F‖ ≤ M₁ on ‖z−c‖ ≤ r₁, ‖F‖ ≤ M₃ on ‖z−c‖ ≤ r₃, r₁ ≤ ‖z−c‖ ≤ r₃ | ‖F z‖ ≤ M₁^{1−θ}M₃^θ, θ = (log‖z−c‖ − log r₁)/(log r₃ − log r₁) |
| `lindelof_core_M8` | 0 < ε ≤ 1, η > 0, B > 0 | ∃ C, ∀ f c A, A > 0 → f holomorphic and zero-free on B(c, 3/2−ε/4) → ‖f‖ ≤ e^A there → ‖f‖ ≤ e^B on B(c, 3/4) → e^{−B} ≤ ‖f c‖ → ∀ z, ‖z−c‖ ≤ 3/2−ε → \|log ‖f z‖\| ≤ ηA + C |
| `LFunction_dirS_bounds_M8` | χ any character mod N, Re s ≥ 5/4 | L(s,χ) ≠ 0 ∧ ‖L(s,χ)‖ ≤ S ∧ ‖L(s,χ)⁻¹‖ ≤ S |
| `norm_LFunction_le_poly_M8` | χ ≠ 1, Re s > 0 | ‖L(s,χ)‖ ≤ 1 + ‖s‖·(2q/Re s) |
| `lindelofBounds_holds` | none | `LindelofBounds` |
| `zeta_pm_M8` | `RiemannHypothesisStrip`, 0 < ε ≤ 1/16 | ∃ C ≥ 0, ∀ s, 1/2+ε ≤ Re s → 3/2 ≤ \|Im s\| → ζ(s) ≠ 0 ∧ ‖ζ(s)‖ ≤ C(\|t\|+3)^ε ∧ ‖ζ(s)⁻¹‖ ≤ C(\|t\|+3)^ε |
| `zetaRHBounds_of_RHStrip_M8` | `RiemannHypothesisStrip` | `ZetaRHBounds` |
| `zetaRHBounds_of_GRH` | `DirichletLZerosOnLine` | `ZetaRHBounds` |
| `zetaRHBounds_of_riemannHypothesis_M8` | Mathlib's `RiemannHypothesis` | `ZetaRHBounds` |
| `theorem11_M8` | none | `Theorem11` (= `DirichletLZerosOnLine → Theorem11Conclusion`) |
| `momentsInput_of_GRH_M8` | `DirichletLZerosOnLine` | `MomentsInput` |

## Hypotheses carried

None. No new hypothesis structure, no literature input. The deep inputs are Mathlib theorems: Borel–Carathéodory (`Complex.borelCaratheodory`), the three-lines theorem (`Complex.HadamardThreeLines`), primitives on discs (`DifferentiableOn.isExactOn_ball`), Cauchy's estimate, 1/L = Σ μχ n^{−s} (`DirichletCharacter.LSeries.mul_mu_eq_one`), and the tree's earlier unconditional lemmas (M5e's head/tail formula, the vendored `Zeta23.RvM.norm_riemannZeta_le_of_re_pos`, S4Dnu's `zetaReg`).

## Verification

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged):

```
Build completed successfully (8997 jobs).
```

The `error:` text in the build log is the pre-existing docstring lint warning of `ZetaGap/Upstream/Analytic/Stirling.lean:61`. The five new files build without warnings (a `show` lint in M8Core was removed).

Greps (`grep -nE "sorry|admit|native_decide|^axiom"` over the five new files and `ZetaGap/Paper1.lean`): no output, exit status 1. (`decide` is used once, for j! ≤ 6 with j ≤ 3.)

Axioms: scratch file `m8/ax.lean` in the session scratchpad (outside the tree) importing `ZetaGap.Paper1.M8Final`, with `#print axioms` for all 33 public theorems of the five new files, run with `lake env lean`: all 33 report `[propext, Classical.choice, Quot.sound]` (output `m8/ax.out`). Main names:

```
'ZetaGap.Paper1.theorem11_M8' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lindelofBounds_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.zetaRHBounds_of_GRH' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.zetaRHBounds_of_riemannHypothesis_M8' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lindelof_core_M8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Parenthesisation: `set_option pp.parens true` with `#check @theorem11_M8`, `#print LindelofBounds`, `#print Theorem11`, `#check @lindelof_core_M8`, `#check @zetaRHBounds_of_GRH` (same scratch file): `theorem11_M8 : Theorem11`, `Theorem11 := DirichletLZerosOnLine → Theorem11Conclusion`, and the core's conclusion is `(|(Real.log ‖(f z)‖)| ≤ ((η * A) + C))` under `(‖(z - c)‖ ≤ ((3 / 2) - ε))`, with ∃ C before ∀ f c A. As intended.

Junk values:
* Logarithms: `Complex.log` is applied only to L(c) at the centre c = 2+it (to fix the constant of the primitive) and, in the three-circles proof, to z − c ≠ 0 (to write z = c + e^w with Re w = log‖z−c‖; only e^{Log(z−c)} = z − c and Re Log(z−c) = log‖z−c‖ are used, no branch property). The logarithm of L or ζ is the primitive F of `exists_log_ball_M8` on a disc where the function has no zero; `Real.log ‖f z‖` = Re F z there.
* `riemannZeta 1`: every disc and compact set on which ζ is evaluated excludes 1 (\|Im z\| > ε/4 on B(2+it, 3/2−ε/4) for \|t\| ≥ 3/2; ‖z−1‖ ≥ 1/8 on the compact region; s ≠ 1 is a hypothesis in `inv_bounded_low`, and 1/ζ(s) is rewritten as (s−1)/zetaReg(s) only for s ≠ 1).
* Inverses: every `x⁻¹` is at a point where x ≠ 0 is proved (L by hypothesis, ζ by RH, zetaReg by RH and zetaReg 1 = 1).
* `iteratedDeriv` is applied to ζ and 1/ζ on discs where both are holomorphic (Cauchy's estimate takes `DiffContOnCl` on the disc).
* `tsum`: S = Σ ‖term 1 (5/4) n‖ is summable (`summable_dirS_M8`); the series of L and 1/L are bounded through `norm_tsum_le_tsum_norm` with summability proved by comparison.

Files outside the new files: only the umbrella. Scratch files (first drafts of M8Core and M8Dirichlet, the axiom and pp checks) are in the session scratchpad under `m8/`.

## Deviations

1. **The polynomial bound.** The paper uses |L(s,ψ)| ≤ 10(K(|t|+1))^{1/2} on 1/2 ≤ σ ≤ 4; the Lean proof uses the cruder ‖L(s,ψ)‖ ≤ 1 + 2K‖s‖/σ (Re s > 0). Any bound polynomial in K(|t|+3) suffices, since the three-circles step makes the coefficient of log X arbitrarily small.
2. **The bound on σ ≥ 1+η.** The paper uses |log L(s,ψ)| ≤ log ζ(1+η), which needs the identification of the holomorphic logarithm with Σ Λ(n)ψ(n)/(n^s log n). The Lean proof avoids it: on σ ≥ 5/4 only ‖L‖ ≤ S is used (an upper bound for Re log L), the centre value is controlled by ‖L(2+it)‖ ≥ 1/S and |Im Log L(c)| ≤ π, and a second Borel–Carathéodory on B(c, 3/4) gives the bound for the logarithm on B(c, 1/2).
3. **Geometry.** Centre 2+it for both ζ and L; radii 1/2 (inner circle), 3/2−ε/2 (outer circle), 3/2−ε/4 (Borel–Carathéodory disc); points with ‖s−c‖ ≤ 3/2−ε, i.e. 1/2+ε ≤ σ ≤ 2 at height t; σ ≥ 5/4 directly from the Dirichlet series. Titchmarsh's specific radii are not followed; only the structure (Borel–Carathéodory, then three circles) is.
4. **ζ for |t| ≥ 3/2, not |t| ≥ 2.** `zeta_pm_M8` covers |t| ≥ 3/2 so that the circles of radius ε ≤ 1/16 about points with |t| ≥ 2 (the derivative clauses) stay in its range; the `zeta_pm` field (|t| ≥ 2) is the restriction.
5. **No reduction to primitive characters** for imprimitive ψ (the task description suggested one): it is unnecessary, because `LindelofBounds` assumes L(s,ψ) ≠ 0 on Re s > 1/2 for ψ itself, and both the polynomial bound and the Dirichlet-series bounds hold for every character.

## Paper findings

None against the paper. The proof sketches of lem:lindelof (944-952) and of lem:zetaRH (1093-1098) went through, with the simplifications above and with the replacement of the σ ≥ 1+η input (Deviation 2). One remark for the coordinator, not an error:
* The headers of the committed files ZetaRH.lean (M5b) and S4Lindelof.lean (M6c) still say that the structures are "NOT proved in this development"; they were not edited (committed files), and the coordinator may want to add a pointer to M8. (Superseded: the coordinator added the pointers in commit 01a2cb1, and the remaining stale paragraphs of both files were rewritten on 17 December 2026; see the last section.)

## What is left

For Theorem 1.1 of paper 1: nothing on the Lean side; `theorem11_M8 : Theorem11` closes the formalization modulo the hostile statement review of the M1-M8 statements (in particular of `Theorem11Conclusion` against the paper's Theorem 1.1, done in earlier milestones) and of this milestone's statements. `DirichletLZerosOnLine` remains the hypothesis inside `Theorem11`, as intended.

## Points for the hostile statement review

1. **`lindelofBounds_holds` is unconditional.** Check that this is not a symptom of vacuity or misstatement of `LindelofBounds`: its per-ψ hypothesis "L(s,ψ) ≠ 0 for Re s > 1/2" is satisfiable (it is GRH for ψ), and the conclusion is the genuine Lindelöf-type bound. The proof uses only that hypothesis (for the holomorphic logarithm on discs in Re s > 1/2 + ε/4) and unconditional bounds.
2. **`lindelof_core_M8`**: the quantifier order (C depends on ε, η, B only; not on f, c, A) and the hypotheses (zero-freeness on the open disc B(c, 3/2−ε/4), the upper bound e^A on that disc, e^B on B(c, 3/4), the lower bound at c only).
3. **Uniformity in K** in `lindelofBounds_holds`: K enters only through A = log(1 + 4K(|t|+4)); the constant is S + exp(ε log 6 + C₀(ε, ε, log S + 1)), independent of K, ψ, s.
4. **`exists_log_ball_M8`**: that `exp (F z) = f z` on the whole ball and F(c) = Log f(c), and that nothing downstream uses a branch property of `Complex.log`.
5. **`zetaRHBounds_of_GRH`** against `ZetaRHBounds` (ZetaRH.lean, lines 1082-1091 of the paper): the fields are discharged with the committed statement unchanged (the structure is built with `where`, so each field has exactly the committed type). In particular `inv_bounded_low` (with s ≠ 1) and `compact_bounds` (|s−1| ≥ 1/4).
6. **`riemannHypothesisStrip_of_riemannHypothesis_M8`**: that Mathlib's `RiemannHypothesis` excludes only trivial zeros and s = 1, both outside 0 < Re s < 1.
7. **`theorem11_M8`**: that `Theorem11` is the committed definition (Statement.lean) and that the proof is the composition `theorem11_of_RHbounds (zetaRHBounds_of_GRH h) lindelofBounds_holds h`, so the GRH hypothesis is used both for ζ (character mod 1) and inside `theorem11_of_RHbounds`.

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group G (`PAPER1-G-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-G-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) and Fable's review of the top-level statement (`PAPER1-TOP-HOSTILE-FABLE.md`) found no FAIL. Changes:

* **`MomentsInput` is a theorem with no hypothesis** (Opus G; checked in Lean by the comparison): added at the end of M8Final.lean,

  ```lean
  theorem momentsInput_holds : MomentsInput
  ```

  by cases on `RiemannHypothesisStrip`: if it holds, `momentsInput_of_RHbounds (zetaRHBounds_of_RHStrip_M8 h) lindelofBounds_holds`; if not, the field is vacuous because it assumes `RiemannHypothesisStrip`. So the hypothesis of `momentsInput_of_GRH_M8` is superfluous and the M3c "trust boundary" structure is provable outright; this changes what the structure means, not what any statement says. `theorem11_M8` does not use it. Docstrings of `MomentsInput` (MomentsInput.lean) and `momentsInput_of_GRH_M8` point to it. Axioms: `[propext, Classical.choice, Quot.sound]`.
* **`ZetaRHBounds` is equivalent to `RiemannHypothesisStrip`** (Opus G, test T6): `zetaRHBounds_of_RHStrip_M8` gives one direction; the other follows from `ZetaRHBounds.riemannZeta_ne_zero` (zeros with Re s > 1/2) and the functional equation `riemannZeta_one_sub` (zeros with Re s < 1/2). Re-checked in scratch on 17 December 2026 (compiles, no new declaration in the tree); recorded in the header of ZetaRH.lean. So the structure is neither stronger nor weaker than RH in the strip.
* **The hypothesis is exactly GRH for primitive characters** (top-level review, documentation point D2): added to GRHBridge.lean,

  ```lean
  theorem dirichletLZerosOnLine_of_primitive (h : PrimitiveDirichletLZerosOnLine) :
      DirichletLZerosOnLine
  theorem dirichletLZerosOnLine_iff_primitive :
      DirichletLZerosOnLine ↔ PrimitiveDirichletLZerosOnLine
  ```

  (the reviewer's scratch proof, with the Euler-factor lemma inlined: for χ induced from ψ = χ.primitiveCharacter, `LFunction_changeLevel` writes L(s,χ) = L(s,ψ)·∏_{p ∣ N}(1 − ψ(p)p^{−s}) for s ≠ 1, and each factor is non-zero for Re s > 0). Axioms: `[propext, Classical.choice, Quot.sound]`. The definitions of `DirichletLZerosOnLine` and `Theorem11` are unchanged.
* Stale documentation (both reviews): the paragraph of the ZetaRH.lean header saying that the step RH ⇒ `ZetaRHBounds` "is not formalised" and that a capstone "would have to prove Titchmarsh §14.2", and the structure docstring's "Not proved here", now point to M8Zeta.lean; the "Truth of `LindelofBounds`" paragraph of S4Lindelof.lean, which sketched a reduction of imprimitive ψ to the primitive character, now says that `lindelofBounds_holds` proves it without that reduction, and the structure docstring no longer says "Carried as a hypothesis" only. The status line and the "Paper findings" remark above (line 110) predated these edits and the coordinator's pointers of 01a2cb1; updated. "Went through as written" (line 109) now names Deviation 2 (Fable).
* Optional docstring note applied: `inv_bounded_low_M8` (M8Zeta.lean) says that the compact set contains s = 1 and that the bound is transferred to `(riemannZeta s)⁻¹` only for s ≠ 1 (Fable).
* Not applied (optional): marking `zetaRHBounds_of_riemannHypothesis_M8` as auxiliary in its docstring (Fable; it is not on the path of `theorem11_M8`, which uses `zetaRHBounds_of_GRH`). The top-level review's documentation points D1 (paper Remark 9.1), D3 and D4 (Statement.lean) are outside this list; D5 needs no change.
