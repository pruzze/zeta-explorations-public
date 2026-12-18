Status: 2026-12-12 08:57 CET, by Claude (Opus subagent, the M6c prover) for the coordinator. Not committed (the coordinator commits); not yet reviewed by anyone. No statement or definition of a committed file was changed. The new statements are candidates until a separate hostile statement review. (Update 17 December 2026: committed in f686a2d; reviewed in the statement reviews of group B, no FAIL; see the last section.)

# Paper 1 in Lean 4, milestone M6c: Section 4.4, the non-principal characters

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition); line numbers refer to it and were checked with grep for this record (lem:lindelof 932-942, proof 944-953; B defined at 956; thm:mollsum 959-969, proof 971-990; prop:Anu 992-1000, proof 1002-1034, (eq:shift) 1004; prop:nonprincipal 1036-1044, proof 1046-1069). Previous record: `PAPER1-M6b.md` (its "What is left for M6c" list).

Scope given by the coordinator, in priority order: (1) lem:lindelof, (2) thm:mollsum, (3) prop:Anu with (eq:shift), (4) the rest of prop:nonprincipal, (5) if time remains, lem:Dnu through thm:principal. Items (1)-(4) are done; item (5) is not started.

Division of labour: S4NPDefs, S4Lindelof, S4Mollsum, S4AnuDefs, S4Nonprincipal by the M6c prover; S4Kappa, S4Shift and S4Anu by three Opus helper subagents working in the session scratchpad on statements fixed by the prover (the statements are the prover's, verbatim; the prover reviewed and integrated the files).

## Files

| File | Lines | Content |
| --- | --- | --- |
| `ZetaGap/Paper1/S4NPDefs.lean` (new) | 62 | definitions: Φ(u,ψ,h) (`PhiE`), κ(h) (`kappaH`), b(n) for a general length y (`bY`, with `bcoef_eq_bY`), B(s,ψ,d,e) (`Bsum`), F₁, F₂ as Dirichlet series (`F1ser`, `F2ser`) |
| `ZetaGap/Paper1/S4Lindelof.lean` (new) | 178 | `LindelofBounds` (hypothesis structure) and `lemLindelof` (all clauses of the lemma) |
| `ZetaGap/Paper1/S4Kappa.lean` (new) | 393 | \|τ(ψ̄)\| = K^{1/2} for primitive ψ modulo composite K; Σ_{K∣k} #{primitive mod K} = φ(k); bounds for κ and Φ; τ₄ counts |
| `ZetaGap/Paper1/S4Mollsum.lean` (new) | 723 | Theorem thm:mollsum |
| `ZetaGap/Paper1/S4Shift.lean` (new) | 537 | (eq:shift); the factorisations of A₁, A₂ on Re s > 1; the closed forms of F₁, F₂ |
| `ZetaGap/Paper1/S4AnuDefs.lean` (new) | 52 | the closed forms `F1c`, `F2c` and the continuations `A1cont`, `A2cont` |
| `ZetaGap/Paper1/S4Anu.lean` (new) | 445 | Proposition prop:Anu |
| `ZetaGap/Paper1/S4Nonprincipal.lean` (new) | 630 | Proposition prop:nonprincipal |
| `ZetaGap/Paper1.lean` (umbrella) | +17 | eight import lines and an M6c header paragraph |

Total 3,020 new lines, 133 theorems.

Imports of committed files outside Section 4: `S5BMellin` (M5b: `Phat`, `lineInt_cpow_mul_Phat`, `eval_eq_sum_Icc`), `S5Perron` (M5b, through S5BMellin: `integrable_inv_pow_line`), `S5Divisor` (M5b: `tauJ`, `exists_card_divisors_le`, `exists_tauJ_le`), `LineShift` (M3b: `lineIntegral_shift`), `KernelLargeT`/`KernelDefs` (M4d/M4b: `What_bound`, `differentiableAt_What`), `ContourIdentity` (M3a: `differentiable_deriv_LFunction`). No S5 file and no `ZetaRH.lean` was modified; Section 4.4 does not need lem:zetaRH (it enters in Section 4.5).

## Statement table

| Paper (lines) | Lean name | Relation to the paper; hypotheses carried |
| --- | --- | --- |
| Φ, κ (926-928) | `PhiE ψ h u`, `kappaH h` | definitions, the paper's |
| \|Φ\| ≤ κ(h), \|∂_uΦ\| ≤ κ(h) log h for Re u ≥ 1/2, κ(h) ≪_ε h^ε (928-930) | `norm_PhiE_le`, `norm_deriv_PhiE_le` (h ≥ 1), `kappaH_le_rpow`; also `norm_PhiE_inv_le` (\|1/Φ\| ≤ κ(h), used in the proof of thm:mollsum, line 976), `PhiE_ne_zero` (Re u > 0), `differentiable_PhiE`, `one_le_kappaH`, `kappaH_le_of_dvd` | exact |
| lem:lindelof, the bounds \|L\|^{±1} ≤ C_L X^ε on σ ≥ 1/2+ε (932-937), proof part "Titchmarsh §14.2 uniformly in K" (944-951) | `LindelofBounds.bound` | **hypothesis structure** (literature input): ∀ ε ∈ (0,1/16] ∃ C ∀ K ≥ 2 (NeZero), ψ ≠ 1 modulo K with L(s,ψ) ≠ 0 on Re s > 1/2, ∀ s with σ ≥ 1/2+ε: ‖L(s,ψ)‖ ≤ C(K(\|t\|+3))^ε and ‖L(s,ψ)⁻¹‖ ≤ C(K(\|t\|+3))^ε. One field, the paper's quantifier order. Not implied by `ZetaRHBounds` (that is about ζ) |
| lem:lindelof, all clauses (932-942); proof part "Cauchy's formula on circles of radius ε" (951-952) | `lemLindelof` | **exact, slightly stronger**: from `LindelofBounds` only; the derivative bounds j! ε^{−j} C (2X)^ε for L^{(j)} and (1/L)^{(j)} hold for every j (the paper: j ≤ 3), and \|L'/L\| ≤ ε^{−1}C²(2X)^{2ε}; C ≥ 0. Proof: Mathlib's `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` on \|z−s\| = ε |
| B(s,ψ,d,e) (956) | `Bsum P y ψ d e s` | definition; finite sum over 1 ≤ m ≤ ⌊y/e⌋, (m,d) = 1 |
| thm:mollsum (959-969) | `mollsum` | **exact**: ∀ ε ∈ (0,1/16], P with P(0) = 0: ∃ C ≥ 0 (= `mollC ε P`, depends on ε, P only) ∀ K ≥ 1 (K = 1 included), ψ, C_H, Hinv: if Hinv is holomorphic on Re u > 1/2, equals (LFunction ψ u)⁻¹ on Re u > 1, and ‖Hinv u‖ ≤ C_H(K(\|Im u\|+3))^ε on Re u ≥ 1/2+ε, then ∀ d, e ≥ 1, y ≥ 2, σ ≥ 1/2+2ε: ‖B(s,ψ,d,e)‖ ≤ C·C_H·κ(de)·(K(\|t\|+3))^ε. "1/L(u,ψ) holomorphic on Re u > 1/2" is rendered by `Hinv` (see Deviations 2). No literature input |
| (eq:shift) (1004-1012) | `eq_shift` | exact, for arithmetic functions over any commutative semiring, m, d ≥ 1 |
| A₂ = −Σ F₁F₂F₂B and A₁ = Σ F₁F₂ on Re s > 1 (1012-1024) | `Apsi_a2_eq`, `Apsi_a1_eq` | exact, for every character ψ modulo any K (no primitivity), d ≥ 1; `Apsi` is M6b's A(s,ψ,d) |
| F₁(s;1) = −L'/L, F₁(s;p^a) = log p/(1−ψ(p)p^{−s}), 0 otherwise (1016-1018) | `F1ser_one`, `F1ser_prime_pow`, `F1ser_eq_zero` | exact (Re s > 1) |
| F₂(s;g;d₂) = log(d₂)LΦ − ∂_s(LΦ) (1019-1023) | `F2ser_eq` | exact (Re s > 1, g, d₂ ≥ 1) |
| "The series A_ν continues holomorphically to Re s > 1/2" (995-997) | `A1cont`, `A2cont` (S4AnuDefs: the closed forms), `A1cont_eq`, `A2cont_eq` (= A_ν on Re s > 1), `differentiableOn_A1cont`, `differentiableOn_A2cont` (holomorphic on Re s > 1/2 for ψ ≠ 1 with L(s,ψ) ≠ 0 there) | exact; the continuation is given explicitly (the paper's own) |
| prop:Anu, the bound \|A_ν\| ≤ C(ε,P)(dK(\|t\|+3))^{5ε} on σ ≥ 1/2+2ε (992-1000) | `propAnu` | **exact**: hypothesis `LindelofBounds`; ∀ ε ∈ (0,1/16], P(0) = 0, ∃ C ≥ 0 (depends on ε, P) ∀ θ, q with y = q^θ ≥ 2, ∀ K ≥ 2, ψ ≠ 1 with L(s,ψ) ≠ 0 on Re s > 1/2, d ≥ 1: both ‖A1cont‖ and ‖A2cont‖ ≤ C(dK(\|t\|+3))^{5ε}. y ≥ 2 is needed by thm:mollsum (Deviations 4) |
| \|τ(ψ̄)\| = K^{1/2} [Dav, Ch. 9] (1059-1060) | `norm_gaussSum_inv_of_primitive`, `norm_gaussSum_of_primitive` | exact, proved for every K ≥ 1 (Mathlib has it only for prime K); route: τ(χ)τ(χ̄) = χ(−1)K by the discrete Fourier transform, conj τ(χ) = χ̄(−1)τ(χ̄) |
| "the number of primitive characters of conductor K summed over K ∣ k is at most φ(k)" (1062-1063) | `sum_card_primitive` (equality, over all K ∣ k), `sum_primCount_le` | exact (stronger: equality) |
| "There are τ₄(d) terms, and τ₄(d)κ(d)³(log 3d)³ ≪_ε d^{4ε}" (1031-1033) | `card_four_fold`, `card_two_fold_le`, `exists_tau4_kappa_log_le` | exact (any exponent ε > 0) |
| the line shift to Re s = 1/2+2ε and "the integral is ≪ 𝒦(kq/d)^{1/2+2ε}(dqK)^{5ε}" (1055-1058) | `column_shift_bound` | exact for an abstract continuation (any A₁, A₂ holomorphic on Re s > 1/2, equal to A(s,ψ,d), A(s,ψ,dq) on Re s > 1, with the bounds of prop:Anu), σ admissible for T (Lean's `Admissible`, c₂ = 600, stronger than the paper's; see below the table), d ≤ k; constant `colC C_W C_A` = (2π)⁻¹·6·C_W·C_A·∫(1+\|t\|)^{−3/2} |
| "Σ_{d∣k}(d,k/K)d^{−1/2} ≤ τ(k)(k/K)^{1/2}" (1060-1062) | `dterm_le` | exact termwise ((d,k/K)d^{−1/2} ≤ (k/K)^{1/2}); no squarefreeness needed |
| the K-term of (eq:decomp) bounded (1059-1066) | `norm_decompTerm_le` | exact |
| the sum over k ≤ y and both signs (1063-1068) | `norm_Enu_le_of_columns`, `exponent_identity`, `nonprincipal_general` | exact; explicit exponents y^{1+13ε}q^{1/2+7ε} |
| prop:nonprincipal (1036-1044) | `propNonprincipal` (explicit exponents), `propNonprincipal'` (paper's form) | **exact**: hypotheses `LindelofBounds` and the proposition's own hypothesis (L(s,ψ) ≠ 0 on Re s > 1/2 for every primitive ψ of conductor 1 < K ≤ y); standing assumptions σ admissible for T (Lean's `Admissible`, c₂ = 600, stronger than the paper's; 0 < σ, 0 < T), q prime, 2 ≤ y = q^θ < q, P(0) = 0, q q̄ ≡ 1 (mod k) for k ≤ y (as in M6b's `Enu_eq_decomp`). `propNonprincipal`: ∀ ε ∈ (0,1/16] ∃ C(ε,P) with ‖E_ν‖ ≤ C 𝒦 y^{1+13ε} q^{1/2+7ε} for ν = 1, 2 (E_ν = M6b's `Enu` at a = `cplxAF a1`, `cplxAF (a2 θ P q)`). `propNonprincipal'`: ∀ η > 0 ∃ C(η,P) with ‖E_ν‖ ≤ C 𝒦 y^{1+η} q^{1/2+η} |

Helper results (proved, not paper statements): `tsum_cG_eq` (G_h(u) = 1/(L(u,ψ)Φ(u,ψ,h)) on Re u > 1, Mathlib's `LFunction_changeLevel` and `LSeries.mul_mu_eq_one`), `Bsum_eq_tsum` and `tsum_BTerm_eq_lineInt` (B as μ(e)(2πi)^{−1}∫_{(1)} G_h(s+z) y'^z P̂(z) dz), `norm_lineInt_G_le` (the core bound), `lineMaj`, `integral_lineMaj_le` (∫(1+\|v\|)^ε/(r²+v²) dv ≤ C₁/r), `norm_Phat_le`, `X_shift_rpow_le`, `norm_lineInt_le`, `changeLevel_apply_nat`, `prod_primeFactors_mul_eq_PhiE`, `twShift`/`LSeries_twShift_conv` (the Dirichlet-series form of one shift step), `F1c_eq_F1ser`, `F2c_eq_F2ser`, `norm_F1c_le`, `norm_F2c_le`, `card_dirichletCharacter` (φ(k) characters modulo k), `primCount`.

Nothing is weaker than the paper except the hypothesis y = q^θ ≥ 2 (Deviation 4) and the inherited `Admissible`: Lean's `Admissible` (WeightTail.lean:300-303) uses c₂ = 600, larger than the paper's c₂ (about 29.3), so the statements assuming it are weaker than the paper on σ ∈ (1/2400, about 1/117]; the standing σ = ωL^{−1/2} is admissible in Lean's sense for large q (`eventually_admissible_M7`). (Corrected 17 December 2026; the sentence read "Nothing is weaker than the paper.")

## Verification

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged):

```
Build completed successfully (8906 jobs).
```

The eight new files build without errors. Remaining warnings are style lints (a few 100-character lines and two `show` lints in S4Mollsum and S4Nonprincipal), as in the other Paper1 files; the `error:` text in the build log is the pre-existing docstring lint warning in `ZetaGap/Upstream/Analytic/Stirling.lean:61`.

Greps (`grep -nE "sorry|admit|native_decide|^axiom"` over the eight new files and `ZetaGap/Paper1.lean`): no output, exit status 1.

Axioms: a scratch file in the session scratchpad (`ax_m6c.lean`, outside the tree) importing `ZetaGap.Paper1`, with `#print axioms` for every theorem of the eight files (133, names by `grep -oE "^(@\[[^]]*\] *)?(private )?theorem [^ ]+"`) and for `theorem11_of_moments`, run with `lake env lean`: 134 lines; 133 print `[propext, Classical.choice, Quot.sound]`, and `div_gcd_dvd_of_mul_eq` (S4Shift) prints the subset `[propext, Quot.sound]`. Main names:

```
'ZetaGap.Paper1.lemLindelof' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.norm_gaussSum_inv_of_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.sum_card_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.mollsum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.eq_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Apsi_a1_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Apsi_a2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.F2ser_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.A2cont_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.differentiableOn_A2cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.propAnu' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.column_shift_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.propNonprincipal' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.propNonprincipal'' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(full output: scratchpad `ax_m6c_out.txt`). `LindelofBounds` is a structure (a hypothesis), not an axiom; no theorem asserts it.

Parenthesisation: `#print` of `bY`, `Bsum`, `F1c` and `#check` of `mollsum`, `LindelofBounds.bound`, `propNonprincipal` with `set_option pp.parens true` (scratch file `pp.lean`): P evaluated at (log(y/n))/(log y); the B-sum over m ∈ Icc 1 ⌊y/e⌋ with (m,d) = 1 of (b(me)·ψ(m))·m^{−s}; F₁(s;p^a) = log p / (1 − ψ(p)·p^{−s}); in `mollsum` the bound ((C·C_H)·κ(de))·(K(\|t\|+3))^ε; in `LindelofBounds` C·(K(\|t\|+3))^ε; in `propNonprincipal` ((C·𝒦)·y^{1+13ε})·q^{1/2+7ε}. As in the paper.

Trust boundary for Section 4.4: `LindelofBounds` and the GRH-type hypothesis of prop:nonprincipal. The overall boundary `theorem11_of_moments : MomentsInput → Theorem11` is unchanged (M6c does not touch the assembly).

Files outside the eight new files: only the umbrella `ZetaGap/Paper1.lean`. No committed file and no S5 file was touched. Scratch files are in the session scratchpad.

## Deviations

1. **Lemma lem:lindelof**: only part (a) of its proof (Titchmarsh §14.2 for L(s,ψ): the two bounds \|L\|^{±1} ≤ C_L X^ε) is a hypothesis; the derivative and L'/L clauses are proved (`lemLindelof`), for every j instead of j ≤ 3.
2. **thm:mollsum, the hypothesis on 1/L**: "1/L(u,ψ) is holomorphic on Re u > 1/2" is stated as the existence of `Hinv`, holomorphic on Re u > 1/2 and equal to `(LFunction ψ u)⁻¹` on Re u > 1. Reason: for K = 1, ψ = 1, the continuation of 1/ζ vanishes at u = 1 while Lean's `(riemannZeta 1)⁻¹` is a nonzero junk value, so `DifferentiableOn (fun u => (LFunction ψ u)⁻¹)` would be false and the theorem vacuous for K = 1. By the identity theorem the two formulations agree. Consumer: `propAnu` instantiates `Hinv := fun u => (LFunction ψ u)⁻¹` (ψ ≠ 1).
3. **thm:mollsum, the proof**: the paper moves the line to Re w = −ε and bounds the residue at w = 0 through G_h^{(i)}(s) by Cauchy's formula. The formalisation moves the line from Re z = 1 to Re z = r := 1/(1/ε + log y') > 0 instead: no pole is crossed, \|y'^z\| ≤ e on Re z = r, and ∫(1+\|v\|)^ε\|z\|^{−j−1} dv ≤ C₁ r^{−j} with (r log y)^{−1} ≤ 1/(ε log 2) + 1, which gives the same y-independent bound. The statement is the paper's.
4. **prop:Anu** assumes y = q^θ ≥ 2 (thm:mollsum is stated for y ≥ 2, line 964, and b depends on y) and K ≥ 2 (lem:lindelof is stated for K ≥ 2; ψ ≠ 1 forces K ≥ 2 anyway). The continuation is the explicit closed form (S4AnuDefs), and `propAnu` bounds A₁ and A₂ with one constant.
5. **prop:nonprincipal**: `propNonprincipal` keeps explicit exponents y^{1+13ε}q^{1/2+7ε} (the paper writes (kq)^{12ε} and "renames ε"); `propNonprincipal'` is the paper's form for every η > 0. `column_shift_bound` assumes d ≤ k (true for d ∣ k), used for kq/d ≥ 1.
6. The sign ± is `sg : ℤ` with sg = ±1 (cast to ℝ for `W`, `What`), as in M6b's `decompTerm`.
7. `div_gcd_dvd_of_mul_eq` depends on [propext, Quot.sound] only (a subset).

## Paper findings

None that are errors. Checked: lines 932-953 (the derivative clauses follow from the first two bounds by Cauchy on \|z−s\| = ε: the circle lies in σ ≥ 1/2+ε and K(\|Im z\|+3) ≤ 2X, which is where (2X)^ε comes from; the L'/L clause is the product of the j = 1 bound and \|1/L\| ≤ C_L X^ε); lines 956-990 (b(me) = μ(e)μ(m)1_{(m,e)=1}P(log(y'/m)/log y) as written; G_h = 1/(LΦ) on Re u > 1; the final bound has no y-dependence); lines 1002-1034 ((eq:shift) and its bijection; the order of coprimality conditions in the threefold application gives exactly F₁(s;d₁)F₂(s;d₁;d₂)F₂(s;d₁d₂;d₃)B(s,ψ,d₁d₂d₃,d₄); F₁ and F₂ closed forms; the exponent count X^{2ε}X^εX^εX^ε = X^{5ε}); lines 1046-1068 (the exponents: the per-k contribution is 𝒦τ(k)k^{12ε}q^{1/2+7ε}, within the paper's 𝒦τ(k)k^{12ε}q^{1/2+12ε}). Presentation remarks, not errors: the inequality Σ_{d∣k}(d,k/K)d^{−1/2} ≤ τ(k)(k/K)^{1/2} (line 1061) holds termwise without the decomposition d = d'd''; "at most φ(k)" (line 1063) is an equality for every k ≥ 1.

## What is left

* The M6c items not started: Lemma lem:Dnu, Proposition prop:reduction (`Wsum_eq_lineInt`, `What_bound`), Proposition prop:euler, Lemma lem:scaling, Proposition prop:Q, Theorem thm:principal (Section 4.5, lines 1071-1447). Lemma lem:zetaRH is available as M5b's `ZetaRHBounds` (ZetaRH.lean).
* The hostile statement review of the eight files of this record (and of M6b's five).
* Points for the review: (i) whether `LindelofBounds` is true as stated for imprimitive ψ uniformly in K (the header argues yes: the Euler factors at p ∣ K contribute ≪_ε K^ε); (ii) the `Hinv` rendering of the hypothesis of thm:mollsum (Deviation 2); (iii) the pole-free proof route of thm:mollsum (Deviation 3); (iv) the quantifier order in `propAnu` and `propNonprincipal` (C before θ, q, σ, T, K, ψ, d, s).

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group B (`PAPER1-B-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-B-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) found no FAIL. Changes (documentation only; no Lean statement changed):

* The sentence "Nothing is weaker than the paper" below the statement table contradicted Deviation 4 (y ≥ 2) and omitted `Admissible` (Opus); corrected, and the `Admissible` caveat (c₂ = 600, both reviews) added to the rows of `column_shift_bound` and `propNonprincipal`.
* Not applied (optional cleanups that would change statements): the redundant `2 ≤ K` beside ψ ≠ 1 in `LindelofBounds`, `propAnu` (Fable). Point (i) of "What is left" (whether `LindelofBounds` is true as stated) is settled by milestone M8: `lindelofBounds_holds` (M8Lindelof.lean) proves it unconditionally.
