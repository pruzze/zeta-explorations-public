Status: 2026-12-12 09:32 CET, by Claude (Opus subagent, the M6d prover) for the coordinator. Not committed (the coordinator commits); not yet reviewed by anyone. No statement or definition of a committed file was changed. The new statements are candidates until a separate hostile statement review. (Update 17 December 2026: committed in b6590af; reviewed in the statement reviews of group B, no FAIL; see the last section.)

# Paper 1 in Lean 4, milestone M6d (partial): Section 4.5, the principal characters

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition); line numbers refer to it and were checked with grep for this record (subsection 4.5 starts at 1071; (eq:Main2) 1076-1080; lem:zetaRH 1082-1099; D_ν, Φ_h, B defined at 1101-1104; lem:Dnu 1106-1124, proof 1126-1132; prop:reduction 1134-1145, proof 1147-1163; (eq:gen) 1169; prop:euler 1188-1209, proof 1211-1254; (eq:D1int), (eq:D2int) 1260-1268; (eq:H) 1276; lem:scaling 1289-1295, proof 1297-1370; prop:Q 1372-1380, proof 1382-1419; thm:principal 1421-1432, proof 1434-1446). Previous record: `PAPER1-M6c.md`.

Scope given by the coordinator, in order: lem:Dnu, prop:reduction, prop:euler, lem:scaling, prop:Q, thm:principal. Done: lem:Dnu (all clauses), (eq:Main2), prop:reduction, prop:Q (Q₂ for every admissible P; Q₁ was already in Residues.lean), and the first step of the proof of thm:principal (the Taylor expansion of Ŵ at s = 1, lines 1435-1437). Not started: prop:euler, lem:scaling, and the rest of thm:principal (which needs lem:scaling).

Division of labour: S4DnuDefs, S4Dnu, S4DnuBound, S4RedMellin, S4RedShift, S4Reduction, S4PrincipalTaylor by the M6d prover; S4Residue, S4PropQ, S4Main2 and S4KLSum by four Opus helper subagents working in the session scratchpad on statements fixed by the prover (verbatim; no helper changed a statement). The prover reviewed, built and integrated the helper files.

## Files

| File | Lines | Content |
| --- | --- | --- |
| `ZetaGap/Paper1/S4DnuDefs.lean` (new) | 302 | Φ_h (`PhiZ`), D(s;l,k') (`Dser`), B(s;h;e) (`BZ`), F₁(s;l₁;k') (`F1z`), F₂(s;h;l₂) (`F2z`), the closed forms `D1c`, `D2c`; bridges to Section 4.4 at the principal character; lem:Dnu on Re s > 1 |
| `ZetaGap/Paper1/S4Dnu.lean` (new) | 311 | (s−1)ζ(s) (`zetaReg`, entire); holomorphy of D₁, D₂ on {Re s > 1/2} ∖ {1}; the pole of order ≤ 3 resp. ≤ 5 |
| `ZetaGap/Paper1/S4DnuBound.lean` (new) | 395 | lem:zetaRH on the region of the lemma; thm:mollsum at the character modulo 1 (`BZ_bound`, with the continuation `zetaInvReg` of 1/ζ); the bound of lem:Dnu |
| `ZetaGap/Paper1/S4Main2.lean` (new, helper) | 282 | (eq:Main2) |
| `ZetaGap/Paper1/S4Residue.lean` (new, helper) | 437 | `resCirc` (residue as circle integral), radius independence, linearity, Taylor expansion with holomorphic remainder, the line shift across a pole of finite order |
| `ZetaGap/Paper1/S4RedMellin.lean` (new) | 252 | 𝒟 (`calD`); the Mellin step on Re s = 3/2; Main_ν as one line integral |
| `ZetaGap/Paper1/S4RedShift.lean` (new) | 380 | the line shift of prop:reduction for an abstract continuation (`reduction_general`) |
| `ZetaGap/Paper1/S4KLSum.lean` (new, helper) | 210 | the k,l-sum estimate `sum_kl_le` |
| `ZetaGap/Paper1/S4Reduction.lean` (new) | 165 | Proposition prop:reduction |
| `ZetaGap/Paper1/S4PropQ.lean` (new, helper) | 345 | Proposition prop:Q, Q₂ for every admissible P; the Theorem 7.2 coefficient identity for every admissible P |
| `ZetaGap/Paper1/S4PrincipalTaylor.lean` (new) | 178 | the Taylor step of thm:principal |
| `ZetaGap/Paper1.lean` (umbrella) | +25 | eleven import lines and an M6d header paragraph |

Total 3,257 new lines, 122 theorems.

Imports of committed files: `S4Anu`, `S4Mollsum`, `S4Kappa`, `S4Shift`, `S4AnuDefs` (M6c), `S4ColumnMellin`, `S4Split` (M6b), `ZetaRH` (M5b, imported, not modified), `KernelLargeT` (`What_bound`), `KernelDefs` (`differentiableAt_What`, `Whatsum`), `LineShift`, `ContourStatement` (`lineInt`), `Residues` (`Q1`, `Q2`), `S5Divisor` (through S4Kappa). No S5 file, no `ZetaRH.lean` and no statement of `S4Lindelof.lean` was touched.

## Statement table

| Paper (lines) | Lean name | Relation to the paper; hypotheses carried |
| --- | --- | --- |
| D_ν(s;l,k'), Φ_h, B(s;h;e) (1101-1104) | `Dser a l k' s` (D_ν = `Dser (cplxAF a_ν)`), `PhiZ h s`, `BZ P y h e s` | definitions, the paper's; `Dser` sums over m ≥ 1, (m,k') = 1, with a(l·m) for a(ml) |
| F₁(s;l₁;k'), F₂(s;h;l₂) (1114-1116) | `F1z k' l₁ s`, `F2z h l₂ s` | definitions, the paper's three cases for F₁ (l₁ = 1; l₁ = p prime, p ∤ k'; else 0) |
| the right sides of lem:Dnu (1110-1112) | `D1c l k' s`, `D2c θ P q l k' s` | definitions; the fourfold product as nested divisor antidiagonals (as M6c's `A2cont`); B taken at y = q^θ |
| lem:Dnu, "as meromorphic functions on Re s > 1/2", the identity (1107-1112) | `Dser_a1_eq`, `Dser_a2_eq` (Re s > 1), `differentiableAt_D1c`, `differentiableAt_D2c` (holomorphic on {Re s > 1/2} ∖ {1}) | **exact**: squarefree l ≥ 1, k' ≥ 1, (l,k') = 1. The identity is proved on Re s > 1, where both sides are defined without continuation; the closed forms are the continuation. Holomorphy carries `ZetaRHBounds` (ζ ≠ 0 on {Re s > 1/2} ∖ {1}) |
| "the only pole is s = 1, of order at most 3 for ν = 1 and 5 for ν = 2" (1117-1118) | `pole_D1c`, `pole_D2c` | **exact**: ∃ h holomorphic on Re s > 1/2 with (s−1)³D₁(s) = h(s) (resp. (s−1)⁵D₂(s) = h(s)) for every s ≠ 1 with Re s > 1/2. Carries `ZetaRHBounds`. Proof: explicit holomorphic forms (s−1)F₁ (`G1z`), (s−1)²F₂ (`G2z`) through `zetaReg` = (s−1)ζ(s) (value 1 at s = 1, from Mathlib's `riemannZeta_residue_one`) |
| the bound of lem:Dnu (1118-1123) | `lemDnu_bound` | **exact, slightly stronger**: hypothesis `ZetaRHBounds`; ∀ ε ∈ (0,1/16], P(0) = 0, ∃ C ≥ 0 (depends on ε, P) ∀ θ, q with y = q^θ ≥ 2, ∀ l, k' ≥ 1 (no squarefreeness or coprimality needed for the closed forms), ∀ s with 1/2+2ε ≤ σ ≤ 3/2 and (|t| ≥ 2 or |s−1| ≥ 1/4): ‖D_ν‖ ≤ C τ₄(l)κ(lk')³(log 3lk')³(|t|+3)^{5ε}, ν = 1, 2. y ≥ 2 is needed by thm:mollsum (Deviation 2) |
| "Theorem thm:mollsum, which applies to the trivial character by Lemma lem:zetaRH" (1130-1131) | `BZ_bound`, `zetaInvReg` | thm:mollsum (M6c's `mollsum`, K = 1) with the continuation 1/ζ = (s−1)/((s−1)ζ(s)) (`zetaInvReg`, 0 at s = 1), bounded on σ ≥ 1/2+ε by the fields `zeta_pm` (|t| ≥ 2) and `inv_bounded_low` (|t| ≤ 2, s ≠ 1) |
| (eq:Main2) (1072-1080) | `MainNu_eq_Main2` | **exact**: 0 < σ ≤ 1, T > 0, q prime, y < q, Σ\|a(n)\|n^{−3/2} < ∞ (general a). The k,l-sum is written over 1 ≤ k, l ≤ ⌊y⌋ with the condition kl ≤ ⌊y⌋, k, l squarefree, (k,l) = 1 |
| 𝒟_ν (1136-1139) | `calD θ P q D s` | definition for a general D(s;l,k'); 𝒟_ν is `calD θ P q D1c` resp. `calD θ P q (D2c θ P q)` (the continuation); on Re s > 1 it equals `calD θ P q (Dser (cplxAF a_ν))` (used inside `reduction_general`, via l < q prime) |
| "By Theorem thm:mellin(iii) at x = 3/2 and Fubini, Σ_{(m,kq)=1} a(ml)W(m/kq) = (2πi)^{−1}∫_{(3/2)} Ŵ(s)(kq)^s D(s;l,kq) ds" (1148-1152) | `main2_column_eq_lineInt` | **exact** with integrability of the integrand: σ admissible for T (needed by Theorem 3.5(iii)), q prime, k, l ≥ 1 |
| "so by (eq:Main2) Main_ν = ((q−1)/q)(2πi)^{−1}∫_{(3/2)} Ŵ(s)q^s𝒟_ν(s) ds" (1153-1155) | `MainNu_eq_lineInt` | **exact**, with integrability |
| Res_{s=1} | `resCirc F 1 r` | **definition**: (2πi)^{−1}∮_{\|s−1\|=r} F(s) ds; independent of r on any punctured disc where F is holomorphic (`resCirc_eq_of_le`); 0 for holomorphic F (`resCirc_eq_zero`) |
| "Move the line to Re s = 1/2+2ε. The only pole in between is s = 1." (1155-1156) | `lineInt_sub_eq_resCirc`, `lineInt_sub_eq_resCirc_of_bound` | general theorem: F holomorphic on the closed strip a ≤ Re s ≤ b minus c, a pole of order ≤ N at c (∃ h holomorphic on a disc with (s−c)^N F = h), integrable on the two lines, horizontal segments → 0 (or a majorant): (2πi)^{−1}∫_{(b)}F − (2πi)^{−1}∫_{(a)}F = resCirc F c r for 0 < r < r₀ |
| prop:reduction (1134-1145) | `propReduction` | **exact up to y ≥ 2**: hypotheses `ZetaRHBounds`, P(0) = 0; ∀ ε ∈ (0,1/16] ∃ C ≥ 0 (depends on ε, P) ∀ σ, T, θ, q: 0 < σ, 0 < T, σ admissible for T, q prime, 2 ≤ y = q^θ < q, ∀ r ∈ (0,1/2): ‖Main_ν − ((q−1)/q) Res_{s=1}[Ŵ(s)q^s𝒟_ν(s)]‖ ≤ C 𝒦 q^{1/2+ε} for ν = 1, 2 (Main₁ = `MainNu θ P q σ T (cplxAF a1)`, Main₂ = `MainNu θ P q σ T (cplxAF (a2 θ P q))`, Ŵ = `Whatsum`, 𝒦 = `Kcal σ T`) |
| the line integral on Re s = 1/2+2ε is ≪ 𝒦q^{1/2+2ε}L³y^{3ε} (1156-1162) | `reduction_general`, `sum_kl_le`, `Sred`, `norm_calD_le` | the explicit bound (2π)^{−1}C_W𝒦q^{1/2+2ε}P̄ C_D S J, with S = Σ_{kl≤y} k^{−1/2+2ε}/(lφ(k))τ₄(l)κ(lkq)³(log 3lkq)³ ≤ C q^{16ε} (`sum_kl_le` at δ = 2ε, using only k, l ≤ y ≤ q) and J = 3∫(1+\|t\|)^{−(2−5ε)}; applied with ε/32 to reach q^{1/2+ε} ("rename ε") |
| prop:Q (1372-1380) | `Q1_zero_admissible`, `Q2_zero` (S4PropQ; `Q1`, `Q2` are the committed definitions of Residues.lean) | **exact**: P(0) = 0, P(1) = 1, θ ≠ 0 |
| "1/2 + 3θI₂ − 2Q₂^{(0)}(θ,P) = λ(θ,P)" (Theorem 7.2, lines 2095-2099) | `lam_eq_of_Q2` | exact, every admissible P, θ > 0 (Residues.lean had it only at P_θ) |
| "Res_{s=1}Ŵq^s𝒟_ν = Σ_{i≤4} Ŵ^{(i)}(1) i!^{−1} Res_{s=1}[(s−1)^iq^s𝒟_ν]" (1435-1437) | `res_taylor` (abstract), `res_Whatsum_calD` | **exact**: `ZetaRHBounds`, 0 < σ ≤ 1, T > 0, q ≠ 0, 0 < r < 1/2; iteratedDeriv is the complex derivative (Ŵ is holomorphic on Re s > 0) |

Helper results (proved, not paper statements): `one_char_apply_nat`, `Dser_eq_Apsi` (D(s;l,k') is M6b's A(s,1 mod k',l)), `LFunction_one_eq` (L(s,1 mod k') = ζ(s)Φ_{k'}(s), s ≠ 1, from Mathlib's `LFunction_changeLevel`), `PhiE_one_char_eq`, `PhiZ_mul`, `PhiZ_eq_PhiE`, `Bsum_one_char_eq`, `logDeriv_PhiZ`, `F1ser_one_char_eq`, `F2ser_one_char_eq`, `prime_of_isPrimePow_of_squarefree`, `differentiable_zetaReg`, `deriv_riemannZeta_eq`, `deriv_zeta_mul_eq`, `zeta_region_bounds`, `norm_F1z_le`, `norm_F2z_le`, `norm_D1c_le`, `norm_D2c_le`, `rectangleIntegral_eq_circleIntegral`, `rectangleIntegral_sub_zpow`, `exists_taylor_remainder`, `tsum_split_gcd`, `sum_reindex`, `summable_Main2_column`, `exists_totient_inv_le`, `alt_factorial_sum`, `calD_pole`, `resCirc_congr`.

Nothing is weaker than the paper except the hypothesis y ≥ 2 (Deviation 2) and the inherited `Admissible` (Deviation 3): Lean's `Admissible` (WeightTail.lean:300-303) uses c₂ = 600, larger than the paper's c₂ (about 29.3), so the statements assuming it are weaker than the paper on σ ∈ (1/2400, about 1/117]; the standing σ = ωL^{−1/2} is admissible in Lean's sense for large q (`eventually_admissible_M7`). (Corrected 17 December 2026; the sentence did not mention `Admissible`.)

## Verification

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged):

```
Build completed successfully (8917 jobs).
```

The eleven new files build without errors; remaining warnings are style lints (100-character lines), as in the other Paper1 files; the `error:` text in the build log is the pre-existing docstring lint warning in `ZetaGap/Upstream/Analytic/Stirling.lean:61`.

Greps (`grep -nE "sorry|admit|native_decide|^axiom"` over the eleven new files and `ZetaGap/Paper1.lean`): no output, exit status 1.

Axioms: a scratch file in the session scratchpad (`ax_m6d.lean`, outside the tree) importing `ZetaGap.Paper1`, with `#print axioms` for every theorem of the eleven files (122 names, by `grep -oE "^(@\[[^]]*\] *)?(private )?(theorem|lemma) [^ ]+"`) and for `theorem11_of_moments`, run with `lake env lean`: 123 lines, all `[propext, Classical.choice, Quot.sound]` (full output: scratchpad `ax_m6d_out.txt`). Main names:

```
'ZetaGap.Paper1.Dser_a1_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Dser_a2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.pole_D1c' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.pole_D2c' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemDnu_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.MainNu_eq_Main2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lineInt_sub_eq_resCirc' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.MainNu_eq_lineInt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.reduction_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.sum_kl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.propReduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Q2_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lam_eq_of_Q2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.res_Whatsum_calD' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Parenthesisation: `#print` of `Dser`, `F1z`, `F2z`, `BZ`, `calD` and `#check` of `lemDnu_bound`, `propReduction`, `pole_D2c`, `Q2_zero`, `res_taylor` with `set_option pp.parens true` and `pp.coercions true` (scratch file `pp_m6d.lean`): F₁(s;1;k') = (−(ζ'(s)/ζ(s))) − Σ_{p∣k'}(log p/(p^s − 1)); F₂ = (log l₂·(ζ(s)Φ_h(s))) − (ζΦ_h)'(s); the 𝒟 term ((((b(kl)·μ(k))·k^{s−1})/(l·φ(k)))·D(s;l,kq)); the lem:Dnu bound ((C·((τ₄(l)·κ(lk')³)·(log(3lk'))³))·(|t|+3)^{5ε}); prop:reduction ‖Main_ν − (((q−1)/q)·Res)‖ ≤ ((C·𝒦)·q^{1/2+ε}); prop:Q as in the paper. As in the paper.

Trust boundary for Section 4.5 so far: `ZetaRHBounds` (Lemma lem:zetaRH, M5b). No new hypothesis structure was introduced. The overall boundary `theorem11_of_moments : MomentsInput → Theorem11` is unchanged.

Files outside the eleven new files: only the umbrella `ZetaGap/Paper1.lean`. Scratch files are in the session scratchpad.

## Deviations

1. **Residue.** Res_{s=1} is the circle integral `resCirc F 1 r` = (2πi)^{−1}∮_{|s−1|=r}F, not a Laurent coefficient (Mathlib has no general residue). For the functions used here (holomorphic on 0 < |s−1| < 1/2 with a pole of order ≤ 5) it is the residue, independent of r ∈ (0,1/2) (`resCirc_eq_of_le`); `propReduction` and `res_Whatsum_calD` are stated for every such r.
2. **y ≥ 2** in `lemDnu_bound` and `propReduction`: thm:mollsum is stated for y ≥ 2 (line 964) and B depends on y; prop:reduction in the paper assumes only y < q. Harmless for thm:principal (q ≥ q₀, θ > 0), as for M6c's `propAnu`.
3. **σ admissible for T** in the prop:reduction chain (Theorem 3.5(iii), `W_eq_lineInt`, the section's standing assumption line 749), as in M6b's `column_eq_lineInt`. Lean's `Admissible` has c₂ = 600 and is stronger than the paper's admissibility (see the sentence below the statement table).
4. **D_ν as continuation.** "As meromorphic functions on Re s > 1/2" is rendered by: equality with the series on Re s > 1 (`Dser_a1_eq`, `Dser_a2_eq`), holomorphy of the closed forms on {Re s > 1/2} ∖ {1}, and the pole statements. 𝒟_ν in prop:reduction is built from the closed forms (`calD θ P q D1c`).
5. **lem:Dnu bound** is proved for the closed forms for all l, k' ≥ 1 (stronger); the identification with D_ν needs l squarefree and (l,k') = 1, as in the paper.
6. **prop:reduction, the line-integral bound.** The paper bounds |𝒟_ν| ≪ L³y^{3ε}(|t|+3)^{5ε} on Re s = 1/2+2ε (using κ(q) ≤ 4); the formalisation bounds the k,l-sum by C q^{16ε'} through κ(lkq)³(log 3lkq)³ ≪ (lkq)^δ (κ(q) ≤ 4 is not used) and then takes ε' = ε/32. Same statement.
7. **`lineInt_sub_eq_resCirc`** carries the hypotheses r < c.re − a and r < b − c.re, which its proof does not use (the decomposition into principal part and holomorphic remainder holds on the whole disc of radius r₀).
8. The sign ± and W = W_+ + W_−, Ŵ = Ŵ_+ + Ŵ_− are M4b's `Wsum`, `Whatsum`; Main_ν is M6b's `MainNu`.

## Paper findings

None that are errors. Checked: lines 1072-1080 ((eq:Main2): K_n = k/(n,k) = k' for squarefree k; (m,q) = 1 iff (n,q) = 1 because l ≤ y < q; the k,l-sum is over coprime squarefree pairs with kl ≤ y); lines 1101-1132 (F₁(s;1;k') = −L'/L(s,1 mod k') = −ζ'/ζ − Σ_{p∣k'} log p/(p^s − 1), F₂(s;h;l₂) with h = l₁k' resp. l₁l₂k', B(s;l₁l₂l₃k';l₄) are exactly M6c's factors at the principal character modulo k'; F₁ has a simple pole, F₂ a double pole, B none, giving orders 3 and 5; the exponents (|t|+3)^{2ε+ε+ε+ε}; thm:mollsum applies at K = 1 because under RH 1/ζ continues to Re s > 1/2 with |1/ζ| ≤ C(|t|+3)^ε on σ ≥ 1/2+ε, including near s = 1 where it is bounded); lines 1134-1163 (the Mellin step, the shift with the pole at s = 1 of order ≤ 5, the bound on Re s = 1/2+2ε: Ŵ ≪ 𝒦(1+|t|)^{−2} against (|t|+3)^{5ε} is integrable since 5ε < 1); lines 1372-1419 (prop:Q, numerically on 180 random admissible P by the helper, and proved). Presentation remarks, not errors: the lem:Dnu bound holds for every l, k' ≥ 1; "κ(q) ≤ 4" (line 1158) is not needed if κ³(log)³ ≪ h^ε is applied to h = lkq; prop:Q's Q₂ formula needs P(1) = 1 (it fails for P = 2x + x² at θ = 1/3), which the proposition assumes. Added 17 December 2026 (both statement reviews): "F₁ = 0 otherwise" (lines 1115-1116) is not the value of the series F₁(s;p;k') = log p/(1 − ψ(p)p^{−s}) at a prime p ∣ k' (ψ the principal character mod k', so the value is log p); harmless, since D_ν uses F₁(s;l₁;k') only with l₁ ∣ l and (l,k') = 1, and the closed form `F1z` (0 there) and the series agree wherever they are used.

## What is left

* **Proposition prop:euler** (lines 1188-1254): the Euler product G_f = ∏_p E_p (for multiplicative f, k, l coprime squarefree, m prime to kq; the q-factor), and G_{f^{(ν)}} = Z^{(ν)}A^{(ν)} with A^{(ν)} analytic and bounded on the region ℛ (five complex variables), A_p = 1 at the special point for p ≠ q, A = 1 + O(q^{−4/5}). Needs a multivariable Euler-product framework; nothing of it exists yet.
* **(eq:D1int), (eq:D2int)** (lines 1256-1268): 𝒟_ν near s = 1 as Perron integrals of ∂_α∂_β[Z^{(1)}A^{(1)}] (resp. three derivatives), via (eq:gen) and analytic continuation in s.
* **Lemma lem:scaling** (lines 1289-1370): the iterated contour argument (radii r₁..r₄, the w'- and w-line shifts to Re = −1/20, the residue at w = −w', the convexity bound for ζ on Re ≥ 0.85 — a further literature input to be carried as a hypothesis — Cauchy estimates for A on a polydisc, Z = Z₀(1 + O(1/L)), the rescaling identifying the main term with the coefficient-extraction Q_ν^{(i)} of Residues.lean). The largest remaining piece.
* **Theorem thm:principal** (lines 1421-1446): from `propReduction`, `res_Whatsum_calD`, `Whatsum_one`, `norm_iteratedDeriv_Whatsum_one_div_factorial_le`, lem:scaling and prop:Q (`Q1_zero_admissible`, `Q2_zero`), with log y = θL; the consumer is the Theorem 7.2 assembly (M7, lines 2075-2113), which also uses `lam_eq_of_Q2`.
* The hostile statement review of the eleven files.

## Points for the hostile statement review

1. **`resCirc` as Res.** Check that the circle-integral definition, with the radius quantified over (0,1/2) in `propReduction` and `res_Whatsum_calD`, is the paper's residue for these functions, and that `lineInt_sub_eq_resCirc` has the right normalisation (lineInt is (2π)^{−1}∫F(c+it)dt = (2πi)^{−1}∫_{(c)}F(s)ds, so the right side is 2πi·Res/(2πi)).
2. **The closed forms.** Compare `F1z`, `F2z`, `BZ`, `D1c`, `D2c` (pp output above) with lines 1101-1116, in particular the order of the arguments F₂(s;l₁k';l₂), F₂(s;l₁l₂k';l₃), B(s;l₁l₂l₃k';l₄) and the condition "p ∤ k'" in F₁.
3. **The pole statements** `pole_D1c`, `pole_D2c`: "∃ h holomorphic on Re s > 1/2 with (s−1)^N D = h off s = 1" as the rendering of "pole of order at most N"; note the closed forms are never evaluated at s = 1 in any statement (ζ(1) is a junk value).
4. **`zetaInvReg`** (S4DnuBound; renamed from `zetaInv` at the merge with Section 5, whose S5ZetaInv defines `zetaInv` as the update of 1/ζ at s = 1 to 0): the continuation of 1/ζ used for thm:mollsum at K = 1 is (s−1)/zetaReg(s); check that it is holomorphic on Re s > 1/2 only under RH (`zetaReg_ne_zero` uses `ZetaRHBounds`), equals 1/ζ off s = 1 and is 0 at s = 1.
5. **`calD` vs the paper's 𝒟_ν**: the k,l-range (1 ≤ k, l ≤ ⌊y⌋, kl ≤ ⌊y⌋, squarefree, coprime) and the coefficient b(kl)μ(k)k^{s−1}/(lφ(k)) with D(s;l,kq).
6. **Quantifier order** in `lemDnu_bound` and `propReduction`: C is chosen before θ, q, σ, T, l, k', s, r; it depends on ε and P only (C_W of `What_bound` is absolute).
7. **The hypothesis y ≥ 2** (Deviation 2) and whether thm:principal's consumer can supply it.
8. **`MainNu_eq_Main2`** (helper file): the splitting by g = (n,k₀) and the reindexing; the statement holds for a general a with Σ|a(n)|n^{−3/2} < ∞.
9. **prop:Q**: `Q2_zero` relies on the committed coefficient-extraction definition `Q2` (Residues.lean); the review of that definition against lines 1282-1287 belongs with lem:scaling, which must connect it to the contour integrals.

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group B (`PAPER1-B-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-B-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) found no FAIL. Changes (documentation only; no Lean statement changed):

* The `Admissible` caveat (c₂ = 600; Opus): added to the sentence below the statement table and to Deviation 3.
* Paper findings: the presentation remark on "F₁ = 0 otherwise" at primes p ∣ k' (both reviews; Fable checked `F1z k' p s = 0` against `F1ser (1 mod k') p s = log p` in Lean). The docstring of `F1z` (S4DnuDefs.lean) now says the same.
* `lemDnu_bound` requires 2 ≤ q^θ also for its ν = 1 clause (Opus); noted in its docstring.
* Residues.lean header: Q₂^{(0)} for general admissible P is `Q2_zero` (this milestone, S4PropQ.lean) and `lam_eq_of_Q2` is consumed by M7; the stale sentence saying otherwise was replaced (Fable).
* Fable's point 3 (review point 9 of this record, `Q1`, `Q2` against 1276-1287) is done in its review. Not applied (optional cleanup that would change a statement): the unused radius hypotheses of `lineInt_sub_eq_resCirc` (both reviews; already Deviation 7).
