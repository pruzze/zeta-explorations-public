Status: 2026-12-12 11:45 CET, by Claude (Opus subagent, the M6f prover) for the coordinator. Not committed (the coordinator commits); not yet reviewed by anyone. No statement or definition of a committed file was changed. The new statements are candidates until a separate hostile statement review. (Update 17 December 2026: committed in 4c40a0d; reviewed in the statement reviews of group C, no FAIL; see the last section.)

# Paper 1 in Lean 4, milestone M6f: Section 4.5 finished ((eq:D1int), (eq:D2int), Lemma lem:scaling)

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition); line numbers refer to it and were checked with grep for this record ((eq:gen) 1169; prop:euler 1188-1254; (eq:D1int), (eq:D2int) 1256-1268, labels at 1263 and 1267; (eq:H) 1276; lem:scaling 1289-1295, proof 1297-1370: (eq:radii) 1302, the w'-shift 1314, the term with Re w' = −1/20 at 1324, the convexity bound at 1328, the residue at w = −w' 1336-1346, Z = Z₀(1 + O(1/L)) and Cauchy's estimate 1359; prop:Q 1372; thm:principal 1421-1432). Previous record: `PAPER1-M6e.md`.

Scope given by the coordinator: discharge the scaffold hypothesis `ScalingConclusion θ P` of M6e under `ZetaRHBounds`, then a corollary of `thmPrincipal` carrying only `ZetaRHBounds`. Both are done:

* `scalingConclusion_holds (hZ : ZetaRHBounds) (hθ : 0 < θ) (hP0 : P.eval 0 = 0) : ScalingConclusion θ P` (S4ScalingFinal.lean). The definition of `ScalingConclusion` (S4Principal.lean) is unchanged.
* `thmPrincipal_RH`: the conclusion of `thmPrincipal`, verbatim, with hypotheses `ZetaRHBounds`, 0 < θ < 1, `AdmissibleP P` only.

Trust boundary for Section 4.5 after M6f: `ZetaRHBounds` (lem:zetaRH) only. No new hypothesis structure and no new scaffold hypothesis was introduced. The overall boundary `theorem11_of_moments : MomentsInput → Theorem11` is unchanged (the Theorem 7.2 assembly, M7, is not touched).

Division of labour: the M6f prover wrote S4ScalingDefs, S4ScalingRegion, S4ScalingInt1, S4ScalingCont1, S4ScalingMain1, S4ScalingMain2a, S4ScalingMain2, S4ScalingFinal; Opus helper subagents wrote S4ScalingParam (A), S4ScalingShift and S4ScalingShift2 (B), S4ScalingPerron (C), S4ScalingCauchy1 and S4ScalingCauchy2 (D), S4ScalingLocal (E), S4ScalingInt2, S4ScalingCirc2 and S4ScalingLines2 (F), S4ScalingTools2 (G), each on statements fixed in advance by the prover and copied verbatim (exceptions: Deviation 9). The prover reviewed, built and integrated all helper files and wrote the module headers.

## Files

| File | Lines | Content |
| --- | --- | --- |
| `S4ScalingDefs.lean` | 65 | `ccSc` (Cauchy integral for f'(0)), `Z1tSc`, `Y2tSc` (Z^{(1)}, (w+w')Z^{(2)} with the reciprocals 1/ζ as `zetaInvReg`), `Phi1Sc`, `Psi2Sc`, `Phi2Sc` |
| `S4ScalingParam.lean` (A) | 273 | holomorphy/continuity of circle, `ccSc` and line integrals in a parameter; `norm_ccSc_le`, `ccSc_eq_deriv`, `resCirc_translate`, `resCirc_sub`, ... |
| `S4ScalingRegion.lean` | 133 | `VSc ρ` (strip 19/20 < Re s < 3/2 minus the closed square of half-side ρ about 1), preconnected; identity theorem `eqOn_VSc` |
| `S4ScalingLocal.lean` (E) | 432 | A^{(ν)} − 1 near the point, (s−1)ζ(s) near 1, bounds for ζ, 1/ζ |
| `S4ScalingPerron.lean` (C) | 489 | Perron formula for b; 𝒟 = (2πi)⁻¹∫_{(1)} K(w)𝒢_a(s,w)dw on 6/5 ≤ Re s ≤ 3/2 |
| `S4ScalingCauchy1.lean` (D) | 398 | (eq:gen) ν = 1 and 𝒢_{a₁} = ∂_β∂_α𝒢_{f^{(1)}} as Cauchy integrals |
| `S4ScalingCauchy2.lean` (D) | 423 | (eq:gen) ν = 2 with b by Perron in w'; 𝒢_{a₂} |
| `S4ScalingShift.lean` (B) | 744 | rectangle = circle integral, and the line shift, for F holomorphic on a strip outside a closed disc; the same with one further simple pole |
| `S4ScalingShift2.lean` (B) | 246 | the pole variant with the majorant on Ξ(s)/(s−p) |
| `S4ScalingInt1.lean` | 529 | ν = 1 integrand: algebra, holomorphy along curves, master bound, kernel bounds, majorants, iterated Cauchy integrals in a parameter |
| `S4ScalingCont1.lean` | 344 | (eq:D1int) on the strip and its continuation to `VSc ρ` |
| `S4ScalingMain1.lean` | 817 | lem:scaling, ν = 1 (`scaling_nu1`) |
| `S4ScalingInt2.lean` (F) | 919 | ν = 2 integrand, master bound, (eq:D2int) on the strip and its continuation |
| `S4ScalingCirc2.lean` (F) | 680 | model H₂ via Cauchy integrals, Φ₂ − H₂ ≪ L³ on the circles, strip holomorphy and bound for Ψ₂ |
| `S4ScalingTools2.lean` (G) | 172 | joint continuity lemma, Fubini for two line integrals, `lineInt_addSc`, the diagonal bound at w = −w' |
| `S4ScalingMain2a.lean` | 570 | ν = 2 shifts (w'-shift, w-shift of the circle term, w-shift across w = −w'), kernel bounds |
| `S4ScalingLines2.lean` (F) | 940 | Fubini for the term with Re w' = −1/20, integrability, the four line bounds |
| `S4ScalingMain2.lean` | 368 | double circle integral vs model, lem:scaling ν = 2 (`scaling_nu2`) |
| `S4ScalingFinal.lean` | 73 | `scalingConclusion_holds`, `thmPrincipal_RH` |
| `ZetaGap/Paper1.lean` (umbrella) | +31 | 19 import lines and an M6f paragraph after the M6e one |

All files are under `lean/ZetaGap/ZetaGap/Paper1/`. Total 8,615 new lines in 19 files, 213 public theorems (79 private). Imports of committed files: S4Principal, S4Euler (and the M6e Euler files through it), S4ScalingRes, S4ScalingModel, S4ZetaStrip, S4DnuBound, S4Dnu, S4DnuDefs, S4RedMellin (`lineInt_const_mul`), S4Mollsum (`norm_lineInt_le`), S5TwistHolo (`differentiableOn_integral_twh`, in S4ScalingParam), S5Perron (`perron_lineInt`, in S4ScalingPerron), S5PoleShift (`lineInt_shift_simple_pole`, in S4ScalingShift), S4KLSum, S5Divisor. No committed file other than the umbrella was modified; no S5 file, `ZetaRH.lean` or `S4Lindelof.lean` was touched.

Names: public declarations of the new files carry the suffix `Sc` or a helper prefix (`scPar_`, `scSh_`, `scSh2_`, `scPer_`, `scCa_`, `scCb_`, `scLoc_`, `scI2_`, `scC2_`, `scL2_`, `scT2_`), or a specific name (`scaling_nu1`, `H1m_eq_ccSc2`, ...); a script checked all 213 public names against the whole `ZetaGap/` tree (no clash; see Deviation 9 for the two renamings).

## Statement table

| Paper (lines) | Lean name | Relation to the paper; hypotheses carried |
| --- | --- | --- |
| b(n) = μ(n)Σ_j p_j j!(log y)^{−j}(2πi)^{−1}∫_{(1)}(y/n)^w w^{−j−1}dw (1170) | `lineInt_perronKerS4_cpow`, `bcoef_eq_lineInt_kerS4` | exact, n ≥ 1, q ≥ 2, θ > 0, P(0) = 0 (the j = 0 term vanishes) |
| "By (eq:gen), the Perron formula for b and absolute convergence for 6/5 ≤ Re s ≤ 3/2" (1256-1258) | `calD_Dser_eq_lineInt`, `GfEu_a1_eq_ccSc`, `GfEu_a2_eq_lineInt_ccSc`, `a1_eq_ccSc`, `a2_eq_lineInt_ccSc` | 𝒟(s) = (2πi)⁻¹∫_{(1)}K(w)𝒢_a(s,w)dw for a of growth n^{1/20}; 𝒢_{a₁} = ∂_β∂_α𝒢_{f^{(1)}}, 𝒢_{a₂} = (2πi)⁻¹∫_{(1)}K(w')∂_γ∂_β∂_α𝒢_{f^{(2)}}dw', derivatives as Cauchy integrals of radius 0 < ρ ≤ 1/20; 6/5 ≤ Re s ≤ 3/2, Re w = 1, q prime. No RH |
| (eq:D1int), (eq:D2int) on the strip | `calD_D1c_eq_lineInt_strip`, `calD_D2c_eq_lineInt_strip` | 𝒟_ν built from M6d's continuations D1c, D2c; θ > 0, q prime, y < q, P(0) = 0, 0 < ρ ≤ 1/20, 6/5 ≤ Re s ≤ 3/2. No RH |
| (eq:D1int), (eq:D2int) "followed by analytic continuation in s ... for 0 < \|s−1\| ≤ 1/20" (1258-1268) | `calD_D1c_eq_lineInt`, `calD_D2c_eq_lineInt` | **form** (Deviation 1): `ZetaRHBounds`, θ > 0, q prime, y < q, P(0) = 0, 0 < ρ < 1/40, s ∈ `VSc ρ` (contains the circle \|s−1\| = 2ρ used in lem:scaling). Integrands `Phi1Sc`, `Phi2Sc` |
| Z^{(ν)} with 1/ζ continued (1199-1203) | `Z1tSc`, `Y2tSc`, `Z1tSc_eq_Z1Eu`, `Y2tSc_div_eq_Z2Eu` | equal to M6e's `Z1Eu`, `Z2Eu` where no reciprocal is taken at 1 |
| Z₀^{(ν)} "replacing each ζ(1+z) by 1/z" (1269-1274) | `Z1tSc_eq_Z0m1_mul`, `Y2tSc_div_eq_Z0m2_mul`, `R1Sc`, `R2Sc` | exact identities Z = Z₀·R, R the quotient of the (s−1)ζ(s) factors |
| "Z^{(ν)} = Z₀^{(ν)}(1+O(1/L)); A^{(ν)} = 1 + O(1/L) + O(q^{−4/5})" (1356-1360) | `exists_norm_R1A1_sub_one_le`, `exists_norm_R2A2_sub_one_le`, `exists_norm_A1Eu_sub_one_local`, `exists_norm_A2Eu_sub_one_local`, `exists_zetaReg_local` | R·A − 1 = O(ε) + O(q^{−4/5}) when all variables are ≤ ε ≤ 1/80; RH used for the lower bound of (s−1)ζ(s) near 1 |
| H_ν (eq:H) as iterated Cauchy integrals | `H1m_eq_ccSc2`, `H2m_eq_ccSc3` | exact for ρ < \|x\|, w ≠ 0, x (w + w' ≠ 0) |
| the error of the model on the circles (1360-1362) | `exists_norm_Phi1Sc_sub_H1m_le`, `exists_norm_Phi2Sc_sub_H2m_le` | \|Φ₁ − H₁\| ≤ KL², \|Φ₂ − H₂\| ≤ KL³ on \|x\| = 1/(4L), \|w\| = 1/(2L), \|w'\| = 1/(4L), ρ = 1/(8L), L ≥ 40; `ZetaRHBounds` |
| the shifts (1314-1324) | `lineInt_Phi1Sc_shift`, `lineInt_Phi2Sc_shift_w'`, `lineInt_GBSc_shift`, `lineInt_Phi2Sc_shift_w_pole`, `lineInt_TASc_swap` | exact identities between line and circle integrals (Deviation 2); `ZetaRHBounds` |
| "every resulting term has \|y^{w+w'}\| ≪ y^{−1/20} and is O(qy^{−1/20}L^C)"; the residue at w = −w' is O(qL^{2−i}) (1330-1346) | `exists_norm_lineInt_Phi1Sc_le`, `exists_norm_lines2Sc_le`, `exists_norm_Y2A2Sc_diag_le`, `norm_K_mul_K_neg_le` | line terms ≪ y^{−1/20}L⁴ (ν = 1), ≪ y^{−1/20}L⁸ (ν = 2), the residue term ≪ L³ before the x-integral (uses \|1/ζ(s)\| ≪ \|x\| and K(w')K(−w') ≪ L^{−2}) |
| the double circle integral (1360-1369) | `exists_norm_TBcircSc_sub_le` | ≪ L³ against the model |
| **Lemma lem:scaling** (1289-1295) | `scaling_nu1`, `scaling_nu2`, `scalingConclusion_holds` | **exact up to the constants**: `ZetaRHBounds`, θ > 0, P(0) = 0; for every i ∃ C₁ C₂ C₃ (depending on θ, P, i) ∀ prime q with L ≥ 40, 2 ≤ y < q, ∀ r ∈ (0,1/2): the ScalingConclusion bounds (C₃ = 3 for ν = 1, 7 for ν = 2, merged by max) |
| Theorem thm:principal (1421-1432) | `thmPrincipal_RH` | M6e's `thmPrincipal` with `ScalingConclusion` discharged: `ZetaRHBounds`, 0 < θ < 1, `AdmissibleP P` |

## Verification

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged):

```
Build completed successfully (8962 jobs).
```

The `error:` text in the build log is the pre-existing docstring lint warning in `ZetaGap/Upstream/Analytic/Stirling.lean:61`; the "ring failed, use ring_nf" information messages come from pre-existing files. The new files produce only style-linter warnings (long lines, `show`, flexible `simp`, unused hypotheses `hq` in `GfEu_a1_eq_ccSc`, `h6` in `Y2tSc_div_eq_Z0m2_mul`, `hZ` in one lemma of S4ScalingMain1; these hypotheses are part of fixed statements and harmless).

Greps (`grep -nE "sorry|admit|native_decide|^axiom"` over the 19 new files and `ZetaGap/Paper1.lean`): no output, exit status 1.

Axioms: scratch file `ax_m6f.lean` in the session scratchpad (outside the tree), importing `ZetaGap.Paper1`, with `#print axioms` for all 213 public theorems of the new files (names by `grep -oE "^theorem [^ ]+"`) and for `theorem11_of_moments`, run with `lake env lean`: 214 results, all `[propext, Classical.choice, Quot.sound]` (one printed over three lines; output in `ax_m6f_out.txt`). Main names:

```
'ZetaGap.Paper1.calD_D1c_eq_lineInt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.scaling_nu1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.calD_D2c_eq_lineInt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lineInt_TASc_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.exists_norm_lines2Sc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.scaling_nu2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.scalingConclusion_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.thmPrincipal_RH' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Parenthesisation: `#check` of `scalingConclusion_holds`, `thmPrincipal_RH`, `scaling_nu2`, `calD_D1c_eq_lineInt`, `calD_D2c_eq_lineInt`, `lineInt_Phi2Sc_shift_w_pole` and `#print` of `Z1tSc`, `Y2tSc`, `Phi2Sc`, `Psi2Sc` with `set_option pp.parens true` (scratch `pp_m6f.lean`, output `pp_m6f_out.txt`): `scaling_nu2` reads ‖resCirc (s ↦ ((s−1)^i)·((q^s)·𝒟₂(s))) 1 r − ((q·L^{3−i})·Q₂(i))‖ ≤ ((C₁·q)·L^{2−i}) + (((C₂·q)·y^{−1/20})·L^{C₃}), the second conjunct of `ScalingConclusion`; `thmPrincipal_RH` reproduces `thmPrincipal`'s conclusion.

## Deviations

1. **(eq:D1int), (eq:D2int)** are stated with the α, β(, γ)-derivatives written as Cauchy integrals on circles of radius ρ (the paper does this at the start of the proof of lem:scaling, line 1298), with every 1/ζ as `zetaInvReg` (so no junk value of `riemannZeta 1` enters), and for s in `VSc ρ` (the strip 19/20 < Re s < 3/2 minus the closed square |Re s − 1|, |Im s| ≤ ρ) instead of 0 < |s−1| ≤ 1/20. `VSc ρ` contains the circle |s−1| = 2ρ, which is all that lem:scaling uses; the Cauchy integrals in α need |s − 1| > ρ, so a fixed ρ cannot cover the whole punctured disc.
2. **The shift of the term with the w'-circle** (paper 1314-1323: the residue at w' = 0 is a meromorphic function of w with poles 0 and x; the w-line is moved in it and the residues are written as an integral over |w| = r₂). Here the circle integral over |w'| = r₃ is shifted directly in w: it is holomorphic in w on the strip outside |w| ≤ r₁ = r₃ (it jumps across |w| = r₃), and the general shift `lineInt_sub_eq_resCirc_annulusSc` (singularities in a closed disc) gives the circle integral over |w| = r₂. Same result; no residue at w' = 0 as a function of w is formed. Likewise for ν = 1 the poles w = 0, x are handled as one disc.
3. **The term with Re w' = −1/20** (1324-1327): the w- and w'-integrals are interchanged by Fubini (`lineInt_TASc_swap`, joint continuity from `continuousAt_uncurry_of_holoSc`) before the w-line is moved; the paper leaves this step implicit. The residue at w = −w' is Ξ(−w') with Ξ(w) = K(w)Ψ₂(1+x,w,w') (`lineInt_sub_eq_resCirc_annulus_poleSc'`).
4. **The convexity bound** of line 1328 is replaced by M6e's elementary `zetaStrip_bound` (exponent 1 − σ₀); the integrand growth on the lines is then (|Im w| + 4)^{73/80}(|Im w'| + 4)^{73/80} instead of (|w|+3)^{1/4}(|w'|+3)^{1/4}; any exponent below 1 suffices against |w|^{−2}|w'|^{−2} (M6e Finding 1).
5. **Constants** of lem:scaling: C₁, C₂, C₃ depend on θ, P and i, as allowed by `ScalingConclusion` (M6e Deviation 3); C₃ = 3 (ν = 1) and 7 (ν = 2) from crude L-power counting on the lines (L⁴, L⁸), merged with max in `scalingConclusion_holds`.
6. **Hypotheses of `scalingConclusion_holds`**: θ > 0 (already implied by 2 ≤ y) and P(0) = 0 (needed for the Perron formula, j ≥ 1); P(1) = 1 and θ < 1 are not needed.
7. **A^{(ν)} = 1 + O(1/L) + O(q^{−4/5})**: obtained one variable at a time by the Lipschitz bound on discs of radius 1/10 (M6e's analyticity form), and q^{−4/5} ≤ (5/4)/L is absorbed into O(1/L).
8. **Radii**: as in the paper, r₁ = r₃ = 1/(4L), r₂ = 1/(2L), r₄ = ρ = 1/(8L); the w'-shift (Re w = 1) uses the disc |w'| ≤ ρ for the singularity w' = 0.
9. **Fixed-statement changes and renamings.** The prover changed its own fixed statements once while helper F worked: the strip lemmas of S4ScalingCirc2 take Re w, Re w' ≥ −1/16 (and Re(w+w') ≥ −1/10 in the bound only) instead of ≥ −1/20, so that they hold on neighbourhoods of the line Re = −1/20; and the pole-shift lemma was added in the variant with the majorant on Ξ/(s−p) (S4ScalingShift2), because Ξ grows linearly on vertical lines. Renamings: `bcoef_eq_lineInt` → `bcoef_eq_lineInt_kerS4` (the name exists in S5BMellin with a different statement); `exists_norm_zeta_one_add_le` → `exists_norm_zeta_one_add_leSc` (the name exists in S5TrivialPrep; found by the clash check before the umbrella build).

## Paper findings

No errors found. Remarks:

1. Line 1324-1327: moving the w-line "in the term with Re w' = −1/20" requires interchanging the w- and w'-integrals first (the inner w'-integral is not holomorphic in w across Re w = 1/20, where the pole w = −w' runs). The interchange is justified by absolute convergence; formalised (Deviation 3).
2. Lines 1314-1323 for ν = 2 and the analogous step for ν = 1: the circle |w'| = r₃ = r₁ meets the point x (|x| = r₁) only as a parameter; with w on |w| = r₂ > r₃ the pole w' = −w stays outside, as the paper says (eq:radii). Confirmed.
3. Lines 1336-1346: the bound O(qL^{2−i}) for the residue at w = −w' needs the factor |1/ζ(s)| ≪ |x| (as the paper writes); with only |1/ζ(s)| ≪ 1 the count would give qL^{3−i}, of the size of the main term. Confirmed with this gain (`exists_norm_Y2A2Sc_diag_le`, L²) and K(w')K(−w') ≪ L^{−2} (all j, i' ≥ 1 since P(0) = 0).
4. Line 1328: see Deviation 4 (exponent counting with the elementary bound: 4·(1/10) + 3·(1/16) = 47/80 per variable for ν = 1, 73/80 for ν = 2).
5. Checked: the radii conditions (eq:radii); "only w' = 0 is crossed" in the w'-shift (Re(w + w') ≥ 19/20 on Re w = 1); the factor y^{w+w'} = 1 at w = −w'; Z = Z₀R with every argument of a ζ(1+z) of modulus ≤ 1/L on the circles; |Z₀^{(1)}| ≤ 50L, |Z₀^{(2)}| ≤ 500L on the circles; the rescaling to Q_ν^{(i)} (M6e's `scalingRes1/2`, here used with q^{1+x} = q e^{Lx} and y^w = e^{θLw}).

## What is left

* The Theorem 7.2 assembly (M7) consuming `thmPrincipal_RH` (or `thmPrincipal` with `scalingConclusion_holds`), `lam_eq_of_Q2`, `Q1_zero_admissible`.
* The hostile statement review of the 19 new files (and of the M6d/M6e files whose reviews are pending).
* Optional cleanup: style-linter warnings (long lines, flexible `simp`) in the new files.

## Points for the hostile statement review

1. **`scalingConclusion_holds`** against `ScalingConclusion` (S4Principal.lean, unchanged) and lines 1289-1295: hypotheses `ZetaRHBounds`, θ > 0, P(0) = 0; check that no hidden extra hypothesis entered (e.g. through `scaling_nu1/2`: θ > 0, P(0) = 0 only).
2. **`thmPrincipal_RH`** reproduces `thmPrincipal`'s conclusion verbatim (pp output) with `ScalingConclusion` removed.
3. **(eq:D1int), (eq:D2int)** (`calD_D1c_eq_lineInt`, `calD_D2c_eq_lineInt`, their strip versions): the order of the iterated Cauchy integrals (inner α, then β, outer γ, as in `eqH1/eqH2`), `ccSc` = (2πi)⁻¹∮f(z)z⁻²dz (Cauchy's formula for f'(0), `ccSc_eq_deriv`), `Z1tSc`/`Y2tSc` against Z^{(ν)} (lines 1199-1203, with `zetaInvReg` for 1/ζ and (w+w')ζ(1+w+w') = zetaReg(1+w+w')), the kernel K = `perronKerS4 θ L P` with L = log q (K(w) = Σ_j p_j j!(log y)^{−j} y^w w^{−j−1}), and the region `VSc ρ` (Deviation 1).
4. **`calD_Dser_eq_lineInt`** (helper C): the identity of the finite sum 𝒟 with the infinite (k,l)-sum through the Perron formula (terms kl > y vanish), and the growth hypothesis ‖a(n)‖ ≤ Cn^{1/20}.
5. **`GfEu_a1_eq_ccSc`, `GfEu_a2_eq_lineInt_ccSc`** (helper D): (eq:gen), the sign of a₂ = −(Λ*log*log*b), the Perron variable w' for b inside a₂.
6. **The shift lemmas** (`lineInt_sub_eq_resCirc_annulusSc`, `..._poleSc`, `..._poleSc'`, helper B): hypotheses (holomorphy on the closed strip outside a closed disc; the simple pole p outside the circle; majorants for |Im s| ≥ Y) and the normalisation (lineInt = (2π)⁻¹∫ = (2πi)⁻¹∫_{(c)}).
7. **The decomposition in `scaling_nu2`** (S4ScalingMain2): that the sum of the five pieces (three line terms, the residue term at w = −w', the double circle integral) is exactly 𝒟₂(1+x) on |x| = r₁, and that only the double circle integral contributes to the main term.
8. **`exists_norm_Y2A2Sc_diag_le`** (helper G): the factor list at w = −w' and the use of |1/ζ(1+x)| ≪ |x| (Finding 3).
9. **`H1m_eq_ccSc2`, `H2m_eq_ccSc3`** and the comparison lemmas: the model is the paper's Z₀^{(ν)} and the circles have the radii of (eq:radii).
10. **Name hygiene**: `bcoef_eq_lineInt_kerS4`, `exists_norm_zeta_one_add_leSc` (Deviation 9); the other prover's Section 5 files are imported by the umbrella together with these files, so a future S5 name equal to one of the 213 new public names would break the umbrella build.

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group C (`PAPER1-C-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-C-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) found no FAIL. Changes (documentation only; no Lean statement changed):

* Status line: committed and reviewed (Opus).
* Deviation 5 refers to M6e's Deviation 3 for the constants of lem:scaling. That deviation said that the paper's constant in the second error term is absolute; by the paper's convention (lines 360-361) implied constants may depend on θ and P, so the dependence of C₁, C₂, C₃ on θ, P is not a weakening, only the dependence on i is (Opus). Corrected in `PAPER1-M6e.md` and in the docstring of `ScalingConclusion` (S4Principal.lean). The paper needs no change.
* The line-bound lemmas bound `lineInt`, which is 0 for a non-integrable integrand; integrability is supplied by the shift identities that consume them (Opus, informational; no change).
* Not applied (optional): a docstring remark in `scalingRes1/2` on why no relation between r₁ and r₂ is needed (Fable); Fable's lint remarks on unused `hq`, `h6`.
