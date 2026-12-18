# Hostile statement review, group B: milestones M6c and M6d (paper 1, Sections 4.4 and 4.5)

Status: 2026-12-16, by Claude (Fable 5.1, hostile reviewer), sealed; written without reading any `*-HOSTILE.md` file for M6c/M6d and without looking at other reviews of these milestones. Reviewed commit `ad8a89d` in the detached worktree `scratchpad/fable/wt-review` (read-only; `git status` clean in the worktree and in the main repository after the review). Read: `lean/ZetaGap/PAPER1-M6c.md`, `lean/ZetaGap/PAPER1-M6d.md`; the paper `after-grh/paper1-arxiv/cgg-family-arxiv.tex` at lines 215-245 (mollifier, admissibility), 370-385 (a_1, a_2), 488-502 and 620-660 (kernels, Theorem thm:mellin, K-cal), 700-920 (Section 4.1-4.3, E_nu, Main_nu, (eq:decomp)), 920-1170 (Sections 4.4 and 4.5 up to (eq:gen)), 1254-1300 (eq:D1int, (eq:H), the Q definitions), 1370-1450 (prop:Q, thm:principal), 2060-2135 (Theorem 7.2 and its proof); the Lean files `S4NPDefs`, `S4Lindelof`, `S4AnuDefs`, `S4DnuDefs` in full, the declaration statements (with docstrings) of `S4Kappa`, `S4Mollsum`, `S4Shift`, `S4Anu`, `S4Nonprincipal`, `S4Dnu`, `S4DnuBound`, `S4Main2`, `S4Residue`, `S4RedMellin`, `S4RedShift`, `S4KLSum`, `S4Reduction`, `S4PropQ`, `S4PrincipalTaylor`, the proofs of `propNonprincipal`, `propNonprincipal'`, `propReduction`, and the consumed definitions `ZetaRHBounds` (ZetaRH.lean), `Q1`/`Q2`/`res2`/`res3`/`H2res`/`expCoeff` (Residues.lean), `Enu`/`MainNu`/`muPhi`/`cplxAF` (S4Split), `decompTerm`/`deltaKD` (S4Decomp, S4Delta), `Apsi` (S4ColumnMellin), `a1`/`a2`/`bcoef`/`ylen`/`lam`/`intP`/`intPsq`/`intDerivSq`/`AdmissibleP` (S4Coef, Defs), `W`/`What`/`Wsum`/`Whatsum` (KernelDefs), `Kcal`/`What_bound` (KernelLargeT), `Admissible` (WeightTail), `lineInt` (ContourStatement), `SummableCoef` (S4Exact), `tauJ` (S5Divisor), and Mathlib's `stdAddChar`, `conductor`, `IsPrimitive`, `LFunction_modOne_eq`, `circleIntegral.integral_sub_inv_of_mem_ball`. Run (scratch files under `scratchpad/fable/review-scratch-B/`, `lake env lean`): `axB.lean` (`#print axioms` on 46 declarations of both milestones plus `theorem11_of_moments`: all 46 lines are `[propext, Classical.choice, Quot.sound]`); `ppB.lean` (`#print`/`#check` of 50 definitions and statements with `pp.parens`, `pp.coercions`); `testB.lean` (five tests, all compile: the normalisation `resCirc (z - c)⁻¹ c r = 1`; the composition of `propReduction` with `res_Whatsum_calD`; `propNonprincipal'` rewritten to the form of Theorem 7.2's proof, `C K-cal q^{θ(1+η)+1/2+η}`; `F1z k' p s = 0` for a prime `p ∣ k'`; the Dirichlet series `F1ser (1 mod k') p s = log p` for such `p`).

## Verdicts

| # | Item (paper lines) | Lean | Verdict |
| --- | --- | --- | --- |
| 1 | Φ(u,ψ,h), κ(h) (926-928) | `PhiE`, `kappaH` | HOLDS |
| 2 | bounds on Φ, ∂Φ, κ ≪ h^ε (928-930) | `norm_PhiE_le`, `norm_PhiE_inv_le`, `norm_deriv_PhiE_le`, `kappaH_le_rpow` | HOLDS |
| 3 | lem:lindelof, part (a) as hypothesis (932-937, 944-951) | `LindelofBounds` | HOLDS WITH MINOR POINTS |
| 4 | lem:lindelof, all clauses (932-942) | `lemLindelof` | HOLDS |
| 5 | B(s,ψ,d,e) and b for general y (956, 225-226) | `Bsum`, `bY`, `bcoef_eq_bY` | HOLDS |
| 6 | thm:mollsum (959-969) | `mollsum` | HOLDS WITH MINOR POINTS |
| 7 | (eq:shift) (1004-1012) | `eq_shift` | HOLDS |
| 8 | A_2, A_1 factorised on Re s > 1 (1012-1024) | `Apsi_a1_eq`, `Apsi_a2_eq`, `F1ser`, `F2ser` | HOLDS |
| 9 | closed forms of F_1, F_2 (1016-1023) | `F1ser_one`, `F1ser_prime_pow`, `F1ser_eq_zero`, `F2ser_eq`, `F1c`, `F2c` | HOLDS |
| 10 | the continuation of A_nu (995-997, 1025) | `A1cont`, `A2cont`, `A1cont_eq`, `A2cont_eq`, `differentiableOn_A1cont`, `differentiableOn_A2cont` | HOLDS |
| 11 | prop:Anu, the bound (992-1000) | `propAnu` | HOLDS WITH MINOR POINTS |
| 12 | |τ(ψ̄)| = K^{1/2}, primitive count (1059-1063) | `norm_gaussSum_inv_of_primitive`, `sum_card_primitive`, `sum_primCount_le` | HOLDS |
| 13 | τ_4(d)κ(d)^3(log 3d)^3 ≪ d^ε (1031-1033) | `card_four_fold`, `exists_tau4_kappa_log_le` | HOLDS |
| 14 | the column bound after the line shift (1049-1058) | `column_shift_bound` | HOLDS |
| 15 | the K-term, the d-sum, the k-sum (1059-1068) | `dterm_le`, `norm_decompTerm_le`, `norm_Enu_le_of_columns`, `nonprincipal_general` | HOLDS |
| 16 | prop:nonprincipal (1036-1044) | `propNonprincipal`, `propNonprincipal'` | HOLDS WITH MINOR POINTS |
| 17 | D_nu, Φ_h, B(s;h;e) (1101-1104) | `Dser`, `PhiZ`, `BZ` | HOLDS |
| 18 | F_1(s;l_1;k'), F_2(s;h;l_2) (1114-1116) | `F1z`, `F2z` | HOLDS WITH MINOR POINTS |
| 19 | lem:Dnu, the identities (1107-1112) | `D1c`, `D2c`, `Dser_a1_eq`, `Dser_a2_eq`, `differentiableAt_D1c`, `differentiableAt_D2c` | HOLDS |
| 20 | lem:Dnu, the poles (1117-1118) | `pole_D1c`, `pole_D2c` | HOLDS |
| 21 | lem:Dnu, the bound (1118-1123) | `lemDnu_bound`, `BZ_bound`, `zetaInvReg` | HOLDS WITH MINOR POINTS |
| 22 | (eq:Main2) (1072-1080) | `MainNu_eq_Main2` | HOLDS |
| 23 | 𝒟_nu (1136-1139) | `calD` | HOLDS |
| 24 | the Mellin step and Main_nu as a line integral (1148-1155) | `main2_column_eq_lineInt`, `MainNu_eq_lineInt` | HOLDS |
| 25 | Res_{s=1} and the line shift across a pole (1155-1156) | `resCirc`, `resCirc_eq_of_le`, `lineInt_sub_eq_resCirc`, `lineInt_sub_eq_resCirc_of_bound` | HOLDS |
| 26 | prop:reduction (1134-1145) | `propReduction`, `reduction_general`, `sum_kl_le` | HOLDS WITH MINOR POINTS |
| 27 | prop:Q (1372-1380), Q_1, Q_2 definitions (1282-1287) | `Q1_zero_admissible`, `Q2_zero`, `Q1`, `Q2` | HOLDS |
| 28 | the Theorem 7.2 coefficient identity (2095-2099) | `lam_eq_of_Q2` | HOLDS |
| 29 | the Taylor step of thm:principal (1435-1437) | `res_taylor`, `res_Whatsum_calD` | HOLDS |
| 30 | lem:zetaRH as consumed hypothesis (1082-1099; M5b) | `ZetaRHBounds` | HOLDS |
| 31 | axioms of the main theorems | 46 declarations | HOLDS |
| 32 | the records' deviations and paper remarks | PAPER1-M6c.md, PAPER1-M6d.md | HOLDS WITH MINOR POINTS |

No FAIL. All minor points are documentation.

## 1. Φ and κ (S4NPDefs.lean 29-35)

`PhiE ψ h u = ∏_{p ∈ h.primeFactors} (1 − ψ(p) p^{−u})` and `kappaH h = ∏_{p ∈ h.primeFactors} (1 − p^{−1/2})⁻¹` are the paper's Φ(u,ψ,h) and κ(h) (lines 926-927). `h.primeFactors` is the set of primes dividing h; for h = 0 it is empty and both are 1 (the paper has h ≥ 1; no statement uses h = 0 in a way that matters). The complex power `(p : ℂ) ^ (-u)` has base p ≥ 2, no junk. Verified with `pp.parens` (ppB_out.txt).

## 2. The bounds on Φ, ∂Φ and κ (S4Kappa.lean 174-290)

`norm_PhiE_le` (|Φ| ≤ κ(h) for Re u ≥ 1/2), `norm_PhiE_inv_le` (|1/Φ| ≤ κ(h), the bound the proof of thm:mollsum actually uses at line 976), `norm_deriv_PhiE_le` (|∂_uΦ| ≤ κ(h) log h for h ≥ 1, Re u ≥ 1/2; for h = 1 both sides are 0 since Φ = 1), `kappaH_le_rpow` (∃ C > 0 ∀ h ≥ 1, κ(h) ≤ C h^ε, for every ε > 0): lines 928-930. Also `one_le_kappaH`, `kappaH_le_of_dvd`, `PhiE_ne_zero` (Re u > 0), `differentiable_PhiE`. Exact.

## 3. `LindelofBounds` (S4Lindelof.lean 52-58)

Statement (pp output): ∀ ε ∈ (0,1/16] ∃ C ∀ K [NeZero K] ψ, 2 ≤ K → ψ ≠ 1 → (∀ s, 1/2 < Re s → L(s,ψ) ≠ 0) → ∀ s, 1/2+ε ≤ Re s → ‖L(s,ψ)‖ ≤ C (K(|Im s|+3))^ε ∧ ‖L(s,ψ)⁻¹‖ ≤ C (K(|Im s|+3))^ε.

Fidelity: this is exactly the first two bounds of Lemma lem:lindelof (lines 932-937) with the paper's quantifier order (C_L(ε) depends on ε only; uniform in K, ψ, s). `ψ ≠ 1` is Mathlib's "not the trivial character modulo K", i.e. non-principal; `LFunction ψ` is entire for ψ ≠ 1, so no pole junk; L(s,ψ) ≠ 0 on the region, so `(LFunction ψ s)⁻¹` is the genuine 1/L and the second bound cannot be satisfied by a junk 0.

Truth (vacuity check, item 3 of the brief): the structure is an unconditional implication "if L(·,ψ) has no zero on Re s > 1/2, then the Lindelöf-type bounds hold with a constant depending on ε alone". For a primitive ψ this is the standard consequence of RH for L(s,ψ) (Titchmarsh §14.2 run on log L(s,ψ) with the convexity-type input |L(s,ψ)| ≤ 10 (K(|t|+1))^{1/2} on 1/2 ≤ σ ≤ 4, which does follow from partial summation with |Σ_{n≤u} ψ(n)| ≤ K after splitting the series at N = |s|K; the constant is uniform in the analytic conductor). For an imprimitive ψ induced by ψ* modulo K* | K, L(s,ψ) = L(s,ψ*) ∏_{p | K, p ∤ K*}(1 − ψ*(p)p^{−s}); on Re s ≥ 1/2 the product and its inverse are bounded by κ(K) ≪_{ε/2} K^{ε/2}, and L(s,ψ) ≠ 0 on Re s > 1/2 iff L(s,ψ*) ≠ 0 there (the Euler factors do not vanish for Re s > 0). So the bound for ψ follows from the one for ψ* at ε/2 with X^{ε/2} · K^{ε/2} ≤ X^ε. The header of S4Lindelof.lean argues the same. I find no reason to doubt the structure's truth; it is not provable in this development and is correctly carried as the trust boundary of Section 4.4.

Minor points (documentation only): `2 ≤ K` is redundant (ψ ≠ 1 forces K ≥ 2 since the only character modulo 1 is 1); harmless. The record's "Not implied by `ZetaRHBounds`" is correct.

## 4. `lemLindelof` (S4Lindelof.lean 85-101)

From `LindelofBounds` alone: (i) the two bounds with C ≥ 0; (ii) for σ ≥ 1/2+2ε and every j, ‖L^{(j)}‖, ‖(1/L)^{(j)}‖ ≤ j! ε^{−j} C (2X)^ε (paper: j ≤ 3, so stronger); (iii) L ≠ 0 and ‖L'/L‖ ≤ ε^{−1} C² (2X)^{2ε} on σ ≥ 1/2+2ε. `iteratedDeriv j (fun z => (LFunction ψ z)⁻¹) s` is the genuine derivative because 1/L is holomorphic on a neighbourhood of s (Re > 1/2, L ≠ 0). Matches lines 937-942. The paper's "(2X)^ε" is reproduced, not weakened to a different constant.

## 5. `Bsum`, `bY` (S4NPDefs.lean 37-52)

`bY P y n = if n ≤ y then μ(n) P(log(y/n)/log y) else 0` (lines 225-226 with y free); `bcoef θ P q = bY P (ylen θ q)` by `rfl`. `Bsum P y ψ d e s = Σ_{m ∈ Icc 1 ⌊y/e⌋₊, (m,d)=1} b(me) ψ(m) m^{−s}` (pp output: `((↑(bY P y (m * e)) * (ψ ↑m)) * (↑m ^ (-s)))`): the paper's B(s,ψ,d,e) (line 956), m ≥ 1 and m ≤ y/e as an integer condition (⌊y/e⌋₊ = Nat.floor; for e = 0 the range is empty, irrelevant since e ≥ 1). The division by log y inside bY is the paper's expression; every statement assumes y ≥ 2.

## 6. `mollsum` (S4Mollsum.lean 656-662)

Statement (pp output): ∀ ε ∈ (0,1/16], P(0) = 0: ∃ C ≥ 0 ∀ K [NeZero K] ψ CH Hinv, `DifferentiableOn ℂ Hinv {Re > 1/2}` → (∀ u, 1 < Re u → Hinv u = (LFunction ψ u)⁻¹) → (∀ u, 1/2+ε ≤ Re u → ‖Hinv u‖ ≤ CH (K(|Im u|+3))^ε) → ∀ d e ≥ 1, y ≥ 2, Re s ≥ 1/2+2ε: ‖Bsum P y ψ d e s‖ ≤ ((C · CH) · κ(de)) · (K(|Im s|+3))^ε.

Comparison with lines 959-969: K ≥ 1 included (NeZero K); the paper's hypothesis "1/L(u,ψ) is holomorphic on Re u > 1/2 and bounded by C_H (K(|Im u|+3))^ε on Re u ≥ 1/2+ε" implies the Lean hypothesis (take Hinv := the continuation of 1/L, which equals `(LFunction ψ u)⁻¹` on Re u > 1 where `LFunction` is the convergent L-series and nonzero), and by the identity theorem the two formulations are equivalent; so the Lean theorem is at least as strong as the paper's on the paper's domain. C depends on ε and P only (`mollC ε P`); the paper's C(ε,P) C_H(ε) κ(de) (K(|t|+3))^ε is reproduced. The Hinv rendering is the right way to avoid the junk value `(riemannZeta 1)⁻¹` at K = 1 (Deviation 2 of the record); the consumers instantiate it with `(LFunction ψ ·)⁻¹` for ψ ≠ 1 (`propAnu`) and with `zetaInvReg` for K = 1 (`BZ_bound`), both checked below.

Minor point: none of substance. The record's Deviation 3 (line shift to Re z = r > 0 instead of to −ε) concerns the proof only; the statement is the paper's.

## 7. `eq_shift` (S4Shift.lean 63-67)

(α*β)(md) = Σ_{(d₁,d₂): d₁d₂ = d} Σ_{(m₁,m₂): m₁m₂ = m, (m₂,d₁)=1} α(m₁d₁) β(m₂d₂), over any commutative semiring, m, d ≥ 1. Exactly (eq:shift), lines 1004-1006; `divisorsAntidiagonal` is the set of ordered factorisations.

## 8. `Apsi_a1_eq`, `Apsi_a2_eq`, `F1ser`, `F2ser` (S4Shift.lean 358-375, S4NPDefs.lean 54-61)

`F1ser ψ d1 s = Σ' m, Λ(m d1) ψ(m) m^{−s}` and `F2ser ψ g d2 s = Σ' m, [ (m,g)=1 ] log(m d2) ψ(m) m^{−s}` are the paper's F₁(s;d₁), F₂(s;g;d₂) (lines 1016, 1021); the m = 0 terms vanish (Λ(0) = 0; `Real.log 0 = 0` and `0^{−s} = 0`). `Apsi_a2_eq`: for d ≥ 1, Re s > 1, A₂(s,ψ,d) = −Σ_{d₁d₂d₃d₄=d} F₁(s;d₁) F₂(s;d₁;d₂) F₂(s;d₁d₂;d₃) B(s,ψ,d₁d₂d₃,d₄) with the nested antidiagonals (x.1, x'.1, x''.1, x''.2) = (d₁,d₂,d₃,d₄): the order of the coprimality arguments is the paper's (lines 1012-1015). `Apsi_a1_eq` is the two-factor version (line 1024). `Apsi a ψ d s = Σ' m≠0, a(dm) ψ(m) m^{−s}` is M6b's A_ν(s,ψ,d) (line 995). Both are summable tsums on Re s > 1 (`summable_F1ser_term`, `summable_F2ser_term`), so no tsum junk. a₁ = Λ*log and a₂ = −Λ*log*log*b are M6b's `a1`, `a2 θ P q` (pp output), the paper's line 379.

## 9. The closed forms of F₁, F₂ (S4Shift.lean 400-508, S4AnuDefs.lean 30-39)

`F1ser_one`: F₁(s;1) = −L'/L on Re s > 1. `F1ser_prime_pow`: F₁(s;p^a) = log p/(1 − ψ(p)p^{−s}) for a ≥ 1. `F1ser_eq_zero`: F₁(s;d₁) = 0 for d₁ ≠ 1 not a prime power (every s). `F2ser_eq`: F₂(s;g;d₂) = log d₂ · L(s,ψ)Φ(s,ψ,g) − ∂_s(LΦ) on Re s > 1, g, d₂ ≥ 1. All as at lines 1016-1023; I checked the mathematics (Λ(mp^a) ≠ 0 iff m = p^k; Σ_{(m,g)=1} ψ(m)m^{−s} = LΦ_g). `F1c` (pp output) is the three-case closed form with p = `d1.minFac`, which is p for d1 = p^a; `F2c` is the paper's expression with `deriv (fun u => L u * Φ u)`. Junk: `1 − ψ(p)p^{−s} = 0` is possible only for Re s = 0 (`one_sub_char_cpow_ne_zero` for Re s > 0); every use has Re s > 1/2.

## 10. The continuation of A_ν (S4AnuDefs.lean 42-52, S4Anu.lean 57-143)

`A1cont ψ d s = Σ_{d₁d₂=d} F1c ψ d₁ s · F2c ψ d₁ d₂ s`, `A2cont θ P q ψ d s = −Σ F1c · F2c · F2c · Bsum P (ylen θ q) ψ (d₁d₂d₃) d₄` (pp output): the paper's closed forms with B at y = q^θ. `A1cont_eq`/`A2cont_eq`: equal to `Apsi (cplxAF a1) ψ d s` resp. `Apsi (cplxAF (a2 θ P q)) ψ d s` for d ≥ 1 and Re s > 1. `differentiableOn_A1cont`/`differentiableOn_A2cont`: holomorphic on {Re s > 1/2} for ψ ≠ 1 with L(s,ψ) ≠ 0 there. Together this is "the series A_ν continues holomorphically to Re s > 1/2" (lines 995-997) with the continuation given explicitly, as in the paper's proof (line 1025).

## 11. `propAnu` (S4Anu.lean 345-352)

Statement (pp output): `LindelofBounds` → ∀ ε ∈ (0,1/16], P(0) = 0, ∃ C ≥ 0 ∀ θ q, 2 ≤ ylen θ q → ∀ K [NeZero K] ψ, 2 ≤ K → ψ ≠ 1 → GRH(ψ) → ∀ d ≥ 1, ∀ s with Re s ≥ 1/2+2ε: ‖A1cont ψ d s‖ ≤ C ((d·K)(|Im s|+3))^{5ε} ∧ ‖A2cont θ P q ψ d s‖ ≤ C ((d·K)(|Im s|+3))^{5ε}.

This is the bound of Proposition prop:Anu (lines 997-1000), with the paper's exponent 5ε, the paper's base dK(|t|+3), and C depending on ε, P only (it is chosen before θ, q, K, ψ, d, s). The paper's hypotheses are ψ non-principal modulo K with L(s,ψ) ≠ 0 on Re s > 1/2, 0 < ε ≤ 1/16, d ≥ 1: all present.

Minor points: (a) the extra hypothesis y = q^θ ≥ 2 (Deviation 4 of the record). It comes from thm:mollsum, which the paper itself states for y ≥ 2 (line 964) and applies here; so the paper's prop:Anu also tacitly needs it (or the trivial case y < 2). The consumer `propNonprincipal` carries the same hypothesis and the Theorem 7.2 assembly can supply it for q ≥ 2^{1/θ}. (b) `2 ≤ K` is redundant. Neither affects use.

## 12. Gauss sums and the primitive count (S4Kappa.lean 78-102; S4Nonprincipal.lean 237-247)

`norm_gaussSum_inv_of_primitive`: ‖gaussSum ψ⁻¹ stdAddChar‖ = √K for ψ.conductor = K, every K ≥ 1. Mathlib's `gaussSum χ e = Σ_a χ(a) e(a)` with `stdAddChar a = exp(2πi a/K)` (CircleAddChar.lean 83-87), and ψ⁻¹ = ψ̄; `ψ.conductor = K` is Mathlib's `IsPrimitive` (Basic.lean 292). So this is |τ(ψ̄)| = K^{1/2} of line 1060, proved for composite K (Mathlib has only prime K). `sum_card_primitive`: Σ_{K ∣ k} #{primitive ψ mod K} = φ(k) (equality; `card_dirichletCharacter` gives φ(k) characters mod k); `sum_primCount_le` restricts to K > 1 and gives ≤ φ(k), the paper's lines 1062-1063.

## 13. The divisor counts (S4Kappa.lean 335-366)

`card_four_fold`: the nested antidiagonal sum has τ₄(d) terms (`tauJ 4 d` with `tauJ j = ζ^j`, the j-fold divisor function). `exists_tau4_kappa_log_le`: ∃ C > 0 ∀ d ≥ 1, τ₄(d) κ(d)³ (log 3d)³ ≤ C d^ε for every ε > 0 (the paper's d^{4ε} at lines 1032-1033, with ε renamed). Exact.

## 14. `column_shift_bound` (S4Nonprincipal.lean 83-102)

For an abstract continuation (A₁, A₂ holomorphic on Re s > 1/2, equal to A(s,ψ,d) resp. A(s,ψ,dq) on Re s > 1, with the bounds of prop:Anu), σ admissible for T, q prime, d ≤ k, K ≥ 1, |sg| = 1, and the Ŵ bound of Theorem thm:mellin(ii): ‖Σ_{(N,q)=1} a(dN) ψ(N) W_±(dN/(kq))‖ ≤ colC · 𝒦 · (kq/d)^{1/2+2ε} · (dqK)^{5ε}. This is the display at lines 1049-1058 plus the line shift, with the explicit constant `colC CW CA = (2π)⁻¹ · 6 · CW · CA · ∫(1+|t|)^{−3/2}`. The tsum is the column of M6b's `decompTerm` verbatim, so the consumer `norm_decompTerm_le` matches syntactically. The hypothesis d ≤ k (Deviation 5) is true for d ∣ k. Proof-level result; statement faithful.

## 15. The assembly of the k-sum (S4Nonprincipal.lean 254-523)

`dterm_le`: (d,k/K) φ(k)^{-1} (kq/d)^c (dqK)^η ≤ √(k/K) φ(k)^{-1} (kq)^c (k²q)^η for c ≥ 1/2, d ∣ k, K ∣ k; the paper's termwise inequality (d,k/K) d^{−1/2} ≤ (k/K)^{1/2} (line 1061) and dqK ≤ k²q (line 1067). I checked the termwise claim: (d,k/K) ≤ min(d, k/K) ≤ √(d · k/K). `norm_decompTerm_le`, `norm_Enu_le_of_columns`, `exponent_identity` (k^ε k^{−1} √k (kq)^{1/2+2ε} (k²q)^{5ε} = k^{13ε} q^{1/2+7ε}), `nonprincipal_general`: the sum over k ≤ y and both signs with M6b's `Enu_eq_decomp`. The exponent bookkeeping gives y^{1+13ε} q^{1/2+7ε}, which lies within the paper's 𝒦 τ(k) k^{12ε} q^{1/2+12ε} per k (line 1066-1067; the paper over-estimates q^{7ε} by q^{12ε}, harmless).

## 16. `propNonprincipal`, `propNonprincipal'` (S4Nonprincipal.lean 561-608)

Statement (pp output): `LindelofBounds` → ∀ ε ∈ (0,1/16], P(0) = 0, ∃ C ≥ 0 ∀ σ T, 0 < σ → 0 < T → Admissible σ T → ∀ θ q [NeZero q], q prime → 2 ≤ ylen θ q → ylen θ q < q → (∀ K [NeZero K] ψ, ψ.conductor = K → 1 < K → K ≤ ylen θ q → ∀ s, 1/2 < Re s → L(s,ψ) ≠ 0) → ∀ qb, (∀ k ∈ Icc 1 ⌊y⌋₊, q·qb k ≡ 1 [ZMOD k]) → ‖Enu θ P q σ T (cplxAF a1) qb‖ ≤ ((C · 𝒦) · y^{1+13ε}) · q^{1/2+7ε} ∧ the same for `cplxAF (a2 θ P q)`. `propNonprincipal'`: for every η > 0, ∃ C(η,P) with the bound C 𝒦 y^{1+η} q^{1/2+η}.

Comparison with lines 1036-1044: the hypothesis "L(s,ψ) ≠ 0 for Re s > 1/2 for every primitive ψ of conductor K with 1 < K ≤ y" is rendered exactly (`ψ.conductor = K` is primitivity); y < q is there; 𝒦 is `Kcal σ T = (1+T)^4 σ^{−1} exp(5/(2σ)+25/(4σ²))` (pp output), the paper's line 633; the standing assumption "σ admissible for T" (line 749) is `Admissible σ T`, which is the paper's Definition (line 240-241; pp output). `Enu` is M6b's E_ν (pp output): ((q−1)/q) Σ_{k≤y} (b(k)/k) Σ'_{(n,q)=1} a(n)[(e(−n q̄_k/k) − μ(K_n)/φ(K_n)) W_+(n/kq) + (e(n q̄_k/k) − μ(K_n)/φ(K_n)) W_−(n/kq)], i.e. the first line of Proposition prop:exact minus Main_ν (lines 784-786, 806-816), with q̄_k = `qb k` and the congruence q q̄ ≡ 1 (mod k) as in Lemma lem:C. `propNonprincipal'` is the paper's form; the "rename ε" is done by η := min(η/13, 1/16).

Consumer test (testB.lean): from `propNonprincipal'` I derived ‖E₁‖ ≤ C 𝒦 q^{θ(1+η)+1/2+η} with C before θ, q, σ, T, which is the form the proof of Theorem 7.2 uses at lines 2103-2105 (with 𝒦 ≤ q^{7/ω²} and 2ε ≥ η(1+θ)). The quantifier order (C before σ, T, θ, q) is what "uniformly in T, as q → ∞" needs.

Minor points: (a) y ≥ 2 (from `propAnu`), satisfiable in the assembly for q ≥ 2^{1/θ}; the paper's standing assumptions do not state it but need it for thm:mollsum anyway. (b) `0 < σ`, `0 < T` alongside `Admissible σ T` are the section's standing assumptions. Documentation only.

## 17. `Dser`, `PhiZ`, `BZ` (S4DnuDefs.lean 32-45)

`Dser a l k' s = Σ'_{m ≠ 0, (m,k')=1} a(l·m) m^{−s}` is D(s;l,k') (line 1102; a(ml) written a(lm)); `PhiZ h s = ∏_{p∣h}(1 − p^{−s})` is Φ_h (line 1102); `BZ P y h e s = Σ_{m ∈ Icc 1 ⌊y/e⌋₊, (m,h)=1} b(me) m^{−s}` is B(s;h;e) (lines 1103-1104). `Dser_eq_Apsi`: D is M6b's A at the principal character modulo k'. Exact.

## 18. `F1z`, `F2z` (S4DnuDefs.lean 48-58)

pp output: `F1z k' l1 s = if l1 = 1 then −(ζ'(s)/ζ(s)) − Σ_{p ∈ k'.primeFactors} log p/(p^s − 1) else if (l1.Prime ∧ ¬ l1 ∣ k') then log l1/(1 − l1^{−s}) else 0`; `F2z h l2 s = log l2 · (ζ(s) Φ_h(s)) − (ζ Φ_h)'(s)`. These are the three cases of lines 1114-1116 verbatim, including the condition p ∤ k'. The record's statement table is right.

Minor point (on the paper, not on Lean): the clause "F₁ = 0 otherwise" (line 1115-1116) is not literally true for l₁ = p prime with p ∣ k': the series Σ_{(m,k')=1} Λ(mp) m^{−s} then equals log p (only m = 1 survives). I checked this in Lean (testB.lean: `F1z k' p s = 0` and `F1ser (1 mod k') p s = log p` for p ∣ k'). The case never arises in Lemma lem:Dnu because (l,k') = 1 and l₁ ∣ l; the Lean identification `F1ser_one_char_eq` carries exactly these hypotheses, and `Dser_a1_eq`/`Dser_a2_eq` are correct. The M6d record ("None that are errors") is right that the lemma is unaffected, but this is a paper presentation point it did not list.

## 19. `D1c`, `D2c`, `Dser_a1_eq`, `Dser_a2_eq`, holomorphy (S4DnuDefs.lean 61-72, 270-302; S4Dnu.lean 185-194)

pp output: `D1c l k' s = Σ_{l₁l₂=l} F1z k' l₁ s · F2z (l₁·k') l₂ s`; `D2c θ P q l k' s = −Σ F1z k' l₁ · F2z (l₁k') l₂ · F2z (l₁l₂k') l₃ · BZ P (ylen θ q) (l₁l₂l₃k') l₄`: the right sides of lines 1110-1112 with the argument order F₂(s;l₁k';l₂), F₂(s;l₁l₂k';l₃), B(s;l₁l₂l₃k';l₄) as in the paper. `Dser_a1_eq`, `Dser_a2_eq`: D_ν(s;l,k') = the closed form on Re s > 1 for squarefree l ≥ 1, k' ≥ 1, (l,k') = 1 (the paper's standing hypotheses on l, k' at line 1101). `differentiableAt_D1c`, `differentiableAt_D2c`: holomorphic at every s with Re s > 1/2, s ≠ 1, under `ZetaRHBounds` (ζ ≠ 0 there). Together with item 20 this renders "as meromorphic functions on Re s > 1/2" (Deviation 4 of the record), which is the correct reading. I checked the paper's identities independently: at ψ = 1 mod k', F₁(s;d₁) of Section 4.4 is F₁(s;d₁;k'), F₂(s;g;d₂) is F₂(s;gk';d₂) when (g,k') = 1, and B(s,1,d,e) is B(s;dk';e); and −L'/L(s,1 mod k') = −ζ'/ζ − Σ_{p∣k'} log p/(p^s−1).

## 20. `pole_D1c`, `pole_D2c` (S4Dnu.lean 270-287)

∃ h holomorphic on {Re s > 1/2} with (s−1)³ D₁(s) = h(s) (resp. (s−1)⁵ D₂(s) = h(s)) for every s ≠ 1 with Re s > 1/2, under `ZetaRHBounds`. This is "pole of order at most 3 resp. 5" (line 1117-1118); with item 19 it gives "the only pole is s = 1". The closed forms are never evaluated at s = 1 in any statement (`riemannZeta 1` is junk), as the record notes. The orders are right: F₁(s;1;k') has a simple pole, F₂ a double pole, B none.

## 21. `lemDnu_bound`, `BZ_bound`, `zetaInvReg` (S4DnuBound.lean 92-320)

pp output of `lemDnu_bound`: `ZetaRHBounds` → ∀ ε ∈ (0,1/16], P(0) = 0, ∃ C ≥ 0 ∀ θ q, 2 ≤ ylen θ q → ∀ l k' ≥ 1, ∀ s, 1/2+2ε ≤ Re s → Re s ≤ 3/2 → (2 ≤ |Im s| ∨ 1/4 ≤ ‖s−1‖) → ‖D1c l k' s‖ ≤ (C · (τ₄(l) κ(lk')³ (log(3·lk'))³)) · (|Im s|+3)^{5ε} ∧ the same for D2c. This is the bound of lines 1118-1123 on exactly the paper's region, for the closed forms and all l, k' ≥ 1 (stronger than the paper's squarefree, coprime l, k'; Deviation 5), with C(ε,P) chosen before θ, q, l, k', s. `BZ_bound` is thm:mollsum at K = 1 with `zetaInvReg s = (s−1)/zetaReg s` (`zetaReg = Function.update ((s−1)ζ(s)) 1 1`, entire with `zetaReg_ne_zero` under RH on Re s > 1/2): equal to `(riemannZeta s)⁻¹` for s ≠ 1 (`zetaInv_of_ne`), 0 at s = 1, holomorphic on Re s > 1/2 under RH, and bounded on σ ≥ 1/2+ε by the fields `zeta_pm` (|t| ≥ 2) and `inv_bounded_low` (|t| ≤ 2, s ≠ 1). This is the paper's "Theorem thm:mollsum, which applies to the trivial character by Lemma lem:zetaRH" (lines 1130-1131).

Minor point: y ≥ 2 (Deviation 2), as in item 11.

## 22. `MainNu_eq_Main2` (S4Main2.lean 216-226)

pp output: for 0 < σ ≤ 1, T > 0, q prime, y < q, Σ|a(n)|n^{−3/2} < ∞: `MainNu θ P q σ T a = ((q−1)/q) Σ_{k ∈ Icc 1 ⌊y⌋₊} Σ_{l ∈ Icc 1 ⌊y⌋₊} [kl ≤ ⌊y⌋₊ ∧ Squarefree k ∧ Squarefree l ∧ (k,l)=1] (b(kl)/(kl)) · (μ(k)/φ(k)) · Σ'_{(m,kq)=1} a(lm) W(m/(kq))`. This is (eq:Main2), lines 1076-1080, "the sum running over coprime squarefree k, l" with kl ≤ y. `MainNu` is M6b's Main_ν (pp output: ((q−1)/q) Σ_{k≤y} (b(k)/k) Σ'_{(n,q)=1} a(n) μ(K_n)/φ(K_n) W(n/(kq)) with `Wsum = W_+ + W_−`), the paper's (eq:Main) at lines 810-814. I checked the paper's derivation: for squarefree k and g = (n,k), K_n = k/g = k'; (m,q) = 1 iff (n,q) = 1 since g ≤ y < q; (m,k') = 1 from (n,k) = g. General a, as the record says.

## 23. `calD` (S4RedMellin.lean 33-38)

pp output: `calD θ P q D s = Σ_k Σ_l [kl ≤ ⌊y⌋₊ ∧ sqfree k ∧ sqfree l ∧ (k,l)=1] ((b(kl) · μ(k)) · k^{s−1}) / (l · φ(k)) · D l (k·q) s`: the paper's 𝒟_ν(s) (lines 1136-1139) with D_ν(s;l,kq), for a general D; 𝒟_ν is `calD θ P q D1c` resp. `calD θ P q (D2c θ P q)`. (l, kq) = 1 holds in the range since (l,k) = 1 and l ≤ y < q prime, so the closed forms are the paper's D_ν there.

## 24. `main2_column_eq_lineInt`, `MainNu_eq_lineInt` (S4RedMellin.lean 91-100, 185-192)

Σ_{(m,kq)=1} a(lm) W(m/kq) = `lineInt (fun s => Ŵ(s) (kq)^s D(s;l,kq)) (3/2)` with the integrand integrable; `lineInt f c = (2π)⁻¹ ∫ f(c + it) dt` (pp output) = (2πi)^{−1}∫_{(c)} f(s) ds, the paper's normalisation. Then Main_ν = ((q−1)/q) lineInt(Ŵ(s) q^s 𝒟(s))(3/2), integrable: lines 1148-1155. Hypotheses: σ admissible for T (Theorem thm:mellin(iii)), q prime, k, l ≥ 1, Σ|a(n)|n^{−3/2} < ∞. No lineInt junk (integrability is part of the statement).

## 25. `resCirc` and the line shift (S4Residue.lean 30-35, 312-389)

`resCirc F c r = (2πi)⁻¹ ∮_{|z−c|=r} F(z) dz` (Mathlib's `circleIntegral`, counterclockwise). Normalisation test (testB.lean): `resCirc (fun z => (z−c)⁻¹) c r = 1` for r > 0. `resCirc_eq_of_le`: independent of r on a punctured disc where F is holomorphic; `resCirc_eq_zero` for holomorphic F. `lineInt_sub_eq_resCirc`: for F holomorphic on a ≤ Re s ≤ b minus c, with a pole of order ≤ N at c ((s−c)^N F = h holomorphic on a disc), integrable on both lines, vanishing horizontal integrals: `lineInt F b − lineInt F a = resCirc F c r`; i.e. (2πi)^{−1}∫_{(b)} − (2πi)^{−1}∫_{(a)} = Res_c, the right orientation for moving the line from b leftwards to a. The unused hypotheses r < c.re − a, r < b − c.re (Deviation 7) are harmless. This is the paper's "Move the line to Re s = 1/2+2ε. The only pole in between is s = 1" (lines 1155-1156) as a general theorem.

## 26. `propReduction` (S4Reduction.lean 84-93)

pp output: `ZetaRHBounds` → ∀ ε ∈ (0,1/16], P(0) = 0, ∃ C ≥ 0 ∀ σ T θ q [NeZero q], 0 < σ → 0 < T → Admissible σ T → q prime → 2 ≤ ylen θ q → ylen θ q < q → ∀ r ∈ (0,1/2): ‖MainNu(cplxAF a1) − ((q−1)/q) · resCirc (fun s => (Ŵ(s) · q^s) · 𝒟₁(s)) 1 r‖ ≤ (C · 𝒦) · q^{1/2+ε} ∧ the same for a₂, 𝒟₂. This is Proposition prop:reduction (lines 1134-1145): Main_ν = ((q−1)/q) Res_{s=1}[Ŵ q^s 𝒟_ν] + O_{ε,P}(𝒦 q^{1/2+ε}), with the residue as the circle integral at any radius r < 1/2 (the integrand is holomorphic on 0 < |s−1| < 1/2 since that disc lies in Re s > 1/2 where Ŵ is holomorphic and 𝒟_ν has its only singularity at 1), C depending on ε, P only, chosen before σ, T, θ, q, r. The proof (read) applies `reduction_general` at ε/32 with `lemDnu_bound`, `Dser_a1_eq`/`Dser_a2_eq`, `pole_D1c`/`pole_D2c`, `What_bound` (absolute C_W) and `sum_kl_le`; the record's Deviation 6 is a proof matter. Consumer test (testB.lean): composed with `res_Whatsum_calD` the residue rewrites to the Taylor sum Σ_{i<5} Ŵ^{(i)}(1)/i! · resCirc((s−1)^i q^s 𝒟_ν) 1 r without friction, which is what thm:principal's proof (lines 1435-1437) needs.

Minor points: y ≥ 2 (Deviation 2; the paper's prop:reduction assumes only y < q); `Admissible σ T` (Deviation 3; the section's standing assumption at line 749). The consumer thm:principal (q ≥ q₀(θ,P,A), standing assumptions) can supply both.

## 27. prop:Q and the definitions of Q₁, Q₂ (S4PropQ.lean 266-334; Residues.lean 58-123)

I checked the committed definitions against lines 1276-1287 (the record defers this to lem:scaling; it bears on prop:Q's fidelity, so I did it). `expCoeff c a = [z^a] e^{cz}`, `resExp c k = Res_{z=0} z^k e^{cz} = [z^{−1−k}] e^{cz}`; `res2 θ i j a b` = iterated residue of x^i e^x e^{θw} w^{−j−1} · x^a w^b; `res3` likewise with w'^{−i'−1} w'^{b'}. `Q1 θ P i = Σ_j p_j j! θ^{−j} (res2 θ i j (−3) 0 − res2 θ i j (−2) (−1))`: H₁ = x^{−3} − x^{−2}w^{−1}, line 1277. `H2res θ i i' j n` (pp output, all exponents in ℤ, no Nat subtraction): the six monomials of −(x+w')(w−x)² = −xw² + 2x²w − x³ − w'w² + 2w'wx − w'x² times x^{−5} w^{−n−2} w'^n, i.e. (a,b,b') = (−4, −n, n), (−3, −n−1, n), (−2, −n−2, n), (−5, −n, n+1), (−4, −n−1, n+1), (−3, −n−2, n+1) with signs −1, 2, −1, −1, 2, −1: exactly the paper's table at lines 1399-1413 with the expansion 1/(w(w+w')) = Σ_n (−1)^n w'^n w^{−n−2} (line 1396-1397). `Q2 θ P i = Σ_{i',j} p_{i'} p_j i'! j! θ^{−i'−j} Σ_{n ≤ i'} (−1)^n H2res θ i i' j n`, with the truncation justified by `H2res_eq_zero_of_lt`. So `Q1 θ P 0`, `Q2 θ P 0` are the paper's Q_ν^{(0)}(θ,P). `Q2_zero`: for `AdmissibleP P` (P(0) = 0, P(1) = 1) and θ ≠ 0, Q₂^{(0)} = 1/12 − (θ/2)∫P + (3θ/2)∫P² − (θ²/2)(∫P)² − (1/(24θ))∫P'², the display at lines 1376-1378 for every admissible P (Residues.lean had it only at P_θ); `Q1_zero_admissible`: Q₁^{(0)} = 1/2 − θ∫P (line 1375). The paper's hypotheses P(0) = 0, P(1) = 1 are the Lean ones; θ ≠ 0 is the paper's θ ∈ (0,1/2).

## 28. `lam_eq_of_Q2` (S4PropQ.lean 339-341)

1/2 + 3θ∫P² − 2Q₂^{(0)}(θ,P) = `lam θ P` for admissible P and θ > 0, where `lam θ P = 1/3 + θ∫P + θ²(∫P)² + (1/(12θ))∫P'²` (pp output; line 2075-2076). Arithmetic checked by hand from item 27: 1/2 − 1/6 = 1/3, 3θI₂ − 3θI₂ = 0, −2·(−θ/2)∫P = θ∫P, −2·(−θ²/2)(∫P)² = θ²(∫P)², −2·(−1/(24θ))J = J/(12θ). This is the identity at lines 2097-2099 for every admissible P.

## 29. `res_taylor`, `res_Whatsum_calD` (S4PrincipalTaylor.lean 34-41, 142-150)

`res_taylor`: for f holomorphic on |s−1| < 1/2 and G with a pole of order ≤ 5 at 1, `resCirc (f·G) 1 r = Σ_{i ∈ range 5} iteratedDeriv i f 1 / i! · resCirc ((s−1)^i G) 1 r` for 0 < r < 1/2. `res_Whatsum_calD` applies it with f = `Whatsum σ T` (holomorphic on Re z > 0, so `iteratedDeriv i (Whatsum σ T) 1` is the genuine Ŵ^{(i)}(1)) and G = q^s 𝒟_ν (pole of order ≤ 5 by `calD_pole`), under `ZetaRHBounds`, 0 < σ ≤ 1, T > 0, q ≠ 0: the display at lines 1435-1437, "Σ_{i≤4}" = `range 5`. The right side's `resCirc` terms are syntactically those `propReduction` produces (tested).

## 30. `ZetaRHBounds` (ZetaRH.lean 71-110; M5b, consumed by M6d)

Read in full. Fields: `zeta_pm` (σ ≥ 1/2+ε, |t| ≥ 2: ζ ≠ 0, |ζ|^{±1} ≤ C(|t|+3)^ε), `deriv_bounds` (σ ≥ 1/2+2ε, |t| ≥ 2, j ≤ 3), `logDeriv_bound`, `compact_bounds` (1/2+2ε ≤ σ ≤ 2, |t| ≤ 2, |s−1| ≥ 1/4: ζ ≠ 0 and all the functions bounded by C), `inv_bounded_low` (σ ≥ 1/2+ε, |t| ≤ 2, s ≠ 1: ζ ≠ 0 and |1/ζ| ≤ C). This is Lemma lem:zetaRH (lines 1082-1091) with s = 1 excluded wherever ζ(1) would be evaluated, the nonvanishing added wherever an inverse is bounded (so a junk 0 cannot satisfy a bound), and one C(ε) per field. Truth under RH (item 3 of the brief): Titchmarsh §14.2 gives ζ^{±1} ≪ t^ε on σ ≥ 1/2+δ for t ≥ t₀; on the strips |t| ∈ [2, t₀] and the compact regions, continuity and RH (no zeros, 1/ζ → 0 at s = 1) give boundedness; Cauchy's formula on discs of radius ε gives the derivative bounds, the discs staying in σ ≥ 1/2+ε and (for |t| ≥ 2) in |Im| ≥ 2−ε > 1, hence off s = 1 and in a region where ζ^{±1} is bounded by C(|t|+3)^ε. `iteratedDeriv` is the genuine derivative on these regions since both ζ and 1/ζ are holomorphic on a neighbourhood. The structure is a faithful rendering and true under RH; it is the trust boundary of Section 4.5 as the record says.

## 31. Axioms

axB.lean: 46 `#print axioms` lines (M6c: `lemLindelof`, `mollsum`, `eq_shift`, `Apsi_a1_eq`, `Apsi_a2_eq`, `F1ser_one`, `F1ser_prime_pow`, `F1ser_eq_zero`, `F2ser_eq`, `A1cont_eq`, `A2cont_eq`, `differentiableOn_A1cont`, `differentiableOn_A2cont`, `propAnu`, `norm_gaussSum_inv_of_primitive`, `sum_card_primitive`, `exists_tau4_kappa_log_le`, `column_shift_bound`, `propNonprincipal`, `propNonprincipal'`, `norm_PhiE_le`, `norm_deriv_PhiE_le`, `kappaH_le_rpow`; M6d: `Dser_a1_eq`, `Dser_a2_eq`, `differentiableAt_D1c`, `differentiableAt_D2c`, `pole_D1c`, `pole_D2c`, `lemDnu_bound`, `BZ_bound`, `MainNu_eq_Main2`, `main2_column_eq_lineInt`, `MainNu_eq_lineInt`, `lineInt_sub_eq_resCirc`, `lineInt_sub_eq_resCirc_of_bound`, `resCirc_eq_of_le`, `reduction_general`, `sum_kl_le`, `propReduction`, `Q1_zero_admissible`, `Q2_zero`, `lam_eq_of_Q2`, `res_taylor`, `res_Whatsum_calD`; and `theorem11_of_moments`): every line is `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`, no extra axiom. `LindelofBounds` and `ZetaRHBounds` are structures taken as hypotheses, not axioms.

## 32. The records

Deviations: M6c 1-7 and M6d 1-8 are each either a strengthening (derivatives for every j; closed-form bounds for all l, k'; equality in the primitive count; explicit exponents), a proof-route matter (M6c 3, M6d 6), an equivalent rendering (Hinv; resCirc; `sg : ℤ`), or a documented, satisfiable extra hypothesis (y ≥ 2; d ≤ k; Admissible; the unused radius hypotheses). None weakens the statement below what its consumer needs; I tested the two consumer compositions that matter (items 16, 26).

Paper remarks: the M6c remarks (termwise inequality at line 1061; equality at line 1063; the exponent count; the per-k exponent q^{1/2+7ε} within the paper's q^{1/2+12ε}) are correct against the TeX. The M6d remarks (K_n = k'; (m,q) = 1 iff (n,q) = 1; orders 3 and 5; κ(q) ≤ 4 not needed; Q₂ needs P(1) = 1) are correct. One remark both records' "no paper error" verdicts could have carried but did not: the "F₁ = 0 otherwise" clause of lem:Dnu (item 18), which is harmless for the lemma. The statement tables' line numbers were spot-checked (lem:lindelof 932-942, B 956, thm:mollsum 959-969, (eq:shift) 1004, prop:nonprincipal 1036-1044; (eq:Main2) 1076-1080, lem:Dnu 1106-1124, prop:reduction 1134-1145, (eq:H) 1276, prop:Q 1372-1380, thm:principal 1421-1432, Theorem 7.2's coefficient identity 2095-2099) and agree with the TeX.

## Documentation points

1. (Paper, lem:Dnu, lines 1115-1116.) "F₁ = 0 otherwise" is false for l₁ = p prime with p ∣ k' (the series equals log p) and for l₁ a higher prime power; both cases are excluded by the hypotheses "l squarefree, (l,k') = 1". A one-clause remark in the paper, or a note in S4DnuDefs.lean's header beside `F1z`, would prevent a reader from taking the three-case formula as a general identity. The M6d record should list this under "Presentation remarks".
2. (S4Lindelof.lean, S4Anu.lean.) `2 ≤ K` is redundant with `ψ ≠ 1`; a comment or its removal would simplify use. Taste.
3. (PAPER1-M6c.md Deviation 4, PAPER1-M6d.md Deviation 2.) The hypothesis y ≥ 2 should be stated once as a standing requirement of Section 4's Lean statements (prop:Anu, prop:nonprincipal, lem:Dnu's bound, prop:reduction) so that the M7 assembly records where q ≥ 2^{1/θ} is used; the paper is silent on it but needs it through thm:mollsum.
4. (PAPER1-M6d.md, point 9.) The review of `Q1`/`Q2` against lines 1276-1287 is done here (item 27) and need not wait for lem:scaling: the definitions are the paper's iterated residues, monomial by monomial.
5. (Residues.lean header.) The header still says "Q₂^{(0)} for general P ... is not formalized"; after S4PropQ.lean's `Q2_zero` this sentence is stale.
6. (S4Residue.lean.) The hypotheses `hra`, `hrb` of `lineInt_sub_eq_resCirc` are unused (the record says so); dropping them would make the statement cleaner for later consumers. Taste.

## What was not checked

- The proofs, beyond the three I read (`propNonprincipal`, `propNonprincipal'`, `propReduction`) to see which hypotheses they consume; everything else is kernel-checked and I relied on that.
- The truth of `LindelofBounds` and `ZetaRHBounds` beyond the mathematical argument given in items 3 and 30; neither is provable in this development, and no formal test can exclude a false literature input.
- M6b's definitions (`Enu`, `MainNu`, `decompTerm`, `deltaKD`, `Apsi`, `W`, `What`) were read and compared with the paper for the purpose of the M6c/M6d statements only; their own M6b review is a separate matter.
- The remaining Section 4.5 items (prop:euler, lem:scaling, thm:principal; files S4Euler*, S4Scaling*, S4Principal) and the M7 assembly: outside group B. In particular whether the formalised lem:scaling uses `resCirc` with the same radius convention as `propReduction` was not checked.
- The numerical check of the M6d record's remark that the Q₂ formula fails for P = 2x + x² at θ = 1/3 (the remark concerns a non-admissible P and no statement depends on it).
- The record's build log and lint claims were not re-run (the `.lake` build was used as is).
