# Review B: statement fidelity of milestones M6c and M6d (paper 1, Sections 4.4 and 4.5)

Status. Hostile statement review by an Opus subagent, 2026-12-12, of the detached worktree at commit ad8a89d1db588fca8f3ffce4f39725ec4b7c341c (`git status` clean). Read: the records `lean/ZetaGap/PAPER1-M6c.md` and `lean/ZetaGap/PAPER1-M6d.md`; the paper `after-grh/paper1-arxiv/cgg-family-arxiv.tex`, lines 215-245 (standing assumptions), 880-1447 (Sections 4.3-4.5) and 2060-2113 (Theorem 7.2, `thm:moments`); the statements and definitions of the nineteen Lean files of the two milestones (S4NPDefs, S4Lindelof, S4Kappa, S4Mollsum, S4Shift, S4AnuDefs, S4Anu, S4Nonprincipal; S4DnuDefs, S4Dnu, S4DnuBound, S4Main2, S4Residue, S4RedMellin, S4RedShift, S4KLSum, S4Reduction, S4PropQ, S4PrincipalTaylor); the definitions they rest on from other milestones, read only to interpret the statements (`ZetaRHBounds` in ZetaRH.lean, `Q1`/`Q2`/`H2res`/`res3` in Residues.lean, `lam`/`intP`/`intPsq`/`intDerivSq`/`ylen`/`bcoef`/`AdmissibleP` in Defs.lean, `a1`/`a2`/`bArith` in S4Coef.lean, `Apsi` in S4ColumnMellin.lean, `MainNu`/`Enu`/`cplxAF` in S4Split.lean, `decompTerm` in S4Decomp.lean, `Kcal` in KernelLargeT.lean, `Admissible` in WeightTail.lean, `lineInt` in ContourStatement.lean, `tauJ` in S5Divisor.lean), and the consumer `thmPrincipal`/`ScalingConclusion` in S4Principal.lean (M6e) as far as it uses M6d. No file whose name contains "HOSTILE" was opened. Run, with `lake env lean` from `lean/ZetaGap` against the pre-built `.lake`, scratch files in `review-scratch-B/`: (1) `ax.lean`, `#print axioms` for 48 main theorems of both milestones; (2) `pp.lean`, `#print`/`#check` with `pp.parens`, `pp.coercions`, `pp.numericTypes` for `H2res`, `Bsum`, `BZ`, `calD`, `F1z`, `F2c`, `Dser`, `resCirc`, `propReduction`, `mollsum`, `LindelofBounds.bound`, `Q2_zero`, `res_taylor`; (3) `tests.lean`, three kernel-checked tests (normalisation of `resCirc`, normalisation of `lineInt`, and a Theorem 7.2-shaped consumer of `propNonprincipal'`); (4) `q2check.py`, an exact rational re-implementation of `Q2` to test the records' remark on P(1) = 1. A `grep` for `sorry|admit|native_decide|^axiom|implemented_by|@[extern` over the nineteen files returned nothing.

## Verdicts

| # | Item (Lean; paper lines) | Verdict |
|---|---|---|
| B1 | Section 4.4 definitions `PhiE`, `kappaH`, `bY`, `Bsum`, `F1ser`, `F2ser` (926-930, 956, 1016-1023) | HOLDS |
| B2 | `LindelofBounds` (hypothesis structure; 932-937, 944-951) | HOLDS |
| B3 | `lemLindelof` (932-942, 951-952) | HOLDS |
| B4 | Bounds for Φ and κ: `norm_PhiE_le`, `norm_PhiE_inv_le`, `norm_deriv_PhiE_le`, `kappaH_le_rpow`, `PhiE_ne_zero` (927-930) | HOLDS |
| B5 | `mollsum` (thm:mollsum, 959-969) | HOLDS |
| B6 | `eq_shift` ((eq:shift), 1004-1006) | HOLDS |
| B7 | `Apsi_a1_eq`, `Apsi_a2_eq`, `F1ser_one`, `F1ser_prime_pow`, `F1ser_eq_zero`, `F2ser_eq` (1012-1024) | HOLDS |
| B8 | S4AnuDefs (`F1c`, `F2c`, `A1cont`, `A2cont`), `A1cont_eq`, `A2cont_eq`, `differentiableOn_A1cont`, `differentiableOn_A2cont` (995-997, 1025) | HOLDS |
| B9 | `propAnu` (prop:Anu, 992-1000) | HOLDS WITH MINOR POINTS |
| B10 | `norm_gaussSum_inv_of_primitive`, `sum_card_primitive`, `sum_primCount_le`, `card_four_fold`, `exists_tau4_kappa_log_le` (1031-1033, 1059-1063) | HOLDS |
| B11 | `column_shift_bound`, `dterm_le`, `norm_decompTerm_le`, `norm_Enu_le_of_columns`, `nonprincipal_general` (1046-1068) | HOLDS |
| B12 | `propNonprincipal`, `propNonprincipal'` (prop:nonprincipal, 1036-1044) | HOLDS WITH MINOR POINTS |
| B13 | Section 4.5 definitions `PhiZ`, `Dser`, `BZ`, `F1z`, `F2z`, `D1c`, `D2c` and the bridges (1101-1104, 1110-1116) | HOLDS WITH MINOR POINTS |
| B14 | `Dser_a1_eq`, `Dser_a2_eq` (lem:Dnu identity, 1107-1112) | HOLDS |
| B15 | `differentiableAt_D1c/D2c`, `pole_D1c`, `pole_D2c`, `zetaReg` (1117-1118) | HOLDS |
| B16 | `ZetaRHBounds` as consumed by M6d (lem:zetaRH, 1082-1099) | HOLDS |
| B17 | `zetaInvReg`, `BZ_bound` (1130-1131) | HOLDS |
| B18 | `lemDnu_bound` (1118-1123) | HOLDS WITH MINOR POINTS |
| B19 | `MainNu_eq_Main2` ((eq:Main2), 1071-1080) | HOLDS |
| B20 | `calD`, `main2_column_eq_lineInt`, `MainNu_eq_lineInt` (1136-1139, 1148-1155) | HOLDS WITH MINOR POINTS |
| B21 | `resCirc`, `resCirc_eq_of_le`, `lineInt_sub_eq_resCirc`, `lineInt_sub_eq_resCirc_of_bound` (1155-1156) | HOLDS |
| B22 | `reduction_general`, `norm_calD_le`, `sum_kl_le` (1155-1162) | HOLDS |
| B23 | `propReduction` (prop:reduction, 1134-1145) | HOLDS WITH MINOR POINTS |
| B24 | `Q1_zero_admissible`, `Q2_zero`, `lam_eq_of_Q2`, with the definitions `Q1`, `Q2` (1282-1287, 1372-1380, 2095-2099) | HOLDS |
| B25 | `res_taylor`, `res_Whatsum_calD` (1435-1437) | HOLDS |
| B26 | `#print axioms` on the main theorems | HOLDS |
| B27 | The records' declared deviations, "no paper error" claims and remarks on the paper | HOLDS WITH MINOR POINTS |

No FAIL. No rule violation was found (no `sorry`, no axiom beyond the standard three, no false or vacuous hypothesis structure, no statement that holds only by a junk value). The minor points are documentation only; they are collected in "Documentation points".

## B1. Section 4.4 definitions (S4NPDefs.lean 30-60)

* `PhiE ψ h u = ∏_{p ∈ h.primeFactors} (1 − ψ(p) p^{−u})` (line 30) is Φ(u,ψ,h) of line 926. `kappaH h = ∏_{p∣h}(1 − p^{−1/2})^{−1}` (line 34) is κ(h) of line 927.
* `bY P y n = μ(n) P(log(y/n)/log y)` for n ≤ y, else 0 (line 39) is b(n) of lines 225-226 with y free; `bcoef_eq_bY` is `rfl`, so it coincides with the committed b. The junk at log y = 0 or n = 0 is never reached: every statement assumes y ≥ 2 and evaluates at n = me ≥ 1.
* `Bsum P y ψ d e s` (line 48): sum over m ∈ [1, ⌊y/e⌋] with `Nat.Coprime m d` of b(me)ψ(m)m^{−s}. `pp.parens` output: `((↑(bY P y (m * e)) * (ψ ↑m)) * (↑m ^ (-s)))`. This is B(s,ψ,d,e) of line 956 (m ≤ y/e iff m ≤ ⌊y/e⌋ for natural m; coprimality with d, not e, as in the paper).
* `F1ser` (line 54) and `F2ser` (line 58) are the Dirichlet series of lines 1016 and 1021, with the condition (m,g) = 1 on F₂. They are `tsum`s; every statement about them assumes Re s > 1 and the proofs establish summability, so the tsum-junk value 0 is not used. The m = 0 term vanishes genuinely (Λ(0) = 0, log 0 = 0, and 0^{−s} = 0 for s ≠ 0).

## B2. `LindelofBounds` (S4Lindelof.lean 54-59)

Statement (`pp.parens` checked): ∀ ε ∈ (0, 1/16] ∃ C ∀ K [NeZero K] ∀ ψ mod K, 2 ≤ K → ψ ≠ 1 → (∀ s, 1/2 < Re s → L(s,ψ) ≠ 0) → ∀ s, 1/2 + ε ≤ Re s → ‖L(s,ψ)‖ ≤ C(K(|t|+3))^ε ∧ ‖L(s,ψ)^{−1}‖ ≤ C(K(|t|+3))^ε.

* Quantifier order: C depends only on ε, before K, ψ, s, as in the paper ("C_L(ε), depending only on ε", line 935).
* Truth. Each clause carries its own zero-free hypothesis for the given ψ, so the structure is an unconditional mathematical statement (it does not assert GRH for any character) and it does not enlarge the GRH hypothesis of the consumer beyond the characters to which it is applied. For primitive ψ the two bounds are the standard Lindelöf-type consequences of the zero-free hypothesis: log L(s,ψ) is holomorphic on σ > 1/2, |L(s,ψ)| ≤ 10(K(|t|+1))^{1/2} on 1/2 ≤ σ ≤ 4 by partial summation, and the Borel–Carathéodory/Hadamard argument of Titchmarsh §14.2 gives |log L(s,ψ)| ≤ C_δ(log X)^{2−2σ+δ} ≤ ε log X + C'_ε on σ ≥ 1/2 + ε, with constants depending only on ε (the argument uses nothing about ψ beyond these two inputs). For imprimitive ψ induced by ψ* (conductor > 1 because ψ ≠ 1; Lean's `1` is the principal character), L(s,ψ) = L(s,ψ*)∏_{p∣K, p∤K*}(1 − ψ*(p)p^{−s}); each factor has modulus in [1 − p^{−1/2}, 1 + p^{−1/2}] for σ ≥ 1/2, so both bounds acquire at most κ(K) ≪_ε K^{ε/2}, which is absorbed by running the primitive bound with ε/2. The zero-free hypothesis for ψ is equivalent to that for ψ* (the extra factors vanish only on Re s = 0). Uniformity in K and imprimitive characters therefore holds. For σ → ∞ both quantities are ≤ ζ(2)-type constants. The structure is true; not vacuous.
* Lean's `LFunction ψ` for ψ ≠ 1 is the entire continuation of the L-series of ψ (including imprimitive ψ), so no pole junk; `(LFunction ψ s)⁻¹` is only asserted where the hypothesis gives L ≠ 0.
* It is not implied by `ZetaRHBounds` (record line 35); correct.

## B3. `lemLindelof` (S4Lindelof.lean 91-105)

C ≥ 0 depends only on ε; for every non-principal ψ mod K ≥ 2 with the zero-free hypothesis: (i) the two bounds on σ ≥ 1/2+ε; (ii) for σ ≥ 1/2+2ε and every j, ‖iteratedDeriv j L‖ and ‖iteratedDeriv j (1/L)‖ ≤ j! ε^{−j} C (2X)^ε; (iii) L ≠ 0 and ‖L'/L‖ ≤ ε^{−1}C²(2X)^{2ε}. This is lines 932-942 with "j ≤ 3" strengthened to all j. `iteratedDeriv j (fun z => (LFunction ψ z)⁻¹) s` is the genuine derivative: 1/L is holomorphic on a neighbourhood of s (σ ≥ 1/2+2ε) and `iteratedDeriv` depends only on the germ. The factor (ε^j)^{−1} is ε^{−j}; X = K(|t|+3) with t = Im s. HOLDS.

## B4. Bounds for Φ and κ (S4Kappa.lean 174, 221, 251, 259, 286)

`norm_PhiE_le` (|Φ| ≤ κ(h), Re u ≥ 1/2), `norm_deriv_PhiE_le` (|∂_uΦ| ≤ κ(h) log h, h ≥ 1, Re u ≥ 1/2), `kappaH_le_rpow` (κ(h) ≤ C h^ε, any ε > 0) are lines 927-930. `norm_PhiE_inv_le` (|1/Φ| ≤ κ(h)) is the bound used in line 976. `deriv (PhiE ψ h)` is genuine (PhiE is entire). HOLDS.

## B5. `mollsum` (S4Mollsum.lean 656-664)

Statement (`pp.parens` checked): for 0 < ε ≤ 1/16 and P(0) = 0, ∃ C ≥ 0 ∀ K [NeZero K] ∀ ψ mod K ∀ C_H ∀ Hinv, Hinv holomorphic on Re u > 1/2 → (∀ u, Re u > 1 → Hinv u = L(u,ψ)^{−1}) → (∀ u, Re u ≥ 1/2+ε → ‖Hinv u‖ ≤ C_H(K(|Im u|+3))^ε) → ∀ d, e ≥ 1 ∀ y ≥ 2 ∀ s, Re s ≥ 1/2+2ε → ‖B(s,ψ,d,e)‖ ≤ ((C·C_H)·κ(de))·(K(|t|+3))^ε.

* K ≥ 1 including K = 1, every ψ (no primitivity), as in line 960.
* The paper's hypothesis "1/L(u,ψ) is holomorphic on Re u > 1/2" is rendered by an explicit continuation `Hinv` that agrees with L^{−1} on Re u > 1, where L(u,ψ) is the L-series and nonzero. By the identity theorem (Re u > 1/2 is connected) this is equivalent to the paper's hypothesis, and the bound hypothesis is then on the continuation, as the paper means. The record's reason (Deviation 2) is correct: Mathlib's `riemannZeta 1` is a nonzero junk value ((γ − log 4π)/2), so `fun u => (riemannZeta u)⁻¹` is not continuous at 1 and a `DifferentiableOn` hypothesis on it would be false, making the K = 1 case vacuous. The chosen rendering avoids this.
* Non-vacuity: the hypothesis is discharged at K = 1 by `BZ_bound` (B17, from `ZetaRHBounds`) and for ψ ≠ 1 by `propAnu` (B9) with `Hinv := L^{−1}`.
* The constant `mollC ε P` depends only on ε and P (chosen before K, ψ, C_H, Hinv, d, e, y, s). P(0) = 0 is the paper's standing assumption (line 225, P(x) = Σ_{j≥1} p_j x^j at line 957). HOLDS.

## B6. `eq_shift` (S4Shift.lean 63-67)

(α*β)(m·d) = Σ_{(d₁,d₂) ∈ antidiag d} Σ_{(m₁,m₂) ∈ antidiag m, (m₂,d₁) = 1} α(m₁d₁)β(m₂d₂), m, d ≥ 1, over any commutative semiring. This is (eq:shift) exactly (the coprimality is on m₂ and d₁, as in line 1006). HOLDS.

## B7. The factorisations on Re s > 1 (S4Shift.lean 358, 370, 400, 414, 451, 505)

* `Apsi_a1_eq`: A₁(s,ψ,d) = Σ_{d₁d₂=d} F₁(s;d₁)F₂(s;d₁;d₂). `Apsi_a2_eq`: A₂(s,ψ,d) = −Σ_{d₁d₂d₃d₄=d} F₁(s;d₁)F₂(s;d₁;d₂)F₂(s;d₁d₂;d₃)B(s,ψ,d₁d₂d₃,d₄), the fourfold factorisation as nested antidiagonals d = d₁r, r = d₂r', r' = d₃d₄; the arguments are in the paper's order (lines 1012-1015). For every ψ, every K, d ≥ 1, Re s > 1. `a2 = −(Λ*log*log*b)` (S4Coef.lean 37) is −a₂ = Λ*(log*(log*b)) by associativity.
* `F1ser_one`: F₁(s;1) = −L'/L(s,ψ); `F1ser_prime_pow`: F₁(s;p^a) = log p/(1 − ψ(p)p^{−s}), a ≥ 1; `F1ser_eq_zero`: 0 if d₁ ≠ 1 and not a prime power, for every s. Lines 1016-1018. When ψ(p) = 0 (p ∣ K) the formula gives log p, which is also the series value; consistent.
* `F2ser_eq`: F₂(s;g;d₂) = log(d₂)L(s,ψ)Φ(s,ψ,g) − ∂_s(LΦ)(s), g, d₂ ≥ 1, Re s > 1 (lines 1019-1023). `deriv` of an entire (ψ ≠ 1) or locally holomorphic (Re s > 1) function is genuine. HOLDS.

## B8. The continuations (S4AnuDefs.lean 29-50, S4Anu.lean 42-150)

`F1c` (line 29): −(deriv L/L) for d₁ = 1; log p/(1 − ψ(p)p^{−s}) with p = minFac d₁ for prime powers; 0 otherwise. `F2c` (line 36), `A1cont` (41), `A2cont` (45, B at y = q^θ). `pp.parens` of `F2c` confirmed. `A1cont_eq`, `A2cont_eq` give equality with A_ν on Re s > 1 for every ψ; `differentiableOn_A1cont/A2cont` give holomorphy on Re s > 1/2 for ψ ≠ 1 with the zero-free hypothesis. Together these are the paper's "continues holomorphically to Re s > 1/2" (lines 995-997) with the paper's own continuation. The only junk-sensitive spot, L'/L, is used only where L ≠ 0. HOLDS.

## B9. `propAnu` (S4Anu.lean 345-352)

∃ C ≥ 0 (depending on ε, P only) ∀ θ q, 2 ≤ q^θ → ∀ K [NeZero K] ∀ ψ, 2 ≤ K → ψ ≠ 1 → zero-free on Re s > 1/2 → ∀ d ≥ 1 ∀ s, Re s ≥ 1/2+2ε → ‖A1cont ψ d s‖ ≤ C(dK(|t|+3))^{5ε} ∧ ‖A2cont θ P q ψ d s‖ ≤ C(dK(|t|+3))^{5ε}. Hypotheses `LindelofBounds` (true, B2) and P(0) = 0.

This is lines 992-1000. K ≥ 2 is automatic for ψ ≠ 1. The added hypothesis y = q^θ ≥ 2 (Deviation 4) is not in the paper's proposition; it is needed because thm:mollsum is stated for y ≥ 2 (line 964). It weakens the statement only for q^θ < 2, i.e. finitely many q for fixed θ > 0; every consumer (prop:nonprincipal, Theorem 7.2 as q → ∞) can supply it. The constant is chosen before θ and q, so it is uniform in y, as the paper's C(ε,P). Minor point: the M6c record states "Nothing is weaker than the paper" (line 56) right after a table that lists this added hypothesis; see Documentation point 1.

## B10. Gauss sums, character counts, divisor counts (S4Kappa.lean 83, 99, 335, 364; S4Nonprincipal.lean 246)

* `norm_gaussSum_inv_of_primitive`: ‖τ(ψ⁻¹)‖ = √K for ψ of conductor K (any K ≥ 1). `ZMod.stdAddChar` is a ↦ e(a/K); only the modulus is used, so the normalisation of τ does not matter. Line 1059 ([Dav, Ch. 9]).
* `sum_card_primitive`: Σ_{K∣k} #{ψ mod K : conductor ψ = K} = φ(k) (equality; the paper says "at most", line 1063). `sum_primCount_le` restricts to K > 1.
* `card_four_fold`: the nested antidiagonal count is τ₄(d) (`tauJ 4`, the 4-fold Dirichlet power of ζ, S5Divisor.lean 21). `exists_tau4_kappa_log_le`: τ₄(d)κ(d)³(log 3d)³ ≤ C d^ε for any ε > 0 (line 1033 with 4ε). HOLDS.

## B11. The assembly lemmas of prop:nonprincipal (S4Nonprincipal.lean 83, 254, 303, 398, 505)

* `column_shift_bound`: for any A₁, A₂ holomorphic on Re s > 1/2, equal to A(s,ψ,d), A(s,ψ,dq) on Re s > 1 and bounded as in prop:Anu, and |Ŵ_±| ≤ C_W𝒦(1+|t|)^{−2} on 1/2 ≤ Re z ≤ 3/2, the N-column is ≤ colC·𝒦(kq/d)^{1/2+2ε}(dqK)^{5ε}. This is lines 1047-1058 ("the integral is ≪ 𝒦(kq/d)^{1/2+2ε}(dqK)^{5ε}"). The hypothesis d ≤ k holds for d ∣ k.
* `dterm_le`: termwise (d,k/K)/φ(k)·(kq/d)^c(dqK)^η ≤ √(k/K)/φ(k)·(kq)^c(k²q)^η. The paper's sum inequality Σ_{d∣k}(d,k/K)d^{−1/2} ≤ τ(k)(k/K)^{1/2} (line 1061) follows termwise since g := (d,k/K) ≤ min(d, k/K) ≤ (d·k/K)^{1/2}; the record's remark that d = d'd'' is unnecessary is correct.
* `norm_decompTerm_le`, `norm_Enu_le_of_columns`, `nonprincipal_general`: exponent count k^{−1}·k^{1/2}·(kq)^{1/2+2ε}(k²q)^{5ε}·k^ε = k^{13ε}q^{1/2+7ε}, summed over k ≤ y to y^{1+13ε}q^{1/2+7ε}. This is within the paper's k^{12ε}q^{1/2+12ε} per k before renaming. HOLDS.

## B12. `propNonprincipal`, `propNonprincipal'` (S4Nonprincipal.lean 561-575, 598-610)

`propNonprincipal`: hypothesis `LindelofBounds`, 0 < ε ≤ 1/16, P(0) = 0; ∃ C ≥ 0 ∀ σ T, 0 < σ, 0 < T, `Admissible σ T` ∀ θ q [NeZero q], q prime, 2 ≤ q^θ < q, (∀ K ψ, conductor ψ = K → 1 < K → K ≤ q^θ → zero-free on Re s > 1/2) → ∀ q̄ with q q̄_k ≡ 1 (mod k) for k ≤ y → ‖E_ν‖ ≤ C𝒦 y^{1+13ε}q^{1/2+7ε} for ν = 1, 2. `propNonprincipal'`: the same with y^{1+η}q^{1/2+η} for every η > 0.

* The GRH hypothesis is exactly the paper's (primitive ψ, 1 < K ≤ y; `conductor ψ = K` is `IsPrimitive` by definition, which the consumer test uses).
* C depends on ε (resp. η) and P only, chosen before σ, T, θ, q, q̄: this is ≪_{ε,P}.
* Consumer test (`tests.lean`, kernel-checked): from `propNonprincipal'` at η, for 0 < θ < 1 and a hypothesis phrased with `ψ.IsPrimitive` and K ≤ q^θ (Theorem 7.2's hypothesis, lines 2071-2073), ‖E₂‖ ≤ C𝒦 q^{1/2+θ+2η}. This is the form used in the proof of Theorem 7.2 (line 2103: q^{1/2+θ+7/ω²+2ε} with 𝒦 ≤ q^{7/ω²}).
* The q̄ hypothesis is satisfiable (k ≤ y < q, q prime). `Admissible σ T` is satisfiable (e.g. T = 1, σ = 1/2400).
* Minor points: (a) y ≥ 2 is added (as in B9); harmless for the consumer. (b) `Admissible` (WeightTail.lean 304) uses c₂ = 600 instead of the paper's c₂ (about 29.3), so it is a stronger hypothesis than the paper's admissibility and the theorem is correspondingly weaker on σ ∈ (1/2400, 1/(4·29.3)]. This is inherited from M4 and documented there, but the M6c record presents "σ admissible for T" as the paper's standing assumption without the caveat. Theorem 7.2 takes σ → 0 as q → ∞, so the consumer is unaffected. Documentation only.

## B13. Section 4.5 definitions (S4DnuDefs.lean 42-75)

* `PhiZ h s = ∏_{p∣h}(1 − p^{−s})` (line 1102). `Dser a l k' s = Σ_{m≠0, (m,k')=1} a(l·m) m^{−s}` (line 1102, a(ml) written a(lm)). `BZ P y h e s` = Σ_{m ≤ ⌊y/e⌋, (m,h)=1} b(me)m^{−s} (lines 1103-1104).
* `F1z k' l₁ s`: −ζ'/ζ(s) − Σ_{p∣k'} log p/(p^s − 1) for l₁ = 1; log l₁/(1 − l₁^{−s}) if l₁ is prime and l₁ ∤ k'; 0 otherwise (`pp.parens` checked). `F2z h l₂ s = log(l₂)ζ(s)Φ_h(s) − (ζΦ_h)'(s)`. `D1c l k' = Σ_{l₁l₂=l} F₁(s;l₁;k')F₂(s;l₁k';l₂)`; `D2c = −Σ F₁(s;l₁;k')F₂(s;l₁k';l₂)F₂(s;l₁l₂k';l₃)B(s;l₁l₂l₃k';l₄)` with l₁ = x.1, l₂ = x'.1, l₃ = x''.1, l₄ = x''.2. The argument order matches lines 1110-1112 (review point 2 of the M6d record).
* Derivation check of the closed forms from (eq:shift) with (m,k') = 1 on every factor: Σ_{(m,k')=1} Λ(m)m^{−s} = −ζ'/ζ − Σ_{p∣k'} log p Σ_{a≥1} p^{−as} = −ζ'/ζ − Σ_{p∣k'} log p/(p^s − 1); for l₁ = p prime with p ∤ k', Σ_a log p · p^{−as} = log p/(1 − p^{−s}); the coprimality (m₂, l₁) = 1 combined with (m₂, k') = 1 gives F₂(s; l₁k'; l₂). Correct.
* Minor point (paper and record): for a prime p ∣ k' the series Σ_{(m,k')=1} Λ(mp)m^{−s} equals log p (the m = 1 term), not 0 as the paper's "F₁ = 0 otherwise" (line 1115) and `F1z` say. This is outside the lemma's domain: (l,k') = 1 forces l₁ ∤ k', and the identification theorems `Dser_a1_eq`, `Dser_a2_eq` carry `Nat.Coprime l k'`. `F1z` follows the paper's definition, so there is no divergence on the domain. Neither record mentions it; Documentation point 3.
* The bridges `Dser_eq_Apsi`, `LFunction_one_eq` (L(s, 1 mod k') = ζ(s)Φ_{k'}(s), s ≠ 1), `PhiE_one_char_eq`, `Bsum_one_char_eq` are correct identifications with the Section 4.4 objects at the principal character.

## B14. `Dser_a1_eq`, `Dser_a2_eq` (S4DnuDefs.lean 267, 280)

For l ≥ 1 squarefree, (l,k') = 1, Re s > 1: D_ν(s;l,k') (the series at a = a_ν) equals the closed form. The hypotheses are the lemma's ("for squarefree l and k' ≥ 1 with (l,k') = 1", line 1101). On Re s > 1 both sides are genuine (ζ(s) ≠ 0, s ≠ 1). HOLDS.

## B15. Holomorphy and poles (S4Dnu.lean 41, 185, 193, 270, 285)

* `differentiableAt_D1c/D2c`: holomorphic at every s with Re s > 1/2, s ≠ 1, under `ZetaRHBounds` (which gives ζ ≠ 0 there, `ZetaRHBounds.riemannZeta_ne_zero`). With `Dser_aν_eq` this is "as meromorphic functions on Re s > 1/2 ... the only pole is s = 1".
* `pole_D1c` (resp. `pole_D2c`): ∃ h holomorphic on Re s > 1/2 with (s−1)³D₁(s) = h(s) (resp. (s−1)⁵D₂(s) = h(s)) for all s ≠ 1 with Re s > 1/2. This is exactly "pole of order at most 3 (5)" (review point 3). The closed forms are never evaluated at s = 1 in a statement. `zetaReg` = (s−1)ζ(s) updated to 1 at s = 1 (the true limit by `riemannZeta_residue_one`), entire. The explicit holomorphic forms `G1z` = (s−1)F₁ and `G2z` = (s−1)²F₂ are algebraically correct (checked by hand: (s−1)(−ζ'/ζ) = −(zetaReg'·(s−1) − zetaReg)/zetaReg). HOLDS.

## B16. `ZetaRHBounds` (ZetaRH.lean 69-103), as the hypothesis of M6d

Fields: `zeta_pm` (σ ≥ 1/2+ε, |t| ≥ 2: ζ ≠ 0, |ζ|^{±1} ≤ C(|t|+3)^ε), `deriv_bounds` (σ ≥ 1/2+2ε, |t| ≥ 2, j ≤ 3), `logDeriv_bound`, `compact_bounds` (1/2+2ε ≤ σ ≤ 2, |t| ≤ 2, |s−1| ≥ 1/4), `inv_bounded_low` (σ ≥ 1/2+ε, |t| ≤ 2, s ≠ 1: |1/ζ| ≤ C). Under RH each field is true: the |t| ≥ 2 fields are Titchmarsh 14.2 (14.2.5-14.2.6) with Cauchy estimates (the discs of radius ε around points with |t| ≥ 2 avoid s = 1, and the bounds persist for σ → ∞); the compact field holds because ζ has no zero with |t| ≤ 2 and σ > 1/2 (unconditionally) and is holomorphic off s = 1; `inv_bounded_low` holds because 1/ζ extends holomorphically through s = 1 with value 0 and tends to 1 as σ → ∞. `iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s` is genuine at every point of these regions (they exclude s = 1, and |s−1| ≥ 1/4 in the compact field). `inv_bounded_low` excludes s = 1, so the junk value (riemannZeta 1)⁻¹ is not asserted. The structure is true under RH, which is a hypothesis of Theorem 7.2; not vacuous. (The structure itself is an M5b object; checked here as the hypothesis carried by every M6d theorem.)

## B17. `zetaInvReg`, `BZ_bound` (S4DnuBound.lean 92-131)

`zetaInvReg s = (s−1)/zetaReg s`: equals (riemannZeta s)⁻¹ for s ≠ 1 (`zetaInv_of_ne`), is 0 at s = 1, and is holomorphic on Re s > 1/2 only through `zetaReg_ne_zero`, which uses `ZetaRHBounds` (review point 4 confirmed). `BZ_bound` is thm:mollsum at the character modulo 1 with this `Hinv`: ∃ C ≥ 0 (ε, P only) ∀ h, e ≥ 1, y ≥ 2, Re s ≥ 1/2+2ε: |B(s;h;e)| ≤ Cκ(he)(|t|+3)^ε. This is the paper's "Theorem thm:mollsum, which applies to the trivial character by Lemma lem:zetaRH" (lines 1130-1131). HOLDS.

## B18. `lemDnu_bound` (S4DnuBound.lean 313-320)

∃ C ≥ 0 (ε, P only) ∀ θ q, 2 ≤ q^θ → ∀ l, k' ≥ 1 ∀ s, 1/2+2ε ≤ Re s ≤ 3/2, (|t| ≥ 2 ∨ |s−1| ≥ 1/4): ‖D_ν‖ ≤ C·(τ₄(l)κ(lk')³(log 3lk')³)·(|t|+3)^{5ε}, ν = 1, 2, for the closed forms. The region and the bound are lines 1118-1123; the statement holds for all l, k' ≥ 1 (stronger), and on the lemma's domain the closed forms are D_ν (B14). Every point of the region has s ≠ 1, so no junk. Minor point: y ≥ 2 is required also for the ν = 1 clause, which does not involve y; harmless (Documentation point 4).

## B19. `MainNu_eq_Main2` (S4Main2.lean 216-226)

For 0 < σ ≤ 1, T > 0, q prime, y < q and Σ|a(n)|n^{−3/2} < ∞: Main_ν = ((q−1)/q) Σ_{k,l ≤ ⌊y⌋} [kl ≤ ⌊y⌋, k, l squarefree, (k,l) = 1] (b(kl)/(kl))·(μ(k)/φ(k))·Σ_{(m,kq)=1} a(lm)W(m/kq). This is (eq:Main2) (lines 1076-1080); kl ≤ ⌊y⌋ iff kl ≤ y. The hypotheses are satisfiable (a₁, a₂ satisfy `SummableCoef`). HOLDS.

## B20. `calD`, `main2_column_eq_lineInt`, `MainNu_eq_lineInt` (S4RedMellin.lean 33, 91, 185)

* `calD θ P q D s = Σ_{k,l} [kl ≤ ⌊y⌋, squarefree, coprime] b(kl)μ(k)k^{s−1}/(l·φ(k))·D(l, kq, s)` (`pp.parens`: `((((↑(bcoef θ P q (k * l)) * ↑(moebius k)) * (↑k ^ (s - 1))) / (↑l * ↑k.totient)) * (D l (k * q) s))`). This is 𝒟 of lines 1136-1139 (review point 5).
* `main2_column_eq_lineInt`: Σ_{(m,kq)=1} a(lm)W(m/kq) = (2πi)^{−1}∫_{(3/2)} Ŵ(s)(kq)^s D(s;l,kq) ds, plus integrability (so the `lineInt` is a genuine integral, not the junk 0). `MainNu_eq_lineInt`: Main_ν = ((q−1)/q)(2πi)^{−1}∫_{(3/2)} Ŵ(s)q^s𝒟(s) ds, with integrability. `lineInt f c = (2π)^{−1}∫ f(c+it)dt`, which is (2πi)^{−1}∫_{(c)} f(s)ds; the normalisation is kernel-checked in `tests.lean`. Lines 1148-1155.
* Minor point: `Admissible σ T` (c₂ = 600) as in B12(b); the paper's section has the standing assumption "σ admissible for T" (line 749) with its own c₂. Documentation point 2.

## B21. `resCirc` and the line shift (S4Residue.lean 30, 33, 312, 381)

* `resCirc F c r = (2πi)^{−1}∮_{C(c,r)} F` (Mathlib's `circleIntegral`, counterclockwise). Kernel-checked test: `resCirc (fun s => (s−1)⁻¹) 1 r = 1` for r > 0, so the orientation and the (2πi)^{−1} factor are right. For F holomorphic on a punctured disc of radius r₀ > r around c, `resCirc_eq_of_le` shows independence of r, so it is the residue (for a pole of finite order, and indeed for any isolated singularity). Review point 1 confirmed.
* `lineInt_sub_eq_resCirc`: for F holomorphic on a ≤ Re s ≤ b off c, a pole of order ≤ N at c (∃ h holomorphic on a disc with (s−c)^N F = h), integrable on the two lines, horizontal integrals → 0: lineInt F b − lineInt F a = resCirc F c r. Signs: the counterclockwise rectangle boundary is ∫_{(b)} − ∫_{(a)} plus horizontal segments, so the identity has the right sign. The extra hypotheses r < c.re − a, r < b − c.re (record Deviation 7) only restrict; they are satisfiable. HOLDS.

## B22. `reduction_general`, `norm_calD_le`, `sum_kl_le` (S4RedShift.lean 73, 149; S4KLSum.lean 122)

`reduction_general` bounds ‖Main_ν − ((q−1)/q)·resCirc(Ŵq^s𝒟_c)‖ by (2π)^{−1}C_W𝒦q^{1/2+2ε}P̄ C_D S(1/2+2ε)·3∫(1+|y|)^{−(2−5ε)} for any family D_c with the properties of lem:Dnu (equality with the series on Re s > 1 for squarefree l prime to k', holomorphy off 1, pole of order ≤ 5, the bound). `sum_kl_le` gives S ≤ C q^{8δ} uniformly in Y ≤ q. These match lines 1155-1162 (the paper's L³y^{3ε} is replaced by q^{16ε'}, then ε' = ε/32; record Deviation 6). The abstract hypotheses are discharged in `propReduction` by B14, B15, B18. HOLDS.

## B23. `propReduction` (S4Reduction.lean 84-94)

Under `ZetaRHBounds`, 0 < ε ≤ 1/16, P(0) = 0: ∃ C ≥ 0 ∀ σ T θ q [NeZero q], 0 < σ, 0 < T, `Admissible σ T`, q prime, 2 ≤ q^θ < q, ∀ r ∈ (0, 1/2): ‖Main_ν − ((q−1)/q)·resCirc(s ↦ Ŵ(s)q^s𝒟_ν(s), 1, r)‖ ≤ C𝒦q^{1/2+ε}, ν = 1, 2, with 𝒟₁ = `calD θ P q D1c`, 𝒟₂ = `calD θ P q (D2c θ P q)` (`pp.parens` checked).

* 𝒟_ν is built from the closed forms, which are the continuation of the series 𝒟_ν (in calD, l ≤ y < q and (k,l) = 1 give (l, kq) = 1, so B14 applies). Ŵq^s𝒟_ν is holomorphic on 0 < |s−1| < 1/2 (Ŵ is holomorphic on Re s > 0; 𝒟_ν by B15), so `resCirc` at every r ∈ (0, 1/2) is the residue (B21).
* C depends on ε and P only, chosen before σ, T, θ, q, r: this is O_{ε,P}.
* Consumer: `thmPrincipal` (S4Principal.lean 239, 276) applies `propReduction` and supplies 2 ≤ q^θ from q ≥ q₀ (`principal_eventually`, line 169); it compiles.
* Minor points: y ≥ 2 (Deviation 2 of the M6d record, correctly declared) and `Admissible` with c₂ = 600 (not mentioned in the M6d record's "Nothing is weaker than the paper except y ≥ 2", line 173). Documentation points 1, 2.

## B24. prop:Q and the Theorem 7.2 coefficient (S4PropQ.lean 266, 333, 339; Residues.lean 73-123)

* Definitions (review point 9). `Q1 θ P i` = Σ_j p_j j! θ^{−j}[res2(i,j,−3,0) − res2(i,j,−2,−1)], i.e. the iterated residue (w, then x) of Σ_j p_j j!θ^{−j}x^i e^x e^{θw}w^{−j−1}H₁ with H₁ = x^{−3} − x^{−2}w^{−1} (line 1277, 1282-1284), each monomial residue being the coefficient [z^{−1−k}]e^{cz}. `Q2 θ P i` expands −(x+w')(w−x)² = −xw² + 2x²w − x³ − w'w² + 2w'wx − w'x² and 1/(w(w+w')) = Σ_{n≥0}(−1)^n w'^n w^{−n−2} (lines 1279, 1285-1287); `H2res` lists exactly these six monomials times x^{−5}w^{−n−2}w'^n. `pp.numericTypes` shows that the exponent arguments of `res3` are elaborated in ℤ (`((2 : ℤ) - ↑n) - (2 : ℤ)` etc.), so there is no truncated ℕ subtraction. The truncation n ≤ i' is exact (`H2res_eq_zero_of_lt`).
* `Q1_zero_admissible`: Q₁^{(0)} = 1/2 − θ∫P; `Q2_zero`: Q₂^{(0)} = 1/12 − (θ/2)∫P + (3θ/2)∫P² − (θ²/2)(∫P)² − (1/(24θ))∫P'² (`pp.parens` checked; `1 / (24 * θ)`); both for P(0) = 0, P(1) = 1, θ ≠ 0. These are lines 1374-1379.
* `lam_eq_of_Q2`: 1/2 + 3θ∫P² − 2Q₂^{(0)} = λ(θ,P) for admissible P, θ > 0, with `lam` = 1/3 + θ∫P + θ²(∫P)² + (1/(12θ))∫P'² (Defs.lean 139, the formula of line 2075). This is the identity used at lines 2095-2099. Checked by hand.
* Independent check (`q2check.py`, exact rationals, θ = 1/3): the re-implemented `Q2` agrees with the right side of `Q2_zero` for P = x, 3x − 2x², (x + x²)/2, and disagrees for P = 2x + x² (P(1) = 3): 137/1620 against −223/1620. This confirms the M6d record's remark that P(1) = 1 is needed. HOLDS.

## B25. The Taylor step (S4PrincipalTaylor.lean 34-41, 142-151)

`res_taylor`: f holomorphic on the disc |s−1| < 1/2, G holomorphic on the punctured disc with (s−1)⁵G = h holomorphic, 0 < r < 1/2: resCirc(fG) = Σ_{i<5} f^{(i)}(1)/i!·resCirc((s−1)^iG). `res_Whatsum_calD` is the case f = Ŵ, G = q^s𝒟_ν under `ZetaRHBounds`, 0 < σ ≤ 1, T > 0, q ≠ 0. This is lines 1435-1437 (Σ_{i≤4}). `iteratedDeriv i (Whatsum σ T) 1` is the genuine complex derivative (Ŵ is holomorphic on a neighbourhood of 1). HOLDS.

## B26. Axioms

`ax.lean` printed `[propext, Classical.choice, Quot.sound]` for all 48 main theorems listed in the status paragraph (among them `lemLindelof`, `mollsum`, `propAnu`, `propNonprincipal`, `propNonprincipal'`, `column_shift_bound`, `Dser_a1_eq`, `Dser_a2_eq`, `pole_D1c`, `pole_D2c`, `lemDnu_bound`, `BZ_bound`, `MainNu_eq_Main2`, `MainNu_eq_lineInt`, `lineInt_sub_eq_resCirc`, `reduction_general`, `sum_kl_le`, `propReduction`, `Q1_zero_admissible`, `Q2_zero`, `lam_eq_of_Q2`, `res_taylor`, `res_Whatsum_calD`). `LindelofBounds` and `ZetaRHBounds` are `Prop`-valued structures carried as hypotheses, not axioms. HOLDS.

## B27. The records' declared deviations and claims about the paper

M6c record.
* Deviation 1 (all j in `lemLindelof`): true, stronger.
* Deviation 2 (`Hinv`): true, equivalent to the paper by the identity theorem; the stated reason (junk `riemannZeta 1`) is correct.
* Deviation 3 (pole-free proof route): proof only; the statement is the paper's.
* Deviation 4 (y ≥ 2, K ≥ 2 in `propAnu`): K ≥ 2 is no weakening; y ≥ 2 is a weakening that suffices for every consumer.
* Deviation 5 (explicit exponents; d ≤ k): `propNonprincipal'` is the paper's form; d ≤ k holds for d ∣ k.
* Deviations 6, 7: correct.
* "Paper findings: none that are errors" (record line 110): checked against lines 932-1068. The Cauchy-circle argument for the derivative clauses (the circle |z−s| = ε lies in σ ≥ 1/2+ε, and K(|Im z|+3) ≤ 2X), b(me) = μ(e)μ(m)1_{(m,e)=1}P(log(y'/m)/log y), the exponent count X^{2ε}X^εX^εX^ε = X^{5ε}, and the per-k exponent k^{12ε}q^{1/2+7ε} within the paper's k^{12ε}q^{1/2+12ε} are all correct. The two presentation remarks (termwise inequality at line 1061; equality at line 1063) are correct.
* Inaccurate summary sentence: "Nothing is weaker than the paper" (line 56) contradicts Deviation 4 and the added y ≥ 2 in `propNonprincipal`, and omits the inherited c₂ = 600 in `Admissible`. Documentation point 1.

M6d record.
* Deviations 1-8: correct as stated (B21 for Deviation 1; B18, B23 for Deviation 2; B20 for Deviation 3; B14-B15 for Deviation 4; B18 for Deviation 5; B22 for Deviation 6; B21 for Deviation 7).
* "Paper findings: none that are errors" (record line 226): checked against lines 1072-1163 and 1372-1419. The K_n = k' observation, the equivalence (m,q) = 1 iff (n,q) = 1 via l ≤ y < q, the identification of F₁, F₂, B with the Section 4.4 factors at the principal character modulo k', the pole orders 3 and 5, κ(q) ≤ 4 (true: (1 − q^{−1/2})^{−1} ≤ (1 − 2^{−1/2})^{−1} ≈ 3.41), and the P(1) = 1 remark (verified numerically in B24) are correct. The record misses one presentation remark on the paper: line 1115's "F₁ = 0 otherwise" is not the series value for primes p ∣ k' (it is log p there); harmless because (l,k') = 1 (B13). Documentation point 3.
* "Nothing is weaker than the paper except the hypothesis y ≥ 2" (record line 173) omits the inherited c₂ = 600 in `Admissible`. Documentation point 2.

## Documentation points

1. PAPER1-M6c.md line 56, "Nothing is weaker than the paper", is inaccurate: `propAnu` and `propNonprincipal`/`propNonprincipal'` assume 2 ≤ y = q^θ, which prop:Anu and prop:nonprincipal (lines 992-1044) do not; the record's own Deviation 4 says so for `propAnu`. Suggested wording: "Nothing is weaker than the paper except the hypothesis y ≥ 2 (Deviation 4) and the inherited admissibility with c₂ = 600." The weakening affects only q < 2^{1/θ} and every consumer supplies y ≥ 2.
2. Both records describe "σ admissible for T" as the paper's standing assumption. The Lean `Admissible` (WeightTail.lean 304) uses c₂ = 600, which is stronger than the paper's admissibility (paper's c₂ about 29.3), so `column_shift_bound`, `propNonprincipal`, `propNonprincipal'`, `main2_column_eq_lineInt`, `MainNu_eq_lineInt`, `reduction_general` and `propReduction` are weaker than the paper on σ between 1/2400 and the paper's bound. This is inherited from M4 and is documented in WeightTail.lean; the M6c and M6d records should mention it in their deviation lists. Theorem 7.2 lets σ → 0, so its consumer is unaffected.
3. Paper, line 1115: "F₁ = 0 otherwise" is, for primes p ∣ k', not the value of Σ_{(m,k')=1}Λ(mp)m^{−s} (which is log p). It is never used there because (l,k') = 1. A clause "(l₁ ∣ l is prime to k')" or "for l₁ ∣ l" would make the definition self-contained. `F1z` follows the paper, so the Lean side is consistent; the M6d record could list this as a presentation remark.
4. `lemDnu_bound` requires 2 ≤ q^θ also for its ν = 1 clause, which does not depend on θ or q. Harmless; a note in the docstring would avoid the question.
5. M6d record, Deviation 7: the unused hypotheses r < c.re − a, r < b − c.re of `lineInt_sub_eq_resCirc` are a matter of taste; they restrict the theorem but every use satisfies them.

## What was not checked

* Proofs. They are kernel-checked; only statements, definitions and hypotheses were reviewed. A full `lake build` was not run; the scratch files compiled against the pre-built `.lake` of the worktree, which shows the modules load at this commit.
* Definitions from other milestones were read only to interpret the M6c/M6d statements and were not reviewed for fidelity: `Enu`, `MainNu`, `Apsi`, `decompTerm`, `deltaKD`, `column_eq_lineInt`, `Enu_eq_decomp` (M6b); `W`, `What`, `Wsum`, `Whatsum`, `Kcal`, `What_bound`, `differentiableAt_What` (M4); `Admissible` beyond its docstring and definition (M4); `tauJ`, `exists_tauJ_le`, `exists_card_divisors_le`, `lineInt_cpow_mul_Phat` (M5b); `lineIntegral_shift` (M3b). `ZetaRHBounds` was checked for truth (B16) but its full correspondence with every clause of lem:zetaRH belongs to the M5b review.
* The truth of `LindelofBounds` was established by the standard literature argument (B2), not formally.
* Mathlib's `DirichletCharacter.LFunction`, `gaussSum`, `circleIntegral` and `riemannZeta` were taken to mean what their documentation says; only `resCirc` and `lineInt` normalisations were tested.
* The M6e consumer `thmPrincipal` and `ScalingConclusion` were read only to confirm that they can use `propReduction` and `res_Whatsum_calD` as stated; their own fidelity (including the weakened constants of `ScalingConclusion`) was not reviewed. No Lean assembly of Theorem 7.2 consuming `propNonprincipal` exists at this commit; its usability was tested only by the scratch consumer in `tests.lean`.
* Section 4.5 items not formalised in M6d (prop:euler, (eq:D1int), (eq:D2int), lem:scaling, the rest of thm:principal) are outside this review.
