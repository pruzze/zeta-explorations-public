# Statement-fidelity review, group A (paper 1, milestones M6a, M6a completion, M6b)

Status. Reviewer: Claude (Opus subagent), 2026-12-12, hostile statement-fidelity review. Worktree: detached at commit ad8a89d (`WORKLOG: Sections 4 and 5 complete (M5e, M6f)`), lean/ZetaGap/.lake as provided, nothing in the worktree or the main repository modified; scratch files in `review-scratch-A/` next to the worktree. Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (unchanged since 87aa40d, `git diff --stat 87aa40d ad8a89d` empty), read at lines 55-120, 170-400, 470-540, 740-1072 and 2060-2116. Records read: `PAPER1-M6a.md`, `PAPER1-M6a-completion.md`, `PAPER1-M6b.md`. Lean files read (statements, definitions, docstrings, and proofs where a statement's meaning depended on them): S4FunctionalEq, S4Exact, S4ExactSum, S4Coef, S4CoefSums, S4CoefTail, S4Eprime, S4BC, S4Split, S4GaussInduced, S4Delta, S4Decomp, S4ColumnMellin (13 files, 3,911 lines, 173 theorem declarations), plus the upstream definitions they rest on (`Xbar`, `kappa` in ContourDefs; `lineInt`, `I1`, `I2`, `ContourIdentityProp` in ContourStatement; `G2` in ContourIdentity; `bcoef`, `M`, `ylen`, `nonprincipal`, `Lq`, `sigma` in Defs; `V`, `W`, `What`, `Wsum`, `norm_V_le_half`, `norm_V_le_three_halves` in KernelDefs; `W_eq_lineInt` in KernelInversion; `Admissible` in WeightTail; `cTwo` in WeightBounds; `e`, `e_mul_inv_eq`, `sum_gaussSum_mul` in CharacterSums) and the consumers' use of them (S4Nonprincipal, S4Principal, S4ScalingFinal, grep). No file with "HOSTILE" in its name was read. Run (all with `lake env lean <file>` from lean/ZetaGap, PATH with ~/.elan/bin): (1) `Axioms.lean`: `#print axioms` for all 173 theorem names grepped from the 13 files; (2) `Parens.lean`: `#print` of 16 definitions and `#check` of 18 main statements with `pp.parens`, `pp.coercions`, `pp.funBinderTypes`; (3) `Consumer.lean`: seven consumer/vacuity tests (below), all compile without errors; (4) `Misc.lean`: `theorem11_of_moments` signature and axioms, periodicity of `e`, `muPhi k 0 = 1`. `lake build` was not re-run (the scratch files elaborate against the existing build).

## Verdicts

| # | Item (paper lines; Lean file:line) | Verdict |
| --- | --- | --- |
| 1 | (eq:X) Gauss-sum form: `Gammaℝ_div_Gammaℝ_one_sub`, `Gammaℝ_add_one_div_Gammaℝ_two_sub`, `Xbar_eq_gauss` (185-188; S4FunctionalEq:60,116,201) | HOLDS |
| 2 | Definitions `Aser`, `Iexact`, `SummableCoef` (778-782; S4Exact:42,46,51) | HOLDS |
| 3 | `Gkn_eq`, `Iexact_eq`: the identity of 796-798 and I(χ) as a double series (799-801; S4Exact:99,335) | HOLDS |
| 4 | `kbar`, `exact_formula` = Proposition prop:exact (778-803; S4ExactSum:30,257) | HOLDS |
| 5 | Definitions `a1`, `a2`, `bArith`, `tau3`, `Pbound` (379, 821; S4Coef:27-45) | HOLDS |
| 6 | Lemma lem:coef, pointwise: `abs_a1_le`, `a1_le`, `abs_a2_le`, `abs_bcoef_le` (821, 827-828; S4Coef:100,146,189) | HOLDS |
| 7 | Lemma lem:coef, n ≤ x: `sum_weighted_le`, `sum_abs_a1_rpow_le`, `sum_abs_a2_rpow_le` (822; S4CoefSums:169,233,241) | HOLDS |
| 8 | Lemma lem:coef, tail: `tsum_tail_le`, `tsum_tail_a1_le`, `tsum_tail_a2_le`, `summable_abs_mul_rpow`, `summable_abs_a1_rpow`, `summable_abs_a2_rpow` (823; S4CoefTail:242-310) | HOLDS |
| 9 | `Eprime` (definition) and `exact_formula_Eprime` (787-788, 810; S4Eprime:35,42) | HOLDS |
| 10 | Proposition prop:Eprime: `Eprime_le`, `Eprime_a1_le`, `Eprime_a2_le`, with `norm_inner_tsum_le`, `log_X_le` (833-845; S4Eprime:279,360,378,448,460) | HOLDS WITH MINOR POINTS |
| 11 | `summable_norm_Eprime_term`, `summableCoef_a1`, `summableCoef_a2` (805, 838; S4Eprime:55,59,254) | HOLDS |
| 12 | Lemma lem:B: `lemB_of_not_dvd`, `lemB_of_dvd`, `lemB` (753-767; S4BC:74,96,109) | HOLDS |
| 13 | Lemma lem:C: `lemC` (769-776; S4BC:130) | HOLDS |
| 14 | Bridges `star_dirichletCharacter_eq_inv`, `star_dirichletCharacter_apply`, `stdAddChar_mul_inv_eq_e` (S4BC:40,45,51) | HOLDS |
| 15 | A₁ = (L'/L)L', A₂ = (L'/L)L'²M: `Aser_a1_eq`, `Aser_a2_eq` (379-382; S4Split:88,135) | HOLDS |
| 16 | I = I_ν: `Iexact_a1_eq_I1`, `Iexact_a2_eq_I2` (805; S4Split:159,169) | HOLDS |
| 17 | χ ↦ χ̄ permutes: `sum_nonprincipal_inv`, `sum_I1_inv` (805-806; S4Split:181,195) | HOLDS |
| 18 | `Kn`, `muPhi`, `norm_muPhi_le`, `MainNu`, `Enu`, `firstLine`, `Enu_eq_rest` (811-816; S4Split:202-325) | HOLDS |
| 19 | (eq:split): `split_general`, `split_one`, `split_two` (807-810; S4Split:325,336,347) | HOLDS |
| 20 | Character-sum helpers: `ramanujan_one`, `gaussSum_changeLevel`, `gaussSum_changeLevel'`, `sum_char_mul_gaussSum_inv`, `primSum`, `sum_by_conductor` (S4GaussInduced:60-325) | HOLDS |
| 21 | δ and τ(ψ̄): `deltaKD`, `gaussSum_inv_eq_sum_e` (852-856; S4Delta:43,371) | HOLDS |
| 22 | (eq:pointwise): `pwTerm`, `dsum_eq`, `lemDelta_pointwise`, `_plus`, `_minus` (858-865; S4Delta:57,152,170,305,314) | HOLDS |
| 23 | (eq:delta) and its equality case: `norm_deltaKD_le`, `norm_deltaKD_eq` (866-868, 904-905; S4Delta:322,342) | HOLDS |
| 24 | (eq:decomp): `decompTerm`, `decomp` (908-919; S4Decomp:60,126) | HOLDS |
| 25 | E_ν through (eq:decomp): `Enu_eq_decomp` (920-922; S4Decomp:193) | HOLDS |
| 26 | A_ν(s,ψ,d) and the splitting q ∣ N: `Apsi`, `coprime_part_eq` (995, 1048; S4ColumnMellin:34,77) | HOLDS WITH MINOR POINTS |
| 27 | First display of prop:nonprincipal: `column_eq_lineInt`, `integrable_column_integrand` (1047-1054; S4ColumnMellin:281,291) | HOLDS WITH MINOR POINTS |
| 28 | The hypothesis predicate `Admissible` as used by items 10, 11, 27 (Definition 2.2, 240-242; line 749; WeightTail:304) | HOLDS WITH MINOR POINTS |
| 29 | `#print axioms` on all 173 theorems of the 13 files | HOLDS |
| 30 | The records' "no paper error" claims and remarks on the paper | HOLDS WITH MINOR POINTS |
| 31 | The records' declared deviations and "nothing is weaker than the paper" | HOLDS WITH MINOR POINTS |

No FAIL. No rule violation found (no `sorry`, no `axiom`, no hypothesis structure in these files; every kernel dependency is standard). The minor points are documentation only; they are collected under "Documentation points".

## 1. (eq:X) in Gauss-sum form

Paper 185-188: X(1−s,χ̄) = τ(χ̄) q^{s−1}(2π)^{−s}Γ(s)(e^{−πis/2} + χ(−1)e^{πis/2}). `Xbar_eq_gauss` (S4FunctionalEq:201) states, for every χ and Re s > 0, `Xbar χ s = gaussSum χ⁻¹ stdAddChar * q^(s−1) * exp(−s log 2π) * Γ(s) * (exp(−(πIs)/2) + χ(−1) exp(πIs/2))` (checked with pp.parens). τ(χ̄) = Σ_a χ⁻¹(a) e(a/q) is the paper's; (2π)^{−s} = exp(−s log 2π) is correct for the principal branch. I rederived both cases: κ = 0 gives 2cos(πs/2) = e^{−iπs/2} + e^{iπs/2}; κ = 1 gives 2 sin(πs/2)/i = e^{−iπs/2} − e^{iπs/2}, matching χ(−1) = −1. Junk: on Re s > 0, Γ(s) has no pole; at s = 1+κ+2m, Gammaℝ(1−s+κ) is Mathlib's junk 0 and `x/0 = 0`, but the true value of X(1−s,χ̄) there is also 0 (1/Γ is entire with zeros at the poles), and the right side vanishes by cos/sin; so the identity does not hold only through junk. The consumer (S4Exact) uses it on Re s = 3/2. HOLDS.

## 2. `Aser`, `Iexact`, `SummableCoef`

`Aser a χ s = Σ' n, a n * χ n * n^(−s)`: the n = 0 term is 0 (0^(−s) = 0 for s ≠ 0, and χ(0) = 0 for q > 1). `Iexact` = `lineInt (Xbar χ s * Aser a χ s * M θ P q χ⁻¹ (1−s) * wtilde σ T s) (3/2)`, and `lineInt f c = (2π)⁻¹ ∫ f(c+it) dt` = (2πi)⁻¹ ∫_{(c)} f ds with upward orientation (ds = i dt). M(1−s,χ̄) = `M θ P q χ⁻¹ (1−s)`. `SummableCoef a` = Summable (‖a n‖ n^{−3/2}) is the paper's hypothesis (line 779). The integral is not a junk value: `Iexact_eq` evaluates it through `integral_tsum_of_summable_integral_norm` with integrable rows. HOLDS.

## 3. `Gkn_eq`, `Iexact_eq`

`Gkn_eq` (S4Exact:99) is the identity of 796-798 for n, k ≥ 1 and Re s > 0, with k^{s−1} written `(k:ℂ)^(−(1−s))`; I checked the arithmetic τ q^{s−1}(2π)^{−s} n^{−s} k^{s−1} = (τ/(qk))(2πn/(kq))^{−s}. `Iexact_eq` (S4Exact:335) gives I(χ) = Σ_{k∈[1,⌊y⌋]} Σ'_n (τ(χ̄)/(qk)) b(k)χ̄(k) a(n)χ(n)[V_+ + χ(−1)V_−](n/kq), the formula of line 800, under q prime, 0 < σ ≤ 1, T > 0, SummableCoef a (no admissibility, which is stronger than the paper's section-wide assumption). Every `tsum` here is summable (`hcol` in the proof). HOLDS.

## 4. `exact_formula` (Proposition prop:exact)

pp.parens output (Parens.lean) of S4ExactSum:257:

Σ_{χ∈nonprincipal q} Iexact … a = ((q−1)/q)·Σ_{k∈Icc 1 ⌊y⌋} (b(k)/k)·Σ'_n [n.Coprime q] a n·(e((−(n·qb k))/k)·W σ T 1 (n/(k·q)) + e((n·qb k)/k)·W σ T (−1) (n/(k·q))) + (1/q)·Σ_k (b(k)/k)·Σ'_n [n.Coprime q] a n·(V σ T 1 (n/(kq)) + V σ T (−1) (n/(kq))),

with n/(kq) a real division `↑n / (↑k * ↑q)`, k over [1, ⌊y⌋] (the paper's k ≤ y), (n,q) = 1 as `Nat.Coprime n q` (excludes n = 0 for q prime), and q̄ any `qb k` with q·qb k ≡ 1 (mod k) for every k in range. Hypotheses: q prime, 0 < σ ≤ 1, T > 0, y < q, SummableCoef a: the paper's, without admissibility. Both n-series are summable (`summable_W_column`, `summable_V_column`, S4ExactSum:156,193), so neither side is a junk 0. I rederived the formula from Lemmas lem:B, lem:C (signs of e(∓n q̄/k) against W_±, and the "+1" terms giving the V line). The qb hypothesis is satisfiable: Consumer.lean `exists_qb` proves ∃ qb for q prime and y < q. HOLDS.

## 5. `a1`, `a2`, `bArith`, `tau3`, `Pbound`

`a1 = vonMangoldt * log`, `a2 θ P q = −(((vonMangoldt * log) * log) * bArith θ P q)` in `ArithmeticFunction ℝ` (Dirichlet convolution; associativity is immaterial): the paper's a₁ = Λ*log, a₂ = −Λ*log*log*b (line 379). `bArith` is `bcoef` (b(0) = 0 since μ(0) = 0). `tau3 n = Σ_{d∣n} τ(d)` = (1*1*1)(n). `Pbound P = Σ_i |coeff_i P|` bounds |P| on [0,1] (`abs_eval_le_Pbound`). HOLDS.

## 6. Lemma lem:coef, pointwise

`abs_a1_le : |a1 n| ≤ (log n)^2` is the paper's |a₁(n)| ≤ log²n exactly; `abs_a2_le : |a2 θ P q n| ≤ Pbound P · τ₃(n) · (log n)^3` replaces ≪_P by the explicit B_P, uniform in θ, q (stronger). `abs_bcoef_le` holds for every n (the argument of P is in [0,1] when 1 ≤ n ≤ y, and b = 0 otherwise). HOLDS.

## 7. Lemma lem:coef, n ≤ x

`sum_weighted_le`: for any c with |c(n)| ≤ B τ₃(n) log³n and real x ≥ 3, Σ_{n∈[1,⌊x⌋]} |c(n)| n^{−1/2} ≤ 8B√x (log x)^5. Specialised to a₁ (B = 1 via `log_sq_le_tau3_mul`, valid since τ₃(n) ≥ 3 and log n ≥ log 2 for n ≥ 2) and a₂ (B = B_P). Explicit constants in place of ≪_P. HOLDS.

## 8. Lemma lem:coef, tail

`tsum_tail_le`: Σ'_n [x < n] |c(n)| n^{−3/2} ≤ tailK · B · x^{−1/2} (log x)^5 for x ≥ 3. The family is non-negative; a non-summable family would make the `tsum` a junk 0 and the bound trivially true, but summability is proved separately (`summable_abs_mul_rpow`, S4CoefTail:250, for the whole series, hence for the tail), and the proof goes through `tsum_le_of_sum_le'` on all finite partial sums, which is the genuine bound. The consumers (S4Eprime's `summable_Emaj`) use the summability theorem. tailK is absolute. HOLDS.

## 9. `Eprime`, `exact_formula_Eprime`

`Eprime θ P q σ T a = (1/q)·Σ_{k∈[1,⌊y⌋]} (b(k)/k)·Σ'_n [n.Coprime q] a n·(V_+(n/(kq)) + V_−(n/(kq)))` (pp.parens confirmed), the second line of prop:exact (787-788), and `exact_formula_Eprime` is `exact_formula` term-for-term (definitional fold). The inner series is absolutely summable for k ≥ 1 (item 11), so `Eprime` is not a junk value. HOLDS.

## 10. Proposition prop:Eprime

Paper 833-835: if T ≤ q and y < q then |E'_ν| ≪_P e^{1/σ²} y (1+T)^{3/2} L^5, under the section's standing assumption (σ admissible, line 749). `Eprime_le` (S4Eprime:378): for q ≥ 3 prime, 0 < σ, 0 < T, `Admissible σ T`, T ≤ q, y < q and any a with ‖a(n)‖ ≤ B τ₃(n) log³n, ‖Eprime‖ ≤ EC · B_P · B · e^{1/σ²} · y · (1+T)^{3/2} · (log q)^5; `Eprime_a1_le` (B = 1) and `Eprime_a2_le` (B = B_P) are the paper's ν = 1, 2. EC = 4^5 · EC0, EC0 = 24/π + 2·VC2·tailK·(2π)^{−3/2}, all absolute; B_P depends only on P. So the implied constant depends only on P, as the paper says, and is uniform in θ, q, σ, T. I rechecked the proof's arithmetic against lines 837-844: T(kq)^{1/2}X^{1/2} = T(1+T)^{1/2}kq; e^{1/σ²}T(1+T)(kq)^{3/2}X^{−1/2} = e^{1/σ²}T(1+T)^{1/2}kq; X = kq(1+T) ≤ q·q·2q ≤ q^4 for k < q, T ≤ q, q ≥ 2 (`log_X_le`). Consumer test 6 (Consumer.lean) applies both bounds at σ = `sigma q` and combines them into the additive error the Theorem 7.2 assembly uses (line 2108). Minor points: (a) `Admissible` is stronger than the paper's admissibility (item 28), so on σ ∈ (1/2400, about 1/117] the Lean statement is weaker than the paper's; the consumer (σ = ω L^{−1/2} → 0) is unaffected; (b) the general form's hypothesis ‖a(n)‖ ≤ Bτ₃(n)log³n at n = 0, 1 (Real.log 0 = Real.log 1 = 0) forces a(0) = a(1) = 0; a₁, a₂ satisfy it, and the a₁/a₂ corollaries are proved, so this is a documentation point. HOLDS WITH MINOR POINTS.

## 11. `summable_norm_Eprime_term`, `summableCoef_a1`, `summableCoef_a2`

`summableCoef_a1 : SummableCoef (fun n => ((a1 n : ℝ) : ℂ))` and the a₂ version are the hypothesis of prop:exact for a = a_ν (line 805), from `summable_abs_a1_rpow`, `summable_abs_a2_rpow`. `summable_norm_Eprime_term` gives absolute convergence of the inner series of E' for k ≥ 1 (assuming `Admissible`; item 28). HOLDS.

## 12. Lemma lem:B

`lemB` (S4BC:109, pp.parens checked): for q prime, integers n, k, k̄ with q ∤ k and k k̄ ≡ 1 (mod q): if q ∤ n, Σ_{χ≠χ₀} τ(χ̄)χ(n)χ̄(k) = (q−1)e(n k̄/q) + 1 and Σ_{χ≠χ₀} τ(χ̄)χ(n)χ̄(k)χ(−1) = (q−1)e(−n k̄/q) + 1; if q ∣ n, both vanish. χ̄ = `star χ` (pointwise conjugate, `star_dirichletCharacter_apply` is `rfl`), τ(χ̄) = `gaussSum (star χ) stdAddChar` = Σ_a χ̄(a)e(a/q), χ(n) = χ at the residue of n. I rederived the identity: the full character sum is (q−1)e(n k̄/q) (only a ≡ n k̄ survives) and τ(χ₀) = −1 gives the "+1"; with χ(−1) the surviving a is −n k̄. Exactly the paper's statement, q prime being the standing assumption (line 66). HOLDS.

## 13. Lemma lem:C

`lemC` (S4BC:130): q prime, k ≥ 1, (k,q) = 1, k k̄ ≡ 1 (mod q), q q̄ ≡ 1 (mod k), any integer n: e(n k̄/q) = e(−n q̄/k)·e(n/(kq)). The identity is true for every integer n (n(k k̄ + q q̄ − 1)/(kq) is an integer). The explicit hypothesis on k̄ is the paper's implicit k̄ of Lemma lem:B. HOLDS.

## 14. Bridges

`star χ = χ⁻¹` (Mathlib `MulChar.star_eq_inv`), `(star χ) a = conj (χ a)`, and `stdAddChar(sgn·n·k⁻¹) = e(sgn·n·k̄/q)` for q ∤ k, k k̄ ≡ 1 (mod q). Correct, and they make the paper's χ̄ (conjugation) interchangeable with the inverse character used in S4Exact/S4ExactSum/S4Split. HOLDS.

## 15. A₁ = (L'/L)L', A₂ = (L'/L)L'²M

`Aser_a1_eq`, `Aser_a2_eq`: for every χ modulo q and Re s > 1, Σ a₁(n)χ(n)n^{−s} = logDeriv L(·,χ)(s) · L'(s,χ) and Σ a₂(n)χ(n)n^{−s} = logDeriv L · (L')² · M(s,χ). Sign check: Σ Λχ n^{−s} = −L'/L, Σ χ log n n^{−s} = −L', so a₁ ↦ (−L'/L)(−L') and a₂ = −Λ*log*log*b ↦ −(−L'/L)(−L')(−L')M = (L'/L)L'²M. `logDeriv` is evaluated at Re s > 1, where L ≠ 0, so no junk. HOLDS.

## 16. I = I_ν

`Iexact_a1_eq_I1` and `Iexact_a2_eq_I2` are equalities for all θ, P, χ, σ, T, by pointwise equality of the integrands on Re s = 3/2 (Re s = 3/2 > 1, item 15). `I1`'s integrand is X(1−s,χ̄)(L'/L)(s,χ)L'(s,χ)M(1−s,χ̄)w̃(s) and `G2` is X(1−s,χ̄)(L'/L)L'²M(s,χ)M(1−s,χ̄)w̃(s), the paper's I₁, I₂ (lines 385-386). The equality is not between two junk values: `Iexact_eq` (item 3) evaluates `Iexact` as a genuine integral. HOLDS.

## 17. χ ↦ χ̄

`sum_nonprincipal_inv` (any f) and `sum_I1_inv : Σ_{χ≠χ₀} I1(χ⁻¹) = Σ_{χ≠χ₀} I1(χ)`. Exactly line 805-806. HOLDS.

## 18. Main_ν, E_ν

`Kn k n = k / gcd(n,k)` (exact Nat division), `muPhi k n = μ(K_n)/φ(K_n)` with φ(K_n) ≥ 1 for k ≥ 1 (`Kn_pos`), `norm_muPhi_le : ‖muPhi‖ ≤ 1`. `MainNu` is ((q−1)/q) Σ_{k≤y} (b(k)/k) Σ'_{(n,q)=1} a(n)·muPhi k n·Wsum(n/kq) with Wsum = W_+ + W_− (line 499): the paper's (eq:Main) for general a. `Enu` is the first line with muPhi subtracted from e(∓n q̄/k) inside the n-sum; `Enu_eq_rest` (S4Split:289) proves firstLine = MainNu + Enu under q prime, 0 < σ ≤ 1, T > 0, SummableCoef a, with all three n-series summable (`summable_column`). So `Enu` is the paper's "rest of the first line" (816). HOLDS.

## 19. (eq:split)

`split_general`: Σ_{χ≠χ₀} Iexact(a) = MainNu a + Enu a qb + Eprime a, under the hypotheses of prop:exact. `split_one`: Σ_{χ≠χ₀} I1(χ⁻¹) = Main₁ + E₁ + E'₁; `split_two`: Σ_{χ≠χ₀} I2(χ) = Main₂ + E₂ + E'₂, a_ν cast to ℂ. Consumer tests (Consumer.lean): test 1, `(fun n => ((a1 n : ℝ) : ℂ)) = cplxAF a1` and the a₂ analogue are `rfl`, so the records' form matches the `cplxAF` form used by S4Principal, S4ScalingFinal, S4Nonprincipal; test 4, from `ContourIdentityProp` (Proposition 2.4 as stated in ContourStatement, with I₁(χ̄) = `I1 θ P q χ⁻¹ σ T`) and `split_one`, the step "sum Proposition 2.4 over χ and use (eq:split)" of Theorem 7.2 (line 2090), Σ S₁ = Σ R₁ − (Main₁ + E₁ + E'₁), compiles; test 5, Σ 2 Re I₂(χ) = 2 Re(Main₂ + E₂ + E'₂) (line 2091), compiles. HOLDS.

## 20. Character-sum helpers (S4GaussInduced)

These carry the proof of Lemma lem:delta in place of the [CGG] citation. Statements: `ramanujan_one` Σ_{y∈(ℤ/M)ˣ} e(y/M) = μ(M); `gaussSum_changeLevel` τ(χ) = μ(M)ψ(M)τ(ψ) for χ mod KM induced by ψ mod K, (K,M) = 1; `sum_char_mul_gaussSum_inv` Σ_χ χ(a)τ(χ̄) = φ(N)e(a/N) for a a unit; `sum_by_conductor` Σ_χ F(χ) = Σ_{K∣N} Σ_{ψ mod K, cond ψ = K} F(ψ induced to N). All are standard and correctly stated; "primitive modulo K" is `ψ.conductor = K` (Mathlib's `IsPrimitive`; the level-1 character has conductor 1). HOLDS.

## 21. δ and τ(ψ̄)

`deltaKD K k d ψ = if d ∣ k/K then ψ(−1)·μ(k/(dK))·ψ⁻¹(k/(dK))·d/φ(k) else 0` (pp.parens: ((((ψ(−1)·μ)·ψ⁻¹(·))·d)/φ(k))), the paper's δ (853-856) with ψ̄ = ψ⁻¹. The Nat divisions k/K, k/(dK) are exact wherever the paper uses δ (K ∣ k, d ∣ k/K). `gaussSum_inv_eq_sum_e`: τ(ψ̄) = Σ_{a<K} ψ̄(a)e(a/K) with M1's `e`, the paper's definition (852). HOLDS.

## 22. (eq:pointwise)

`lemDelta_pointwise` (S4Delta:170): k ≥ 1 squarefree, any integers qq, q̄ with qq·q̄ ≡ 1 (mod k), ε ∈ {1, −1}, every n ∈ ℕ: e(−(ε n q̄)/k) − muPhi k n = Σ_{K∣k, K>1} pwTerm k qq ε n K, with pwTerm = Σ_{ψ mod K, cond ψ = K} τ(ψ̄)·ψ̄(ε·qq)·Σ_{d∣(n,k)} δ(K,k,d,ψ)ψ(n/d). Signs: ε = 1 gives e(−n q̄/k) and ψ̄(q), ε = −1 gives e(n q̄/k) and ψ̄(−q): the paper's upper and lower signs. n/d is exact (d ∣ (n,k)). The hypothesis (k,q) = 1 of the paper is implied by qq·q̄ ≡ 1 (mod k), and n = 0 is allowed (both sides are 0: Misc.lean checks muPhi k 0 = 1, and ψ(0) = 0 for K > 1), so the statement is at least the paper's. `_plus`, `_minus` are the two signs in the syntactic form of `Enu`. `dsum_eq` is the computation of lines 891-903 in the other direction. No citation enters. HOLDS.

## 23. (eq:delta)

`norm_deltaKD_le`: ‖δ(K,k,d,ψ)‖ ≤ gcd(d, k/K)/φ(k) with no hypothesis (for d ∣ k/K the gcd is d and |ψ(−1)μψ̄| ≤ 1; otherwise δ = 0); `norm_deltaKD_eq`: equality for k ≥ 1 squarefree, K ∣ k, d ∣ k/K (lines 904-905; needs ψ̄(k/dK) of modulus 1, i.e. (k/dK, K) = 1, which squarefreeness gives). At k = 0 the bound is 0 ≤ 0 by φ(0) = 0 and division by 0, outside the paper's domain and harmless. HOLDS.

## 24. (eq:decomp)

`decomp` (S4Decomp:126), pp.parens checked: for q prime, SummableCoef a, k ≥ 1 squarefree, (k,q) = 1, q·q̄ ≡ 1 (mod k), ε = ±1, 0 < σ ≤ 1, T > 0: Σ'_n [(n,q)=1] a(n)·((e(−(εnq̄)/k) − muPhi k n)·W_ε(n/kq)) = Σ_{K∣k,K>1} decompTerm, where decompTerm = Σ_{ψ primitive mod K} τ(ψ̄)ψ̄(εq)·Σ_{d∣k} δ(K,k,d,ψ)·Σ'_N [(N,q)=1] a(dN)ψ(N)W_ε(↑(dN)/(↑k↑q)) (the argument is a real division of the cast of dN, confirmed with pp.coercions). This is the paper's right side (916-918) for general a; for a_ν the hypothesis is `summableCoef_a1/2`. The N-series are summable (`summable_decompH`), the left series by `summable_column_one`. HOLDS.

## 25. `Enu_eq_decomp`

Enu = ((q−1)/q) Σ_{k≤y} (b(k)/k)·[k squarefree]·(Σ_K decompTerm(ε=1) + Σ_K decompTerm(ε=−1)), under prop:exact's hypotheses. The paper's sentence (920-922) sums over squarefree k implicitly (b(k) = 0 otherwise, which the proof shows); (k,q) = 1 follows from k ≤ y < q. Consumed by S4Nonprincipal (`norm_Enu_le_of_columns`). HOLDS.

## 26. `Apsi`, `coprime_part_eq`

`Apsi a ψ d s = Σ'_m [m ≠ 0] a(dm)ψ(m)m^{−s}`: the paper's A_ν(s,ψ,d) = Σ_{m≥1} a_ν(md)ψ(m)m^{−s} (995) for general a, as a series. `coprime_part_eq`: on Re s = 3/2, for q prime, d ≥ 1, any ψ: Σ'_{(N,q)=1} a(dN)ψ(N)N^{−s} = A(s,ψ,d) − ψ(q)q^{−s}A(s,ψ,dq) (line 1048); both series are summable there (`summable_Apsi_term`). Minor point: `Apsi` is a `tsum` and so equals Lean's junk 0 wherever its series is not summable (in general for Re s ≤ 1); it is not the holomorphic continuation of prop:Anu. Consumers must, and do, pass to a separate continuation (S4Nonprincipal uses `A1cont`). The docstring does not say this. HOLDS WITH MINOR POINTS.

## 27. `column_eq_lineInt`, `integrable_column_integrand`

`column_eq_lineInt` (S4ColumnMellin:281): for 0 < σ, 0 < T, `Admissible σ T`, q prime, SummableCoef a, k, d ≥ 1, any ψ modulo any K, |ε| = 1: Σ'_N [(N,q)=1] a(dN)ψ(N)W_ε(↑(dN)/(↑k↑q)) = lineInt(Ŵ_ε(s)·((kq/d : ℝ) : ℂ)^s·(A(s,ψ,d) − ψ(q)q^{−s}A(s,ψ,dq))) at 3/2 (pp.parens checked; (kq/d)^s is a cpow of a positive real). This is the paper's display (1050-1054) in greater generality (no primitivity, squarefreeness or d ∣ k). The integrand is integrable (`integrable_column_integrand`), so `lineInt` is not junk, and Ŵ = Mathlib `mellin` of W, integrable on Re z > 0 by M4's results. Consumer test 7 instantiates it at a = a₁ (`cplxAF a1`) with ε ∈ {±1} coerced from ℤ, which is the exact shape of the N-column inside `decompTerm`. Minor point: the hypothesis is Lean's `Admissible` (item 28), inherited from M4d's `W_eq_lineInt`; the record calls it "the section's standing assumption", which it is only up to the c₂ = 600 strengthening. HOLDS WITH MINOR POINTS.

## 28. `Admissible`

The only hypothesis predicate in these milestones (there are no hypothesis structures in the 13 files; `ZetaRHBounds`, `LindelofBounds` are not used here). `Admissible σ T := σ ≤ 1/2 ∧ σ ≤ 1/(4·cTwo) ∧ σ ≤ 2T/5 ∧ (1+T)^4 e^{−1/(2σ²)} ≤ 1` with `cTwo = 600` (WeightBounds:35). The paper's c₂ = sup_{σ'≤1} σ'^{−1}∫G_{σ'}(v)[(1+2|v|+4v²)²−1]dv = 4/√π + 6 + 16/√π + 12 ≈ 29.28 (I computed it from Γ-moments: E|v|^j = σ^jΓ((j+1)/2)/√π). So Lean's predicate is strictly stronger than the paper's admissibility (σ ≤ 1/2400 instead of about 1/117.1), which the docstring of `Admissible` says. It is a true, satisfiable condition: Consumer test 3 proves `Admissible (1/10000) 1`; at the standing σ = ω L^{−1/2} → 0 with T_0 ≤ T ≤ L^A it holds for q ≥ q_0(A, T_0), which is the only regime the Theorem 7.2 assembly uses. Not vacuous. The effect is that items 10, 11, 27 are weaker than the paper on σ ∈ (1/2400, ≈1/117], a range the consumer never enters. HOLDS WITH MINOR POINTS (documentation: item 31).

## 29. Axioms

`#print axioms` on all 173 theorem names of the 13 files (Axioms.lean, output `ax_out.txt`): 172 print `[propext, Classical.choice, Quot.sound]`, `Kn_pos` prints `[propext, Quot.sound]` (a subset). No `sorryAx`, so no `sorry` anywhere in the dependency closure. This includes the two `Gammaℝ_…` names that the M6a partial record could not resolve (they resolve as `ZetaGap.Paper1.Gammaℝ_div_Gammaℝ_one_sub` and `ZetaGap.Paper1.Gammaℝ_add_one_div_Gammaℝ_two_sub`). `theorem11_of_moments : MomentsInput → Theorem11`, axioms standard (Misc.lean): the trust boundary is as the records say. HOLDS.

## 30. The records' remarks on the paper

Checked against the TeX:
* M6a-completion, "Paper findings: none": lines 833-845 rechecked (item 10); the two displayed equalities of 840 and 842-843 are correct; log X ≤ 4L holds for k < q, T ≤ q, q ≥ 2. Correct.
* Deviation 4 / remark that the n ≤ X terms lack e^{1/σ²} and the final bound absorbs them through e^{1/σ²} ≥ 1 without saying so (843-844): correct; a presentation remark, not an error.
* "Lemma lem:C does not say what n is and relies on the k̄ of Lemma lem:B": correct (769-772); presentation.
* M6b, "Paper findings: none": lines 805-816 (I = I_ν holds for every χ by the Dirichlet-series identity on Re s = 3/2), 849-906 (signs ψ̄(±q), e(∓n q̄/k) agree: kernel-confirmed by `lemDelta_pointwise`; the K = 1 term Σ_{d∣g} μ(k/d)d/φ(k) = μ(k/g)φ(g)/φ(k) = μ(K_n)/φ(K_n) for squarefree k: I rederived it with μ(k/d) = μ(g/d)μ(k'), Σ_{d∣g}μ(g/d)d = φ(g), φ(k) = φ(g)φ(k')), 908-922 ((k,q) = 1 from k ≤ y < q; (n,q) = 1 iff (N,q) = 1 for n = dN, d ∣ k), 1047-1054 (the split N = qM gives ψ(q)q^{−s}A(s,ψ,dq)): all correct.
* "Lemma lem:delta's hypothesis (k,q) = 1 is implied by q q̄ ≡ 1 (mod k)" and "(eq:pointwise) also holds for n = 0": both correct.
* I found no error in lines 753-922, 995 or 1047-1054 beyond these presentation remarks.
Minor point: line references off by one. "With a = a_ν in Proposition prop:exact, I = I_ν" is line 805 of the TeX, not 806 as in PAPER1-M6a-completion.md (statement table row for `summableCoef_a1/2`, and "What M6b needs next"), S4Eprime.lean:53, S4Split.lean:155,157,167; "χ ↦ χ̄ permutes" is 805-806, not 806-807 (S4Split.lean:179,194). The M6b record's own table has 805 and 805-806 correctly. HOLDS WITH MINOR POINTS.

## 31. The declared deviations

M6a-completion deviations 1-4 and M6b deviations 1-7 each checked: (1) χ̄ as `star χ` in S4BC vs χ⁻¹ elsewhere, bridged, interchangeable: true; (2) explicit k̄ in lem:C: the paper's implicit condition, true; (3) explicit constants EC·B_P·B_ν instead of ≪_P, general coefficient, explicit q ≥ 3: no weaker, true; (4) remark, true (item 30). M6b: ψ̄ = ψ⁻¹ and primitive = `conductor = K`: equal to Mathlib's `IsPrimitive`, true; ε ∈ {±1} with W_+ = `W σ T 1`, W_− = `W σ T (−1)`: true; E_ν defined in decomp form and proved equal to the rest: true; `lemDelta_pointwise` stronger: true; `Apsi` with a(dm), m = 0 excluded: harmless (multiplication commutes; the m = 0 term is absent from the paper's sum); `column_eq_lineInt` assumes admissibility: true, but see below; `Kn_pos` axioms subset: true. The records' blanket claims "No statement is weaker than the paper's" (M6a-completion, after the statement table) and "Nothing is weaker than the paper" (M6b) are not literally true for the statements carrying `Admissible σ T` (`Eprime_le`, `Eprime_a1_le`, `Eprime_a2_le`, `summable_norm_Eprime_term`, `norm_inner_tsum_le`, `norm_V_half_at`, `norm_V_three_halves_at`, `column_eq_lineInt`, `integrable_column_integrand`): Lean's `Admissible` (c₂ = 600) is stronger than the paper's admissibility (c₂ ≈ 29.3), so these are weaker than the paper for σ ∈ (1/2400, ≈1/117]. The weakening suffices for every consumer (item 28), and it is an inherited, documented deviation of an earlier milestone; the records should say so. HOLDS WITH MINOR POINTS.

## Documentation points

* D1 (items 10, 27, 28, 31). The records PAPER1-M6a-completion.md and PAPER1-M6b.md call `Admissible σ T` "the section's standing assumption (line 749)" and state that nothing is weaker than the paper. Add one sentence: `Admissible` uses c₂ = 600 (the paper's c₂ ≈ 29.3), so the theorems assuming it are weaker than the paper on σ ∈ (1/2400, about 1/117], which the standing σ = ωL^{−1/2} → 0 never enters. Same sentence for the docstrings of `Eprime_le` (S4Eprime header, lines 16-17) and `column_eq_lineInt` (S4ColumnMellin).
* D2 (item 10). `Eprime_le`'s coefficient hypothesis ‖a(n)‖ ≤ Bτ₃(n)log³n at n = 0, 1 forces a(0) = a(1) = 0 (Real.log 0 = Real.log 1 = 0). True for a₁, a₂; worth a docstring clause, since a reader of the general form might expect it for any a with the paper's growth.
* D3 (item 26). The docstring of `Apsi` could state that it is the Dirichlet series as a `tsum`, equal to Lean's 0 where the series is not summable (in general Re s ≤ 1), and not the holomorphic continuation of Proposition prop:Anu; the continuation is a separate object (`A1cont` in the consumers).
* D4 (item 30). Line references: "With a = a_ν …, I = I_ν" is TeX line 805 (not 806) in PAPER1-M6a-completion.md (two places), S4Eprime.lean:53, S4Split.lean:155,157,167; "χ ↦ χ̄ permutes" is 805-806 (not 806-807) in S4Split.lean:179,194.
* D5 (item 29). PAPER1-M6a.md says two `Gamma…` names did not resolve in the coordinator's axiom check; they resolve with the full namespace and print the standard three axioms. The record can be updated to 87 of 87.
* D6 (item 8). `tsum_tail_le`'s docstring could say that the bound is on a `tsum` whose summability is `summable_abs_mul_rpow` (as S4CoefTail's header does), so that a reader does not take the inequality alone as the convergence statement.
* D7 (items 4, 24). `exact_formula`, `split_*`, `Enu`, `Enu_eq_decomp` take the inverse q̄ as a function `qb` with a hypothesis; its existence for q prime, y < q is a three-line lemma (Consumer.lean `exists_qb`). Not needed for correctness (the downstream theorems quantify over qb); a shared lemma would save each consumer from re-proving it.

## What was not checked

* The proofs (kernel-checked; read only where needed to understand a statement), and the full `lake build` (not re-run; the scratch files elaborate against the existing build of the worktree).
* Upstream definitions of earlier milestones were read for meaning but not re-reviewed: `Xbar` (M3a), `M`, `bcoef`, `wtilde`, `w` (Defs), `V`, `W`, `What`, `Acal`, `VC2`, `norm_V_le_half`, `norm_V_le_three_halves` (M4b), `W_eq_lineInt` (M4d), `I1`, `G2`, `ContourIdentityProp` (M3a), `e` and the M1 character-sum lemmas. Their own statement reviews are assumed.
* Whether `ContourIdentityProp` (Proposition 2.4) is proved or remains an input: it was used in consumer test 4 only as a hypothesis.
* Later consumers (S4Nonprincipal, S4Principal, S4Scaling*, S4Reduction, the Section 5 files, Assembly) beyond the greps and the seven scratch tests; in particular the remaining steps of Proposition prop:nonprincipal and the final wiring of (eq:split) into Theorem 7.2 in Lean.
* Numerical evaluation of the explicit constants EC, tailK, VC2 (only their absoluteness and positivity were checked).
* The source of the root-namespace `e` (a `BoundedContinuousFunction ℝ ℂ`) that makes an unqualified `e` ambiguous outside `namespace ZetaGap.Paper1`: inside the 13 files every `e` elaborates to `ZetaGap.Paper1.e` (pp output), so it does not affect any statement here.
