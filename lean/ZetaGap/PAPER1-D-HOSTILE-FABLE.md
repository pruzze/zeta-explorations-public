# Hostile statement review, group D: milestones M5a, M5b, M5c of the Lean formalization of paper 1

Status: 2026-12-16 23:45 CET, by Claude (Fable 5.1 subagent) for Fredrik. Reviewed at commit ad8a89d in the detached worktree `scratchpad/fable/wt-review` (read-only; `lean/ZetaGap/.lake` prebuilt). Read: `PAPER1-M5a.md`, `PAPER1-M5b.md`, `PAPER1-M5c.md`; the paper `after-grh/paper1-arxiv/cgg-family-arxiv.tex` at lines 55-80 (standing assumptions), 176-235 (L, κ, τ(χ), y, b(n), M), 346-362 (implied constants), 1075-1105 (Lemma lem:zetaRH), 1446-1600 (Section 5 definitions, prop:afe, lem:stirling, lem:orth, lem:G, S, P̂, lem:Ssum), 1640-1730 (𝓜_κ, thm:twisted with proof), 1740-1760 (lem:Mstar), 1792-1815 (lem:trivial), 2066-2115 (thm:moments assembly); the Lean files `S5Defs`, `S5AFE`, `S5GBound`, `S5XBound`, `S5VBound`, `S5Orth`, `S5PoleShift`, `S5XiBound`, `S5Stirling`, `ZetaRH`, `S5Divisor`, `S5LemG`, `S5Perron`, `S5BMellin`, `S5ZetaInv`, `S5SsumDecomp`, `S5SsumMellin`, `S5SsumBound`, `S5SsumTrivial`, `S5Remaining`, `S5DShift` (every definition and every theorem statement named in the records, with docstrings; proofs only where a statement's meaning depended on them), the earlier-milestone definitions they rest on (`lineInt`, `Lq`, `ylen`, `bcoef`, `kappa`, `nonprincipal`, `kappa_inv`, `completedLSym_eq`, `rootNumber_mul_rootNumber_inv`, `sum_even/odd_nonprincipal_char_pairs`), the vendored `Zeta23.ThmE.completedLSym` and `completedLSym_one_sub`, Mathlib's `rootNumber` and `gammaFactor`, and the in-tree consumers of group D (`S5TwistDefs`, `S5TwistExpand`, `S5TwistOff`, `S5TwistRest`, `S5Twisted.thm_twisted`, `S5TrivialPrep`). No file whose name contains HOSTILE was opened. Run (scratch files under `scratchpad/fable/review-scratch-D/`, `lake env lean` from `lean/ZetaGap`): `AxiomsD.lean` (`#print axioms` on 52 theorems of the three milestones plus the two consumers `MkExt_eq_Mk` and `thm_twisted`: all 54 lines read `[propext, Classical.choice, Quot.sound]`); `ParensD.lean` (`set_option pp.parens true` on every definition and main statement listed below; output in `parens.out`). Grep of the TeX for `2608` and `AF26`: only the bibliography entry arXiv:2608.16034 at line 2586.

The proofs are kernel-checked and were not re-examined. The verdicts concern the statements: do they say what the paper says, or something at least as strong on the paper's domain, so that the consumers can use them.

## Verdicts

| # | Item (milestone) | Lean | Verdict |
| --- | --- | --- | --- |
| 1 | γ_κ (M5a, line 1450) | `gammaK` | HOLDS |
| 2 | Ξ(s,χ) entire, Ξ = γ_κ L (1451) | `XiL`, `XiL_eq_gammaK_mul`, `XiL_eq_gammaK_mul_of_re_pos`, `differentiable_XiL` | HOLDS |
| 3 | functional equation, ε(χ)ε(χ̄) = 1 (1452-1454) | `XiL_one_sub`, `rootNumber_mul_inv_eq_one` | HOLDS |
| 4 | G, s₁, s₂, g_κ, 𝒱_κ, 𝒳_κ (1455-1467) | `Gfun`, `s1`, `s2`, `gK`, `VKer`, `VKc`, `VK`, `XK` | HOLDS |
| 5 | poles of g_κ at Re u ≤ −3/8 (1468) | `differentiableAt_gK`, `differentiableOn_gK` | HOLDS |
| 6 | independence of the line in 𝒱_κ (1468-1469) | `VKc_eq`, `VK_eq_VKc`, `integrable_VKer_line` | HOLDS |
| 7 | Proposition prop:afe (1471-1480) | `afe`, `afe_prod`, `summable_afeTerm` | HOLDS |
| 8 | proof of prop:afe, Ξ(z₁)Ξ(z₂) = I + I (1483-1489) | `afe_identity`, `Ifun_eq_tsum`, `gammaK_ratio_eq_XK` | HOLDS |
| 9 | Lemma lem:stirling(a) (1495-1497) | `exists_norm_gK_le` | HOLDS |
| 10 | Lemma lem:stirling(b), first clause (1498-1499) | `exists_norm_XK_le` | HOLDS WITH MINOR POINTS |
| 11 | 𝒳_κ(0,0,t) = 1 (1500) | `XK_zero_zero` | HOLDS |
| 12 | lem:stirling, last clause (1507-1508) | `exists_norm_VK_le` | HOLDS |
| 13 | Lemma lem:orth (1522-1529) | `orth`, `orth_nat` | HOLDS |
| 14 | shift across a simple pole (supporting) | `lineInt_shift_simple_pole`, `lineIntegral_shift_simple_pole` | HOLDS |
| 15 | two-sided Stirling, Ξ strip bound (supporting) | `exists_Gamma_two_sided`, `exists_norm_XiL_strip_le`, `exists_norm_afePhi_le` | HOLDS |
| 16 | Lemma lem:zetaRH as hypotheses (M5b, 1082-1091) | `ZetaRHBounds` | HOLDS WITH MINOR POINTS |
| 17 | nonvanishing contained in it | `ZetaRHBounds.riemannZeta_ne_zero` | HOLDS |
| 18 | τ_j and the divisor bound (1546) | `tauJ`, `tauJ_two`, `exists_card_divisors_le`, `exists_tauJ_le` | HOLDS |
| 19 | Lemma lem:G, first clause (1536-1540) | `GCond`, `lemG_first` | HOLDS |
| 20 | Lemma lem:G, second clause (1540-1543) | `lemGTerm`, `lemG_second` | HOLDS |
| 21 | Perron integral (1577) | `perronKer`, `perron_lineInt`, `integrable_perronKer` | HOLDS |
| 22 | P̂ and b(h) as a Mellin integral (1561, 1577-1580) | `Phat`, `lineInt_cpow_mul_Phat`, `bcoef_eq_lineInt` | HOLDS |
| 23 | S(ξ,η) (M5c, 1559) | `Ssum` | HOLDS |
| 24 | Lemma lem:Ssum(b) (1571-1573) | `lemSsum_b`, `norm_Ssum_le_of_re` | HOLDS |
| 25 | trivial bound S ≪ L³ (1803) | `norm_Ssum_le_L3`, `norm_Ssum_le_trivial` | HOLDS |
| 26 | integrand of D_κ, D*_κ (1700-1705) | `Dker` | HOLDS |
| 27 | 𝓜_κ (1643-1647) | `Mk` | HOLDS WITH MINOR POINTS |
| 28 | remaining integrals ≪ q^{−1/4}y^ε (1716-1724) | `remaining_integral_bound` | HOLDS |
| 29 | shift of D_κ, residues at 0 and u₀ (1709-1712) | `DK_shift` | HOLDS |
| 30 | 𝒳_κ g(u₁;−β,−α) = (q/π)^{−α−β} g(u₀;α,β) (1712-1713) | `XK_mul_gK_neg` | HOLDS |
| 31 | D_κ + 𝒳_κD*_κ = 𝓜_κ + R_κ (1713-1716) | `DK_add_XK_DKstar` | HOLDS WITH MINOR POINTS |
| 32 | its bound | `DK_add_XK_DKstar_sub_Mk_le` | HOLDS |
| 33 | 1/ζ, E_d, U_d (supporting) | `zetaInv`, `exists_norm_zetaInv_le`, `LSeries_muCop`, `Ud`, `Ssum_eq_sum_Ud`, `Ud_eq_lineInt` | HOLDS |
| 34 | the records' claims about the paper and their declared deviations | PAPER1-M5a/b/c.md | HOLDS WITH MINOR POINTS |

No FAIL. No rule violation found (no junk-value statement, no false hypothesis structure, no vacuous hypothesis, axioms clean). The minor points are documentation.

## 1. γ_κ

Paper line 1450: γ_κ(s) := (q/π)^{s/2} Γ((s+κ)/2). `S5Defs.lean:46-47`: `((q : ℂ) / Real.pi) ^ (s / 2) * Complex.Gamma ((s + κ) / 2)`; pp.parens confirms `((↑q / ↑π) ^ (s/2)) * Γ((s + ↑κ)/2)`. The base q/π is a positive real cast to ℂ, so the cpow is the principal power the paper means. Exact.

## 2. Ξ, Ξ = γ_κ L, entire

Paper 1451: Ξ(s,χ) := γ_κ(s)L(s,χ), "an entire function". `XiL χ s := π^{κ/2} · completedLSym χ s` with `completedLSym χ s = q^{s/2} · completedLFunction χ s` (vendored `CountByIntegralChi.lean:42`). Mathlib's `completedLFunction χ = gammaFactor χ · LFunction χ` off the poles, `gammaFactor χ s = Γ_ℝ(s)` for even χ and `Γ_ℝ(s+1)` for odd χ (`DirichletContinuation.lean:207-208`), and `kappa χ = if χ(−1) = 1 then 0 else 1` (`ExplicitFormula.lean:34-35`) is 0 exactly for even χ, so `completedLSym_eq` (`ContourDefs.lean:94-99`) gives Λ_sym = q^{s/2} Γ_ℝ(s+κ) L. Then π^{κ/2} q^{s/2} π^{−(s+κ)/2} Γ((s+κ)/2) L = (q/π)^{s/2} Γ((s+κ)/2) L = γ_κ L: `XiL_eq_gammaK_mul` (`S5Defs.lean:203-206`) states exactly this under Γ_ℝ(s+κ) ≠ 0, and `XiL_eq_gammaK_mul_of_re_pos` under Re s + κ > 0, which covers every evaluation of the product in Section 5 (s₁+u, s₂+u on Re u = 2 and at u = 0, Re s_j = 1/2 + Re α ≥ 3/8). Deviation 1 of the record is correct and necessary: Mathlib's Γ is 0 at its poles, so the literal product would be a junk 0 at the trivial zeros, where Ξ is finite and nonzero; defining Ξ as the entire function is the paper's own meaning ("an entire function"). `differentiable_XiL` for χ ≠ 1 is the entireness claim. HOLDS.

## 3. Functional equation and ε(χ)ε(χ̄) = 1

Paper 1452-1454: Ξ(s,χ) = ε(χ)Ξ(1−s,χ̄), ε(χ) = τ(χ)/(i^κ q^{1/2}), τ(χ) = Σ_a χ(a)e(a/q) (line 181-182). Mathlib `rootNumber χ = gaussSum χ stdAddChar / I^{(if χ.Even then 0 else 1)} / N^{1/2}` (`DirichletContinuation.lean:272-273`), gaussSum χ stdAddChar = Σ_a χ(a)e(a/N): the paper's ε(χ) exactly. `XiL_one_sub` (`S5Defs.lean:179-183`): `XiL χ (1 − s) = rootNumber χ * XiL χ⁻¹ s` for primitive χ, i.e. the paper's identity with s replaced by 1 − s (χ̄ = χ⁻¹ throughout the development, `Defs.lean:167-168`; `kappa_inv` makes the π^{κ/2} factors agree). For q prime every χ ≠ 1 is primitive (`isPrimitive_of_prime`, used in `afePhi_neg`). `rootNumber_mul_inv_eq_one` re-exports M3a's `rootNumber_mul_rootNumber_inv` (`ContourDefs.lean:128-129`). HOLDS.

## 4. G, s₁, s₂, g_κ, 𝒱_κ, 𝒳_κ

`S5Defs.lean:55-85`, compared term by term with lines 1455-1467 and with the pp.parens output: `Gfun u = exp(u²)`; `s1 α t = 1/2 + α + t·I`, `s2 β t = 1/2 + β − t·I`; `gK` = Γ((s₁+u+κ)/2)Γ((s₂+u+κ)/2) / (Γ((s₁+κ)/2)Γ((s₂+κ)/2)); `VKer` = (g_κ(u) · (πx)^{−u} · G(u)) / u, base πx a positive real cast; `VKc κ x α β t c' = lineInt (VKer …) c'`, `VK = VKc … 1`; `XK` = ((q/π)^{−α−β} · (Γ((1−s₂+κ)/2)Γ((1−s₁+κ)/2))) / (Γ((s₁+κ)/2)Γ((s₂+κ)/2)). `lineInt f c = (2π)⁻¹ ∫ f(c + t·I) dt` (`ContourStatement.lean:28`) is (2πi)^{−1}∫_{(c)} f(u) du since du = i dt: the sign and the (2πi)^{−1} are right. Junk: `gK`'s denominator is nonzero for ‖α‖,‖β‖ ≤ 1/8 (`gK_den_ne_zero`, real parts of the arguments in [3/16, 13/16]); the numerator Γ's are at Mathlib's junk 0 only at the true poles; `VKer` divides by u on lines Re u ≠ 0 only. Exact.

## 5. Poles of g_κ

Paper 1468: "the poles of g_κ have real part at most −3/8". `differentiableAt_gK` (`S5Defs.lean:260-262`): g_κ is differentiable at every u with Re u > −3/8, for ‖α‖,‖β‖ ≤ 1/8. This is the content the paper uses (holomorphy of the integrand on the strips it shifts across) and is equivalent to the location statement for the only purpose it serves. The record says so ("stated as holomorphy on Re u > −3/8, the content used"). HOLDS.

## 6. Independence of the line

Paper 1468-1469: the line Re u = 1 may be replaced by any Re u = c' > 0. `VKc_eq` (`S5Defs.lean:500-502`): for x > 0, ‖α‖,‖β‖ ≤ 1/8, c, c' > 0, `VKc κ x α β t c = VKc κ x α β t c'`; `integrable_VKer_line` gives the integrability on each such line, so the two Bochner integrals are not a junk 0 = 0. The paper leaves x > 0 implicit (𝒱_κ(mn/q) with m, n ≥ 1); the Lean hypothesis x > 0 is the standing one. HOLDS.

## 7. Proposition prop:afe

Paper 1471-1480. `afe` (`S5AFE.lean:562-570`), pp.parens: L(s₁,χ)·L(s₂,χ⁻¹) = (Σ'_m Σ'_n ((χ m · χ⁻¹ n)/(m^{s₁} · n^{s₂})) · 𝒱_κ((m·n)/q; α, β, t)) + 𝒳_κ · (Σ'_m Σ'_n ((χ m · χ⁻¹ n)/(m^{1−s₂} · n^{1−s₁})) · 𝒱_κ((m·n)/q; −β, −α, t)), κ = `kappa χ`, for q prime, χ ≠ 1, ‖α‖,‖β‖ ≤ 1/8, t real. Term by term the paper's formula, including the order (1−s₂, 1−s₁) of the exponents and (−β,−α) in the second 𝒱_κ. Sums over ℕ: the m = 0 and n = 0 terms vanish because χ(0) = 0 for q > 1 (`char_natCast_zero`), so Σ_{m,n∈ℕ} = Σ_{m,n≥1}; `summable_afeTerm` proves absolute summability over ℕ × ℕ, hence the iterated tsums are genuine (`tsum_afeTerm_eq_iterated`). `VK` at x = 0 (m = 0 or n = 0) is multiplied by χ(0) = 0 and never carries weight. `afe_prod` is the same identity with the sums over ℕ × ℕ, and is the form the consumer `PhiK_eq_twistSum` (`S5TwistExpand.lean:115`) uses. Hypotheses: "non-principal χ of parity κ" is χ ≠ 1 with κ := `kappa χ` (Deviation 2), and q prime is the paper's standing assumption (line 66). HOLDS.

## 8. The identity of the proof of prop:afe

Paper 1483-1489. `Ifun χ z₁ z₂ = lineInt (Ξ(z₁+u,χ) Ξ(z₂+u,χ̄) G(u)/u) 2` is I(z₁,z₂) verbatim. `afe_identity`: Ξ(s₁,χ)Ξ(s₂,χ̄) = I(s₁,s₂) + I(1−s₂,1−s₁) for q prime, χ ≠ 1, ‖α‖,‖β‖ ≤ 1/8. The record calls this "weaker (only at (z₁,z₂) = (s₁,s₂))"; since every (z₁,z₂) with |z_j − 1/2| ≤ 1/8 is (s1 α 0, s2 β 0), the formalised range is the polydisc around (1/2,1/2) of radius 1/8, and the paper uses the identity only there (line 1487). `Ifun_eq_tsum` is the expansion on Re u = 2 with the interchange of sum and integral; `gammaK_ratio_eq_XK` is the identification of the Gamma ratio with 𝒳_κ. HOLDS.

## 9. Lemma lem:stirling(a)

Paper 1495-1497: for Re u in a compact 𝒞 ⊂ (−3/8, ∞), |g_κ(u)| ≪_𝒞 (1+|t|+|Im u|)^{Re u}(1+|Im u|), uniformly in κ ∈ {0,1}, |α|,|β| ≤ 1/8, real t. `exists_norm_gK_le c₁ c₂` (`S5GBound.lean:117-120`), pp.parens: for −3/8 < c₁ ≤ c₂ there is C ≥ 0 such that for all κ ≤ 1, ‖α‖,‖β‖ ≤ 1/8, t, u with c₁ ≤ Re u ≤ c₂: ‖g_κ(u)‖ ≤ (C · ((1+|t|)+|Im u|)^{Re u}) · (1+|Im u|). Quantifier order: C depends on (c₁,c₂) only, before κ, α, β, t, u. Every compact 𝒞 lies in such an interval. The rpow has base ≥ 1, so a negative exponent Re u is meaningful. Exact.

## 10. Lemma lem:stirling(b), first clause

Paper 1498-1499: for |t| ≤ q and |α|,|β| ≤ C₀/L, |𝒳_κ(α,β,t)| ≪ e^{4C₀}, uniformly in κ, α, β, t under the lemma's preamble (so the implied constant is absolute). `exists_norm_XK_le` (`S5XBound.lean:96-98`): ∃ K > 0 such that for all C₀, q ≥ 3, κ ≤ 1, ‖α‖,‖β‖ ≤ 1/8 with ‖α‖,‖β‖ ≤ C₀/L, |t| ≤ q: ‖𝒳_κ‖ ≤ K e^{4C₀}. K absolute, before C₀ and q: at least the paper's statement; q ≥ 3 need not be prime. Minor point (documentation): the statement carries the standing hypothesis ‖α‖,‖β‖ ≤ 1/8 in addition to ‖α‖,‖β‖ ≤ C₀/L; when C₀/L > 1/8 the lemma is silent on the part of the disc |α| ≤ C₀/L outside |α| ≤ 1/8. This is the paper's own standing restriction (line 1455: 𝒳_κ is defined for |α|,|β| ≤ 1/8), and every consumer (`DK_add_XK_DKstar_sub_Mk_le`, `thm_twisted`) derives ‖α‖ ≤ 1/8 from L ≥ 8C₀, so nothing is lost. HOLDS WITH MINOR POINTS.

## 11. 𝒳_κ(0,0,t) = 1

`XK_zero_zero κ q t : XK κ q 0 0 t = 1` for every κ, q, t (`S5XBound.lean:26`). At α = β = 0 the numerator and denominator Gamma products coincide and are nonzero (`gK_den_ne_zero` at 0), so the 1 is a genuine x/x, not Lean's 0/0 = 0 (which would give 0, not 1) and not a junk cpow (the exponent is 0, (q/π)^0 = 1 also for q = 0 by `cpow_zero`). HOLDS.

## 12. lem:stirling, last clause

Paper 1507-1508: for every fixed B ≥ 1 and x > 0, |𝒱_κ(x;α,β,t)| ≪_B (1+x/(1+|t|))^{−B}. `exists_norm_VK_le B` (`S5VBound.lean:270-272`), pp.parens: for B ≥ 1 there is C ≥ 0 with ‖𝒱_κ(x;α,β,t)‖ ≤ C · (1 + x/(1+|t|))^{−B} for all κ ≤ 1, ‖α‖,‖β‖ ≤ 1/8, t, x > 0. C before κ, α, β, t, x, as the paper's ≪_B. The Bochner integral `VK` is genuine for x > 0 (`integrable_VKer_line`). Consumers use B = 3 (`S5TwistDefs.lean:167`, `S5TwistOff.lean:329`, `S5TwistRest.lean:143`). Exact.

## 13. Lemma lem:orth

Paper 1522-1529: for (ab,q) = 1 and κ ∈ {0,1}, Σ_{χ≠χ₀, χ(−1)=(−1)^κ} χ(a)χ̄(b) = ((q−1)/2)(1_{a≡b} + (−1)^κ 1_{a≡−b}) − 1_{κ=0}. `orth_nat` (`S5Orth.lean:47-51`), pp.parens: for q prime, κ ≤ 1, a, b ∈ ℕ with (a·b).Coprime q: Σ_{χ ∈ nonprincipal q with χ(−1) = (−1)^κ} χ(a)·χ⁻¹(b) = ((↑q − 1)/2) · (1_{a ≡ b [MOD q]} + (−1)^κ · 1_{q ∣ a+b}) − 1_{κ=0}. `nonprincipal q = {χ | χ ≠ 1}`; the parity filter `χ(−1) = (−1)^κ` in ℂ is χ(−1) = 1 for κ = 0 and −1 for κ = 1; a ≡ −b (mod q) is q ∣ a + b for naturals (the only correct rendering without ℤ); χ̄ = χ⁻¹ (values roots of unity or 0). `orth` is the ZMod form with a, b ≠ 0. I checked the record's remark that `orth` also holds for q = 2 by hand: both sides are 0 (nonprincipal 2 = ∅; in ZMod 2, 1 = −1, so the right side is (1/2)(1 + (−1)^κ) − 1_{κ=0} = 0 for both κ). Consumer `S5TwistExpand.lean:54` uses `orth_nat` under (ab,q) = 1 and 0 otherwise, as the paper (line 1662: "the terms with q ∣ mn vanish"). Exact.

## 14. Shift across a simple pole (supporting)

`lineInt_shift_simple_pole` (`S5PoleShift.lean:230-235`): Φ holomorphic on a set containing a ≤ Re s ≤ b, a < Re p < b, ‖Φ(x+iy)‖ ≤ B(y) on the strip with B integrable and → 0 at ±∞: lineInt(Φ/(s−p)) b − lineInt(Φ/(s−p)) a = Φ(p). Orientation: the right line minus the left line equals the counterclockwise rectangle, residue Φ(p), (2πi)^{−1}·2πi Φ(p) = Φ(p). The right sign. The hypotheses are satisfiable in every use (Gaussian majorants). HOLDS.

## 15. Two-sided Stirling and the Ξ strip bound (supporting)

`exists_Gamma_two_sided` (`S5Stirling.lean:349-355`): for 0 < a₀ ≤ a₁ there are c, C > 0 with c(1+|y|)^{a−1/2}e^{−π|y|/2} ≤ |Γ(a+iy)| ≤ C(1+|y|)^{a−1/2}e^{−π|y|/2} on a₀ ≤ a ≤ a₁, all real y: the standard two-sided Stirling bound, with the lower bound needed for the denominators of g_κ and 𝒳_κ. `exists_norm_XiL_strip_le` (`S5XiBound.lean:122-125`): ‖Ξ(s,χ)‖ ≤ C(|Im s|+4)e^{2|Im s|} on −2 ≤ Re s ≤ 3, |Im s| ≥ 1, C = C(q,χ): a convergence input only; any e^{O(|Im s|)} bound suffices against G(u) = e^{u²} on vertical lines, as the record says. `exists_norm_afePhi_le`: the Gaussian majorant K e^{−y²/2} on −2 ≤ Re u ≤ 2. These are the inputs of the shift of line 1484 that the paper leaves implicit. HOLDS.

## 16. Lemma lem:zetaRH as the hypothesis structure ZetaRHBounds

Paper 1082-1091, reproduced verbatim in the file header of `ZetaRH.lean`. The five fields (pp.parens output checked):

* `zeta_pm`: ∀ ε ∈ (0, 1/16], ∃ C, ∀ s with 1/2 + ε ≤ Re s, 2 ≤ |Im s|: ζ(s) ≠ 0 ∧ ‖ζ(s)‖ ≤ C(|Im s|+3)^ε ∧ ‖ζ(s)⁻¹‖ ≤ C(|Im s|+3)^ε. The paper's "|ζ(s)|^{±1} ≤ C(ε)(|t|+3)^ε for σ ≥ 1/2+ε, |t| ≥ 2".
* `deriv_bounds`: σ ≥ 1/2 + 2ε, |t| ≥ 2, j ≤ 3: ‖ζ^{(j)}(s)‖, ‖(1/ζ)^{(j)}(s)‖ ≤ C(|t|+3)^ε. The paper's second clause.
* `logDeriv_bound`: σ ≥ 1/2 + 2ε, |t| ≥ 2: ζ(s) ≠ 0 ∧ ‖ζ'(s)/ζ(s)‖ ≤ C(|t|+3)^{2ε}. The paper's third clause.
* `compact_bounds`: 1/2 + 2ε ≤ σ ≤ 2, |t| ≤ 2, ‖s − 1‖ ≥ 1/4: ζ(s) ≠ 0, ‖ζ^{(j)}‖, ‖(1/ζ)^{(j)}‖ ≤ C (j ≤ 3), ‖ζ'/ζ‖ ≤ C. "The same functions are bounded by C(ε) on {…}" (j = 0 covers ζ and 1/ζ).
* `inv_bounded_low`: σ ≥ 1/2 + ε, |t| ≤ 2, s ≠ 1: ζ(s) ≠ 0 ∧ ‖ζ(s)⁻¹‖ ≤ C. "1/ζ is bounded on {σ ≥ 1/2+ε, |t| ≤ 2}", off the point s = 1.

Truth under RH (the question of vacuity). Each field is a true statement under the Riemann hypothesis, with the constant depending on ε only: (i) for 1/2 + ε ≤ σ ≤ 1 and |t| ≥ 2, Titchmarsh §14.2 (Theorem 14.2 with (14.2.5)-(14.2.6)) gives |ζ(s)|^{±1} = exp(O((log |t|)^{2−2σ+ε'})) uniformly for σ ≥ 1/2 + δ, and 2 − 2σ ≤ 1 − 2ε < 1, so |ζ|^{±1} ≪_ε (|t|+3)^ε; for σ ≥ 1 the bounds hold unconditionally (ζ ≪ log|t|, 1/ζ ≪ (log|t|)^7, and both bounded for σ ≥ 2); ζ ≠ 0 on σ > 1/2 off s = 1 under RH; (ii) Cauchy's formula on the disc of radius ε about s gives the derivative bounds on σ ≥ 1/2 + 2ε from the bounds for |ζ|^{±1} on the disc; the disc reaches |t'| ≥ 2 − ε ≥ 31/16, and on the compact zero-free set {1/2+ε ≤ σ' ≤ 3, 31/16 ≤ |t'| ≤ 2} both |ζ|^{±1} are bounded by continuity (the record's Finding 2 notes exactly this gap and its closure); the factor j!/ε^j and (|t|+3+ε)^ε/(|t|+3)^ε go into C(ε); (iii) ζ'/ζ = ζ' · (1/ζ) ≪ (|t|+3)^{2ε}; (iv) the compact region is at distance ≥ 2ε from the critical line and ≥ 1/4 from s = 1, where ζ, 1/ζ and their derivatives are continuous, hence bounded; (v) on {σ ≥ 1/2+ε, |t| ≤ 2} ∖ {1}, 1/ζ is the restriction of a function holomorphic on Re s > 1/2 (removable singularity at 1 with value 0), bounded on the compact part σ ≤ 3 and by ζ(3)/ζ(6) < 2 for σ ≥ 3. So the structure is a faithful rendering of the cited result and not vacuous. There is no modulus and no imprimitive character here (ζ only), so the uniformity questions of the task's item 3 do not arise.

The formalised genuine derivatives: `iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s` is the j-th derivative of the holomorphic function 1/ζ at s whenever ζ ≠ 0 on a neighbourhood of s and s ≠ 1, which `zeta_pm` (whose region contains that of `deriv_bounds`) and the region conditions guarantee; `iteratedDeriv` is local, so the junk values of (ζ z)⁻¹ at zeros and at z = 1 elsewhere in ℂ do not enter. Every bound on ζ⁻¹ or ζ'/ζ is paired with ζ(s) ≠ 0 (Deviation 2 of the record), so no field is satisfiable by Lean's x⁻¹ = 0. `riemannZeta 1` (a junk finite value) lies in none of the five regions.

Minor points (documentation only). (a) `inv_bounded_low` excludes s = 1, where the paper's 1/ζ means the holomorphic continuation with value 0; the exclusion costs nothing (consumers evaluate 1/ζ off s = 1, and `zetaInv` of M5c, item 33, restores the value 0 with a genuine proof of holomorphy there). (b) `deriv_bounds` is the only field without a conjunct ζ(s) ≠ 0; it is implied by `zeta_pm` on the larger region, and the field's conclusions do not involve an inverse of ζ at s itself except through the genuine derivative, so nothing is at stake. (c) The implication RH ⇒ `ZetaRHBounds` is not formalised, as the record states; every theorem of M5b/M5c that uses it carries `(hZ : ZetaRHBounds)` explicitly, and the in-tree consumer `thm_twisted` carries it too. The final theorem of the development must state this hypothesis next to GRH; the record says so. HOLDS WITH MINOR POINTS.

## 17. ZetaRHBounds.riemannZeta_ne_zero

ζ(s) ≠ 0 for Re s > 1/2, s ≠ 1, from `zeta_pm` (|Im s| ≥ 2) or `inv_bounded_low` (|Im s| ≤ 2) with ε = min(1/16, Re s − 1/2): a correct consequence of the fields and the sanity check that the structure contains RH on the half-plane. HOLDS.

## 18. τ_j and the divisor bound

`tauJ j n := (ArithmeticFunction.zeta ^ j) n` is the j-fold Dirichlet convolution power of 1, i.e. the number of ordered factorisations of n into j factors, the paper's τ_j (line 1537); `tauJ_two : tauJ 2 n = n.divisors.card` confirms τ_2 = τ. `exists_tauJ_le j ε`: for j ≥ 1, ε > 0 there is C ≥ 1 with τ_j(n) ≤ C n^ε for n ≥ 1 ("τ_j(a)τ_j(b) ≪ Z^ε", line 1546). Standard, correctly stated. HOLDS.

## 19. Lemma lem:G, first clause

Paper 1536-1540: Z ≥ 1, j ≥ 1; the sum of τ_j(a)τ_j(b)(ab)^{−1/2} over pairs a, b ≥ 1 with ab ≤ Z and (a ≡ b (mod q), a ≠ b) or a ≡ −b (mod q) is ≪_{j,ε} Z^{1/2+ε} q^{−1}. `GCond q a b := (a ≡ b [MOD q] ∧ a ≠ b) ∨ q ∣ a + b` is the paper's condition (a ≡ −b as q ∣ a+b, as in `orth_nat`; pairs in both classes are counted once in both texts). `lemG_first j ε` (`S5LemG.lean:317-322`), pp.parens: ∃ C ≥ 0, ∀ q ≥ 1, ∀ Z ≥ 1, Σ_{x ∈ Icc 1 ⌊Z⌋ × Icc 1 ⌊Z⌋ with ↑x.1·↑x.2 ≤ Z ∧ GCond q x.1 x.2} (τ_j(x.1)·τ_j(x.2)) · (↑x.1·↑x.2)^{−1/2} ≤ (C · Z^{1/2+ε})/q. Every pair a, b ≥ 1 with ab ≤ Z lies in [1,⌊Z⌋]², so the Finset is the paper's set. C depends on (j, ε) only, before q and Z; q ≥ 1 arbitrary (paper: q prime), stronger. Exact.

## 20. Lemma lem:G, second clause

Paper 1540-1543: W ≥ 1, B ≥ 2, 0 ≤ c ≤ log 2W; the sum of τ(a)τ(b)(ab)^{−1/2+c/log 2W}(1+ab/W)^{−B} over the same pairs, no condition on ab, is ≪_{c,ε} W^{1/2+ε} q^{−1}. `lemGTerm q W B c x` is that summand on pairs a, b ≥ 1 with GCond and 0 elsewhere (pp.parens: (τ(a)·τ(b)) · (ab)^{(−1/2) + c/log(2W)} · (1 + ab/W)^{−B}). `lemG_second ε c₀` (`S5LemG.lean:393-396`): ∃ C ≥ 0, ∀ q ≥ 1, W ≥ 1, B ≥ 2, 0 ≤ c ≤ c₀ with c ≤ log 2W: Summable (lemGTerm q W B c) ∧ Σ' lemGTerm ≤ (C · W^{1/2+ε})/q. The summability conjunct makes the tsum genuine (a non-summable tsum would be 0 and the inequality empty). The constant is uniform in c ∈ [0, c₀] (the paper's ≪_{c,ε}; a monotone strengthening), q ≥ 1 arbitrary. Consumer: `S5TwistOff.lean:330` with (ε/2, 4C₀), matching line 1680 ("c ≤ 4C₀"). Exact and stronger.

## 21. The Perron integral

Paper 1577: (2πi)^{−1}∫_{(1)} x^z z^{−j−1} dz = 1_{x>1}(log x)^j/j! for j ≥ 1. `perronKer j x z = x^z · (z^{j+1})⁻¹` (`S5Perron.lean:161`; z^{j+1} is the monoid power, no branch), `perron_lineInt` (`S5Perron.lean:178-180`): for j ≥ 1, c > 0, x > 0, lineInt (perronKer j x) c = ↑(if 1 < x then (log x)^j/j! else 0); pp.parens shows the cast of the whole `if`. At x = 1 both sides are 0. `integrable_perronKer` makes the lineInt genuine on every line Re z = c > 0 (|z|^{−j−1} ≤ |z|^{−2}). Every c > 0 instead of c = 1: stronger. Exact.

## 22. P̂ and b(h) as a Mellin integral

Paper 1561: P̂(z) := Σ_{j=1}^J p_j j!/(log y)^j z^{−j−1}. `Phat P Ly z = Σ_{j ∈ Icc 1 natDegree} ((p_j · j!)/Ly^j) · (z^{j+1})⁻¹` (`S5BMellin.lean:26-28`), with Ly = log y supplied by the caller (every use passes `Real.log (ylen θ q)`). Exact. `bcoef_eq_lineInt` (`S5BMellin.lean:82-85`): for θ > 0, q ≥ 2, P(0) = 0, h ≥ 1, c > 0, ↑(b(h)) = μ(h) · lineInt ((y/h)^z · P̂(z)) c with y = q^θ. Check against `bcoef` (`Defs.lean:107-111`: μ(n)P(log(y/n)/log y) if n ≤ y, else 0) through `lineInt_cpow_mul_Phat` (= 1_{y/h>1} Σ_{j≥1} p_j (log(y/h)/log y)^j = 1_{h<y} P(log(y/h)/log y) when P(0) = 0): for h < y both sides agree; for h = y (possible when q^θ ∈ ℕ) b(h) = μ(h)P(0) = 0 and the integral is 0 by the indicator; for h > y both are 0. The paper writes this step implicitly ("Since … and P(0) = 0, S(ξ,η) = (2πi)^{−2}∫∫…"); the Lean statement is the single-variable fact behind it. The division by log y is genuine (y > 1 for q ≥ 2, θ > 0). HOLDS.

## 23. S(ξ,η)

Paper 1559: S(ξ,η) := Σ_{h,k≤y} b(h)b(k)(h,k)^{1+ξ+η}/(h^{1+ξ}k^{1+η}). `Ssum θ P q ξ η` (`S5SsumDecomp.lean:24-27`), pp.parens: Σ_{h ∈ Icc 1 ⌊y⌋} Σ_{k ∈ Icc 1 ⌊y⌋} ((b(h)·b(k)) · gcd(h,k)^{(1+ξ)+η}) / (h^{1+ξ} · k^{1+η}). Bases are positive naturals cast to ℂ, so the cpows are principal. The record's verbatim block agrees with the file. Exact.

## 24. Lemma lem:Ssum(b)

Paper 1571-1573: assume RH; for Re ξ, Re η ≥ −1/4 − C/L and ε > 0, S(ξ,η) ≪_{ε,P,C} y^ε(1+|Im ξ|+|Im η|)^ε (implied constants may also depend on θ, line 360). `lemSsum_b hZ hθ hP0 C hε` (`S5SsumBound.lean:588-591`), pp.parens: ∃ K, ∀ q ≥ 2, ∀ ξ η with ((−1)/4) − C/L ≤ Re ξ, Re η: ‖S(ξ,η)‖ ≤ (K · y^ε) · ((1+|Im ξ|)+|Im η|)^ε. K after (θ, P, C, ε) and before q: the paper's dependence. The RH input is `hZ : ZetaRHBounds` (item 16), used only through `zeta_pm` and `inv_bounded_low` (via `exists_norm_zetaInv_le`), which is exactly the paper's use ("1/ζ ≪ (1+|Im|)^ε there by the Riemann hypothesis", line 1592). All q ≥ 2 and every real C are covered (Deviation 2: for the finitely many q with L < 8C, where the paper's range reaches below Re ξ = −3/8 and the contour argument does not apply as written, the finite-sum bound `norm_Ssum_le_trivial` closes the gap; the record's Finding 2 records this correctly). The finite sum `Ssum` has no junk. `norm_Ssum_le_of_re` is the main case Re ξ, Re η ≥ −3/8 with 0 ≤ K. The proof route (single Mellin integrals over common divisors instead of the paper's double integral and Euler product, Deviation 1) is a proof matter, not a statement matter, and the statement is the paper's. Exact (and stronger in q and C).

## 25. The trivial bound S ≪ L³

Paper 1803: "|S(ξ,η)| ≪ L³ trivially", used with |α|,|β| ≤ 3/L. `norm_Ssum_le_L3 hθ P C` (`S5SsumTrivial.lean:125-127`): ∃ K, ∀ q ≥ 2, |Re ξ|, |Re η| ≤ C/L → ‖S(ξ,η)‖ ≤ K · L³; K = (Σ|p_i|)² e^{4Cθ}(1/log 2 + θ)³ explicit in the proof. Hypotheses on the real parts only and no RH: stronger than the paper's use; the bound is indeed independent of Im ξ, Im η since |h^{−1−ξ}| = h^{−1−Re ξ}. Consumer: `S5TrivialPrep.lean:148` with C = 3. `norm_Ssum_le_trivial`: |S| ≤ y^{2+2R}(Σ|p_i|)² for Re ξ, Re η ≥ −R, the finite-sum bound used in item 24. HOLDS.

## 26. The integrand of D_κ and D*_κ

Paper 1700-1705: D_κ := (2πi)^{−1}∫_{(1)} g_κ(u;α,β,t)G(u)(q/π)^u ζ(1+α+β+2u) S(β+u,α+u) du/u; D*_κ the same with g_κ(u;−β,−α,t), ζ(1−α−β+2u), S(−α+u,−β+u). `Dker θ P q κ α β t u` (`S5Remaining.lean:30-32`), pp.parens: (((((g_κ(u)·G(u))·(q/π)^u)·ζ(((1+α)+β)+2u))·S(β+u, α+u))/u. `Dker θ P q κ (−β) (−α) t u` = g_κ(u;−β,−α,t) G(u) (q/π)^u ζ(1−β−α+2u) S(−α+u, −β+u)/u: exactly D*_κ's integrand, so `lineInt (Dker … (−β) (−α) t) 1` is D*_κ. Junk: `riemannZeta` at 1+α+β+2u is the junk value only at u = u₀ = −(α+β)/2, which lies on neither line Re u = 1 nor Re u = −1/4 (Re u₀ ∈ [−1/8, 1/8]); on the line Re u = −1/4 the argument has real part 1/2 + Re(α+β) ≠ 1. Division by u on lines Re u ≠ 0 only. Exact.

## 27. 𝓜_κ

Paper 1643-1647: for α+β ≠ 0, 𝓜_κ(α,β,t) := ζ(1+α+β)S(β,α) + 𝒳_κ(α,β,t)ζ(1−α−β)S(−α,−β). `Mk` (`S5DShift.lean:407-409`), pp.parens: (ζ((1+α)+β) · S(β,α)) + ((𝒳_κ · ζ((1−α)−β)) · S(−α,−β)). Exact for α+β ≠ 0. Minor point: at α+β = 0 the Lean expression evaluates `riemannZeta 1` (junk) and is not the paper's holomorphically extended 𝓜_κ; the docstring says so, every theorem about `Mk` in M5c assumes α+β ≠ 0 (items 29, 31, 32), and the consumer M5d defines the extension `MkExt` (`S5TwistDefs.lean:87-90`) without any value of ζ at 1 and proves `MkExt_eq_Mk` for α+β ≠ 0 from item 31. The paper's thm:twisted statement "𝓜_κ extends holomorphically to α+β = 0" (record M5b Finding 4) is therefore handled downstream in the way the record prescribed. HOLDS WITH MINOR POINTS.

## 28. The remaining integrals

Paper 1716-1724: on Re u = −1/4 the two remaining integrals are ≪ q^{−1/4}y^ε (uniformly for |t| ≤ q, |α|,|β| ≤ C₀/L, L ≥ 8C₀, κ ∈ {0,1}, ≪_{ε,C₀,P}). `remaining_integral_bound hZ hθ hP0 C₀ hε` (`S5Remaining.lean:130-136`), pp.parens: ∃ K, ∀ q ≥ 2, 8C₀ ≤ L, κ ≤ 1, ‖α‖,‖β‖ ≤ C₀/L, ∀ t: Integrable (v ↦ Dker(↑(−1/4) + v·I)) ∧ ‖lineInt Dker (−1/4)‖ ≤ (K · q^{−1/4}) · y^ε. The integrability conjunct makes the bound a statement about a genuine integral (a non-integrable lineInt would be 0 and the bound empty). The D*_κ integral is the instance (−β,−α), covered by the same universal statement since ‖−β‖ = ‖β‖. Uniform in all real t (paper: |t| ≤ q), which is right: on Re u = −1/4, |g_κ| ≪ (1+|t|+|v|)^{−1/4}(1+|v|) ≤ 1+|v| independently of t. K after (θ, P, C₀, ε), before q, κ, α, β, t: the paper's dependence. The convexity bound of line 1722 is not assumed (record Finding 1; `exists_norm_zeta_strip_le`, no RH, suffices against the Gaussian). Exact and stronger.

## 29. The shift of D_κ

Paper 1709-1712: for α+β ≠ 0, moving D_κ to Re u = −1/4 crosses u = 0 (residue giving 𝓜_κ's first term) and the pole u₀ = −(α+β)/2 of ζ(1+α+β+2u) with residue −(α+β)^{−1}g(u₀)G(u₀)(q/π)^{u₀}S((β−α)/2,(α−β)/2). `DK_shift` (`S5DShift.lean:306-314`): lineInt Dker 1 = ζ(1+α+β)·S(β,α) + Φ(u₀)/u₀ + lineInt Dker (−1/4), with Φ = `DPhi` = g_κ G (q/π)^u S(β+u,α+u) Z(1+α+β+2u)/2, Z(s) = (s−1)ζ(s) with Z(1) = 1 (`Zfun`, entire by `differentiable_Zfun`). I verified both residues by hand. At u₀: 1+α+β+2u₀ = 1, Z = 1, S(β+u₀,α+u₀) = S((β−α)/2,(α−β)/2), Φ(u₀)/u₀ = g G (q/π)^{u₀} S/2 · (−2/(α+β)) = −(α+β)^{−1} g(u₀)G(u₀)(q/π)^{u₀}S: the paper's residue with the upper sign, as the record states. At 0: Dker = Φ(u)/(u(u−u₀)), residue Φ(0)/(−u₀) = (g(0)G(0)S(β,α)(α+β)ζ(1+α+β)/2)·(2/(α+β)) = ζ(1+α+β)S(β,α) (g_κ(0) = 1 by `gK_zero`, G(0) = 1). Hypotheses q ≥ 2, L ≥ 8C₀, κ ≤ 1, ‖α‖,‖β‖ ≤ C₀/L (hence ≤ 1/8), α+β ≠ 0: the paper's. `ZetaRHBounds` enters only through the majorant of S on the strip (via `lemSsum_b`), which the paper also takes from lem:Ssum(b). Exact.

## 30. 𝒳_κ g_κ(u₁;−β,−α,t) = (q/π)^{−α−β} g_κ(u₀;α,β,t)

Paper 1712-1713. `XK_mul_gK_neg` (`S5DShift.lean:413-415`): XK κ q α β t · gK κ (−β) (−α) t ((α+β)/2) = (q/π)^{−α−β} · gK κ α β t (−(α+β)/2), for ‖α‖,‖β‖ ≤ 1/8 (so that the denominators are nonzero and the identity is not a junk 0 = 0). u₁ = (α+β)/2, u₀ = −(α+β)/2 as in the paper. Exact.

## 31. D_κ + 𝒳_κ D*_κ = 𝓜_κ + R_κ

Paper 1713-1716: the residues at u = 0 give 𝓜_κ, the residues at u₀ (in D_κ) and 𝒳_κ times that at u₁ (in D*_κ) cancel. `DK_add_XK_DKstar` (`S5DShift.lean:443-450`), pp.parens: lineInt Dker(α,β) 1 + 𝒳_κ · lineInt Dker(−β,−α) 1 = Mk + (lineInt Dker(α,β) (−1/4) + 𝒳_κ · lineInt Dker(−β,−α) (−1/4)), for α+β ≠ 0 and the hypotheses of item 29. I verified the cancellation by hand: the D*_κ residue at u₁ is +(α+β)^{−1}g(u₁;−β,−α)G(u₁)(q/π)^{u₁}S((β−α)/2,(α−β)/2) (residue 1/2 of ζ(1−α−β+2u) at u₁, divided by u₁; S(−α+u₁,−β+u₁) = S((β−α)/2,(α−β)/2)); multiplied by 𝒳_κ and using item 30, G even, (q/π)^{−α−β+u₁} = (q/π)^{u₀}, it equals +(α+β)^{−1}g(u₀;α,β)G(u₀)(q/π)^{u₀}S, the negative of D_κ's residue. The paper's line 1711 is correct as written (record M5c, "Findings"), and the Lean identity is the paper's. Consumer: `MkExt_eq_Mk` (`S5Twisted.lean:32-38`) is this identity rearranged.

Minor point: both sides are Bochner integrals, so the identity is meaningful only because both line integrals are genuine. On Re u = −1/4 integrability is on record (item 28); on Re u = 1 it follows from `integrable_DPhi_div` (`S5DShift.lean:273-278`, every c ∈ [−1/4, 1] and both poles) and Dker = u₀^{−1}(Φ/(u−u₀) − Φ/u) on the line, which is how the proof obtains the identity, but no named theorem states "Dker is integrable on Re u = 1". The consumer that identifies the l-sum with D_κ (M5d, `S5TwistDiag`) must have proved it for itself; not a defect of M5c's statement, a documentation point. HOLDS WITH MINOR POINTS.

## 32. The bound for D_κ + 𝒳_κ D*_κ − 𝓜_κ

`DK_add_XK_DKstar_sub_Mk_le hZ hθ hP0 C₀ hε` (`S5DShift.lean:509-514`): ∃ K, ∀ q ≥ 3, 8C₀ ≤ L, κ ≤ 1, ‖α‖,‖β‖ ≤ C₀/L, α+β ≠ 0, |t| ≤ q: ‖D_κ + 𝒳_κD*_κ − 𝓜_κ‖ ≤ (K · q^{−1/4}) · y^ε. Items 28 and 31 with 𝒳_κ ≪ e^{4C₀} (item 10; hence q ≥ 3 and |t| ≤ q). This is the paper's "the two remaining integrals are ≪ q^{−1/4}y^ε" before the factor (q−1)/2 (line 1723: q^{3/4+ε} after it), stated for the quantity the consumer needs. K after (θ, P, C₀, ε). Exact.

## 33. Supporting results of M5c

`zetaInv := Function.update (s ↦ (ζ s)⁻¹) 1 0`: 1/ζ off s = 1, 0 at s = 1 (the genuine value of the holomorphic 1/ζ), `differentiableAt_zetaInv_one` unconditional. `exists_norm_zetaInv_le hZ hε hε1`: ∃ C ≥ 0, ‖zetaInv s‖ ≤ C(|Im s|+3)^ε on Re s ≥ 1/2 + ε (0 < ε ≤ 1/16), from `zeta_pm` and `inv_bounded_low`; the s = 1 point is covered by zetaInv 1 = 0 ≤ C·3^ε, so the exclusion of item 16(a) costs nothing here. `LSeries_muCop`: Σ_{(m,d)=1} μ(m)m^{−s} = E_d(s)^{−1} zetaInv(s) for Re s > 1 (absolutely convergent; `Efac d s = Π_{p∣d}(1 − p^{−s})` nonzero for Re s ≥ 1/2 by `Efac_ne_zero`, so the inverse is genuine). `Ud θ P q ξ d = Σ_{h ≤ y, d ∣ h} b(h)/h^{1+ξ}`, `Ssum_eq_sum_Ud` (unconditional Möbius decomposition over common divisors), `Ud_eq_lineInt` (U_d(ξ) = (2πi)^{−1}∫_{(1)} Ψ_d for d ≥ 1, Re ξ ≥ −1/2, with integrability and the summability of the integrals of the norms proved before the interchange). None of these is a paper statement; each is correctly stated and junk-free. HOLDS.

## 34. The records' claims about the paper and their declared deviations

Checked against the TeX:

* M5a, Findings 1-3 (growth bound for Ξ implicit at line 1484; the identity of 1483-1486 used only at (s₁,s₂); Stirling cited in a stronger form than needed): all three are accurate readings of lines 1483-1489 and 1512-1515, and none is an error of the paper.
* M5a, Finding 4 (Section 5 cites no result of AF26; the only arXiv:2608.* bibliography item is 2608.16034 at line 2586; RH enters Section 5 only through Lemma lem:zetaRH, used at lines 1592 and 1602): confirmed by grep (`2608` occurs only at line 2586; `lem:zetaRH` is referenced at lines 1129, 1131, 1328, 1343, 1602, and line 1592 invokes "the Riemann hypothesis" for 1/ζ). The record's correction of the M4d plan sentence is right.
* M5a, Deviations 1-4: verified in items 2, 7, 9-12 (Deviation 5, the renaming of `Hker` to `afeMaj`, and Deviation 6, repairs to proofs, do not touch statements).
* M5b, Findings 1-2: verified in item 16. Finding 3 (thm:twisted uses only lem:Ssum(b), line 1723; lem:Mstar uses (a), line 1780; lem:trivial uses the trivial bound, line 1803): consistent with the text read (lines 1716-1724, 1803); line 1780 was not read. Finding 4 (𝓜_κ is defined for α+β ≠ 0 only, lines 1643-1647, and the extension must be a separate holomorphic function in Lean): correct, and realised as `MkExt` in M5d.
* M5b, Deviations 1-6: verified in items 16, 19-22. Deviation 3 (Rankin's trick instead of the paper's dyadic blocks) is a proof matter; the statements are the paper's.
* M5c, Findings 1-4: Finding 1 (convexity bound not needed; the linear bound `riemannZeta_linear_growth` of `Upstream/RvM/ZetaGrowth.lean:87-88`, ‖ζ(s)‖ ≤ (5/2 + δ^{−1})|Im s| for Re s ≥ δ, |Im s| ≥ 1, exists with that statement) correct; Finding 2 (the range of lem:Ssum(b) for small q) correct, see item 24; Finding 3 (at z = −ξ the integrand of line 1590 has the zero of 1/ζ, not a pole) correct; Finding 4 (the trivial bound needs only the real parts) correct, item 25. The residue check of line 1711 ("upper sign for D_κ, including the factor 1/2") is confirmed by my own computation in items 29 and 31.
* M5c, Deviations 1-7: verified in items 24, 26-32.
* The "Verbatim: the main statements" block of PAPER1-M5c.md agrees with the files (`Ssum`, `lemSsum_b`, `norm_Ssum_le_L3`, `Dker`, `Mk`, `DK_add_XK_DKstar`); the verbatim `ZetaRHBounds` block of PAPER1-M5b.md agrees with `ZetaRH.lean`.
* Line numbers quoted by the records were spot-checked (1450-1469, 1471-1480, 1495-1508, 1522-1529, 1536-1543, 1559-1561, 1563-1574, 1577, 1643-1659, 1700-1724, 1803, 1082-1091) and are right.

Minor points: (a) M5a's table marks `afe_identity` as "weaker"; the formalised domain is the full polydisc |z_j − 1/2| ≤ 1/8 (item 8), which is all the paper uses, so "exact on the paper's domain of use" would be the more precise label. (b) M5a's "Lemma lem:stirling(c)" row defers "real and even" to M5b; M5b and M5c did not take it up (it belongs to thm:cont, M5e, outside this group). HOLDS WITH MINOR POINTS.

## Documentation points

1. (Item 10) `exists_norm_XK_le` carries the standing hypothesis ‖α‖,‖β‖ ≤ 1/8 beside ‖α‖,‖β‖ ≤ C₀/L; harmless for every consumer (all have L ≥ 8C₀), but a reader of the statement alone should know that it says nothing when C₀/L > 1/8. The docstring says this.
2. (Item 16) `ZetaRHBounds` is a hypothesis, not a theorem; RH ⇒ `ZetaRHBounds` (Titchmarsh §14.2 plus Cauchy and continuity) is not formalised, so the final theorem must list `ZetaRHBounds` next to GRH, and its documentation must name Titchmarsh §14.2 as the literature input. `inv_bounded_low` is stated off s = 1 (paper: the holomorphic 1/ζ there); `deriv_bounds` has no ζ ≠ 0 conjunct (implied by `zeta_pm`).
3. (Item 27) `Mk` at α+β = 0 is not the paper's 𝓜_κ (junk `riemannZeta 1`); every M5c theorem assumes α+β ≠ 0; the extension is `MkExt` (M5d). Any future consumer must use `MkExt` on the full polydisc.
4. (Item 31) No named theorem states the integrability of `Dker` on Re u = 1; it is derivable from `integrable_DPhi_div` and the decomposition Dker = u₀^{−1}(Φ/(u−u₀) − Φ/u), and `remaining_integral_bound` states it on Re u = −1/4. A one-line lemma would make `DK_add_XK_DKstar` self-documenting.
5. (Item 8) The record's "weaker" label for `afe_identity` could read "exact on the paper's domain of use".
6. (Items 24, 25) `lemSsum_b` and `norm_Ssum_le_L3` give `∃ K` without `0 ≤ K` (harmless; `norm_Ssum_le_of_re` and `lemSsum_b_nonneg` have it).
7. (Item 20) The constant of `lemG_second` is uniform in c ∈ [0, c₀]; the paper's ≪_{c,ε} is weaker. Consumers should pass c₀ = 4C₀, as `S5TwistOff` does.

## What was not checked

* Proofs: the files are kernel-checked (axioms verified); proof bodies were read only where a statement's meaning depended on them (the residue computations of items 29 and 31 were redone by hand from the definitions, not from the Lean proofs).
* Lemma lem:stirling(c) (lines 1501-1504): not in group D's scope (M2b, M5e).
* Lemma lem:Ssum(a) (lines 1564-1570, proof 1593-1646), Theorem thm:twisted's expansion, off-diagonal and holomorphy (M5d), Lemmas lem:Mstar, lem:trivial and Theorem thm:cont (M5d/M5e), and the Theorem 7.2 (thm:moments) assembly itself: outside group D. Of the assembly I checked only that the in-tree consumer chain compiles with group D's statements (`thm_twisted`, `MkExt_eq_Mk`: axioms clean) and that the group D results are used there with the hypotheses the paper has (prime q, L ≥ 8C₀, |t| ≤ q, C₀ ≥ 1, θ < 1/2).
* The truth of `ZetaRHBounds` was checked by the classical argument from Titchmarsh §14.2 as cited by the paper, not against a copy of Titchmarsh.
* The M1 character-sum lemmas `sum_even/odd_nonprincipal_char_pairs`, M3a's `rootNumber_mul_rootNumber_inv`, M3b's `lineIntegral_shift`, M4b's digamma bound and the vendored `completedLSym_one_sub` were read as statements only; they were reviewed in their own milestones.
* No numerical or Lean counterexample search was needed: no candidate FAIL arose.
