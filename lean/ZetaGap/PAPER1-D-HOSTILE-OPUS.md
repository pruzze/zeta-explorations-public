Status: 2026-12-12 11:56 CET, hostile statement-fidelity review of group D (milestones M5a, M5b, M5c of the Lean formalization of paper 1), by Claude (Opus subagent). Worktree detached at commit ad8a89d (`/private/tmp/.../scratchpad/wt-review`), read-only; `git status --short` was empty at the end. The 21 Lean files of the three milestones are unchanged between their milestone commits (027aba4, adcb2f0, 7ab9f7f) and ad8a89d (`git diff --stat`: empty), and the paper `after-grh/paper1-arxiv/cgg-family-arxiv.tex` is unchanged since the milestones, so the line numbers below refer to the file at ad8a89d. Read: the records `lean/ZetaGap/PAPER1-M5a.md`, `PAPER1-M5b.md`, `PAPER1-M5c.md` (no HOSTILE file and no other review was opened); the paper lines 55-80 (standing assumption q prime), 215-227 (θ, P, b(n), M), 346-356, 1082-1131 (lem:zetaRH and its Section 4 consumers), 1320-1346, 1440-1866 (all of Section 5), 2036-2056 and 2088-2113 (the Theorem 7.2 assembly and lem:R1, the consumers of lem:orth), and the bibliography (2548-2647); the statements and definitions of `ZetaRH.lean`, `S5Defs.lean`, `S5Stirling.lean`, `S5GBound.lean`, `S5XBound.lean`, `S5VBound.lean`, `S5Orth.lean`, `S5PoleShift.lean`, `S5XiBound.lean`, `S5AFE.lean`, `S5Divisor.lean`, `S5LemG.lean`, `S5Perron.lean`, `S5BMellin.lean`, `S5ZetaInv.lean`, `S5SsumDecomp.lean`, `S5SsumMellin.lean`, `S5SsumBound.lean`, `S5SsumTrivial.lean`, `S5Remaining.lean`, `S5DShift.lean`, and the base definitions they rely on (`lineInt`, `kappa`, `nonprincipal`, `Lq`, `ylen`, `bcoef`, `completedLSym`). Run (with `lake env lean`, PATH with `~/.elan/bin`, scratch files under `scratchpad/review-scratch-D/`): `Axioms.lean` (`#print axioms` on 37 main and supporting theorems), `Parens.lean` (`set_option pp.parens true`, `#check` of 10 main statements and `#print` of 9 definitions), `Consumers.lean` (five consumer tests, T1-T5, all compile without error). Grep over the 21 files for `sorry|admit|native_decide|axiom|implemented_by|extern|structure|class`: only `structure ZetaRHBounds` (ZetaRH.lean:69).

# Review D: statement fidelity of M5a, M5b, M5c (paper 1, Section 5 first half)

## Verdicts

| # | Item (record) | Lean | Paper lines | Verdict |
| --- | --- | --- | --- | --- |
| 1 | γ_κ (M5a) | `gammaK` | 1450 | HOLDS |
| 2 | Ξ, entire, Ξ = γ_κ L (M5a, Dev. 1) | `XiL`, `differentiable_XiL`, `XiL_eq_gammaK_mul(_of_re_pos)` | 1451 | HOLDS |
| 3 | Functional equation, ε(χ)ε(χ̄) = 1 (M5a) | `XiL_one_sub`, `rootNumber_mul_inv_eq_one` | 1452-1454 | HOLDS |
| 4 | G, s₁, s₂, g_κ, 𝒱_κ, 𝒳_κ and the (2πi)^{-1}∫ convention (M5a) | `Gfun`, `s1`, `s2`, `gK`, `VKer`, `VKc`, `VK`, `XK`, `lineInt` | 1455-1467 | HOLDS |
| 5 | Poles of g_κ at Re u ≤ −3/8 (M5a) | `differentiableAt_gK`, `differentiableOn_gK` | 1468 | HOLDS |
| 6 | Independence of the line in 𝒱_κ (M5a) | `VKc_eq`, `VK_eq_VKc`, `integrable_VKer_line` | 1468-1469 | HOLDS |
| 7 | Proposition prop:afe (M5a, Dev. 2, 3) | `afe`, `afe_prod`, `summable_afeTerm`, `tsum_afeTerm_eq_iterated` | 1471-1480 | HOLDS |
| 8 | Proof identity Ξ(z₁)Ξ(z₂) = I + I (M5a, declared weaker) | `afe_identity`, `Ifun_eq_tsum`, `gammaK_ratio_eq_XK` | 1483-1489 | HOLDS WITH MINOR POINTS |
| 9 | lem:stirling(a) (M5a) | `exists_norm_gK_le` | 1495-1497 | HOLDS |
| 10 | lem:stirling(b), first clause (M5a, declared stronger) | `exists_norm_XK_le` | 1498-1499 | HOLDS WITH MINOR POINTS |
| 11 | lem:stirling(b), 𝒳_κ(0,0,t) = 1 (M5a) | `XK_zero_zero` | 1500 | HOLDS |
| 12 | lem:stirling, last clause (M5a) | `exists_norm_VK_le` (+ `_large`, `_small`) | 1507-1508, 1516-1519 | HOLDS |
| 13 | lem:orth (M5a) | `orth`, `orth_nat` | 1522-1529 | HOLDS |
| 14 | Supporting analytic inputs (M5a) | `exists_Gamma_two_sided`, `lineInt_shift_simple_pole`, `exists_norm_XiL_strip_le`, `exists_norm_afePhi_le` | (implicit, 1484, 1512-1519) | HOLDS |
| 15 | lem:zetaRH as hypothesis structure (M5b, Dev. 1, 2) | `ZetaRHBounds`, `ZetaRHBounds.riemannZeta_ne_zero` | 1082-1100 | HOLDS WITH MINOR POINTS |
| 16 | τ_j and the divisor bound (M5b) | `tauJ`, `tauJ_two`, `exists_card_divisors_le`, `exists_tauJ_le` | 1546 | HOLDS |
| 17 | lem:G, first clause (M5b, Dev. 4, 5) | `lemG_first`, `GCond` | 1536-1540 | HOLDS |
| 18 | lem:G, second clause (M5b, declared stronger) | `lemG_second`, `lemGTerm` | 1540-1543 | HOLDS WITH MINOR POINTS |
| 19 | Perron integral (M5b, Dev. 6) | `perron_lineInt`, `perronKer`, `integrable_perronKer` | 1577 | HOLDS |
| 20 | P̂ (M5b) | `Phat` | 1560 | HOLDS |
| 21 | b(h) as a Mellin integral (M5b) | `bcoef_eq_lineInt`, `lineInt_cpow_mul_Phat` | 1577-1580 | HOLDS |
| 22 | S(ξ,η) (M5c) | `Ssum` | 1558-1559 | HOLDS |
| 23 | lem:Ssum(b) (M5c, Dev. 1, 2) | `lemSsum_b`, `norm_Ssum_le_of_re` | 1572-1573 | HOLDS |
| 24 | \|S\| ≪ L³ trivially (M5c) | `norm_Ssum_le_L3` | 1804-1805 | HOLDS |
| 25 | D_κ, D*_κ and the integrand (M5c) | `Dker`, `lineInt (Dker …) 1` | 1698-1706 | HOLDS WITH MINOR POINTS |
| 26 | Remaining integrals ≪ q^{−1/4}y^ε (M5c, Dev. 6, 7) | `remaining_integral_bound` | 1719-1725 | HOLDS |
| 27 | Shift of D_κ, residues at 0 and u₀ (M5c, Dev. 4) | `DK_shift`, `DPhi`, `Zfun`, `differentiable_Zfun` | 1709-1715 | HOLDS |
| 28 | 𝒳_κ g_κ(u₁;−β,−α) = (q/π)^{−α−β} g_κ(u₀;α,β) (M5c) | `XK_mul_gK_neg` | 1714-1717 | HOLDS |
| 29 | Cancellation, D_κ + 𝒳_κD*_κ = 𝓜_κ + R_κ (M5c) | `DK_add_XK_DKstar`, `DK_add_XK_DKstar_sub_Mk_le` | 1709-1725 | HOLDS |
| 30 | 𝓜_κ (M5c, Dev. 5) | `Mk` | 1643-1647 | HOLDS WITH MINOR POINTS |
| 31 | Supporting M5c objects (1/ζ, E_d, Möbius series, U_d) | `zetaInv`, `exists_norm_zetaInv_le`, `Efac`, `LSeries_muCop`, `LSeries_muDvd`, `Jfun`, `Ud`, `Ssum_eq_sum_Ud`, `Ud_eq_lineInt`, `norm_Ud_le` | (proof of 1572-1573) | HOLDS |
| 32 | Declared deviations, all three records | M5a 1-6, M5b 1-6, M5c 1-7 | — | HOLDS WITH MINOR POINTS |
| 33 | "No paper error" and the remarks on the paper, all three records | — | — | HOLDS WITH MINOR POINTS |
| 34 | Axioms | 37 theorems | — | HOLDS |

No item is FAIL. No rule violation was found (no `sorry`, no axiom beyond the standard three, no hypothesis structure other than `ZetaRHBounds`, English only in the files read). The "minor points" are documentation points (line numbers, naming, notes for consumers), listed per item and collected at the end.

## 1. γ_κ

`gammaK κ q s = ((q : ℂ) / π) ^ (s / 2) * Γ((s + κ)/2)` (S5Defs.lean:46-47) is line 1450 verbatim; the base q/π is a positive real, so cpow is the principal power with no junk for q ≥ 1. `gammaK_ne_zero` requires Re s + κ > 0, which is where Γ has no pole. HOLDS.

## 2. Ξ

`XiL χ s := π^{κ/2} · completedLSym χ s` with `completedLSym χ s = q^{s/2} · completedLFunction χ s` (Upstream/ThmE/CountByIntegralChi.lean:42-43). Mathlib's completed L-function is Γ_ℝ(s+κ)L(s,χ) for χ ≠ 1, and Γ_ℝ(s+κ) = π^{−(s+κ)/2}Γ((s+κ)/2), so π^{κ/2}q^{s/2}Γ_ℝ(s+κ) = (q/π)^{s/2}Γ((s+κ)/2) = γ_κ(s). `XiL_eq_gammaK_mul` (S5Defs.lean:203) proves exactly this wherever Γ_ℝ(s+κ) ≠ 0, which excludes only the poles of Γ, i.e. the points where the literal product would be a Mathlib junk 0. The deviation (Ξ defined as the entire function rather than as the product) is the faithful choice: the paper calls Ξ "an entire function" (1451), meaning the continuation. `differentiable_XiL` needs χ ≠ 1, which is the paper's domain (non-principal χ). HOLDS.

## 3. Functional equation

Paper (1452-1453): Ξ(s,χ) = ε(χ)Ξ(1−s,χ̄), ε(χ) = τ(χ)/(i^κ q^{1/2}). Lean (S5Defs.lean:179): `XiL χ (1 - s) = rootNumber χ * XiL χ⁻¹ s` for primitive χ. This is the paper's identity with s ↦ 1−s; with ε(χ)ε(χ̄) = 1 (`rootNumber_mul_inv_eq_one`) the two forms are equivalent (apply the Lean form to χ̄ and multiply by ε(χ)). Mathlib's `rootNumber χ` is `gaussSum χ stdAddChar / I^(0 or 1) / N^(1/2)`, with the exponent of I equal to κ (`kappa`: 0 iff χ(−1) = 1, ExplicitFormula.lean:34) and N = q; this is τ(χ)/(i^κ q^{1/2}). χ̄ is `χ⁻¹`, which agrees with complex conjugation on units and is 0 on non-units (χ⁻¹ a = χ(Ring.inverse a)). For q prime every χ ≠ 1 is primitive (`isPrimitive_of_prime`), so the primitivity hypothesis costs nothing on the paper's domain. HOLDS.

## 4. G, s₁, s₂, g_κ, 𝒱_κ, 𝒳_κ

Checked against 1455-1467 with `#print` under `pp.parens`:

* `gK κ α β t u = (Γ((s1+u+κ)/2) · Γ((s2+u+κ)/2)) / (Γ((s1+κ)/2) · Γ((s2+κ)/2))`; s1 = 1/2+α+it, s2 = 1/2+β−it (signs of it as in 1456-1457).
* `VKer κ x α β t u = ((gK · ↑(π x)^(−u)) · G(u)) / u`; `VK = lineInt (VKer …) 1`.
* `XK κ q α β t = ((q/π)^((−α)−β) · (Γ((1−s2+κ)/2) Γ((1−s1+κ)/2))) / (Γ((s1+κ)/2) Γ((s2+κ)/2))`. Numerator order (1−s₂ first) as in 1465.
* `lineInt f c = (2π)⁻¹ ∫ f(c + t i) dt` (ContourStatement.lean:28). With u = c + it, du = i dt, so this is (2πi)^{−1}∫_{(c)} f(u)du, upward orientation. Correct.

Junk: the denominator of g_κ and 𝒳_κ is nonzero for ‖α‖,‖β‖ ≤ 1/8 (`gK_den_ne_zero`: real parts ≥ 3/16 > 0). (πx)^{−u} has base πx > 0 in every statement that bounds or shifts 𝒱_κ (x > 0 is a hypothesis); at x = 0 the term is killed by χ(0) = 0 in `afe` (item 7). HOLDS.

## 5. Poles of g_κ

`differentiableAt_gK`: g_κ is complex-differentiable at every u with Re u > −3/8 for ‖α‖,‖β‖ ≤ 1/8. The numerator poles are at (s_j+u+κ)/2 = −n, i.e. Re u = −1/2 − Re(α or β) − κ − 2n ≤ −3/8, so the paper's sentence is exactly the content stated. HOLDS.

## 6. Independence of the line

`VKc_eq`: for x > 0 and c, c' > 0, the integrals on Re u = c and c' agree; proved by `lineIntegral_shift` with a Gaussian majorant, and `integrable_VKer_line` gives integrability on each line, so 𝒱_κ is a genuine integral, not a junk 0. The record's "x > 0 explicit" is a real hypothesis that the paper leaves implicit (x = mn/q > 0 in every use with χ(m)χ̄(n) ≠ 0). HOLDS.

## 7. Proposition prop:afe

`afe` (S5AFE.lean:562), printed with `pp.parens`:

L(s1 α t, χ) · L(s2 β t, χ⁻¹) = (Σ'm Σ'n ((χ m · χ⁻¹ n)/(m^{s1} · n^{s2})) · VK κ ((m·n)/q) α β t) + XK κ q α β t · (Σ'm Σ'n ((χ m · χ⁻¹ n)/(m^{1−s2} · n^{1−s1})) · VK κ ((m·n)/q) (−β) (−α) t), with κ = `kappa χ`, hypotheses q prime, χ ≠ 1, ‖α‖,‖β‖ ≤ 1/8, t real.

This is 1474-1478 verbatim: the second sum has m^{1−s₂}n^{1−s₁} and 𝒱_κ(·;−β,−α,t), and the second double sum is the argument of the multiplication by 𝒳_κ. The sums run over ℕ; m = 0 or n = 0 terms vanish since χ(0) = 0 for q > 1 (`char_natCast_zero`), so Σ_{m,n∈ℕ} = Σ_{m,n≥1}. The tsums are not junk: `summable_afeTerm` proves absolute summability over ℕ × ℕ, and `tsum_afeTerm_eq_iterated` gives iterated = double. "Non-principal χ of parity κ" as χ ≠ 1 with κ := `kappa χ` is the paper's reading (for q > 2 a character in the paper's parity class κ has `kappa χ = κ`; for q = 2 there is no non-principal character, so the statement is vacuous there exactly as in the paper). HOLDS.

## 8. The identity in the proof of prop:afe

The record declares `afe_identity` "weaker" (stated only at (z₁,z₂) = (s₁,s₂), ‖α‖,‖β‖ ≤ 1/8). This is the only use (1487); the general identity is a proof device. The weakening suffices for its consumer (`afe_prod`, which compiles). `Ifun` is internal and does not appear in `afe`. Minor point: the record's row "Proof of prop:afe … (1483-1486)" is accurate; nothing to correct. HOLDS WITH MINOR POINTS (documentation only: `Ifun` is defined for general z₁, z₂ but only proved to satisfy the identity at (s₁,s₂); a future reader should not cite `Ifun` for the general identity).

## 9. lem:stirling(a)

`exists_norm_gK_le c₁ c₂ (hc₁ : −3/8 < c₁) (hc : c₁ ≤ c₂)`: ∃ C ≥ 0, ∀ κ ≤ 1, ∀ α β with ‖α‖,‖β‖ ≤ 1/8, ∀ t u with c₁ ≤ Re u ≤ c₂, ‖g_κ(u)‖ ≤ (C · ((1+|t|)+|Im u|)^{Re u}) · (1+|Im u|). Quantifier order: C depends on (c₁,c₂) only and is uniform in κ, α, β, t, as in "≪_𝒞 … uniformly for |α|,|β| ≤ 1/8, κ ∈ {0,1} and real t" (1493-1497). A compact 𝒞 ⊂ (−3/8,∞) lies in such an interval. The base (1+|t|+|Im u|) ≥ 1, so rpow with a possibly negative exponent is genuine. HOLDS.

## 10. lem:stirling(b), first clause

`exists_norm_XK_le`: ∃ K > 0, ∀ C₀ q, 3 ≤ q → ∀ κ ≤ 1, ∀ α β, ‖α‖,‖β‖ ≤ 1/8 → ‖α‖,‖β‖ ≤ C₀/L → ∀ t, |t| ≤ q → ‖𝒳_κ(α,β,t)‖ ≤ K e^{4C₀}. K is absolute (chosen before C₀), as "≪ e^{4C₀}" requires; q need not be prime (stronger). The extra hypothesis ‖α‖,‖β‖ ≤ 1/8 is the standing hypothesis of line 1455 under which 𝒳_κ is defined; it is implied by ‖α‖ ≤ C₀/L whenever L ≥ 8C₀, which is the hypothesis of every consumer (thm:twisted, 1650-1651). Test T1 (`Consumers.lean`) derives the bound in thm:twisted's form (q prime, C₀ ≥ 1, L ≥ 8C₀, |t| ≤ q, ‖α‖,‖β‖ ≤ C₀/L, no separate 1/8 hypothesis) from `exists_norm_XK_le`: it compiles. Sanity check of the constant: |(q/π)^{−α−β}| ≤ e^{2C₀}·O(1) and each Gamma ratio is ≍ (1+|t|)^{−Re(α+β)/2}, with (1+|t|) ≤ q, giving e^{4C₀} overall; the paper's exponent is reproduced. HOLDS WITH MINOR POINTS (documentation: the 1/8 hypothesis is redundant in the intended use; T1 shows how to discharge it).

## 11. 𝒳_κ(0,0,t) = 1

`XK_zero_zero κ q t` with no hypothesis. At α = β = 0, 1 − s₂ = s₁ and 1 − s₁ = s₂ (`one_sub_s2`, `one_sub_s1`), (q/π)^0 = 1, and the quotient is `div_self` with the denominator Γ((1/2+it+κ)/2)Γ((1/2−it+κ)/2) ≠ 0 (real parts ≥ 1/4). A genuine 1/1, not a junk value. HOLDS.

## 12. lem:stirling, last clause

`exists_norm_VK_le B (hB : 1 ≤ B)`: ∃ C ≥ 0, ∀ κ ≤ 1, ∀ α β with ‖α‖,‖β‖ ≤ 1/8, ∀ t x, 0 < x → ‖𝒱_κ(x;α,β,t)‖ ≤ C · (1 + x/(1+|t|))^{−B}. This is 1507-1508; C depends on B only. 𝒱_κ is a genuine integral for x > 0 (item 6), so the bound is not satisfied by a junk 0. Consumer test T4 derives the paper's line 1689 form |𝒱_κ(mn/q)| ≪ (1 + l₁²/2)^{−3} from x ≥ q l₁², |t| ≤ q at B = 3: it compiles. The residue claim of the proof ("crosses only u = 0 with residue 1", 1518) is formalised as `gK_zero` (g_κ(0) = 1) and `Gfun_zero`. HOLDS.

## 13. lem:orth

`orth` (a, b ∈ ZMod q nonzero) and `orth_nat` (a, b ∈ ℕ, `Nat.Coprime (a*b) q`):

Σ_{χ ∈ nonprincipal q, χ(−1) = (−1)^κ} χ(a)χ⁻¹(b) = ((q−1)/2)·(1_{a≡b} + (−1)^κ·1_{q∣a+b}) − 1_{κ=0},

for q prime and κ ≤ 1. `nonprincipal q` is `univ.filter (· ≠ 1)` (Defs.lean:60), i.e. χ ≠ χ₀. The paper's hypothesis (ab,q) = 1 is `Nat.Coprime (a*b) q`; a ≡ −b (mod q) is q ∣ a+b. Exact. For q = 2 both sides are 0 (no non-principal character; RHS (1/2)(1+(−1)^κ) − 1_{κ=0} = 0), so "holds also for q = 2" (record) is correct. Test T2 instantiates `orth_nat` at b = 1, the form consumed by lem:R1 (paper 2045, 2051), from `Nat.Coprime n q`: compiles. HOLDS.

## 14. Supporting analytic inputs of M5a

* `exists_Gamma_two_sided` (S5Stirling.lean:349): for 0 < a₀ ≤ a₁, c(1+|y|)^{a−1/2}e^{−π|y|/2} ≤ |Γ(a+iy)| ≤ C(1+|y|)^{a−1/2}e^{−π|y|/2} on a₀ ≤ a ≤ a₁. True (Stirling on a compact a-range, a₀ > 0 avoids the poles).
* `lineInt_shift_simple_pole` (S5PoleShift.lean:230): Φ holomorphic on a set containing the closed strip, a < Re p < b, a strip majorant B(y) integrable and → 0 at ±∞; then lineInt(Φ/(·−p)) b − lineInt(Φ/(·−p)) a = Φ(p). Correct sign (b to the right of a, positive residue Φ(p)) and normalisation (lineInt already contains (2π)^{−1}, and (2πi)^{−1}∫ around a simple pole gives Φ(p)).
* `exists_norm_XiL_strip_le`: ‖Ξ(s,χ)‖ ≤ C(|Im s|+4)e^{2|Im s|} on −2 ≤ Re s ≤ 3, |Im s| ≥ 1, χ primitive; C depends on q and χ. Used only inside the fixed-χ identity `afe_identity`, where non-uniformity in q is harmless.

HOLDS.

## 15. ZetaRHBounds (lem:zetaRH)

The structure (ZetaRH.lean:69-103) has five fields, each "∀ ε ∈ (0, 1/16], ∃ C, ∀ s in the region, …". Clause-by-clause against 1083-1091:

* `zeta_pm`: σ ≥ 1/2+ε, |t| ≥ 2 ⇒ ζ(s) ≠ 0 ∧ ‖ζ(s)‖ ≤ C(|t|+3)^ε ∧ ‖ζ(s)⁻¹‖ ≤ C(|t|+3)^ε. Clause "|ζ(s)|^{±1} ≤ C(ε)(|t|+3)^ε" (1084-1085).
* `deriv_bounds`: σ ≥ 1/2+2ε, |t| ≥ 2, j ≤ 3 ⇒ ‖ζ^{(j)}(s)‖, ‖(1/ζ)^{(j)}(s)‖ ≤ C(|t|+3)^ε (1085-1087), as `iteratedDeriv j riemannZeta s` and `iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s`.
* `logDeriv_bound`: σ ≥ 1/2+2ε, |t| ≥ 2 ⇒ ζ(s) ≠ 0 ∧ ‖ζ'(s)/ζ(s)‖ ≤ C(|t|+3)^{2ε} (1087-1088).
* `compact_bounds`: 1/2+2ε ≤ σ ≤ 2, |t| ≤ 2, |s−1| ≥ 1/4 ⇒ ζ(s) ≠ 0, ζ^{(j)}, (1/ζ)^{(j)} (j ≤ 3) and ζ'/ζ bounded by C (1088-1090; "the same functions" read as all of them, including j = 0, i.e. ζ and 1/ζ).
* `inv_bounded_low`: σ ≥ 1/2+ε, |t| ≤ 2, s ≠ 1 ⇒ ζ(s) ≠ 0 ∧ ‖ζ(s)⁻¹‖ ≤ C (1090-1091).

Truth under RH (so that the structure is not a false hypothesis making its consumers vacuous). I checked each field against Titchmarsh §14.2 as the paper cites it (Theorem 14.2 and (14.2.5)-(14.2.6): under RH, log ζ(s) = O((log t)^{2−2σ+ε}) uniformly for σ ≥ σ₀ > 1/2, hence ζ(s), 1/ζ(s) = O(t^ε), and ζ'/ζ(s) = O(t^{2ε}) in the stated ranges); for σ ≥ 1 the classical bounds ζ, 1/ζ, ζ'/ζ ≪ log t, and for σ ≥ 2 the trivial bounds |ζ| ≤ ζ(2), |1/ζ| ≤ ζ(2):
* `zeta_pm` and `logDeriv_bound`: true, uniformly in σ ≥ 1/2+ε (respectively 1/2+2ε) and |t| ≥ 2; nonvanishing is RH on σ > 1/2 plus ζ ≠ 0 on σ ≥ 1.
* `deriv_bounds`: Cauchy's formula on the disc of radius ε about s stays in σ ≥ 1/2+ε, |t| ≥ 2−ε ≥ 2−1/16; the strip 2−ε ≤ |t| < 2 is covered by continuity of 1/ζ on σ ∈ [1/2+ε, 2] (no zero there under RH, s = 1 not in it) and the trivial bound on σ ≥ 2. True, with C(ε) carrying j!ε^{−j}.
* `compact_bounds`: the region is compact and lies in the open set {Re s > 1/2} ∖ {1} on which ζ has no zero under RH (the real segment [1/2+2ε, 3/4] has ζ < 0); ζ^{(j)}, (1/ζ)^{(j)}, ζ'/ζ are continuous there. True.
* `inv_bounded_low`: 1/ζ → 0 at s = 1, is continuous and zero-free on the rest of the compact part, and |1/ζ| ≤ ζ(2) on σ ≥ 2. True.

Junk values: `riemannZeta 1` is excluded from every region (|t| ≥ 2, |s−1| ≥ 1/4, s ≠ 1). `iteratedDeriv j f s` is local (iteratedDeriv (n+1) f = deriv (iteratedDeriv n f), and `deriv` at s depends only on the germ at s), and every region lies in an open set on which ζ and, under RH, 1/ζ are holomorphic; so the fields speak of the genuine derivatives. Every bound on ζ⁻¹ or ζ'/ζ is paired with ζ(s) ≠ 0 in the same field or, for `deriv_bounds`, in `zeta_pm` on a larger region, so no bound is satisfiable by Lean's 0⁻¹ = 0. Uniformity in ε: one existential C per ε, depending on ε only, as in the paper. No modulus or character enters (the lemma is about ζ only), so the uniformity-in-q and imprimitive-character questions of the brief do not arise for this structure. `LindelofBounds` and every other hypothesis structure are absent from the 21 files of group D (grep).

Deviation 1 (`inv_bounded_low` off s = 1) is weaker than the paper at the single point s = 1, where the paper's 1/ζ is the holomorphic function with value 0. The weakening suffices for its consumers in this group: `exists_norm_zetaInv_le` (S5ZetaInv.lean:106) bounds the holomorphic `zetaInv` (value 0 at s = 1) on all of Re s ≥ 1/2+ε, including s = 1. `ZetaRHBounds.riemannZeta_ne_zero` (ζ ≠ 0 on Re s > 1/2, s ≠ 1) is a correct consequence.

Minor points (documentation only): (i) the implication RH ⇒ `ZetaRHBounds` is not formalised; every RH-conditional theorem of the group (items 23, 26, 27, 29, 31) is conditional on this structure, which is true under RH but is literature input; it should be listed in the capstone's inventory of carried hypotheses next to whatever discharges RH. (ii) The record (M5b, line 66 of the record) attributes `compact_bounds`'s reading "ζ^{(j)}, (1/ζ)^{(j)} (j ≤ 3) and ζ'/ζ"; the paper's "the same functions" also includes |ζ|^{±1}, which the Lean field covers through j = 0; worth one sentence in the docstring. HOLDS WITH MINOR POINTS.

## 16. τ_j and the divisor bound

`tauJ j n := (ζ^j)(n)` (Dirichlet power of the arithmetic function ζ): the number of ordered j-tuples with product n, τ_j(0) = 0. `tauJ_two`: τ_2 = number of divisors. `exists_card_divisors_le ε`: ∃ C ≥ 1, ∀ n ≥ 1, τ(n) ≤ C n^ε. `exists_tauJ_le j ε` (j ≥ 1): ∃ C ≥ 1, ∀ n ≥ 1, τ_j(n) ≤ C n^ε. Standard and as stated. HOLDS.

## 17. lem:G, first clause

`lemG_first j hj ε hε`: ∃ C ≥ 0, ∀ q ≥ 1, ∀ Z ≥ 1, Σ over (a,b) ∈ ([1,⌊Z⌋]×[1,⌊Z⌋]) with ab ≤ Z ∧ `GCond q a b` of (τ_j(a)τ_j(b))·(ab)^{−1/2} ≤ (C·Z^{1/2+ε})/q. `GCond q a b := (a ≡ b [MOD q] ∧ a ≠ b) ∨ q ∣ a + b` is 1539-1540 ("either a ≡ b (mod q), a ≠ b, or a ≡ −b (mod q)"). Every pair a, b ≥ 1 with ab ≤ Z lies in [1,⌊Z⌋]², so the Finset is the paper's set. C depends on (j, ε) only (chosen before q and Z), as "≪_{j,ε}". Any q ≥ 1 is stronger than q prime. HOLDS.

## 18. lem:G, second clause

`lemG_second ε hε c₀`: ∃ C ≥ 0, ∀ q ≥ 1, ∀ W ≥ 1, ∀ B ≥ 2, ∀ c with 0 ≤ c ≤ c₀ and c ≤ log 2W: `Summable (lemGTerm q W B c)` ∧ Σ' lemGTerm ≤ (C·W^{1/2+ε})/q, with `lemGTerm` = τ(a)τ(b)(ab)^{−1/2 + c/log(2W)}(1+ab/W)^{−B} on pairs a, b ≥ 1 with `GCond`, 0 elsewhere. This is 1540-1542 with the paper's ≪_{c,ε} replaced by a constant uniform in c ∈ [0, c₀] and in B ≥ 2 (stronger: the term is monotone in c and decreasing in B). Summability is part of the conclusion, so the tsum is not a junk 0. Consumer check: thm:twisted takes c = C₀ log(2W)/L, which satisfies c ≤ log 2W when C₀ ≤ L and c ≤ 4C₀ for |t| ≤ q (1676); the off-diagonal file `S5TwistOff.lean` consumes `lemG_second` and builds. Minor point (documentation only): a pair that lies in both classes (a ≡ b, a ≠ b, and a ≡ −b) is counted once in `GCond`, whereas the consumer (1671-1678) treats the two classes with separate coefficients ±(q−1)/2; since the terms are nonnegative, each class sum is dominated by the `GCond` sum, so the consumer pays at most a factor 2. HOLDS WITH MINOR POINTS.

## 19. Perron integral

`perron_lineInt` (S5Perron.lean:178): for j ≥ 1, c > 0, x > 0, `lineInt (perronKer j x) c = ↑(if 1 < x then (log x)^j / j! else 0)`, with `perronKer j x z = (x : ℂ)^z · (z^{j+1})⁻¹` (natural power of z, no branch issue; base x > 0). This is line 1577 for every line Re z = c > 0 (stronger than c = 1); `integrable_perronKer` shows the integral is genuine. At x = 1 both sides are 0, as they must be for j ≥ 1. HOLDS.

## 20. P̂

`Phat P Ly z = Σ_{j ∈ [1, natDegree P]} (p_j · j! / Ly^j) · (z^{j+1})⁻¹` with p_j = `P.coeff j` and Ly = log y in every use (`PsiD`, `bcoef_eq_lineInt`). This is line 1560 (P = Σ_{j=1}^J p_j x^j, P(0) = 0). HOLDS.

## 21. b(h) as a Mellin integral

`bcoef_eq_lineInt`: for θ > 0, q ≥ 2, P(0) = 0, h ≥ 1, c > 0: b(h) = μ(h)·lineInt(z ↦ (y/h)^z P̂(z)) c with y = q^θ and P̂ built with log y. `bcoef` (Defs.lean:107) is μ(n)P(log(y/n)/log y) for n ≤ y and 0 otherwise, which is the paper's b (225-226). At h = y (if y is an integer) both sides are 0 (P(0) = 0 and the Perron integral vanishes at x = 1); for h > y both sides are 0. `lineInt_cpow_mul_Phat` is the coefficient form of the same identity. This is the single-variable step behind 1577-1580; the paper's double Mellin integral is not formalised (declared), and lem:Ssum(b) is proved without it (item 23). HOLDS.

## 22. S(ξ,η)

`Ssum θ P q ξ η = Σ_{h ∈ [1,⌊y⌋]} Σ_{k ∈ [1,⌊y⌋]} ((b(h)·b(k))·gcd(h,k)^{(1+ξ)+η}) / (h^{1+ξ}·k^{1+η})` (printed with `pp.parens`). This is 1558; "h, k ≤ y" over positive integers is [1,⌊y⌋]. All cpow bases are positive naturals (h, k, gcd ≥ 1). HOLDS.

## 23. lem:Ssum(b)

`lemSsum_b (hZ : ZetaRHBounds) (hθ : 0 < θ) (hP0 : P(0) = 0) C (hε : 0 < ε)`: ∃ K, ∀ q ≥ 2, ∀ ξ η with ((−1)/4 − C/L) ≤ Re ξ, Re η, ‖S(ξ,η)‖ ≤ (K·y^ε)·((1+|Im ξ|)+|Im η|)^ε. This is 1572-1573 under the paper's RH assumption (through `ZetaRHBounds`), with K depending on (ε, P, C, θ) as "≪_{ε,P,C}" (θ is a standing parameter). It is stated for every q ≥ 2 (stronger than q prime) and every real C. For the finitely many q with L < 8C the paper's range is not covered by its contour argument (Re(1+ξ+z) may drop to 1/2 or below on Re z = ε); the Lean proof uses the trivial bound there, which is legitimate: for those q, y ≤ e^{8Cθ} and S is a finite sum bounded uniformly in Im ξ, Im η. Consumer test T5 instantiates `lemSsum_b` at ξ = −α + u, η = −β + u on Re u = −1/4, ‖α‖,‖β‖ ≤ C₀/L (the D*_κ instance of line 1723): compiles; the D_κ instance is used in `S5Remaining.lean`, which builds. HOLDS.

## 24. |S| ≪ L³

`norm_Ssum_le_L3 hθ P C`: ∃ K, ∀ q ≥ 2, |Re ξ|, |Re η| ≤ C/L ⇒ ‖S(ξ,η)‖ ≤ K L³. Paper 1804-1805: "|S(ξ,η)| ≪ L³ trivially" for |α|,|β| ≤ 3/L, used at (β,α) and (−α,−β), and on circles |α'| ≤ 2/L. Mathematical check: |gcd^{1+ξ+η}h^{−1−ξ}k^{−1−η}| ≤ (g/hk)·y^{2(|Re ξ|+|Re η|)} ≤ (g/hk)e^{4Cθ}, and Σ_{h,k≤y} (h,k)/(hk) ≤ H_{⌊y⌋}³ ≪ (θL)³. True without RH and without P(0) = 0. The hypothesis on real parts only is stronger than the paper's |α|,|β| ≤ 3/L. HOLDS.

## 25. D_κ, D*_κ

`Dker θ P q κ α β t u = (((((g_κ(u;α,β,t)·G(u))·(q/π)^u)·ζ((1+α+β)+2u))·S(β+u, α+u)) / u`; D_κ = `lineInt (Dker … α β t) 1`, D*_κ = `lineInt (Dker … (−β) (−α) t) 1`. Against 1699-1705: D*_κ has g_κ(u;−β,−α,t), ζ(1 + (−β) + (−α) + 2u) = ζ(1−α−β+2u), and S(−α+u, −β+u) (because `Dker` at (α',β') = (−β,−α) evaluates S(β'+u, α'+u)). Exact. On Re u = 1 the ζ argument has real part ≥ 3 − 1/4, and on Re u = −1/4 it is 1/2 + Re(α+β) ≤ 3/4, so `riemannZeta 1` is never evaluated on either line. Minor point (documentation only): no M5c statement exports the integrability of `Dker` on Re u = 1; D_κ is the genuine integral because the integrand is integrable there (this is proved inside `DK_shift` through `integrable_DPhi_div` and the partial-fraction split), but a consumer that needs the integrability as a fact (the diagonal identification, M5d/M5e) must re-derive it; `S5TwistDiag.lean` does its own integrability work. HOLDS WITH MINOR POINTS.

## 26. Remaining integrals

`remaining_integral_bound hZ hθ hP0 C₀ hε`: ∃ K, ∀ q ≥ 2 with 8C₀ ≤ L, ∀ κ ≤ 1, ∀ α β with ‖α‖,‖β‖ ≤ C₀/L, ∀ t real: `Integrable (v ↦ Dker(−1/4 + iv))` ∧ ‖lineInt (Dker …) (−1/4)‖ ≤ (K·q^{−1/4})·y^ε. This is "the two remaining integrals are ≪ q^{−1/4}y^ε" (1719-1724), with integrability part of the conclusion (no junk 0), K depending on (θ, P, C₀, ε) as the paper's ≪_{ε,C₀,P}, and uniform in real t (stronger than |t| ≤ q). D*_κ is the instance (α,β) ↦ (−β,−α) (hypotheses symmetric under that map). The ζ-bound used is the linear bound |ζ(s)| ≤ C(1+|Im s|) on 1/4 ≤ Re s ≤ 3/4 (`exists_norm_zeta_strip_le`, from the vendored `riemannZeta_linear_growth`, a theorem, no hypothesis); the paper's (1+|v|)^{1/2} is stronger than needed because G(u) is Gaussian. HOLDS.

## 27. The shift of D_κ

`DK_shift`: for α+β ≠ 0 (and the hypotheses of item 26), D_κ = ζ(1+α+β)S(β,α) + Φ(u₀)/u₀ + lineInt(Dker)(−1/4), u₀ = −(α+β)/2, Φ = `DPhi` = g_κ G (q/π)^u S(β+u,α+u) Z(1+α+β+2u)/2, Z(s) = (s−1)ζ(s) with Z(1) := 1 (`Zfun`, proved entire by `differentiable_Zfun` from `riemannZeta_residue_one`, so Z(1) = 1 is the genuine value, not junk). I recomputed the residues. At u = 0: g_κ(0)G(0)(q/π)^0 ζ(1+α+β)S(β,α) = ζ(1+α+β)S(β,α). At u₀: ζ(1+α+β+2u) has residue 1/2 in u, so the residue of the integrand is g(u₀)G(u₀)(q/π)^{u₀}S(β+u₀,α+u₀)/(2u₀) = −(α+β)^{−1}g(u₀)G(u₀)(q/π)^{u₀}S((β−α)/2,(α−β)/2), the paper's 1712-1713 with the upper sign; and Φ(u₀)/u₀ is the same expression (Z(1) = 1). Moving left from Re u = 1 to −1/4 gives D_(1) = Σ residues + D_(−1/4); the statement has this sign. The poles u₀ and 0 are at distance ≥ 1/8 from both lines (|Re u₀| ≤ 1/8). HOLDS.

## 28. 𝒳_κ g_κ(u₁;−β,−α,t) = (q/π)^{−α−β} g_κ(u₀;α,β,t)

`XK_mul_gK_neg`: XK κ q α β t · gK κ (−β) (−α) t ((α+β)/2) = (q/π)^{−α−β} · gK κ α β t (−(α+β)/2), for ‖α‖,‖β‖ ≤ 1/8. Check of "same numerator": s₁(−β)+u₁ = 1/2 − β + it + (α+β)/2 = 1/2 + (α−β)/2 + it = s₁(α)+u₀, and likewise for s₂. The denominators: 𝒳_κ's numerator Γ((1−s₂+κ)/2)Γ((1−s₁+κ)/2) equals g_κ(·;−β,−α)'s denominator Γ((s₁(−β)+κ)/2)Γ((s₂(−α)+κ)/2), so they cancel and leave 𝒳_κ's denominator, which is g_κ(·;α,β)'s. This is 1714-1717 exactly. HOLDS.

## 29. Cancellation and the bound

`DK_add_XK_DKstar`: for α+β ≠ 0, D_κ + 𝒳_κD*_κ = 𝓜_κ + (R_κ + 𝒳_κR*_κ), R the integrals on Re u = −1/4. I checked the cancellation independently: 𝒳_κ times the residue of D*_κ at u₁ = (α+β)/2 is 𝒳_κ(α+β)^{−1}g*(u₁)G(u₁)(q/π)^{u₁}S((β−α)/2,(α−β)/2) = (α+β)^{−1}g(u₀)G(u₀)(q/π)^{−α−β+u₁}S(…) = (α+β)^{−1}g(u₀)G(u₀)(q/π)^{u₀}S(…), the negative of D_κ's residue at u₀ (item 27); the residues at 0 give ζ(1+α+β)S(β,α) + 𝒳_κζ(1−α−β)S(−α,−β) = 𝓜_κ. `DK_add_XK_DKstar_sub_Mk_le`: ∃ K, ∀ q ≥ 3 with 8C₀ ≤ L, κ ≤ 1, ‖α‖,‖β‖ ≤ C₀/L, α+β ≠ 0, |t| ≤ q: ‖D_κ + 𝒳_κD*_κ − 𝓜_κ‖ ≤ (K q^{−1/4}) y^ε. This is "≪ q^{−1/4}y^ε" before the factor (q−1)/2 (1724-1725); q ≥ 3 and |t| ≤ q come from `exists_norm_XK_le` and are implied by thm:twisted's hypotheses (q prime, L ≥ 8C₀ ≥ 8). The consumer `S5Twisted.lean` uses `DK_add_XK_DKstar` and `remaining_integral_bound` and builds. HOLDS.

## 30. 𝓜_κ

`Mk θ P q κ α β t = ζ(1+α+β)·S(β,α) + (𝒳_κ(α,β,t)·ζ(1−α−β))·S(−α,−β)` is 1645-1646 for α+β ≠ 0. At α+β = 0 it evaluates `riemannZeta 1`, a Mathlib junk value; test T3 shows `Mk θ P q κ α (−α) t = ζ(1)·S(−α,α) + 𝒳_κ·ζ(1)·S(−α,α)` by `ring_nf`. The docstring says so, and every M5c theorem about `Mk` assumes α+β ≠ 0, so no M5c statement holds by this junk value. The paper's holomorphic extension of 𝓜_κ to α+β = 0 is not part of M5c (declared, Deviation 5); a later file defines `MkExt` and proves `MkExt_eq_Mk` off α+β = 0 from `DK_add_XK_DKstar` (S5Twisted.lean:32-36), which shows the M5c statement is usable for that purpose. Minor point (documentation only): `Mk` must never be cited at α+β = 0; the extension `MkExt` is the paper's 𝓜_κ there. HOLDS WITH MINOR POINTS.

## 31. Supporting M5c objects

* `zetaInv = Function.update (s ↦ ζ(s)⁻¹) 1 0`: the holomorphic 1/ζ; `differentiableAt_zetaInv_one` (unconditional) and `differentiableAt_zetaInv` (Re s > 1/2, under `ZetaRHBounds`) make the value 0 at s = 1 genuine.
* `exists_norm_zetaInv_le`: ‖zetaInv s‖ ≤ C(|Im s|+3)^ε on Re s ≥ 1/2+ε, 0 < ε ≤ 1/16, from `zeta_pm` and `inv_bounded_low`. Correct reading of lem:zetaRH, including s = 1.
* `Efac d s = ∏_{p∣d}(1−p^{−s})`, nonzero on Re s ≥ 1/2. `LSeries_muCop`: Σ_{(m,d)=1}μ(m)m^{−s} = E_d(s)^{−1}·zetaInv(s) on Re s > 1 (true: the left side is ∏_{p∤d}(1−p^{−s}) = ζ(s)^{−1}/∏_{p∣d}(1−p^{−s})). `LSeries_muDvd` is an identity of tsums valid for all s (reindexing), used only on Re s > 1.
* `Jfun c d = Σ_{ab=d}μ(a)b^c`, `sum_divisors_Jfun` (Σ_{d∣n}J_c(d) = n^c, Möbius inversion), `Ud`, `Ssum_eq_sum_Ud` (S = Σ_{d≤y}J_{1+ξ+η}(d)U_d(ξ)U_d(η)): correct, since (h,k)^c = Σ_{d∣h, d∣k}J_c(d).
* `Ud_eq_lineInt` (Re ξ ≥ −1/2, d ≥ 1): U_d(ξ) = (2πi)^{−1}∫_{(1)}Ψ_d; `norm_Ud_le` with the explicit constant; the interchange of Σ_h and ∫ is justified in the proof (`integral_tsum_of_summable_integral_norm`).

These replace the paper's double Mellin integral and Euler product A (Deviation 1 of M5c); the statement of lem:Ssum(b) does not depend on that choice. HOLDS.

## 32. Declared deviations

M5a:
1. Ξ as the entire function: correct and necessary (item 2).
2. χ ≠ 1 with κ := `kappa χ`, q prime: correct (items 3, 7).
3. Double sums over ℕ, iterated, with summability proved: correct (item 7).
4. Stirling only through the digamma bound; constants existential with the paper's dependence: the statements carry the paper's quantifier order (items 9, 10, 12).
5. Name clash fix (`Hker` → `afeMaj`): no statement content; `afeMaj` is internal.
6. Repairs to `S5GBound.lean`: proof-only; the statement of `exists_norm_gK_le` is the one reviewed in item 9 and unchanged since 027aba4.

M5b:
1. `inv_bounded_low` off s = 1: weaker at one point, compensated by `zetaInv` (item 15).
2. Nonvanishing inside the fields: makes the bounds on ζ⁻¹ and ζ'/ζ non-junk; implied by RH (item 15).
3. lem:G by Rankin's trick: proof-only (items 17, 18).
4. a ≡ −b as q ∣ a+b, q ≥ 1: correct.
5. First sum as a Finset over [1,⌊Z⌋]²: correct (item 17).
6. Perron with `lineInt`, (z^{j+1})⁻¹, every c > 0: correct (item 19).

M5c:
1. lem:Ssum(b) without the double integral and A: statement unaffected (item 23).
2. All q ≥ 2, every real C: correct; the small-q range is covered by the trivial bound (item 23).
3. `zetaInv`: correct (item 31).
4. The pole of ζ via `Zfun`: correct; `Dker` is evaluated only on Re u ∈ {1, −1/4} (items 25, 27).
5. `Mk` only for α+β ≠ 0: correct and documented (item 30).
6. Uniform in real t for the remaining integrals; |t| ≤ q only where 𝒳_κ ≪ 1 is used: correct (items 26, 29).
7. Uniformity of K: matches the quantifier order (items 26, 29).

Every deviation is either no weaker than the paper on its domain or weaker in a way its consumer does not need. Minor point: the line numbers cited in M5c's deviations and summary drift by up to four lines (collected below). HOLDS WITH MINOR POINTS.

## 33. The records' claims about the paper

* M5a "No error found … with the paper's constants (−3/8, e^{4C₀}, residue 1)": confirmed (items 5, 10, 12).
* M5a remarks 1-3 (implicit growth bound for Ξ in the strip, identity used only at (s₁,s₂), more Stirling than needed): correct as remarks, not errors.
* M5a remark 4 (the arXiv edition's Section 5 cites no AF26 result; the only arXiv:2608.* item is at line 2586, arXiv:2608.16034): confirmed by grep of the bibliography (2548-2647) and of the citations in 1448-1866 (only Dav and WW are cited there).
* M5b "No error found" in lem:G, the Perron integral, P̂: confirmed. Its check of the paper's proof of lem:G: I re-derived 2Z^{1/2}q^{−1}Σ_{b≤Z/q}b^{−1}, 4Z^{1/2}q^{−1}Σ_{r≤2Z/q}r^{−1}, and (ab)^{c/log 2W} ≤ e^c 2^i on 2^iW ≤ ab < 2^{i+1}W (this needs c ≤ log 2W, as the record says): correct.
* M5b remarks 1-2 (1/ζ at s = 1; Cauchy discs reach |t| ≥ 2−ε): correct; remark 2 is covered by continuity, as I also found in item 15.
* M5b planning remarks 3-4 (thm:twisted uses only lem:Ssum(b), line 1723; lem:Mstar uses lem:Ssum(a), line 1780; lem:trivial uses only |S| ≪ L³; 𝓜_κ needs an extension statement): confirmed against 1723, 1780, 1804-1805, 1652-1653.
* M5c "No error found" in lem:Ssum(b), the trivial bound, the residues and their cancellation, the remaining integrals: confirmed (items 23, 24, 27-29), including the factor 1/2 of the residue of ζ(1+α+β+2u) cancelling the 2 in 2/(α+β).
* M5c remark 1: correct that the paper's ζ(1/2+α+β+2iv) ≪ (1+|v|)^{1/2} (1722) is more than is needed. Minor point: the record calls (1+|v|)^{1/2} "the convexity bound"; on the critical line convexity gives (1+|v|)^{1/4+ε}, and (1+|v|)^{1/2} is a weaker consequence of it. The remark's conclusion is unaffected.
* M5c remarks 2-4 (small q in lem:Ssum(b); the zero of 1/ζ at z = −ξ is not a pole; the trivial bound needs only real parts, with constant (Σ|p_i|)²e^{12θ}(1/log 2 + θ)³ at C = 3): correct; remark 3's condition −1 < Re ξ < −ε for z = −ξ to lie between the lines Re z = ε and Re z = 1 is right; remark 4's constant matches `norm_Ssum_le_L3`'s K = Pabs(P)²e^{4Cθ}(1/log 2 + θ)³ at C = 3.

HOLDS WITH MINOR POINTS (the convexity naming and the line numbers below).

## 34. Axioms

`Axioms.lean` printed `#print axioms` for 37 theorems: `ZetaRHBounds.riemannZeta_ne_zero`, `XiL_one_sub`, `XiL_eq_gammaK_mul`, `differentiable_XiL`, `differentiableAt_gK`, `VKc_eq`, `afe`, `afe_prod`, `summable_afeTerm`, `afe_identity`, `exists_norm_gK_le`, `exists_norm_XK_le`, `XK_zero_zero`, `exists_norm_VK_le`, `orth`, `orth_nat`, `lineInt_shift_simple_pole`, `exists_Gamma_two_sided`, `exists_tauJ_le`, `lemG_first`, `lemG_second`, `perron_lineInt`, `bcoef_eq_lineInt`, `lineInt_cpow_mul_Phat`, `exists_norm_zetaInv_le`, `LSeries_muCop`, `Ssum_eq_sum_Ud`, `Ud_eq_lineInt`, `norm_Ud_le`, `lemSsum_b`, `norm_Ssum_le_L3`, `remaining_integral_bound`, `DK_shift`, `XK_mul_gK_neg`, `DK_add_XK_DKstar`, `DK_add_XK_DKstar_sub_Mk_le`, `differentiable_Zfun`. Every line of output was `depends on axioms: [propext, Classical.choice, Quot.sound]`; for example:

```
'ZetaGap.Paper1.afe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemSsum_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.DK_add_XK_DKstar_sub_Mk_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`ZetaRHBounds` is a hypothesis (a `structure … : Prop` taken as an explicit argument), not an axiom, so it does not appear here; see item 15. HOLDS.

## Documentation points

1. `ZetaRHBounds` is literature input (Titchmarsh §14.2 under RH), not derived from `RiemannHypothesis` in Lean. It is true under RH (item 15), but every RH-conditional result of group D rests on it; it belongs on the capstone's list of carried hypotheses.
2. `ZetaRHBounds.compact_bounds`: the docstring could say that "the same functions" includes ζ and 1/ζ (j = 0), which the field covers.
3. `exists_norm_XK_le` carries ‖α‖,‖β‖ ≤ 1/8 next to ‖α‖,‖β‖ ≤ C₀/L; the former follows from the latter when L ≥ 8C₀ (test T1).
4. `lemG_second`: a pair in both congruence classes is counted once in `GCond`; the consumer's per-class sums are each dominated by it.
5. M5c exports no theorem stating the integrability of `Dker` on Re u = 1; consumers that need it must derive it.
6. `Mk` is the paper's 𝓜_κ only for α+β ≠ 0 (at α+β = 0 it evaluates `riemannZeta 1`, test T3); `MkExt` (later milestone) is the extension.
7. `Ifun` is defined for general (z₁,z₂), but the identity is proved only at (s₁,s₂) (`afe_identity`).
8. M5c record, remark 1: "(1+|v|)^{1/2} is the convexity bound" should read "follows from the convexity bound" (convexity gives exponent 1/4+ε on the critical line).
9. Line numbers in the records that are off (paper unchanged since the milestones): M5b "P̂ … (1561)" is line 1560. M5c "𝒳_κ g_κ(u₁;−β,−α,t) = (q/π)^{−α−β} g_κ(u₀;α,β,t) (1712-1713)" is lines 1716-1717; "the residues at u = 0 give 𝓜_κ (1713-1716)" is lines 1710 and 1718-1719; "the remaining integrals … (1716-1724)" is lines 1719-1725; "|S(ξ,η)| ≪ L³ trivially (1803)" is lines 1804-1805 (M5b's record cites 1805 correctly); "move both lines to Re z = Re w = ε (line 1590)" is line 1591.

## What was not checked

* The proofs: they are kernel-checked; I read proof text only where it bore on a statement (the residue algebra and junk values). I did not rebuild the project; I relied on the existing `.lake` build and compiled only my scratch files against it.
* RH ⇒ `ZetaRHBounds`: checked mathematically against Titchmarsh §14.2 as the paper cites it (from my knowledge of the book; the book itself was not downloaded in this session). Whether Mathlib's `RiemannHypothesis` is proved somewhere in the repository was not checked.
* lem:stirling(c) (`ellHalf_sub_Lq_le`, M2b) and the "real and even" clause: outside group D.
* lem:Ssum(a), thm:twisted beyond its diagonal core, lem:Mstar, lem:trivial, thm:cont, `MkExt` and the other later Section 5 files (M5d, M5e): outside group D; they were opened only to confirm that they consume the group D statements and build.
* Section 4 consumers of `ZetaRHBounds` (S4 files) and `LindelofBounds`: outside group D; only confirmed that `LindelofBounds` does not occur in the 21 files.
* Style lints and the records' "Where the time went" sections.
