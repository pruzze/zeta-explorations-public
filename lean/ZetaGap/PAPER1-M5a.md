Status: 2026-12-12 07:52 CET, by Claude (Opus subagent) for Fredrik. Milestone M5a of the Lean formalization of paper 1, the first milestone of Section 5 ("The continuous sums"), as planned in PAPER1-M4d.md ("First milestone M5a"). Worked in a separate git worktree detached at e13545b, in parallel with M6a in the main tree. A previous prover (stopped by a usage limit, no record) had left seven untracked files; this session built them, repaired the one that did not build (`S5GBound.lean`), added three results (`S5XBound.lean`, `S5VBound.lean`, `orth_nat`), resolved a name clash with M4c, wired everything into the umbrella and wrote this record. Not committed; not yet reviewed by anyone. No field was added or changed; no statement of an existing file was changed. The new definitions and theorem statements are candidates until a separate hostile statement review.

# Paper 1 in Lean 4, milestone M5a: Section 5, definitions, Lemmas lem:stirling and lem:orth, Proposition prop:afe

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition, the file at e13545b); line numbers refer to it and were recounted with awk in this session. Previous records: `PAPER1-M1.md` ... `PAPER1-M4d.md`. Code: nine new files under `lean/ZetaGap/ZetaGap/Paper1/` (3,020 lines) and the umbrella `ZetaGap/Paper1.lean` (nine import lines and a header paragraph for M5a; `git diff --stat`: 18 insertions, 0 deletions).

| File | Lines | Theorems | Definitions | Content |
| --- | --- | --- | --- | --- |
| `S5Defs.lean` | 539 | 42 | 10 | γ_κ, Ξ, G, s₁, s₂, g_κ, the integrand of 𝒱_κ, 𝒱_κ on Re u = c', 𝒱_κ, 𝒳_κ; Ξ entire, its functional equation, Ξ = γ_κ L; the poles of g_κ; a crude vertical bound for g_κ; absolute convergence and independence of the line in 𝒱_κ |
| `S5Stirling.lean` | 446 | 11 | 1 | two-sided Stirling bound for |Γ(a+iy)| on compact a-ranges |
| `S5GBound.lean` | 322 | 3 | 0 | Lemma lem:stirling(a) |
| `S5XBound.lean` | 194 | 4 | 0 | Lemma lem:stirling(b) (new in this session) |
| `S5VBound.lean` | 318 | 10 | 0 | the last clause of Lemma lem:stirling, the decay of 𝒱_κ (new in this session) |
| `S5Orth.lean` | 66 | 3 | 0 | Lemma lem:orth (ZMod form, and the paper's form `orth_nat`, new in this session) |
| `S5PoleShift.lean` | 243 | 6 | 0 | shifting a vertical line of integration across one simple pole |
| `S5XiBound.lean` | 315 | 8 | 1 | a growth bound for Ξ on −2 ≤ Re s ≤ 3 and the Gaussian bound for the integrand of I(z₁,z₂) |
| `S5AFE.lean` | 577 | 34 | 4 | Proposition prop:afe |
| total | 3,020 | 121 | 16 | |

## Summary: paper results and their Lean statements

"Exact" means the Lean statement is the paper's statement under the paper's standing assumptions (q ≥ 3 prime, line 66; |α|,|β| ≤ 1/8 and t real, lines 1455-1456; κ ∈ {0,1}); "stronger" means fewer hypotheses or a more explicit conclusion; "weaker" is explained in the row.

| Paper (lines) | Lean | Relation |
| --- | --- | --- |
| γ_κ(s) = (q/π)^{s/2}Γ((s+κ)/2) (1450) | `gammaK κ q s` | exact |
| Ξ(s,χ) = γ_κ(s)L(s,χ), "an entire function" (1451) | `XiL χ s := π^{κ/2} Λ_sym(s,χ)` (Λ_sym = q^{s/2}Λ(s,χ), the vendored `Zeta23.ThmE.completedLSym`); `XiL_eq_gammaK_mul` (Ξ = γ_κ L wherever Γ_ℝ(s+κ) ≠ 0), `XiL_eq_gammaK_mul_of_re_pos` (Re s + κ > 0), `differentiable_XiL` (entire for χ ≠ 1) | definition by the entire function; agrees with the paper's product off the poles of Γ (see Deviation 1) |
| Ξ(s,χ) = ε(χ)Ξ(1−s,χ̄), ε(χ) = τ(χ)/(i^κ q^{1/2}) (1452-1453) | `XiL_one_sub : XiL χ (1 - s) = rootNumber χ * XiL χ⁻¹ s` for primitive χ; Mathlib's `rootNumber χ = gaussSum χ stdAddChar / I ^ (if χ.Even then 0 else 1) / N ^ (1/2)` | exact (the paper's identity at 1 − s; for q prime every χ ≠ 1 is primitive) |
| ε(χ)ε(χ̄) = 1 (1454) | `rootNumber_mul_inv_eq_one` (M3a's `rootNumber_mul_rootNumber_inv`) | exact, primitive χ, q > 1 |
| G, s₁, s₂, g_κ, 𝒱_κ, 𝒳_κ (1455-1467) | `Gfun`, `s1`, `s2`, `gK`, `VKer`, `VKc`, `VK` (`VKc` on Re u = 1), `XK` | exact (verbatim; `lineInt f c = (2π)⁻¹∫ f(c+iy) dy` is (2πi)^{−1}∫_{(c)} f(u) du) |
| The poles of g_κ have real part ≤ −3/8 (1468) | `differentiableAt_gK`, `differentiableOn_gK`: g_κ is holomorphic at every u with Re u > −3/8, for |α|,|β| ≤ 1/8 | exact (stated as holomorphy on Re u > −3/8, the content used) |
| The line Re u = 1 in 𝒱_κ may be replaced by any Re u = c' > 0 (1468-1469) | `VKc_eq` (x > 0, c, c' > 0), `VK_eq_VKc`; absolute convergence `integrable_VKer_line` (x > 0, c > 0) | exact (x > 0 explicit) |
| **Proposition prop:afe** (1471-1480) | **`afe`**: for q prime, χ ≠ 1, κ = `kappa χ`, ‖α‖,‖β‖ ≤ 1/8, t real, L(s₁,χ)L(s₂,χ̄) = Σ_m Σ_n χ(m)χ̄(n)/(m^{s₁}n^{s₂}) 𝒱_κ(mn/q;α,β,t) + 𝒳_κ(α,β,t) Σ_m Σ_n χ(m)χ̄(n)/(m^{1−s₂}n^{1−s₁}) 𝒱_κ(mn/q;−β,−α,t); `afe_prod` (the same over ℕ × ℕ); `summable_afeTerm` (absolute summability of both double series) | exact; sums over m, n ∈ ℕ as iterated sums (the terms with m = 0 or n = 0 vanish since χ(0) = 0; the double series is absolutely summable, so iterated = double = Σ_{m,n≥1}) |
| Proof of prop:afe: Ξ(z₁,χ)Ξ(z₂,χ̄) = I(z₁,z₂) + I(1−z₂,1−z₁) (1483-1486) | `afe_identity` at (z₁,z₂) = (s₁,s₂); `Ifun`; `Ifun_eq_tsum` (expansion on Re u = 2, 1487-1488); `gammaK_ratio_eq_XK` (the factor 𝒳_κ, 1487-1489) | weaker (only at (s₁,s₂) with |α|,|β| ≤ 1/8; this is the only use, line 1487) |
| **Lemma lem:stirling(a)** (1495-1497) | **`exists_norm_gK_le c₁ c₂`**: for −3/8 < c₁ ≤ c₂ there is C ≥ 0 with ‖g_κ(u;α,β,t)‖ ≤ C(1+|t|+|Im u|)^{Re u}(1+|Im u|) for all κ ≤ 1, ‖α‖,‖β‖ ≤ 1/8, t real, c₁ ≤ Re u ≤ c₂ | exact (a compact subset of (−3/8,∞) lies in such an interval; C depends only on c₁, c₂) |
| **Lemma lem:stirling(b)**, first clause (1498-1499) | **`exists_norm_XK_le`**: ∃ K > 0 (absolute) such that for all C₀, q ≥ 3, κ ≤ 1, ‖α‖,‖β‖ ≤ 1/8 with ‖α‖,‖β‖ ≤ C₀/L (L = `Lq q` = log q) and |t| ≤ q, ‖𝒳_κ(α,β,t)‖ ≤ K e^{4C₀} | stronger (q need not be prime; the exponent 4C₀ of the paper reproduced; implied constant absolute) |
| **Lemma lem:stirling(b)**, 𝒳_κ(0,0,t) = 1 (1500) | **`XK_zero_zero`** (every κ, q, t) | exact |
| Lemma lem:stirling(c), first inequality (1503) | M2b's `ellHalf_sub_Lq_le` (`EllBound.lean`) | exact (already in M2b) |
| Lemma lem:stirling(c), "real and even" and the second inequality (1501, 1504) | not formalised | not in M5a's scope; the second inequality is not used by the formalised chain (PAPER1-M2b.md); "real and even" to be checked against thm:cont's proof in M5b |
| **Lemma lem:stirling, last clause** (1507-1508) | **`exists_norm_VK_le B`**: for B ≥ 1 there is C ≥ 0 with ‖𝒱_κ(x;α,β,t)‖ ≤ C(1 + x/(1+|t|))^{−B} for all κ ≤ 1, ‖α‖,‖β‖ ≤ 1/8, t real, x > 0; components `exists_norm_VK_le_large` (‖𝒱_κ‖ ≤ C_B(1+|t|)^B(πx)^{−B}), `exists_norm_VK_le_small` (‖𝒱_κ‖ ≤ C for x ≤ 1+|t|) | exact |
| **Lemma lem:orth** (1522-1529) | **`orth`** (a, b ∈ ZMod q nonzero, indicators a = b, a = −b) and **`orth_nat`** (a, b ∈ ℕ with Nat.Coprime (a*b) q, indicators a ≡ b [MOD q] and q ∣ a + b), both for q prime, κ ≤ 1, the sum over `(nonprincipal q).filter (χ(−1) = (−1)^κ)` of χ(a)χ⁻¹(b) | exact (q prime explicit; holds also for q = 2) |

Supporting results (implicit in the paper):

* `S5Stirling.lean`: **`exists_Gamma_two_sided`** — for 0 < a₀ ≤ a₁ there are c, C > 0 with c(1+|y|)^{a−1/2}e^{−π|y|/2} ≤ |Γ(a+iy)| ≤ C(1+|y|)^{a−1/2}e^{−π|y|/2} on a₀ ≤ a ≤ a₁; in the range |y| ≥ 1 with explicit constants, **`norm_Gamma_stirling`**: Γ(a+iy) = Γ(1/2+iy)exp∫₀¹(a−1/2)ψ(1/2+iy+v(a−1/2))dv (`Gamma_eq_Gamma_half_mul_exp`, from M4c's `Gamma_add_eq_exp_integral`), |Γ(1/2+iy)|² = π/cosh πy (M4b), and |ψ(w) − log w| ≤ 7/(2|Im w|) (M4b's Lemma 3.6(a)). This replaces the "Stirling's formula in the forms log Γ(z) = … + O(1/|z|), Γ'/Γ(z) = log z − 1/(2z) + O(|z|^{−2})" of lines 1512-1515: only the digamma form with error O(1/|Im w|) is used.
* `S5PoleShift.lean`: **`lineIntegral_shift_simple_pole`**, **`lineInt_shift_simple_pole`** — Φ holomorphic on a set containing a ≤ Re s ≤ b, a < Re p < b, ‖Φ(x+iy)‖ ≤ B(y) on the strip with B integrable and → 0 at ±∞: ∫Φ(b+iy)/(b+iy−p)dy − ∫Φ(a+iy)/(a+iy−p)dy = 2πΦ(p). M3b's `lineIntegral_shift` with PNT+'s `ResidueTheoremOnRectangleWithSimplePole'`.
* `S5XiBound.lean`: **`exists_norm_XiL_strip_le`** (‖Ξ(s,χ)‖ ≤ C(q,χ)(|Im s|+4)e^{2|Im s|} on −2 ≤ Re s ≤ 3, |Im s| ≥ 1, χ primitive; from M3c's strip bound for L, the Γ_ℝ bounds, and the functional equation for Re s < −3/4), **`exists_norm_afePhi_le`** (‖Ξ(s₁+u,χ)Ξ(s₂+u,χ̄)G(u)‖ ≤ K e^{−(Im u)²/2} on −2 ≤ Re u ≤ 2). These are the convergence inputs of "moving the line to Re u = −2" (line 1484), which the paper leaves implicit.
* `S5Defs.lean`: `exists_norm_gK_le_poly` (non-uniform polynomial bound for g_κ on vertical strips, used only for convergence), `exists_norm_VKer_le` (Gaussian majorant of the integrand of 𝒱_κ), `gammaK_mul_gammaK_div` (γ_κ(s₁+u)γ_κ(s₂+u) = γ_κ(s₁)γ_κ(s₂)(q/π)^u g_κ(u)).
* `S5XBound.lean`: `exists_norm_Gamma_ratio_le` (|Γ(a+iy)| ≤ K₀(1+|z|)^{a−b}|Γ(b+iz)| for a, b ∈ [3/16, 13/16], |y − z| ≤ 1/8), `q_div_pi_rpow_le`.
* `S5VBound.lean`: `gK_zero` (g_κ(0) = 1), `norm_lineInt_le_of_gauss`, Gaussian majorant helpers.

## Proofs in brief

* lem:stirling(a) (`S5GBound.lean`): numerator Γ's by the upper, denominator Γ's by the lower two-sided Stirling bound; exponential factors ≤ e^{π/8}; the polynomial factors regrouped as ((1+|Im z_j|)/(1+|Im d_j|))^{Re d_j−1/2}(1+|Im z_j|)^{Re u/2}, giving (1+|Im u|)^{5/8+3/8} and Λ^{Re u}, Λ = 1+|t|+|Im u|.
* lem:stirling(b) (`S5XBound.lean`): pair Γ((1−s₂+κ)/2) with Γ((s₁+κ)/2) and Γ((1−s₁+κ)/2) with Γ((s₂+κ)/2): real parts in [3/16, 13/16], imaginary parts within 1/8, so each ratio is ≤ K₀(1+|Im d_j|)^{−Re(α+β)/2}. With |Re(α+β)| ≤ 2C₀/L, 1+|Im d_j| ≤ q (|t| ≤ q, q ≥ 3) and π/q, q/π ≤ q, |𝒳_κ| ≤ K₀² q^{2C₀/L}q^{C₀/L}q^{C₀/L} = K₀² e^{4C₀}.
* Last clause (`S5VBound.lean`): the paper's proof (lines 1516-1519). For x ≥ 1+|t|, c' = B and (a) on Re u = B: |𝒱_κ| ≤ C_B(1+|t|)^B(πx)^{−B} ≤ C_B 2^B(1+x/(1+|t|))^{−B}. For x ≤ 1+|t|, `lineInt_shift_simple_pole` from Re u = 1 to Re u = −1/4 with residue g_κ(0)(πx)^0G(0) = 1, and (a) on Re u = −1/4: |g_κ(−1/4+iv)|(πx)^{1/4} ≤ C(1+|t|)^{−1/4}(1+|v|)·π^{1/4}(1+|t|)^{1/4}.
* prop:afe (`S5AFE.lean`): the paper's proof. Shift of I(s₁,s₂) from Re u = 2 to Re u = −2 across u = 0 (`lineInt_shift_simple_pole` with the Gaussian majorant of `S5XiBound.lean`); on Re u = −2, u = −v and the functional equation twice (`afePhi_neg`, ε(χ)ε(χ̄) = 1) give −I(1−s₂,1−s₁); on Re u = 2 the L-functions are Dirichlet series (Mathlib's `LFunction_eq_LSeries`), the product a double series, and the interchange of Σ_{(m,n)} and ∫ is Mathlib's `integral_tsum_of_summable_integral_norm` with the majorant (q/π)²(mn)^{−19/8}H(y) (`summable_integral_norm_afeKer`); division by γ_κ(s₁)γ_κ(s₂) ≠ 0 and `gammaK_ratio_eq_XK`.

## Deviations

1. **Ξ is defined as the entire function, not as the product.** Mathlib's Γ is 0 at its poles, so the literal product γ_κ(s)L(s,χ) would be 0 (junk) at the trivial zeros instead of Ξ's finite nonzero value. `XiL` is π^{κ/2}Λ_sym(s,χ); `XiL_eq_gammaK_mul` is the paper's identity wherever Γ_ℝ(s+κ) ≠ 0, which covers every point where Section 5 evaluates the product (Re s + κ > 0, `XiL_eq_gammaK_mul_of_re_pos`).
2. **"Non-principal χ of parity κ"** is `χ ≠ 1` with κ := `kappa χ` (0 if χ(−1) = 1, else 1), q prime (the standing assumption of line 66; primality gives primitivity, hence the functional equation).
3. **The double sums of prop:afe** are over ℕ, iterated (Σ_m Σ_n); the m = 0 and n = 0 terms vanish (χ(0) = 0 for q > 1; also 0^{s} = 0 for s ≠ 0). Absolute summability over ℕ × ℕ is a separate theorem (`summable_afeTerm`), so the tsums are not junk.
4. **Stirling** is used only in the form of the digamma bound |ψ(w) − log w| ≤ 7/(2|Im w|) (M4b) integrated along a horizontal segment; constants for |Im| ≤ 1 come from compactness and are existential. All implied constants of lem:stirling are existential; their dependence is as in the paper (C on (c₁,c₂) in (a); absolute in (b); on B in the last clause).
5. **Name clash fixed**: the previous prover's `Hker`, `integrable_Hker`, `Hker_nonneg` in `S5AFE.lean` clashed with M4c's `Hker` (`KernelReal.lean`); renamed `afeMaj`, `integrable_afeMaj`, `afeMaj_nonneg`. No other S5 name occurs elsewhere under `ZetaGap.Paper1`, also not in the M6a files of the main tree at c809778 (checked read-only by grep of declaration names).
6. **Repairs to `S5GBound.lean`** (it did not build when found): a `rw` in `v_factors_eq` rewritten, two `congr` goals closed (`rw [hT₁]`), `clear_value` on the eleven `set` abbreviations (they caused `whnf` timeouts), `abs_div v 2` instead of `abs_div` (which matched the wrong subterm), and two `nlinarith` calls replaced by `linarith` after expanding the product (the `nlinarith` calls timed out). No statement changed.

## Junk-value audit

* `gK`: denominator Γ((s₁+κ)/2)Γ((s₂+κ)/2) ≠ 0 for ‖α‖,‖β‖ ≤ 1/8 (`gK_den_ne_zero`); numerator Γ's vanish (junk) only at the true poles, all at Re u ≤ −3/8; every bound on g_κ is stated on Re u ≥ c₁ > −3/8.
* `VK`, `VKc` are Bochner integrals; for x > 0 and c > 0 the integrand is integrable (`integrable_VKer_line`), so `exists_norm_VK_le` and `VKc_eq` are not true by a junk 0. `VK` at x = 0 occurs in `afe` only multiplied by χ(0) = 0.
* `VKer` divides by u; it is integrated on Re u = c > 0 only, and after the shift on Re u = −1/4 (u ≠ 0 there).
* `XK`: denominator nonzero as for g_κ; `XK_zero_zero` is a genuine 1/1 (`div_self` with the nonzero denominator).
* `cpow`: bases πx > 0, q/π > 0 (cast of a positive real), m, n ≥ 1 in every nontrivial term; `(q : ℝ) ^ (C₀ / Lq q)` has base q ≥ 3.
* `Lq q = log q > 0` for q ≥ 3 (division by L is genuine).
* `LFunction` is Mathlib's analytic continuation (defined everywhere); used at s₁, s₂ and on Re > 1 where it equals the Dirichlet series (`LFunction_eq_tsum`).
* `Ifun` (the line integrals of the proof of prop:afe) is internal; the final statement `afe` does not involve it.
* tsums: `summable_afeTerm` (both double series), `summable_norm_char_mul_cpow` (the L-series on Re > 1).
* Parenthesisation checked with `set_option pp.parens true` on `afe`, `lineIntegral_shift_simple_pole`, `Gamma_eq_Gamma_half_mul_exp`, `Ifun_eq_tsum`: the first double sum of `afe` is parenthesised, the second is the argument of 𝒳_κ·; the integrals of the shift lemma are parenthesised separately; the exponential in `Gamma_eq_Gamma_half_mul_exp` has the whole interval integral as argument.

## Verification output

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged), 07:55 CET:

```
✔ [8879/8880] Built ZetaGap (4.8s)
Build completed successfully (8880 jobs).
```

Warnings in the nine files are style lints only (long lines, `show`, flexible `simp`, `<;>`), besides the pre-existing lints of the vendored files.

Greps over the nine S5 files: `grep -nE "sorry|admit|native_decide|axiom" ZetaGap/Paper1/S5*.lean` — no output (exit 1).

Axioms: `#print axioms` on each of the 121 theorems of the nine files (scratch file in the session scratchpad, importing `ZetaGap.Paper1`, names by `grep -oE "^(@\[simp\] )?theorem [^ ]+"`, run with `lake env lean`), output summarised with `sort | uniq -c`:

```
 121 [propext, Classical.choice, Quot.sound]
```

Among them, verbatim:

```
'ZetaGap.Paper1.VKc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.differentiableAt_gK' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.XiL_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.XiL_eq_gammaK_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.exists_Gamma_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.exists_norm_gK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.XK_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.exists_norm_XK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.exists_norm_VK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.orth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.orth_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lineInt_shift_simple_pole' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.exists_norm_XiL_strip_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.afe_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Ifun_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.summable_afeTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.afe_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.afe' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Files changed outside the new files: `ZetaGap/Paper1.lean` only (nine imports, one header paragraph). Not changed: toolchain, Mathlib pin, lakefile, manifest, every other `Paper1/*.lean` file, the vendored `Upstream/`. Merge note for the coordinator: the main tree's umbrella has gained M6a imports and a header paragraph since e13545b; the two edits touch different lines (both append) and should merge by hand without conflict in content.

## Findings about the paper

No error found in the statements formalised; every statement held as written, with the paper's constants (−3/8, e^{4C₀}, residue 1).

1. Remark (not an error), line 1484: "Moving the line to Re u = −2 crosses only u = 0" needs a growth bound for Ξ in the strip −2 ≤ Re ≤ 3 to make the horizontal segments vanish; the paper leaves it implicit. Any bound of order e^{O(|Im s|)} suffices against G(u) = e^{u²}; `exists_norm_XiL_strip_le` gives e^{2|Im s|}.
2. Remark (not an error), lines 1483-1486: the identity Ξ(z₁)Ξ(z₂) = I(z₁,z₂) + I(1−z₂,1−z₁) is stated for general (z₁,z₂) but used only at (s₁,s₂); it is formalised there.
3. Remark (not an error), lines 1512-1515: the two forms of Stirling's formula cited are more than is needed; (a), (b) and the last clause follow from |ψ(w) − log w| ≪ 1/|Im w| alone (plus compactness).
4. For the M5b plan (not about the paper's correctness): the arXiv edition's Section 5 (lines 1448-1866) cites no result of AF26 (arXiv:2608.13637); the bibliography of `cgg-family-arxiv.tex` has no AF entry (the only arXiv:2608.* item, line 2586, is arXiv:2608.16034). The Riemann hypothesis enters Section 5 only through Lemma lem:zetaRH (lines 1082-1100, proved there from Titchmarsh §14.2, Theorem 14.2 and (14.2.5)-(14.2.6)), used in the proof of lem:Ssum (lines 1592, 1602). The plan sentence of PAPER1-M4d.md ("their AF26 inputs isolated as fields") should therefore read "their RH inputs (Lemma lem:zetaRH)"; if a consumer is later found to rest on AF26, it is cited at proof/Lean level per af-review.md.

## Plan for M5b

Scope: Lemma lem:G (lines 1536-1543), Lemma lem:Ssum (1563-1574), Theorem thm:twisted (1649-1659, proof to 1730), Lemmas lem:Mstar (1752-1760) and lem:trivial (1792-1798), Theorem thm:cont (1816-1866). Estimate 3,000-4,000 lines, one to two sessions.

1. **Input structure first.** Before any proof, a structure (working name `S5RHInputs`) whose fields are exactly the statements of Lemma lem:zetaRH (lines 1083-1091: |ζ(s)|^{±1} ≤ C(ε)(|t|+3)^ε for σ ≥ 1/2+ε, |t| ≥ 2; the derivative bounds j ≤ 3 and ζ'/ζ for σ ≥ 1/2+2ε; boundedness on the compact region; 1/ζ bounded on σ ≥ 1/2+ε, |t| ≤ 2), each as a Prop over Mathlib's `riemannZeta`, uniform in ε ∈ (0, 1/16]. These are Titchmarsh's consequences of RH, not provable from the current stock in one session; they stay fields, never theorems, unless proved. Section 4 (M6, prop:Anu and lem:Dnu) uses the same lemma: the structure should be shared with M6 (one definition, in a file both import), coordinated with the M6 prover before it is written. Any AF26 input found later goes into the same structure, cited at proof level (af-review.md).
2. **Lemma lem:G** (no RH): elementary divisor-sum counting over a ≡ ±b (mod q); only Mathlib's divisor function bounds τ_j(n) ≪ n^ε (available as `Nat.card_divisors_le_self`-type bounds or ArithmeticFunction.sigma; if τ_j ≪_ε n^ε is missing in Mathlib at this pin, prove it or carry it as a named hypothesis lemma).
3. **Lemma lem:Ssum** from the input structure: the double Mellin representation of S(ξ,η) needs (2πi)^{−1}∫_{(1)}x^z z^{−j−1}dz = 1_{x>1}(log x)^j/j! (Perron, j ≥ 1; M3b's line-shift tools plus a residue of order j+1, which `S5PoleShift.lean` does not cover: extend it to poles of higher order or use the Cauchy integral formula for the j-th derivative), the Euler-product factor A (holomorphic and bounded for real parts ≥ 1/2+δ), and two successive line shifts. This is the largest item; (b) first (no residues), then (a).
4. **Theorem thm:twisted** from prop:afe (`afe`), lem:orth (`orth_nat`, with a = mh, b = nk), the last clause of lem:stirling at B = 3 (`exists_norm_VK_le`, for the interchanges, line 1669), lem:stirling(b) (`exists_norm_XK_le`, 𝒳_κ ≪ 1 at line 1682), lem:G and lem:Ssum. Needs the mollifier M(s,χ) and the coefficients b(h) of Section 4 (M6a's `S4Coef`/`S4Exact` definitions; reuse, do not redefine).
5. **lem:Mstar, lem:trivial, thm:cont**: thm:cont uses lem:stirling(c) (line 1845; the first inequality is M2b's `ellHalf_sub_Lq_le`; check whether "real and even" is used and, if so, prove it from the series of `ellHalf_eq`, M2b) and M2/M3a's weight lemmas (`lem:weight`(b),(c),(f): M3a's `WeightBounds`, `WeightTail`). Its conclusion should be stated in the form the Section 7 assembly (M7) consumes (Σ M₁(χ), Σ M₂(χ)).

## Where the time went

The seven inherited files: six built at once; `S5GBound.lean` needed five build rounds (the `set`-variable timeouts were the only real obstacle; `clear_value` fixed them). `S5XBound.lean` built at the first attempt; `S5VBound.lean` in four short rounds (the norm of the cast (2π)⁻¹, a missing import of `Gfun_zero`, and the elaboration of a higher-order argument, which needed explicit `(f := …)`); `orth_nat` at the first attempt. The name clash with M4c's `Hker` appeared only in the umbrella build.
