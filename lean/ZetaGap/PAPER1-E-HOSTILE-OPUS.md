# Review E: statement fidelity of milestones M5d and M5e (paper 1, Section 5)

Status: 2026-12-12, 11:56 CET. Hostile statement review by an Opus reviewer of the milestones whose records are `lean/ZetaGap/PAPER1-M5d.md` and `lean/ZetaGap/PAPER1-M5e.md`, at commit ad8a89d (detached worktree `wt-review`, `lean/ZetaGap/.lake` prebuilt, worktree clean before and after). Read: both records in full; Section 5 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (lines 1448-1866), the standing assumptions and weight (lines 200-360), the definitions of M_1, M_2, ell_kappa (lines 180-200, 375-400), Lemma lem:zetaRH (lines 1082-1100) and the consumer thm:moments (lines 2070-2113); the Lean definitions `PhiK`, `twTerm`, `orthCoef`, `offCoef`, `twistSum`, `diagFull`, `diagRest`, `MkExt` (S5TwistDefs.lean), `Hser`, `Aloc`, `Afun`, `AOpen`, `AClosed`, `AProps`, `zetaRegS5`, `SmainLy`, `SsumMain`, `SsumKer` (S5SsumADefs.lean), `fMstar`, `phiMstar`, `I2Mstar`, `JMstar`, `Mstar` (S5MstarDefs.lean), and the earlier definitions they rest on (`nonprincipal`, `Lq`, `sigma`, `InWindow`, `w`, `wR`, `mw`, `ylen`, `bcoef`, `M`, `AdmissibleP` in Defs.lean; `gK`, `XK`, `VK` in S5Defs.lean; `Dker` in S5Remaining.lean; `Mk`, `Zfun` in S5DShift.lean; `Ssum` in S5SsumDecomp.lean; `Phat` in S5BMellin.lean; `kappa`, `ellHalf` in ExplicitFormula.lean; `lineInt`, `M1`, `M2` in ContourStatement.lean; `MomentsInput`; `ZetaRHBounds` in ZetaRH.lean; `Admissible`, `le_mw_of_admissible` in WeightTail.lean). Run (scratch files under `review-scratch-E/`, each with `lake env lean` from `lean/ZetaGap`): `Stmts.lean` (`set_option pp.parens true`, `#check` of 33 main statements and `#print` of 11 definitions); `Axioms.lean` (`#print axioms` on all 350 theorem names of the 32 files plus `theorem11_of_moments`); `Consumer.lean` (three consumer tests, all compile without error); `Rfl.lean` (`I2Mstar = intPsq`, `JMstar = intDerivSq` by `rfl`). Greps over the 32 files for `sorry|admit|native_decide|^axiom|implemented_by|@[extern|opaque` (no output) and `set_option` (only four `linter.unusedVariables false`). The files named `*-HOSTILE.md` were not opened.

## Verdicts

| # | Item | Verdict |
| --- | --- | --- |
| E1 | `PhiK`, `PhiK_zero_zero`, `deriv_deriv_PhiK_zero`, `differentiable_PhiK` | HOLDS |
| E2 | `MkExt`, `MkExt_eq_Mk`, `differentiableOn_MkExt` (and `continuousOn_`, `_fst`, `_snd`) | HOLDS |
| E3 | Theorem thm:twisted: `thm_twisted` | HOLDS |
| E4 | Proof steps of thm:twisted: `orthCoef`/`sum_char_eq_orthCoef`, `PhiK_eq_twistSum`, `offSum_bound`, `diagFull_eq_lineInt`, `diagRest_bound` (Deviations 2, 3 of M5d) | HOLDS |
| E5 | Pieces of lem:trivial: `norm_Mk_le_L4`, `norm_MkExt_le_L4`, `norm_deriv_deriv_le_of_torus_twc` (Deviations 5, 6 of M5d) | HOLDS |
| E6 | `lemTrivial_small_t` (Deviation 4 of M5d) | HOLDS |
| E7 | Lemma lem:trivial in full: `lemTrivial`, `lemTrivial_large_t`, `lemTrivial_bounded_q_trf`, `norm_LFunction_half_le_lp`, `norm_deriv_LFunction_half_le_lp` | HOLDS |
| E8 | Lemma lem:Ssum(a): `SmainLy`, `SsumMain`, `lemSsum_a`, `differentiable_Ssum_sub_SsumMain_fst/_snd_ssa` (Deviations 3, 4 of M5e) | HOLDS WITH MINOR POINTS |
| E9 | Internal objects of lem:Ssum(a): `Ssum_eq_lineInt_lineInt`, `SsumKer`, `Hser`, `Aloc`, `Afun`, `Hser_eq_zeta_mul_Afun`, `AProps`, `aprops_Afun`, `zetaRegS5` (Deviations 1, 2 of M5e) | HOLDS WITH MINOR POINTS |
| E10 | 𝓜* and (eq:Mstar0): `Mstar`, `fMstar`, `phiMstar`, `I2Mstar`, `JMstar`, `Mstar_eq_div_smd`, `differentiable_Mstar_smd`, `Mstar_zero_smd`, `deriv_deriv_Mstar_zero_smd` (Deviation 5 of M5e) | HOLDS WITH MINOR POINTS |
| E11 | `XK_sub_exp_le_sxa` | HOLDS |
| E12 | Lemma lem:Mstar: `lemMstar`, `norm_MkExt_sub_Mstar_far_smm` (Deviations 6, 7 of M5e) | HOLDS |
| E13 | Pointwise core of thm:cont: `cont_pointwise_scp` (Deviation 11 of M5e) | HOLDS |
| E14 | Theorem thm:cont: `thm_cont`, `thm_cont_of_pointwise_sct` (Deviation 12 of M5e), consumer thm:moments | HOLDS WITH MINOR POINTS |
| E15 | Hypothesis structure `ZetaRHBounds` (truth under RH, vacuity) | HOLDS |
| E16 | The records' "no error in the paper" claims and their remarks on the paper | HOLDS WITH MINOR POINTS |
| E17 | Axioms and hygiene | HOLDS |

No FAIL. No rule violation was found. The points under "HOLDS WITH MINOR POINTS" are documentation only and are collected in "Documentation points".

## E1. Φ_κ and its values at (0,0)

Paper (lines 1634-1640): Φ_κ(α,β,t) = Σ over χ ≠ χ₀ with χ(−1) = (−1)^κ of L(1/2+α+it,χ)L(1/2+β−it,χ̄)M(1/2+it,χ)M(1/2−it,χ̄), for |α|,|β| ≤ 1/8.

Lean (`S5TwistDefs.lean:34-39`): the sum over `(nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ)` of `LFunction χ (1/2 + α + t*I) * LFunction χ⁻¹ (1/2 + β - t*I) * M θ P q χ (1/2 + t*I) * M θ P q χ⁻¹ (1/2 - t*I)`. `nonprincipal q` is `univ.filter (· ≠ 1)` (Defs.lean:60), χ̄ is the group inverse χ⁻¹ (equal to the complex conjugate on units and 0 off units), `M` is the mollifier of line 226 summed over 1 ≤ n ≤ ⌊y⌋ with `bcoef` = μ(n)P(log(y/n)/log y). Signs of α, β, t and the placement of χ⁻¹ match. Every statement that uses Φ_κ restricts to κ ≤ 1. Defined for all (α,β), which is harmless.

`PhiK_zero_zero` (pp.parens output): Φ_κ(0,0,t) = Σ_{parity κ} ‖L(1/2+it,χ)M(1/2+it,χ)‖², any q with `NeZero q`. `deriv_deriv_PhiK_zero`: `deriv (fun α => deriv (fun β => PhiK … α β t) 0) 0` = Σ_{parity κ} ‖L'(1/2+it,χ)M(1/2+it,χ)‖². These are the paper's lines 1638-1640; the ∂_α∂_β is read as an iterated complex derivative, which for the entire function Φ_κ (`differentiable_PhiK`, jointly Fréchet differentiable on ℂ × ℂ) is the paper's mixed partial. The derivative is not a junk value: `LFunction χ` is entire for χ ≠ 1 and the β-derivative is computed from `HasDerivAt`. The right sides involve only genuine objects, so a consumer gets the paper's quantities.

## E2. 𝓜_κ through the explicit extension `MkExt`

Paper: 𝓜_κ(α,β,t) = ζ(1+α+β)S(β,α) + 𝒳_κζ(1−α−β)S(−α,−β) for α+β ≠ 0 (lines 1643-1647), "extends holomorphically to α+β = 0" (lines 1650-1653, 1724-1730). D_κ (line 1700): (2πi)^{−1}∫_{(1)}g_κ(u;α,β,t)G(u)(q/π)^uζ(1+α+β+2u)S(β+u,α+u)du/u; D*_κ the same with g_κ(u;−β,−α,t), ζ(1−α−β+2u), S(−α+u,−β+u) (lines 1702-1705); 𝓜_κ = D_κ − R_κ + 𝒳_κ(D*_κ − R*_κ) with R on Re u = −1/4 (lines 1706-1723).

Lean (`#print MkExt`): `((lineInt (Dker θ P q κ α β t) 1 − lineInt (Dker θ P q κ α β t) (−1/4)) + XK κ q α β t * (lineInt (Dker θ P q κ (−β) (−α) t) 1 − lineInt (Dker θ P q κ (−β) (−α) t) (−1/4)))`. `lineInt f c` = (2π)^{−1}∫_ℝ f(c+it)dt, which is (2πi)^{−1}∫_{(c)} f(s)ds with upward orientation (ds = i dt). `Dker` = g_κ(u;α,β,t)·G(u)·(q/π)^u·ζ(1+α+β+2u)·S(β+u,α+u)/u (S5Remaining.lean:30). Under (α,β) ↦ (−β,−α): g_κ(u;−β,−α,t), ζ(1−β−α+2u), S(−α+u,−β+u), exactly the paper's D*_κ. Lines 1 and −1/4 as in the paper.

`MkExt_eq_Mk` (S5Twisted.lean:32): for q ≥ 2, 8C₀ ≤ L, κ ≤ 1, ‖α‖,‖β‖ ≤ C₀/L, α+β ≠ 0, `MkExt = Mk`, where `Mk` (S5DShift.lean:407) is the paper's formula. With C₀ := L/8 the hypotheses cover the closed polydisc of radius 1/8 off α+β = 0, so the identity holds wherever the paper's 𝓜_κ is defined. On that set ζ is evaluated at 1±(α+β) ≠ 1 (genuine values). `differentiableOn_MkExt`: `MkExt` is jointly (Fréchet) holomorphic on the open polydisc {‖α‖ < 1/8, ‖β‖ < 1/8} for each q ≥ 2, κ ≤ 1, t, with no RH. Hence `MkExt` is the unique holomorphic extension (continuity and density of α+β ≠ 0). The junk value `riemannZeta 1` is confined to `Mk` at α+β = 0, which no statement of this group uses: confirmed in `Consumer.lean`, test 3 (`Mk θ P q κ 0 0 t` reduces by `simp [Mk]` to an expression in `riemannZeta 1`), while every main statement is phrased with `MkExt`. Deviation 1 of M5d (the extension is stated explicitly, the continuity step of line 1728 is dropped) is no weaker than the paper.

`MkExt_eq_Mk` carries `ZetaRHBounds` although the identity is unconditional; this is a superfluous hypothesis, not a weakening that matters, since every consumer is under RH (taste).

## E3. Theorem thm:twisted

Paper (lines 1649-1659): RH, fixed C₀ ≥ 1; uniformly for q prime with L ≥ 8C₀, κ ∈ {0,1}, |t| ≤ q, |α|,|β| ≤ C₀/L: Φ_κ = ((q−1)/2)𝓜_κ + O_{ε,C₀,P}(yq^{1/2+ε}(1+|t|)^{1/2+ε} + q^{3/4+ε}).

Lean (pp.parens): `ZetaRHBounds → 0 < θ → θ < 1/2 → P.eval 0 = 0 → 1 ≤ C₀ → 0 < ε → ∃ K, ∀ (q) [NeZero q], q.Prime → 8*C₀ ≤ Lq q → ∀ κ ≤ 1, ∀ t, |t| ≤ q → ∀ α β, ‖α‖ ≤ C₀/Lq q → ‖β‖ ≤ C₀/Lq q → ‖PhiK … − ((q−1)/2) * MkExt …‖ ≤ K * (((ylen θ q * q^(1/2+ε)) * (1+|t|)^(1/2+ε)) + q^(3/4+ε))`.

Quantifiers: K is chosen after θ, P, C₀, ε and before q, κ, t, α, β, which is the paper's uniformity (constants depending on ε, C₀, P and the standing θ). Parenthesisation is the paper's error term. `[NeZero q]` is an instance binder of a Subsingleton class; any consumer with a prime q can supply it. The hypotheses are satisfiable (e.g. C₀ = 1, any prime q ≥ e^8). Statement on the whole polydisc including α+β = 0, as the paper's final sentence intends. "The remainder is holomorphic there" (line 1730) is `differentiable_PhiK` together with `differentiableOn_MkExt`. P(1) = 1 is not assumed (stronger). HOLDS.

## E4. Proof steps of thm:twisted

* `orthCoef q κ a b` = `if Coprime (a*b) q then (q−1)/2·(1_{a≡b (q)} + (−1)^κ 1_{q∣a+b}) − 1_{κ=0} else 0`: Lemma lem:orth (lines 1534-1541) with a ≡ −b written as q ∣ a+b, and 0 for (ab,q) ≠ 1. `sum_char_eq_orthCoef` proves that it equals Σ_{parity κ} χ(a)χ⁻¹(b) for every a, b and q prime, so no case is lost.
* `twTerm` = b(h)b(k)h^{−(1/2+it)}k^{−(1/2−it)}·m^{−s₁}n^{−s₂}𝒱_κ(mn/q): the exponents of lines 1662-1664 and of prop:afe. Terms with m = 0 or n = 0 are genuinely 0 (0^{−s} = 0 for s ≠ 0, Re s₁, Re s₂ ≥ 3/8).
* `PhiK_eq_twistSum`: Φ_κ = Σ(α,β) + 𝒳_κΣ(−β,−α), q prime, ‖α‖,‖β‖ ≤ 1/8. Exact.
* `offSum_bound` (no RH): ‖offSum‖ ≤ K·y q^{1/2+ε}(1+|t|)^{1/2+ε} for q prime with L ≥ 8C₀, |t| ≤ q, ‖α‖,‖β‖ ≤ C₀/L. `offCoef` = `orthCoef` − (q−1)/2·1_{a=b, q∤a}, so `offSum` contains the classes a ≡ b, a ≠ b and a ≡ −b and the term −1_{κ=0}, as in lines 1670-1685.
* `diagFull_eq_lineInt`: Σ_{h,k≤y}Σ_{mh=nk} = `lineInt (Dker …) 1` = D_κ for any q ≥ 1, ‖α‖,‖β‖ ≤ 1/8, κ ≤ 1, no RH. Exact and stronger.
* `diagRest_bound`: ‖diagRest‖ ≤ K y²/q (extra hypothesis ⌊y⌋ < q, which `floor_ylen_lt` supplies for θ < 1). Weaker than the paper's y/q (Deviation 2). After the factor (q−1)/2 it is ≤ K y² ≤ K y q^{1/2} (θ ≤ 1/2), inside the error term of thm:twisted, and `thm_twisted` is proved with the paper's error term, so the weakening is sufficient for its only consumer. Deviation 3 (the restored terms are bounded through q ∣ m, q ∣ n rather than l = ql₁) is a proof route only.
* `twistSum_eq_diag_off`: the split Σ = (q−1)/2(diagFull − diagRest) + offSum uses that q ∣ mh with h ≤ ⌊y⌋ < q prime forces q ∣ m, and that the coefficient (−1)^κ1_{q∣2a} on the diagonal vanishes for odd q; both are correct for prime q ≥ 3.

## E5. Pieces of lem:trivial

* `norm_Mk_le_L4` (no RH): ‖𝓜_κ(α,β,t)‖ ≤ K L⁴ for q ≥ 3, L ≥ 24, κ ≤ 1, |t| ≤ q, ‖α‖,‖β‖ ≤ 3/L, ‖α+β‖ ≥ 1/(2L). This is lines 1803-1805; the hypothesis ‖α+β‖ ≥ 1/(2L) keeps ζ(1±(α+β)) away from the junk value. Exact.
* `norm_MkExt_le_L4` (RH): the same bound for `MkExt` on ‖α‖,‖β‖ ≤ 1/L, including α+β = 0. Lines 1806-1808; the paper's "Cauchy's formula in α" is used as the maximum principle (Deviation 5), which is what a bound needs.
* `norm_deriv_deriv_le_of_torus_twc`: for f continuous on the open polydisc of radius R around (c₁,c₂), separately holomorphic, and ‖f‖ ≤ M on the torus of radius r < R, ‖∂_a∂_b f(c₁,c₂)‖ ≤ M/r². This is the Cauchy estimate of lines 1808-1809 and Lemma lem:Mstar. The hypotheses are weaker than joint holomorphy (Deviation 6), so the lemma is stronger than what the paper uses, and the derivative is of a genuinely differentiable function (the separate-holomorphy hypothesis excludes a junk `deriv`). HOLDS.

## E6. `lemTrivial_small_t`

Statement (pp.parens): ∃ K, ∀ q prime with L ≥ 24, ∀ t with |t| ≤ q: Σ_{χ∈nonprincipal q}‖L(1/2+it,χ)M(1/2+it,χ)‖² ≤ K(qL⁸ + ((yq^{1/2+ε}(1+|t|)^{1/2+ε} + q^{3/4+ε})L²)), and the same for ‖L'M‖². The sum is over all χ ≠ χ₀ (both parities), as in line 1793. The L ≥ 24 restriction (Deviation 4) is removed by `lemTrivial` (E7), so this theorem is now an intermediate result. HOLDS.

## E7. Lemma lem:trivial in full

Paper (lines 1792-1798): RH; for |t| ≤ q the two sums are ≪ qL⁸ + (yq^{1/2+ε}(1+|t|)^{1/2+ε} + q^{3/4+ε})L²; for |t| > q they are ≪ q²(1+|t|)y²(log q|t|)².

`lemTrivial` (pp.parens): ∃ K, ∀ (q) [NeZero q], q.Prime → ∀ t, (|t| ≤ q → both sums ≤ K(q·L⁸ + (E_t)·L²)) ∧ (q < |t| → both sums ≤ K(((q²·(1+|t|))·y²)·(log(q·|t|))²)). One K for all primes and both ranges, as the paper's ≪. Junk: `Real.log (q*|t|)` is evaluated only at q|t| > q² ≥ 4, so it is positive and genuine. `lemTrivial_large_t` (no RH, no P(0) = 0) and `lemTrivial_bounded_q_trf` (for each q, a bound on |t| ≤ q: the paper's "finitely many q with L < 24 ... by continuity", line 1802) are true and correctly stated. `norm_LFunction_half_le_lp`, `norm_deriv_LFunction_half_le_lp`: ‖L(1/2+it,χ)‖ ≤ 50√(q(1+|t|)) and ‖L'(1/2+it,χ)‖ ≤ 50√(q(1+|t|))(4 + log(2q(1+|t|))) for every χ ≠ 1 modulo any q ≥ 1 and every real t: the paper's L^{(j)} ≪ (q(1+|t|))^{1/2}(log q(1+|t|))^j (lines 1811-1813) with explicit constants, valid also for imprimitive χ (the partial sums of any non-principal character are bounded by q). HOLDS.

## E8. Lemma lem:Ssum(a)

Paper (lines 1563-1571): RH; C₁ ≥ 1; uniformly for |ξ|,|η| ≤ C₁/log y, S(ξ,η) = (log y)^{−1}∫_0^1(ξ log y P(x) + P'(x))(η log y P(x) + P'(x))dx + O_{P,C₁}((log y)^{−2}); the error term is holomorphic in (ξ,η) on |ξ|,|η| < 2C₁/log y.

`SmainLy P Ly ξ η` = (1/Ly)·∫_{0}^{1}((ξ·Ly)·P(x) + P'(x))·((η·Ly)·P(x) + P'(x))dx (pp.parens), P' = `P.derivative`; `SsumMain θ P q` = `SmainLy P (log (ylen θ q))`. Exact. `Ssum` (S5SsumDecomp.lean:24) is the paper's S of line 1558: h, k over [1, ⌊y⌋], b(h)b(k)(h,k)^{1+ξ+η}/(h^{1+ξ}k^{1+η}).

`lemSsum_a` (pp.parens): `ZetaRHBounds → 0 < θ → P.eval 0 = 0 → ∀ C₁ : ℝ, ∃ K, ∀ q, 2 ≤ q → ∀ ξ η, ‖ξ‖ ≤ C₁/log y → ‖η‖ ≤ C₁/log y → ‖Ssum − SsumMain‖ ≤ K/(log y)²`. K before q, ξ, η (uniformity). log y = θ log q > 0 for q ≥ 2, so no division by 0. Any real C₁ and every q ≥ 2 (Deviation 3): stronger than the paper (a negative C₁ gives an empty region, which is harmless). P(1) = 1 not used.

Holomorphy of the error term (Deviation 4): stated as `differentiable_Ssum_sub_SsumMain_fst_ssa` (entire in ξ for each fixed η) and `_snd_ssa` (entire in η for each fixed ξ). The domain is larger than the paper's polydisc, the form (separately holomorphic) is formally weaker than joint holomorphy, but S is a finite sum of exponentials and the main term a polynomial, so joint holomorphy is true and follows from the separate form by Hartogs; no consumer in the formalised chain uses joint holomorphy of this error term (lem:Mstar's maximum principle and Cauchy estimates are applied to `MkExt` − `Mstar`, which are jointly holomorphic by E2 and E10). Documentation point D3.

## E9. Internal objects of the proof of lem:Ssum(a)

These are not paper results consumed downstream; the final `lemSsum_a` mentions none of them. Checked for the fidelity the record claims.

* `Ssum_eq_lineInt_lineInt` (no RH): S = `lineInt (fun z => lineInt (fun w => SsumKer … z w) 1) 1`, iterated with z outside, both lines Re = 1; `SsumKer` = y^z y^w P̂(z)P̂(w)ζ(1+ξ+z)^{−1}ζ(1+η+w)^{−1}H with `zetaInv` (value 0 at s = 1, never reached since Re(1+ξ+z) ≥ 15/8). This is lines 1577-1581 with F written through the d-decomposition (Deviation 2).
* `Aloc` (pp.parens): (1 + p^{−(1+z+w)}·(1 − p^{−(1+ξ+η)})/((1 − p^{−(1+ξ+z)})(1 − p^{−(1+η+w)})))·(1 − p^{−(1+z+w)}). With X = p^{−1−ξ−z}, Y = p^{−1−η−w}, W = p^{−1−z−w}, V = p^{−1−ξ−η}: (1−X)(1−Y) + W(1−V) = 1 − X − Y + W because XY = WV (both p^{−2−ξ−η−z−w}). So `Aloc` equals the paper's local factor (1−X−Y+W)(1−W)/((1−X)(1−Y)) (line 1584) exactly. I also checked the paper's factor: the local factor of F at p is 1 − X − Y + p^{1+ξ+η}XY = 1 − X − Y + W, times (1−W)/((1−X)(1−Y)) from ζ(1+z+w)^{−1}ζ(1+ξ+z)ζ(1+η+w); the paper is right. `Afun` = `∏' p : Nat.Primes, Aloc p …`; multipliability is proved, not assumed (record).
* `Hser_eq_zeta_mul_Afun`: H = ζ(1+z+w)·A on Re z, Re w ≥ 1, ‖ξ‖,‖η‖ ≤ 1/8 (ζ at real part ≥ 3, genuine).
* `AProps`: separate holomorphy in z and in w on AOpen (the three real parts Re(ξ+z), Re(η+w), Re(z+w) > −7/16, i.e. Re(1+·) > 1/2 + 1/16), joint continuity there, a bound on AClosed (≥ −3/8 = −1/2 + 1/8), and ‖A − 1‖ ≤ K(‖ξ‖+‖η‖+‖z‖+‖w‖) on norms ≤ 1/16 (which contains A(0,0,0,0) = 1). This is the paper's "holomorphic and bounded where the three real parts are ≥ 1/2+δ, and A(0,0,0,0) = 1" (lines 1586-1588) for δ = 1/16 resp. 1/8, in separately-holomorphic form. `aprops_Afun : AProps Afun` is a theorem; `AProps` is not a hypothesis of any final theorem (checked: `lemSsum_a` takes only `hZ`, `hθ`, `hP0`, `C₁`).
* `zetaRegS5 s` = `dslope (fun s => Zfun (1+s)) 0 s`; with Zfun(s) = (s−1)ζ(s) and Zfun(1) = 1, this is ζ(1+s) − 1/s for s ≠ 0, extended at 0. Correct.

Minor: the docstring of S5SsumADefs.lean (header, the `Aloc` bullet) says the local factor is the paper's "times the factor p^{−c}-correction coming from J_c", which reads as if `Aloc` differed from the paper's factor; it does not (identity above). Documentation point D4.

## E10. 𝓜* and (eq:Mstar0)

Paper (lines 1732-1750): 𝓜*(a,b) := (f(a,b) − e^{−(a+b)}f(−a,−b))/(θ(a+b)), f(a,b) = ∫_0^1(aθP + P')(bθP + P'); closed form abθI₂φ(ς) + (1+e^{−ς})/2 + (J/θ)φ(ς) with φ(ς) = (1−e^{−ς})/ς; 𝓜*(0,0) = 1 + J/θ, ∂_a∂_b𝓜*(0,0) = θI₂ + 1/2 + J/(3θ).

Lean: `Mstar θ P a b` = (((a·b)·θ)·I₂)·φ(a+b) + (1 + e^{−(a+b)})/2 + (J/θ)·φ(a+b) with `phiMstar ς` = ∫_0^1 e^{−ςx}dx (= (1−e^{−ς})/ς for ς ≠ 0, = 1 at 0: entire), `I2Mstar` = ∫P², `JMstar` = ∫P'² (both `rfl`-equal to `intPsq`, `intDerivSq` of Defs.lean, `Rfl.lean`). `fMstar` is the paper's f. `Mstar_eq_div_smd`: for θ ≠ 0, P admissible, a+b ≠ 0, `Mstar` equals the paper's quotient. I recomputed the closed form: f(±a,±b) = abθ²I₂ ± (a+b)θ∫PP' + J with ∫PP' = (P(1)² − P(0)²)/2 = 1/2 for admissible P, which gives the paper's closed form; so `Mstar` is the paper's 𝓜* exactly when P(0) = 0, P(1) = 1, and every statement that relates `Mstar` to 𝓜_κ (`lemMstar`, `norm_MkExt_sub_Mstar_far_smm`) assumes `AdmissibleP P`. `Mstar_zero_smd` (1 + J/θ) and `deriv_deriv_Mstar_zero_smd` (θI₂ + 1/2 + J/(3θ)) match (eq:Mstar0); I verified φ(0) = 1, φ''(0) = 1/3 and ∂_a∂_b(e^{−(a+b)}/2) = 1/2 at 0. The iterated `deriv` is of an entire function (`differentiable_Mstar_smd`), not junk.

Minor: Deviation 5 says "(eq:Mstar0) is proved from the closed form (it does not need P(1) = 1)". True of the Lean closed form; for a non-admissible P the paper's quotient 𝓜* has 𝓜*(0,0) = P(1)² + J/θ, not 1 + J/θ, so the remark should say that `Mstar` is the paper's 𝓜* only for admissible P. Documentation point D5.

## E11. `XK_sub_exp_le_sxa`

Statement: ∀ C, ∃ K, ∀ q ≥ 3 with 8C ≤ L, κ ≤ 1, |t| ≤ q, ‖α‖,‖β‖ ≤ C/L: ‖𝒳_κ(α,β,t) − e^{−(α+β)L}‖ ≤ K(‖α‖+‖β‖)(log(|t|+2)+1). With α = a/L, β = b/L this is 𝒳_κ = e^{−(a+b)} + O((|a|+|b|)log(|t|+2)/L), equivalent to the paper's e^{−(a+b)}(1 + O(log(|t|+2)/L)) (lines 1765-1779) since e^{−(a+b)} is bounded above and below on |a|,|b| ≤ C. No RH (as in the paper). `XK` itself (S5Defs.lean:82) is the paper's 𝒳_κ (lines 1464-1466). HOLDS.

## E12. Lemma lem:Mstar

Paper (lines 1752-1760): RH, fixed C ≥ 1; uniformly for q with L ≥ 8(2C+1), |t| ≤ q, κ ∈ {0,1}, |a|,|b| ≤ C: 𝓜_κ(a/L,b/L,t) = 𝓜*(a,b) + O(log(|t|+2)/L), and the same for ∂_a∂_b of both sides.

`lemMstar` (pp.parens): `ZetaRHBounds → 0 < θ → AdmissibleP P → 1 ≤ C → ∃ K, ∀ q, 3 ≤ q → 8*(2C+1) ≤ Lq q → ∀ κ ≤ 1, ∀ t, |t| ≤ q → ∀ a b, ‖a‖ ≤ C → ‖b‖ ≤ C → ‖MkExt θ P q κ (a/L) (b/L) t − Mstar θ P a b‖ ≤ (K·log(|t|+2))/L ∧ ‖deriv (fun a' => deriv (fun b' => MkExt … (a'/L) (b'/L) t − Mstar θ P a' b') b) a‖ ≤ (K·log(|t|+2))/L`.

K before q, κ, t, a, b; q need not be prime (stronger: `MkExt` involves no characters, and the holomorphy it needs is `differentiableOn_MkExt` for q ≥ 2); q ≥ 3 is implied by L ≥ 24. The derivative statement is for the difference (Deviation 6). Junk check: for ‖a‖,‖b‖ ≤ C and L ≥ 8(2C+1), ‖a/L‖,‖b/L‖ < 1/16, interior to the polydisc where `MkExt` is jointly holomorphic, and `Mstar` is entire, so both nested derivatives are of genuinely differentiable functions and the difference of derivatives equals the derivative of the difference; the second conjunct is therefore the paper's "same for ∂_a∂_b of both sides". The consumer (`cont_pointwise_scp`) uses it at a = b = 0 with `deriv_deriv_Mstar_zero_smd` and reaches the paper's constant; `Consumer.lean` test 2 derives ‖MkExt(0,0,t) − (1 + J/θ)‖ ≤ K log(|t|+2)/L from `lemMstar` and `Mstar_zero_smd` in three lines. `norm_MkExt_sub_Mstar_far_smm` (region ‖a+b‖ ≥ 1/4, ‖a‖,‖b‖ ≤ 2C+1, bound K(log(|t|+2)+1)/L) is stronger than the paper's region |a+b| ≥ 1/2. Deviation 7 (radii 1/2, threshold 1/4) affects only the proof and the constant. HOLDS.

## E13. `cont_pointwise_scp`

Paper (lines 1850-1858): Σ_κ ℓ_κ(1/2+it)³Φ_κ(0,0,t) = (q−1)L³[𝓜*(0,0) + O(log(|t|+2)/L)] + O(E_tL³), and the same with ℓ_κ ∂_α∂_βΦ_κ and ∂_a∂_b𝓜*(0,0).

Lean (pp.parens): ∃ K, ∀ q prime with L ≥ 24, |t| ≤ q: |Σ_{χ≠χ₀}(ellHalf (kappa χ) q t)³‖LM‖² − ((q−1)L³)(1 + J/θ)| ≤ K(((q−1)L²)log(|t|+2) + E_t·L³), and the same for Σ ellHalf·‖L'M‖² with θI₂ + 1/2 + J/(3θ). `ellHalf κ q t` = log(q/π) + Re ψ(1/4 + κ/2 + it/2), which is the paper's ℓ_κ(1/2+it) = log(q/π) + ½ψ((1/2−it+κ)/2) + ½ψ((1/2+it+κ)/2) (ψ(z̄) = conj ψ(z)); `kappa χ` = 0 iff χ(−1) = 1. Σ_κ over parity classes of Φ_κ(0,0,t) is Σ_{χ≠χ₀}, and Σ_κ (q−1)/2 = q−1. (eq:Mstar0) is inserted. The left sides involve only genuine objects, so the statement cannot be satisfied by any junk value. Deviation 11 (radius 2/L, bound for all |t| ≤ q) is proof-only. HOLDS.

## E14. Theorem thm:cont and the consumer thm:moments

Paper (lines 1816-1828): RH; fix ε > 0 small, δ := min(1/2−θ,1/4) − 3ε; under the standing assumptions (A ≥ 1, T₀ > 0 fixed, ω = max(3, log L), σ = ωL^{−1/2}, T₀ ≤ T ≤ L^A; lines 345-361), as q → ∞ uniformly in T: Σ_{χ≠χ₀}M₁(χ) = −(q−1)𝔪(w)L³(1 + J/θ)(1 + O(log(T+2)/L)) + O(q^{1−δ}), Σ M₂(χ) = 3(q−1)𝔪(w)L³(1/2 + θI₂ + J/(3θ))(1 + O(log(T+2)/L)) + O(q^{1−δ}).

`thm_cont` (pp.parens): `ZetaRHBounds → 0 < θ → θ < 1/2 → AdmissibleP P → 1 ≤ A → 0 < T₀ → 0 < ε → ∃ K Q₀, ∀ (q) [NeZero q], q.Prime → Q₀ ≤ q → ∀ T, InWindow A T₀ q T → |Σ M1 θ P q χ (sigma q) T + (((q−1)·mw)·L³)·(1 + J/θ)| ≤ K·((((q−1)·mw)·L³)·(log(T+2)/L)) + K·q^(1 − (min(1/2−θ)(1/4) − 3ε)) ∧ |Σ M2 … − ((3(q−1)·mw)·L³)·((1/2 + θI₂) + J/(3θ))| ≤ (same)`.

* Signs: M₁ = −(2π)^{−1}∫ℓ³|LM|²w (ContourStatement.lean:58, line 387), so Σ M₁ + (q−1)𝔪L³(1+J/θ) is the deviation from the paper's main term. Correct. M₂ = 3(2π)^{−1}∫ℓ|L'M|²w. Correct.
* "(1 + O(log(T+2)/L))" written additively as K(q−1)𝔪L³·log(T+2)/L: equivalent.
* "As q → ∞, uniformly in T" as ∃ Q₀ independent of T, with T in `InWindow A T₀ q T` = T₀ ≤ T ≤ (log q)^A (Defs.lean:75): the paper's window. σ = `sigma q` = ωL^{−1/2}. K and Q₀ depend on θ, P, A, T₀, ε, as the paper's implied constants (line 360).
* "Fix ε > 0 small" is ∀ ε > 0: stronger (for large ε the bound is trivially weak, for small ε it is the paper's).
* Junk: `M1`, `M2` are Bochner integrals over ℝ; the integrands are integrable (record; and if one were not, the left side would be 0 and the inequality would fail for large q, since log(T+2)/L → 0 in the window and 1 + J/θ > 0, so the proved statement is not satisfied by a junk 0). `mw` is genuinely ≥ T/(2π) for admissible σ (`le_mw_of_admissible`, used in the proof).
* Consumer: thm:moments (lines 2089-2099) uses Σ_χ(M₁ + M₂) with coefficient −(1 + J/θ) + 3(1/2 + θI₂ + J/(3θ)) = 1/2 + 3θI₂. `Consumer.lean` test 1 derives from `thm_cont`, by `field_simp; ring` and the triangle inequality, |Σ(M1 + M2) − (q−1)𝔪L³(1/2 + 3θI₂)| ≤ 2K(q−1)𝔪L³ log(T+2)/L + 2Kq^{1−δ} for all primes q ≥ Q₀ in the window; it compiles. `I2Mstar`, `JMstar` are `rfl`-equal to the `intPsq`, `intDerivSq` used by `lam` and `MomentsInput`. The remaining step to the ε-form of `MomentsInput.moments` (absorb q^{1−δ} and log(T+2)/L ≤ log(L^A+2)/L into ε(q−2)𝔪L³ via 𝔪 ≥ T₀/(2π) and q−1 ≤ 2(q−2)) needs only a small ε in `thm_cont` (δ > 0) and was argued, not run (see "What was not checked").
* `thm_cont_of_pointwise_sct` is thm:cont with the pointwise statement as a hypothesis; that hypothesis is exactly the conclusion of `cont_pointwise_scp` (so it is satisfiable, and discharged). It takes `ZetaRHBounds` (through `lemTrivial`). Deviation 12 is proof-only.

Minor: the record's "Hypotheses carried" section lists `thm_cont_of_pointwise_sct` under "Unconditional" and in the same parenthesis says it carries `ZetaRHBounds`; the signature confirms it takes `hZ : ZetaRHBounds`. Documentation point D2.

## E15. `ZetaRHBounds`

The only hypothesis structure in the statements of this group (no `LindelofBounds`, no other structure; `AProps` is discharged, E9). Its fields (ZetaRH.lean:69-107) concern ζ only, so the questions of uniformity in the modulus and imprimitive characters do not arise. Truth under RH, field by field:

* `zeta_pm`: σ ≥ 1/2+ε, |t| ≥ 2, ε ∈ (0, 1/16]: ζ(s) ≠ 0 and |ζ(s)|^{±1} ≤ C(ε)(|t|+3)^ε. Titchmarsh Theorem 14.2 gives log ζ(s) = O((log t)^{2−2σ+ε'}) uniformly for 1/2 < σ₀ ≤ σ ≤ 1, so |log ζ| ≤ ε log t + C there; for σ ≥ 1 the classical bounds |ζ|^{±1} ≪ log t, and for σ ≥ 2 boundedness. True with C depending on ε only.
* `deriv_bounds`, `logDeriv_bound`: on σ ≥ 1/2+2ε, |t| ≥ 2, by Cauchy on circles of radius ε (which stay in σ ≥ 1/2+ε; the part with 2−ε ≤ |t'| < 2 is compact and zero-free under RH). `iteratedDeriv` of `fun z => (riemannZeta z)⁻¹` is the genuine derivative because ζ is holomorphic and nonzero on a neighbourhood. True.
* `compact_bounds`: on {1/2+2ε ≤ σ ≤ 2, |t| ≤ 2, |s−1| ≥ 1/4}, compact, ζ zero-free (RH, no trivial zeros there), away from the pole. True.
* `inv_bounded_low`: σ ≥ 1/2+ε, |t| ≤ 2, s ≠ 1: ζ(s) ≠ 0 and |1/ζ(s)| ≤ C. 1/ζ extends continuously by 0 at s = 1, tends to 1 as σ → ∞, and is continuous on the zero-free closed region. The exclusion s ≠ 1 avoids the junk `(riemannZeta 1)⁻¹`. True.

Hence the structure is a true consequence of RH and not vacuous; `ZetaRHBounds.riemannZeta_ne_zero` shows it contains RH on Re s > 1/2 (so it is also not stronger than RH in a false direction). The step RH ⇒ `ZetaRHBounds` is not formalised; this is declared in ZetaRH.lean and in both records. HOLDS (the non-formalisation is a declared trust boundary, not a fidelity defect).

## E16. The records' claims about the paper

"No error found in the statements formalised": I found none either, in thm:twisted, lem:trivial, lem:Ssum(a), 𝓜*, (eq:Mstar0), lem:Mstar, thm:cont. The remarks, checked against the TeX:

* M5d remark 1 (lines 1661-1670): at a = b coprime to q the lem:orth coefficient is (q−1)/2(1 + (−1)^κ1_{q∣2a}); for prime q ∤ a the second indicator is 1 only if q = 2, and q ≥ e^8 by L ≥ 8C₀ ≥ 8. Correct; the paper uses it silently.
* M5d remark 2 (lines 1690-1698): y²/q suffices since (q−1)/2·y²/q ≪ y² ≤ yq^{1/2} for θ ≤ 1/2. Correct.
* M5d remark 3 (lines 1724-1730): correct; defining 𝓜_κ^ext by the four integrals makes the continuity step unnecessary.
* M5d remark 4 and M5e remark 4: ‖𝓜_κ‖ ≪ L⁴ gives Σ|LM|² ≪ qL⁴ + E_t and Σ|L'M|² ≪ qL⁶ + E_tL² (Cauchy at radius 1/L); for |t| > q, |L| ≪ (q(1+|t|))^{1/2} gives no log factor for |LM|². Correct; the paper's qL⁸ and (log q|t|)² are generous, not wrong.
* M5d remark 5 (line 1805, "S ≪ L³ trivially"): only Re ξ, Re η ≥ −3/L enter (y^{3/L} = e^{3θ}). Correct.
* M5e remark 1 (lines 1786-1789): with C = 1 the derivative bound at |a|,|b| ≤ C by Cauchy on unit circles needs the value bound on |a'|,|b'| ≤ C+1, which near a'+b' = 0 is obtained by the maximum principle on further unit circles reaching |a''| ≤ C+2 = 2C+1, i.e. |α| = 1/8 when L = 8(2C+1). Correct; it is a boundary case (the paper's argument survives with continuity on the closed polydisc), not an error.
* M5e remark 2 (line 1780): |β| ≤ (2C+1)/L = θ(2C+1)/log y, so C₁ = θ(2C+1) suffices; the paper's (2C+1)/θ is larger for θ < 1 and also satisfies the paper's C₁ ≥ 1. Correct.
* M5e remark 3 (lines 1594-1600): the circle representation of the z-residue is valid for |w| > 1/8 only (for |w| < 1/8 the circle |z| = 1/8 also encloses z = −w); the true residue function of w has its only pole at w = 0, so the paper's shift is valid. Correct.
* M5e remark 5: C₁ ≥ 1 is not needed (E8). Correct.

Minor: some line citations in the records are off by a few lines. M5d's table cites Φ_κ as "1638-1642" (the display is 1634-1640) and the "so that Φ_κ(0,0,t) and ∂_α∂_βΦ_κ(0,0,t) are the sums ..." clause as "1642-1644" (it is 1638-1640); "|𝓜_κ| ≪ L⁴ ... (1802-1803)" is 1803-1805 and "Cauchy's formula in α (1803-1806)" is 1806-1808. The records state that line numbers were checked with `grep -n`. Documentation point D1.

## E17. Axioms and hygiene

`#print axioms` on all 350 theorem names extracted from the 32 files (the records' perl pattern, private included) plus `theorem11_of_moments`: 334 report `[propext, Classical.choice, Quot.sound]`, `exists_factor_twd` reports `[propext, Quot.sound]`, `GCond_one_two` reports `[propext]`; the 14 `private` names (all in S5TwistHolo.lean and S5TorusCauchy.lean) cannot be addressed by name and report "Unknown constant", as expected; their axioms are included in the public theorems that use them. Verbatim for the main theorems: `thm_twisted`, `MkExt_eq_Mk`, `differentiableOn_MkExt`, `PhiK_zero_zero`, `deriv_deriv_PhiK_zero`, `lemTrivial`, `lemTrivial_large_t`, `norm_deriv_LFunction_half_le_lp`, `lemSsum_a`, `Mstar_eq_div_smd`, `Mstar_zero_smd`, `deriv_deriv_Mstar_zero_smd`, `lemMstar`, `cont_pointwise_scp`, `thm_cont`, `theorem11_of_moments`: all `[propext, Classical.choice, Quot.sound]`. This agrees with both records' counts (M5d: 77 + 1 + 1 public; M5e: 258 including `theorem11_of_moments`). Greps: no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern`, `opaque` in the 32 files; no `maxHeartbeats`; four `set_option linter.unusedVariables false in` (three in S5TorusCauchy.lean, one in S5SsumShift.lean; the M5e record mentions only the latter, the others belong to M5d, whose record does not list set_options). The verbatim statements in the records agree with the elaborated statements (`Stmts.out`).

## Documentation points

D1. Line citations off by 2-4 lines in PAPER1-M5d.md: Φ_κ is lines 1634-1640 (cited 1638-1642), the "so that" clause 1638-1640 (cited 1642-1644), "|𝓜_κ| ≪ L⁴" 1803-1805 (cited 1802-1803), "Cauchy's formula in α" 1806-1808 (cited 1803-1806). The same drift appears in the docstrings that copy them.

D2. PAPER1-M5e.md, "Hypotheses carried": `thm_cont_of_pointwise_sct` is listed under "Unconditional" but takes `ZetaRHBounds`; move it to the first bullet.

D3. PAPER1-M5e.md, Deviation 4 / E8: say explicitly that joint holomorphy of the lem:Ssum(a) error term follows from the separate form (finite exponential sum minus a polynomial; Hartogs) and that no formalised consumer uses it.

D4. S5SsumADefs.lean header, `Aloc` bullet: the phrase "times the factor p^{−c}-correction coming from J_c" suggests a difference from the paper's local factor; state instead that (1 + Wλ_p)(1 − W) = (1−X−Y+W)(1−W)/((1−X)(1−Y)) because XY = W·p^{−(1+ξ+η)}.

D5. PAPER1-M5e.md, Deviation 5: "(eq:Mstar0) ... does not need P(1) = 1" is true of the Lean closed form `Mstar`; add that `Mstar` is the paper's 𝓜* only for admissible P (for P(0) = 0 the paper's quotient gives 𝓜*(0,0) = P(1)² + J/θ), and that `lemMstar` assumes `AdmissibleP`.

D6. Taste, not a defect: `MkExt_eq_Mk` carries `ZetaRHBounds` although the identity (a residue computation on a finite Dirichlet polynomial) is unconditional.

## What was not checked

* Proofs: kernel-checked; not read beyond what statement fidelity required. Internal helper statements (the `_sds`, `_sak`, `_sp1`, `_sp2`, `_sdi`, `_sea`, `_ssa`, `_smc`, `_smm`, `_scp`, `_sct`, `_twd`, `_two`, `_twh`, `_twc` families other than those named above) were read only where they are consumed by a main statement; their statements are true because they are proved, and none is a paper result consumed outside the group.
* The step RH ⇒ `ZetaRHBounds` (Titchmarsh §14.2) is not formalised; its truth was assessed from the theorem as stated in Titchmarsh, not from a fresh reading of the book in this session.
* Definitions from earlier milestones (`gK`, `XK`, `VK`, `Dker`, `Mk`, `Ssum`, `Phat`, `M`, `bcoef`, `w`, `mw`, `M1`, `M2`, `ellHalf`, `kappa`) were checked against the TeX only as far as the statements of this group use them; they belong to other review groups.
* The full derivation of `MomentsInput.moments` from `thm_cont` (absorption of K q^{1−δ} and K log(T+2)/L into ε(q−2)𝔪(w)L³, and the other inputs lem:R1, thm:principal) was not written in Lean; only the algebraic combination of the two statements of `thm_cont` (Consumer test 1) was compiled. The absorption was checked on paper (δ > 0 for small ε, 𝔪(w) ≥ T₀/(2π) for admissible σ, log(L^A+2)/L → 0).
* The 14 private theorems were not passed to `#print axioms` individually.
* Name clashes with the main tree at merge time (the records' own open item) were not rechecked.
