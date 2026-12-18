# J1 check: do Hua–Yang's papers give an explicit rate "by a one-line choice of λ"?

**Status.** Written 19 November 2026, 08:43 CET, by a Fable reader working only from the local copies `external-review/hua-yang-2608.16034v2.pdf` (HY2, 34 pp.) and `external-review/hua-yang-2609.27808v1.pdf` (HYC, 27 pp.), read in full via pdftotext. Target: judgement J1 of `repositioning/HUA-YANG-COMPARISON.md` (line 48) and item 7 of its disagreement list (line 86), which assert that HYC's error list (3) plus Lemma 5.5 "gives the Montgomery–Taylor constant with the same O(log log q/log q) rate by a one-line choice of λ", and that HY2's §12 table does the same. Page numbers are the printed ones. Hua–Yang's own proofs were not re-verified; everything below is conditional on them being correct as written. Not committed.

## 1. What the two papers prove about rates

**HY2** (arXiv:2608.16034v2). Theorem 2.1 (p. 4), for fixed η > 0, A₀ > 0, uniformly for (log Q)^{1+η}/Q ≤ T ≤ Q^{A₀}, Q = log q:

> N^s_{0,q}/N_q ≥ C_MT − o_{η,A₀}(1), with "every o_{η,A₀}(1) tends to zero as q → ∞, uniformly in T" (2.4), p. 4.

The uniformity is in T only. §2.2 (p. 5): "The order of limits at the end of the proof is essential: first q → ∞ ... for fixed η, A₀ and every fixed triple in (2.6); then θ ↓ 0, then Gevrey approximation to the optimizing window, and finally the supremum over fixed λ < 1. We never take η = η(q), A₀ = A₀(q), λ = λ(q), θ = θ(q), or a q-dependent window." §12 (p. 32) tabulates the error scales for fixed data; the quantified entries are O(log(T+2)/Q) + O(H⁻¹) (denominator), O_{A₀}(log Q/Q) + O(q⁻¹) (first-moment gamma), O(H⁻¹) (finite centres, twice; ratio PNT and reciprocal congruences), O(q^{λ/2−1}Q⁻¹) and O(q^{λ−1}Q⁻²) + O(q^{λ/2−1}Q⁻¹) (principal subtraction), O_{A₀}(log Q/Q) (second-moment gamma), O(Q⁻²) (exceptional deletion), Q^{C_{λ,A₀}} exp[−cH^{1/s}] and O_B(Q^{−B}) (Gevrey tails), O(Q^{−B}/H), O(Q^{−B}/√H), O(Q^{−2B}/H) (trace transfer), H = TQ. Then, verbatim (p. 32): "No displayed little-oh estimate is uniform as η ↓ 0, A₀ → ∞, λ ↑ 1, or θ ↓ 0; these limits are taken only in the order specified in Section 2." Three limits are therefore unquantified: θ ↓ 0, the window limit ψ_n → (v*_λ)^{1/2} (§11, p. 30–31), and λ ↑ 1 (p. 31: "To pass to the endpoint without introducing a q-dependent bandwidth, fix ε > 0, choose one λ < 1 ... then let q → ∞ in the uniform fixed-λ estimate"). What HY2 proves with a rate is Proposition 2.3 (p. 6): for every FIXED (λ, θ, ψ), proportion ≥ (1−2θ)(4 − 1/c_λ(v)) − 2 + o_{η,A₀}(1), where the o(1) is the table and is O_{λ,θ,ψ,A₀}(log log q/log q) at T = Q^{2+ε}; its constant is strictly below C_MT.

**HYC** (arXiv:2609.27808v1). Theorem 2.2 (p. 4) is a liminf statement: lim inf_{q} N^s₀/N ≥ 2 − 1/c*_{λ*}, λ* = λ_bw(T); Corollary 2.3 gives C_MT = 0.6725... for log T = o(log q), "in particular ... every fixed T = (log q)^A with A > 1". The relative errors "in the two trace formulae" are displayed as (3), p. 4:

> 1/ℓ, log L/(TL), log L log(2T)/T, 1/T, X/(qTℓ), √X/(qTℓ),   ℓ = log(qT/2π), L = λℓ, X = e^L.

Lemma 2.5 (p. 4–5) computes the last two explicitly: X/(qTℓ) = e^{−(1−λ)ℓ}/(2πℓ), √X/(qTℓ) = e^{−(1−λ/2)ℓ}/(2πℓ). The other quantified pieces of the o(1) are: Lemma 5.5 (p. 13), a = a*_λ + O(L⁻¹), b = b*_λ + O(L⁻¹), J = J*_λ + O(L⁻¹), c_λ(ϕ) = c*_λ + O(L⁻¹); Proposition 5.7 (p. 15), nuclear tail ‖Ê_χ‖₁ ≤ (qT)^{−B} uniformly in χ, with K = K(B, λ, s); the boundary layer Σ_χ N_χ(I′∖I) ≪ qD₀ℓ, D₀ = (Kℓ)^s (p. 15, bottom); the six relative errors of the second trace restated after (41) (p. 24); the two of the first trace, O(ℓ⁻¹) and O(√X/(qTℓ)) (p. 21, Step 3). The ONLY unquantified step is the bandwidth limit. p. 5: "The proof fixes s as above and 0 < λ < λ_bw(T), lets q → ∞, and only then lets λ ↑ λ_bw(T). For each prescribed tail exponent B, the buffer constant K = K(B, λ, s) is fixed before q → ∞. No finite-q argument takes the limiting bandwidth." §3, p. 5: "All implied constants may depend on the fixed parameters s and λ (and on K after it is chosen), but not on q, T, the character, or a zero." §9, p. 26: "no estimate proved for fixed λ < 1 is used at the endpoint ... First let q → ∞ for fixed 0 < λ < λ_bw(T), then let λ ↑ λ_bw(T). Continuity of (2) proves Theorem 2.2."

A bandwidth fact that matters for the rate: HYC measures X against qT, not q (X = (qT/2π)^λ, (5) p. 5), and uses only X < q − 1 (§6 p. 16, Lemma 6.2 p. 17, Prop. 7.1 Step 2 p. 21, Prop. 7.2 p. 23). At T = (log q)^{2+ε} this forces 1 − λ ≥ (2 + ε + o(1)) log log q/log q at every finite q, regardless of how the proof is organised; so log log q/log q is HYC's floor, not an artefact of a choice. (HY2 uses X = q^λ, (2.7) p. 5, so its floor is the gamma remainder O(log Q/Q) of the table.)

## 2. Where λ < 1 fixed is used, and whether the dependence on 1 − λ is explicit

**HYC.** Every occurrence found:

| step | page | what is used | dependence on 1 − λ |
|---|---|---|---|
| Lemma 2.5, X/(q−1) ≤ e^{−ηℓ}, η = η(λ,T) | 4–5 | liminf definition gives an exponential margin | implicit as stated; but the margin is consumed only as "X < q − 1" (p. 16, 17, 21, 23) and through the two explicit displays e^{−(1−λ)ℓ}/(2πℓ), e^{−(1−λ/2)ℓ}/(2πℓ) (p. 5). With λ(q), X/(q−1) ≍ T ℓ^{−C}, a polylog margin, which suffices. |
| §3 convention "implied constants may depend on s and λ" | 5 | blanket declaration | implicit everywhere; see rows below for the actual sources |
| (11): ‖H_λ^{(j)}‖_∞ ≤ C_λ A_λ^j j!, from v_λ ≥ cos(λ/√2) > 0 | 10 | Cauchy estimates on a λ-dependent neighbourhood | implicit; trivially uniform for 0 < λ ≤ 1 (cos(λ/√2) ≥ cos(1/√2) > 0, neighbourhood independent of λ). Monotone in λ. |
| Lemma 5.1: ‖ϕ_{λ,L}‖₁ ≪_{λ,s} L, ‖ϕ^{(k)}‖₁ ≤ C_{λ,s}B_{λ,s}^k(k!)^s | 11 | (11) and (12) | implicit; inherits uniformity from (11). ‖ϕ‖_∞ ≤ 1 for every λ. |
| Prop. 5.2, Lemma 5.3, (16)–(17): C, c, R₀, C₁, C₂ "depending only on the displayed data" | 11–12 | the data of Lemma 5.1 | implicit; uniform via the previous two rows. The strip factor e^{L/4} = X^{1/4} is explicit. |
| Prop. 5.4 "For 0 < λ < 1" | 13 | coercivity 1 − λ²/2 > 0 | absent (holds up to λ < √2); c*_λ is analytic at λ = 1 |
| Lemma 5.5, O(L⁻¹) | 13 | ‖δ‖₁ = O(1), ‖V_L‖₁ = O(L), "the displayed rational functional is smooth near the limiting triple" | implicit under §3's convention; in fact uniform for λ ∈ [1/2, 1] since b*_λ ≥ cos²(1/√2) and a*_λ ≥ 0.92 |
| Prop. 5.7, K = K(B, λ, s) with cK − λ/2 > B + 1 | 15 | tail ≪ ℓ^{M′} exp{(λ/2 − cK)ℓ} ≤ (qT)^{−B} | explicit and monotone: K(B, 1, s) works for every λ ≤ 1; the "sufficiently large q" threshold then depends on (B, s, M′) only |
| Lemma 6.1, O(XL²), O(qL³ + XL²) | 17 | orthogonality needs X < q − 1; log(nm) ≥ log 4; Σ_{n<X}Λ(n)² ≪ XL | explicit through X and L; no hidden constant |
| Lemma 6.2, Σ_χ|S_χ|² = (q−1)Σ_{n<X}Λ(n)²/n ≪ qL² | 17 | X < q | explicit |
| Lemma 6.3, Prop. 7.1, Prop. 7.2 main terms and errors (27)–(41) | 18–24 | L = λℓ, (17), Lemma 3.2 | explicit (every bound is a monomial in q, T, L, ℓ, X); the window constants enter via (17) only |
| §9, "Continuity of (2)" | 26 | c*_λ → c*_1 | absent: continuity only. A rate needs |c*_λ − c*_1| ≪ 1 − λ, which is immediate from analyticity of (2) at λ = 1 but is not written. |

I found no step in HYC where a constant degenerates as 1 − λ → 0. The three "fixed λ" phrases (p. 4–5, p. 26) are organisational, not load-bearing. UNCERTAIN: whether a line-by-line check of Theorem 5.6 and Lemma 6.3 would surface a dependence I did not see; I read them, I did not re-derive them.

**HY2.** The λ-dependence is likewise explicit or benign: (4.17) p. 14 and (5.13) p. 16 need X < q; (6.4) p. 19 "since λ < 1 is fixed" covers an error whose size q^{λ/2−1}Q⁻¹ is displayed in the table; (7.9)–(7.10) p. 21 give "O_λ(1)" and "O_λ(qL²)" whose λ-content is the factor L/Q = λ; (7.13)–(7.14) p. 21–22 "λ < 1 is fixed" covers O(q^{λ−1}Q⁻²), O(q^{λ/2−1}Q⁻¹); Lemma 9.1 (p. 26) has constants "depending only on the fixed window and the lattice spacing", with L entering explicitly; Prop. 9.2 (p. 26) uses L dist(γ, J) ≥ λθH and e^{L|δ|} ≤ Q^{24λ}, both explicit. With λ = 1 − C log Q/Q every one of these is O(Q^{−C/2−1}) or better. The blocking dependence in HY2 is NOT λ but the window: the constants O_v(1) in (5.3) p. 15, C_A in the envelope (5.8) p. 16, Lemma 5.3 and Props. 5.2/5.4 (p. 17–18, errors O(q) with window-dependent constants), O_ψ(qQ²) and O_{η,ψ}(q∆LQ log Q) in (7.2) p. 20, O_v(L²) in (7.7)–(7.8) p. 21, c, C, C₀, R₀ in Lemma 9.1 (p. 26) and the threshold of Prop. 9.2. The approximating windows ψ_n = (v*_λ)^{1/2}ζ_n (p. 30) have cutoffs ζ_n with Gevrey constant R ≍ n and envelope constants C_A ≍ n^A, so these errors grow with n; approaching c*_λ within 1/n costs polynomial factors in n in at least the finite-centre, overlap and tail estimates. Quantifying that is a re-derivation of §5, §7.1 and §9 with an explicit window scale, which is exactly what HYC does differently (fixed-width ramp r_L, Lemma 5.5, the majorant (17) with its log L losses, Lemma 6.3). §12's "not uniform as ... λ ↑ 1" is, as far as I can see, a conservative declaration rather than an actual blow-up in λ; the "θ ↓ 0" and window statements are real. UNCERTAIN on the λ part: I did not re-derive every constant.

## 3. Verdict on "the same rate by a one-line choice"

**HYC: TRUE WITH WORK.** The choice λ = 1 − C log ℓ/ℓ with C > 2 + ε (forced by X < q − 1 at T = ℓ^{2+ε}) is one line. The justification is not in the paper and is disclaimed by it (p. 5, p. 26, §3). A reader must (i) note that (11) is uniform for λ ≤ 1 and hence so are Lemma 5.1, Prop. 5.2, Lemma 5.3, (16)–(17); (ii) note that Lemma 5.5's O(L⁻¹) is uniform; (iii) take K = K(B, 1, s) in Prop. 5.7; (iv) replace Lemma 2.5's η(λ, T) by the explicit displays on p. 5 and check that only X < q − 1 is consumed downstream (four places); (v) replace "continuity of (2)" by a Lipschitz bound at λ = 1; (vi) assemble: with s ≤ 1 + ε and T = (log q)^{2+ε},

> N^s₀/N ≥ C_MT − O(log log q/log q),

the log log q/log q coming from 1 − λ, everything else (1/ℓ from the traces and Lemma 5.5, ℓ^{s−2−ε} from the boundary layer, 1/T, ℓ^{−C−1} from the principal deletion, (qT)^{−B+1/2} from the tail) being O(1/log q). I estimate the work at half a page to a page of routine checking plus one display; none of it is mathematics, all of it is bookkeeping HY did not write and explicitly declined to write. The result is a remark on HYC, and it carries HYC's constant 0.6725, not 2/3.

**HY2: FALSE as a one-line matter.** Two of the three unquantified limits (window, θ) carry implied constants that genuinely depend on the limiting parameter in at least eight displayed places (section 2), the paper states non-uniformity in so many words (p. 32), and removing it is a multi-page re-derivation, not a choice. HY2's §12 table quantifies the fixed-data error only; item 7 of the comparison (line 86) overstates what the table gives.

The comparison's substantive point survives for HYC: an explicit rate O(log log q/log q) at the Montgomery–Taylor constant is obtainable from HYC's displayed estimates with routine work, so an improved rate of ours at 2/3 is not a contribution; it is a weaker constant at a rate HYC's text supports after a page of checking. The phrase "one-line" should be replaced by "one-line choice plus a uniformity check HY disclaim and do not perform".

## 4. Best rate honestly attributable to HY2 or HYC as written

- **HYC, as written:** for the Montgomery–Taylor constant, no rate (liminf, Theorem 2.2; Corollary 2.3). For each FIXED λ < 1 and T = (log q)^A, A > 1, with s < A: N^s₀/N ≥ 2 − 1/c*_λ − O_λ(1/log q + (log q)^{s−A}), from (3), Lemma 5.5, Prop. 5.7 and the boundary display on p. 15, where the subscript λ is the paper's own convention (§3) and has not been examined by the authors. At A = 2 + ε and s ≤ 1 + ε this is O_λ(1/log q), with a constant strictly below C_MT.
- **HY2, as written:** for C_MT, no rate; the paper says so (p. 32). For fixed (λ, θ, ψ) and T = (log q)^{2+ε}: proportion ≥ (1 − 2θ)(4 − 1/c_λ(v)) − 2 − O_{λ,θ,ψ,A₀}(log log q/log q), from the §12 table (the gamma remainders O(log Q/Q) dominate; the deletion O(Q⁻²), H⁻¹ = Q^{−3−ε} and the principal terms are smaller), again with a constant strictly below C_MT.
- **Neither paper displays a rate at C_MT.** The honest sentence for our text is: Hua–Yang's companion quantifies every error except the bandwidth limit, and its argument admits a q-dependent bandwidth after a uniformity check they do not make; with that check, C_MT − O(log log q/log q) at T = (log q)^{2+ε} follows from their estimates.

## Not done

- No re-verification of HYC's Theorem 5.6, Lemma 6.3, Prop. 7.2 or HY2's Prop. 9.2; constants were read, not re-derived.
- The implied constant in the O(log log q/log q) of section 3 (roughly (2 + ε)·|d(1/c*_λ)/dλ| at λ = 1) was not computed.
- Our own paper's Prop. 6.1 and condition A5 were not re-read for this note; the comparison's description of them was taken as given.
