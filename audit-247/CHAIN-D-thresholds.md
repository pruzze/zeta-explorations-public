# Chain D — admissibility conditions and thresholds (Appendix E)

Manuscript: latex/family-theorem.tex, Version 2.4.7-draft, build 8cf25ff.
Mode: chain audit. Each condition A1–A8 is followed from the place in the
proof that needs it, to Table 1's "where it is used", to the number printed
for it; every printed number is recomputed from the manuscript's own
definitions (Section 1) by an independent script
(scratchpad/chainD_recompute.py, mpmath, written from the text and only
afterwards compared with audit-242/scripts). Line numbers refer to the
tex file at build 8cf25ff.

Written incrementally; sections are appended in the order the work was done.

## 0. Recomputation record

Script: scratchpad/chainD_recompute.py + chainD_a8_honest.py (mpmath, 30 digits;
roots by scan + bisection in log q). Definitions taken verbatim from Section 1
(lines 175–180, 189–192, 906) and Appendix A (I_b by quadrature, 7.02986e-3).

| quantity | printed (line) | recomputed | note |
|---|---|---|---|
| I_b, C_ϱ, C_ϱ² | 7.0299e-3, ≤2.6e4, 6.56e8 (l.186, 730, 947) | 7.02986e-3, 25610, 6.5587e8 | ok |
| A1–A4 from q ≥ 10⁴ (l.3476) | — | A2 root q = 15.2; A3 root q = 726 (ε₀→0); A4 root q = 27 | ok, wide margin |
| A5 size half, ε₀* (l.3477, 2409) | 1.50981 / 1.509810 | 1.5098103 | ok |
| A5 size half at ε₀ = 2 (l.3478, 2410) | fails on log q ∈ [7.06, 32.18]; holds from 10^13.98 | [7.0555, 32.179]; 10^13.9751 | ok |
| A5 X ≥ 2 half (l.3479) | log q > 3.37 for every ε₀ ≤ 2 | 3.3629 at ε₀→0, decreasing in ε₀ (3.276, 3.209, 3.112 at 0.5, 1, 2) | ok |
| A5 sufficient cond. log q > (2+ε₀)LL² (l.3450, 2404) | — | implies X < q/2 on the whole grid ε₀ ∈ {0.5,1,2,3}, log q ∈ [2.75, 400] | ok |
| identity X < q/2 ⇔ log T < l/LL + log π (l.3589) | — | exact: λl − log q + log 2 = log T − log π − l/LL | ok |
| A6 sup D₀/T over q ≥ 10⁴ (l.3484) | ≤ 0.035 at ε₀ ∈ {0.5,1,2} | 0.03492 (ε₀ = 0.5, interior max at log q = 9.66), 0.01673, 0.00351 | ok, margin 2e-4 |
| A6 ε₀ = 0 limit (l.3482) | 9/64 = 0.1407 | 0.140625 | ok (round-up) |
| A7 roots, log₁₀ q (Table 2) | 361.32, 169.45, 77.14 → 10^362, 10^170, 10^78 | 361.318, 169.447, 77.136 | ok |
| A8 roots (l.3506) | 16.33, 7.65, 4.69 | 16.331, 7.648, 4.693 | ok as printed; see F2 |
| Cor. 1.2 squares (l.3525) | 722.64, 338.89, 154.27 → 10^723, 10^339, 10^155 | 722.636, 338.894, 154.271 | ok |
| H ≥ 0.5 (l.3538) | LL ≥ 5.37, q ≥ 10^93.53 | 5.3723, 93.527 | ok |
| H ≥ 0.6044 (l.3541) | LL ≥ 12.15, 10^81905, exact 81904.13 | 12.1473, 81904.126 | ok |
| H ≥ 2/3 − 0.01 (l.3544) | LL ≥ 68.16, log₁₀ q ≥ 1.7276e29 = 10^29.238 | 68.1557, 1.72762e29, 10^29.2374 | ok |
| 5/6 variant vacuous (l.3556) | λ ≤ (9−√69)/2 = 0.3467 | 0.346688, H_dist = 0 there | ok |
| expansions (l.324, 3536, 3555) | 2/3 − H = (2/3)δ + δ² + O(δ³); 5/6 − H_dist = δ/3 + O(δ²) | exact Taylor: H(1−δ) = 2/3 − (2/3)δ − δ² − δ³…; H_dist(1−δ) = 5/6 − δ/3 − δ²/2 | ok |
| crossovers, Section 1 (l.346–352) | off-diag > (2/3)/LL until 10^19.53, 10^6.18, never; off-diag > buffer until 10^29.43, 10^22.76, 10^13.98; buffer < (2/3)/LL throughout | 19.533, 6.178, none; 29.433, 22.764, 13.977; none | ok (10^13.98 here and in A5 are two different roots, 13.9773 and 13.9751) |
| D.7 A7 variant roots (l.3386–3388) | 362.17, 169.88, 77.35 (κ² = 1.1025) | 362.166, 169.878, 77.353 | ok; with κ = 1.048722: 362.145, 169.867, 77.347 |
| D.7 Δlog₁₀q₀ ≈ 0.43/ε₀ (l.3385) | 0.86, 0.43, 0.215 | actual 0.848, 0.431, 0.217; the displayed formula 16 log κ/(λε₀) gives 0.797, 0.407, 0.210 | see F9 |
| D.7 (C_ϱ^MT)², 1.05 C_ϱ | 7.24e8, ≤ 2.7e4 | 7.231e8, 26890 | ok |
| D.7 MT budget crossover (l.3399–3401) | ratio 3.1005, q > 10^9.65; 0.0180884/0.0058341 | 3.10050, 10^9.6452; 0.0180884/0.0058340 | ok |
| D.7 A8 under H* | "thresholds are those of A7" | A8 roots under H*: 16.27, 7.63, 4.69 | ok |
| e^{e²}, e^{e⁹} (l.966, 961) | > 1617, ≈ 10^3519 | 1618.18, 10^3519.12 | ok |
| Lemma F(iv) l ≥ 60 (l.1574) | — | reached at 10^22.6, 10^21.8, 10^20.2 | not in Table 1, see F12 |

## 1. Chain table

Columns: where the proof needs it (line, quote) | Table 1's "where it is used" | as stated vs as needed | printed | recomputed | verdict.

**A1  q ≥ 5.**
Needed: l.2211 "Let q ≥ 5 be prime and let 2 ≤ X < q/2" (Lemma F); l.1313 "exactly one of them lies below q/2, q being odd" (Lemma offdiag, needs q odd); B.7 "2/(q−3) ≤ 3/(q−2) (q ≥ 5)"; l.175 "q ≥ 5".
Table 1 (l.3435): normalization q−2, parity count and (q−3)-denominators of Lemma F(ii), "Lemma F is stated for q ≥ 5". Matches.
Stated = needed. Number: none (implied by q ≥ 10⁴). Verdict: OK.

**A2  LL > 1, hence 0 < λ < 1.**
Needed: l.178 definition; λ > 0 for X > 1; λ ≤ 1 at l.1094 "Because λ ≤ 1, one has √X/q ≤ q^{-1/2}T^{1/2}"; λ < 1 strictly is the import convention l.1447–1456 ("fixed λ < 1 form").
Table 1 (l.3440): "the bandwidth is a genuine bandwidth: λ ≤ 0 gives X ≤ 1". Names the λ > 0 half only; the λ < 1 half (Section 5 import convention, Lemma trace Step 4) is not named.
Stated = needed (LL > 1 ⇔ q > e^e = 15.2). Verdict: OK (omission is TASTE, F11).

**A3  L ≥ 4.**
Needed: l.784–786 "1 − 2w/L ≤ a ≤ 1 and L ≥ 4, which is what the factor 2 requires: a ≥ 1 − 2w/L ≥ 1/2 at w = 1 (condition A3)"; also l.813 "h^{-1} = L/2π ≥ 1/π" (needs L ≥ 2) and the non-empty flat top (L > 2w).
Table 1 (l.3443): "the flat top of φ is non-empty and a = L^{-1}∫φ² ≥ 1/2 (Lemma tail, Step 1)". Matches.
Stated = needed. Printed "holds for q ≥ 10⁴"; recomputed root q = 726 (ε₀ → 0). Verdict: OK. Note: A3 also implies Lemma tail's lower hypothesis D₀ ≥ 1 (D₀ ≥ (3L/8)² ≥ 9/4), which Table 1 does not list (F1).

**A4  d = ⌊LT/2π⌋ ≥ 1.**
Needed: l.192 lattice definition; l.1025 "∫S = 2πd/L = T + O(1)".
Table 1 (l.3446): "the Gabor lattice, hence the Gram matrix, is non-empty". Matches.
Stated = needed. Root q = 27 (ε₀ → 0). Verdict: OK.

**A5  2 ≤ X and λl < log q − log 2 (X < q/2); sufficient: log q > (2+ε₀)LL².**
Needed: l.1255 "Let q be prime and 2 ≤ X < q/2" (Lemma offdiag); l.1272–1278 scope "The hypothesis X < q/2 enters twice … log q > (2+ε₀)(log log q)² suffices (Appendix B.4)"; l.2211 Lemma F; l.2316–2317 "Here X < q/2 is needed, not merely X < q: … 2 ≤ m+n ≤ 2X < q" (B.3 Step 2); l.2305–2309 B.3 Step 0 "If q | n then n is a power of q, hence n ≥ q > 2X" (X < q would do here); l.1785–1787 Prop G3(a) "under the standing condition A5 (X < q/2), every n ≤ X with Λ(n) ≠ 0 is coprime to q"; l.1631 (R6) "empty for 1 < n ≤ X under condition A5"; l.1163 Lemma diag "void for X < q"; l.1466 Prop uniform hypothesis.
Table 1 (l.3448–3457): B.3 Step 2, both hypotheses of Lemma F and hence (R2), Lemma offdiag scope "its largest single consumer". Matches the three main sites; Prop G3(a), (R6), Lemma diag not named (TASTE, F11).
Stated = needed (same inequality; the sufficient condition verified to imply the sharp one on the grid; the "X ≥ 2" half matches Lemma F's and Lemma offdiag's "2 ≤ X").
Printed: ε₀* = 1.50981; band to 10^13.98 at ε₀ = 2; X ≥ 2 from log q > 3.37. Recomputed: 1.5098103; 10^13.9751 (band [7.0555, 32.179]); 3.3629. Verdict: OK.

**A6  D₀ ≤ T/4.**
Needed: l.745 "Let 1 ≤ D₀ ≤ T/4"; l.854–859 "D₀ ≤ T/4 (condition A6), without which the block j ≤ T is not controlled. It is D₀ ≤ T/4 that keeps the argument q(2T + D₀ + j + 3) at ≍ qT"; l.868 "Under D₀ ≤ T/4 this is ≪ e^{-2c√(wD₀)}" (uses T ≥ 3D₀); Steps 2–3 use D ≥ D₀ ≥ 1 (l.799 "r ≥ D₀ ≫ 1", l.813 "For D ≥ 1", l.828 "once D > 9/(16w)").
Table 1 (l.3458): "the three-block split of the shell sum (Lemma tail, Step 4)". Site matches for the upper half.
Stated ≠ needed: the lemma's hypothesis is two-sided, 1 ≤ D₀ ≤ T/4; Table 1 carries the upper half only. The lower half is discharged at l.922 ("D₀ ≥ 1 once l ≥ 16/3", which presumes λ ≥ 1/2) and is in fact implied by A3. No number moves. Verdict: MINOR (F1).
Printed: D₀/T ≤ 0.035 for q ≥ 10⁴, limit 9/64. Recomputed: sup 0.03492 (interior max at log q = 9.66, ε₀ = 0.5); 0.140625. OK.

**A7  C_ϱ² L D₀ log(qT) e^{-λε₀l/8} ≤ 1.**
Derived: l.949–955 Corollary tail "θ₀ < 1 is a genuine condition … Written out with the constant restored it is condition A7 … The condition reads C_ϱ² L D₀ log(qT) e^{-λε₀l/8} ≤ 1"; the exponent identity X^{1/2}e^{-2c√D₀} = e^{-λε₀l/8} (l.924–933) checks.
Consumed: l.690–693 (Lemma ranktrace Step 4) "|tr Ê_χ| ≤ ‖Ê_χ‖₁ ≤ θ₀ … both displays hold for Ĝ_χ up to O(θ₀√(Tl) + θ₀²) = o(1)"; l.1379–1383 (Section 5) "The trace side costs avg|tr Ê_χ| ≤ θ₀. The Frobenius side costs … = O(θ₀√(Tl)) = o(1)". What these need is 4θ₀ = o(avg N) and 2θ₀(m avg N)^{1/2} = o(avg N), i.e. θ₀ = o((Tl)^{1/2}).
Table 1 (l.3461–3466): "θ₀ = o(1) with the constants of Appendix A restored rather than absorbed into ≪ l⁴ (Corollary tail)". Points to the derivation site, not the consumers.
Stated ≠ needed in strength: "θ₀ ≤ 1" is a normalization; the consumers need θ₀ ≪ (Tl)^{1/2}. At the ε₀ = 0.5 root (θ₀ = 1): relative Frobenius cost 4.7e-5, relative trace cost 1.5e-9, while Step 4's literal absolute claim θ₀√(Tl) = o(1) reads 1.3e5. The convention is sufficient and every downstream number is consistent with it; it is not what any step consumes. Verdict: MINOR (F3).
Printed roots 361.32, 169.45, 77.14 (→ 10^362, 10^170, 10^78); recomputed 361.318, 169.447, 77.136. "Room L²" at the roots: 5.2e5, 1.1e5, 2.5e4. OK.

**A8  8π²λ(λl+2)/T + 6D₀/T + 4l/T + 4q^{-1/2} < H(λ(q)).**
Needed: l.1379–1401 assembly (trace 4·tr Â/avg N = 4(1 + O(𝒯_q)); "2N_χ(I') … 4D₀/T"; return "2D₀/T = o(1) more"); off-diagonal rate l.1288–1294 "2π·4πbL(L+2)/(Tl) ≤ 8π²λ(λl+2)/T … This is the term of condition A8"; trace error l.1096–1103 "𝒯_q ≪ l/T + q^{-1/2+o(1)}"; N(I') l.1411 and Prop uniform(d) l.1476–1480.
Table 1 (l.3467–3471): "the assembled error stays below the certificate's budget (Section 5)". Matches. The six-fold buffer accounting (l.3512–3515) checks: 2N(I')/avg N = 2 + 4D₀/T, return 2D₀/T.
Stated vs needed: three of four terms are the lemmas' explicit bounds with implied constants set to 1 (off-diagonal exact with b ≤ 1; 6D₀/T exact up to (1 + O(1/l)); 4l/T is Lemma trace Step 2's O(l/T) at constant 1). The fourth, 4q^{-1/2}, is a placeholder: Lemma trace delivers ≪ √X/q + q^{-1/2} with √X/q ≤ q^{-1/2}T^{1/2}, and its Step 3 constants give (2/ℓ₁)[λl(2√X/q + q^{-1/2}) + 2.08√X/(q−2)] per unit charge. Verdict: MINOR (F2).
Printed roots 16.33, 7.65, 4.69; recomputed as printed 16.331, 7.648, 4.693. With the Step-3 prime part: 16.331, 7.658, 4.942. Term sizes at the printed roots (budget H): ε₀ = 0.5: off-diag 0.227, buffer 0.130, 4l/T 0.021, 4q^{-1/2} 0.000, H 0.378; ε₀ = 1: 0.168, 0.061, 0.018, 0.0006, H 0.248; ε₀ = 2: 0.043, 0.016, 0.005, 0.018, H 0.082. The sentence "Both terms are numerically negligible at the roots" (l.3516) fails at ε₀ = 2 (22 percent of the budget).

**Corollary 1.2 inheritance (l.373–379, 3518–3528).** Stated: W-form needs Q > q₀, raw-count form Q > q₀². Proof l.402–415: "Q > q₀ already puts every modulus in the support above the threshold" (q ≥ Q on supp W ⊂ [1,2]); "q > √Q > q₀ for Q > q₀²". Matches Appendix E; squares of the exact roots recompute (722.636, 338.894, 154.271 → 10^723, 10^339, 10^155). Verdict: OK.

**Appendix D.7 (l.3380–3410).** A7 roots 362.17, 169.88, 77.35 recompute (κ = 1.05, factor 1.1025); the round-up sentence (10^363, 10^170, 10^78) is right; A8 sentence (roots 70–350 decades below A7; MT budget larger iff LL > 3.1005 ⇔ q > 10^9.65; H moved by < 0.02 for q ≥ 10⁴) recomputes; A8 roots under H* are 16.27, 7.63, 4.69, so "its thresholds are those of A7" holds. The displayed shift formula Δl = 16 log κ/(λε₀) is leading-order only (F9). Verdict: OK.

**Uniformity in T (l.3558–3607).** Gate (c)'s identity for A5 is exact; the cT statement is right for A7 as printed (every T inside l: L = λl, D₀ ∝ l², log(qT) = l + log 2π) and for A8's three T-terms (T in the denominator, l in the numerator; the fourth term is T-free). Completeness of the gate list: one T-occurrence outside them, the tail passage Â → Ĝ (F4); the rest of the checklist (every T-line of l.515–3410, Section 0 of the script log) falls into (a)–(c) or into trivial lower-side needs (T ≥ 4 in Lemma tail Step 4's log(4qT), log(5qj); T − h ≥ 1 in Lemma trace Step 2). Verdict: MINOR (F4).

## 2. Findings

Severity scale: FATAL / SERIOUS / MINOR / TASTE.

**F1 — MINOR — l.3458 (Table 1, A6) and l.922 (Corollary tail).**
Quoted: "A6 & $D_0 \le T/4$ &" ; "$D_0 \ge 1$ once $l \ge 16/3$".
Defect: Lemma tail's hypothesis (l.745) is two-sided, $1 \le D_0 \le T/4$, and Steps 2–3 use the lower half ($r \ge D_0 \gg 1$; $D \ge 1$; $g$ decreasing once $D > 9/16$). Table 1 lists the upper half only. The discharge in Corollary tail, "$l \ge 16/3$", is $8/(3\lambda(1+\varepsilon_0/4)) \le 16/3$ only for $\lambda \ge 1/2$, which the proof states a paragraph later ($q \ge \e^{\e^2}$). The lower half is in fact a consequence of A3: $D_0 = (3/8)^2(1+\varepsilon_0/4)^2L^2 \ge 9/4$ at $L \ge 4$. No number moves.
Replacement: A6 row "$1 \le D_0 \le T/4$; the lower half follows from A3 ($D_0 \ge (3L/8)^2 \ge 9/4$)". Corollary tail: "and $D_0 \ge (3L/8)^2 \ge 9/4 \ge 1$ by condition A3".

**F2 — MINOR — l.3467 (Table 1, A8), l.3506–3516.**
Quoted: "$+\,4q^{-1/2} < H(\lambda(q))$" ; "Condition A8 binds nowhere: its roots are $10^{16.33}$, $10^{7.65}$ and $10^{4.69}$" ; "Both terms are numerically negligible at the roots."
Defect: the term $4q^{-1/2}$ is not what Lemma trace delivers. Step 3–4 give $\mathcal T_q \ll l/T + \sqrt X/q + q^{-1/2}$ with $\sqrt X/q \le q^{-1/2}T^{1/2}$, and Step 3's own constants give a relative prime part $(2/\ell_1)[\lambda l(2\sqrt X/q + q^{-1/2}) + 2.08\sqrt X/(q-2)]$. The printed form fixes the constant at 1 and the exponent at exactly $-1/2$. At the $\varepsilon_0 = 2$ root the printed term is $0.018$ against the budget $H = 0.082$ (22 percent), so "numerically negligible" is false there as printed; charged with Lemma trace's constants it is $0.061$ (74 percent) and the root moves to $10^{4.94}$ ($\varepsilon_0 = 1$: $10^{7.65} \to 10^{7.66}$; $\varepsilon_0 = 0.5$ unchanged). The term $4l/T$ is 5–7 percent of the budget at each root. None of this reaches A7 (72–345 decades above), so $q_0$ is unaffected.
Replacement: in A8 write the trace term as Lemma trace states it, "$4(l/T + q^{-1/2})$ with the constant of Lemma trace, Step 4, taken as 1"; replace the last sentence by "At the roots the term $4l/T$ is 5–7 percent of the budget and $4q^{-1/2}$ is negligible except at $\varepsilon_0 = 2$, where it is 22 percent; charging the prime part with the constants of Lemma trace, Step 3, moves that root to $10^{4.94}$ and the other two by at most $0.01$. None of this approaches A7."

**F3 — MINOR — l.3461–3466 (Table 1, A7) and l.949 (Corollary tail), l.692 (Lemma ranktrace, Step 4).**
Quoted: "$\theta_0 = o(1)$ with the constants of Appendix A restored rather than absorbed into $\ll l^4$ (Corollary tail)" ; "$\theta_0 < 1$ is a genuine condition and not a formality" ; "up to $O(\theta_0\sqrt{Tl} + \theta_0^2) = o(1)$".
Defect: the "where it is used" names the site where $\theta_0$ is defined and A7 derived, not a consumer. The consumers are Lemma ranktrace Step 4 and Section 5 (l.1379–1383), and what they need is $4\theta_0 = o(\avg N)$ and $2\theta_0(m\,\avg N)^{1/2} = o(\avg N)$, i.e. $\theta_0 = o((Tl)^{1/2})$ — a different inequality from "$\theta_0 \le 1$". The "$\le 1$" is a normalization: at the $\varepsilon_0 = 0.5$ root it leaves relative costs $4.7\cdot10^{-5}$ (Frobenius) and $1.5\cdot10^{-9}$ (trace), while Step 4's literal absolute claim $\theta_0\sqrt{Tl} = o(1)$ reads $1.3\cdot10^5$ there. Since A7 is the binding condition and sets every $q_0$ in the paper, the reader should be told that $q_0$ is the point where the tail bound with restored constants drops below $1$, by convention, and that no step consumes $\theta_0 < 1$ as such. Nothing is wrong numerically; the convention is sufficient.
Replacement: A7 row "the passage $\widehat A_\chi \to \Ghat_\chi$ (Lemma ranktrace, Step 4; Section 5), whose costs $4\theta_0$ and $2\theta_0(m\,\avg N)^{1/2}$ must be $o(\avg N)$; the normalization $\theta_0 \le 1$, with the constants of Appendix A restored (Corollary tail), is the convention that defines $q_0$". Corollary tail: "$\theta_0 < 1$ is the normalization that fixes $q_0$, and with $C_\varrho^2 = 6.56\cdot10^8$ it is not a formality". Step 4: "$= o(\avg N)$" in place of "$= o(1)$", or the relative form.

**F4 — MINOR — l.3563–3570 and l.3578–3588 (Uniformity in T, gate (b)).**
Quoted: "provided $T$ enters the chain only through the three gates listed below … that the list is complete has been checked in the repository".
Defect: one T-occurrence lies outside the three gates: the tail passage $\widehat A_\chi \to \Ghat_\chi$ (l.692 "$O(\theta_0\sqrt{Tl} + \theta_0^2) = o(1)$"; l.1383 "$= O(\theta_0\sqrt{Tl}) = o(1)$"). Gate (a) covers where $\theta_0$ is produced (Lemma tail, Corollary tail), not where it is consumed; gate (b) lists four specific divisions by $Tl$ and this is a division by $(Tl)^{1/2}$ (relative form $\theta_0/\sqrt{Tl}$, decreasing in $T$) or a multiplication by $\sqrt{Tl}$ (absolute form as written, increasing in $T$). It is benign — $\theta_0 = O((\log q)^{-K})$ absorbs any polylog $T$ with $K$ depending on $A$, which the paragraph's "implied constants now depending on $(\varepsilon, A)$" already allows — but the later sentence "replacing $T$ by $cT$ enters A7 only through $l \to l + \log c$" is true of A7 as printed and not of the consumer's literal claim, which picks up $\sqrt c$. Two further occurrences are of class (b) but unnamed: (R3)'s "$O(1/T)$-relative" parity average (l.1595) and $\int S = T + O(1)$ (l.1025). Trivial lower-side needs ($T \ge 4$ in Lemma tail Step 4; $T - h \ge 1$ in Lemma trace Step 2) are absorbed by $T \ge (\log q)^{2+\varepsilon}$.
Replacement: add to (b) "the passage $\widehat A_\chi \to \Ghat_\chi$ of Section 5, whose relative costs $4\theta_0/\avg N$ and $2\theta_0(m/\avg N)^{1/2}$ are divisions by $Tl$ and by $(Tl)^{1/2}$, and the $O(1/T)$-relative parity average of step (R3)".

**F5 — MINOR — l.2023–2025 (Section 9, Imports from Part I).**
Quoted: "Both figures are the coefficient of $l^2$ in $D_0$, not the ratio $D_0/T$, which Appendix E evaluates at a numerically identical $0.14$ against the A6 bound $1/4$."
Defect: Appendix E evaluates $D_0/T$ at $\le 0.035$ for $q \ge 10^4$ at the tabulated $\varepsilon_0$ (l.3484) and gives $9/64 = 0.1407$ only as the $\varepsilon_0 = 0$ limit (l.3481–3483). "evaluates at 0.14" misquotes the appendix; the coincidence with the coefficient $0.14\,l^2$ is the $\lambda \to 1$, $\varepsilon_0 \to 0$ limit of the same expression.
Replacement: "not the ratio $D_0/T$, whose $\varepsilon_0 \to 0$ limit Appendix E gives as $9/64 = 0.14$ against the A6 bound $1/4$ (its computed values at $\varepsilon_0 \in \{0.5, 1, 2\}$ are at most $0.035$)".

**F6 — TASTE — l.3476.** "A1–A4 hold for $q \ge 10^4$." True with a wide margin: the largest root among them is A3's, $q = 726$ ($\varepsilon_0 \to 0$; A4: $q = 27$; A2: $q = 16$). The $10^4$ is the scan start inherited from the A6 computation, not a root, though the paragraph opens "The numbers below are the largest root of each condition". Say "from $q \ge 10^3$ on (the largest root is A3's, $q = 726$)", or keep $10^4$ and drop the "largest root" framing for A1–A4.

**F7 — TASTE — l.3484.** "$D_0/T \le 0.035$ for every $q \ge 10^4$ at $\varepsilon_0 \in \{0.5, 1, 2\}$." The supremum at $\varepsilon_0 = 0.5$ is $0.03492$, attained at an interior maximum $\log q = 9.66$ ($q \approx 1.6\cdot10^4$), not at $q = 10^4$ ($0.03488$); the margin to the printed bound is $2\cdot10^{-4}$. Correct; a reader recomputing at $q = 10^4$ only will find $0.0349$ and may think $0.035$ is a value rather than a bound. "at most $0.0350$, the maximum $0.03492$ falling at $q \approx 1.6\cdot10^4$" would remove the ambiguity.

**F8 — TASTE — l.3478–3479.** "its $X \ge 2$ half holds from $\log q > 3.37$ on for every $\varepsilon_0 \le 2$." The root is $3.3629$ at $\varepsilon_0 \to 0$ and decreases in $\varepsilon_0$, so the statement holds for every $\varepsilon_0 \ge 0$; the "$\le 2$" is a needless restriction that suggests the bound might fail above 2.

**F9 — TASTE — l.3383–3385 (D.7).** "$\Delta l = 16\log\kappa_{\mathrm{MT}}/(\lambda\varepsilon_0)$, i.e. $\Delta\log_{10}q_0 \approx 0.43/\varepsilon_0$." The displayed formula gives $0.80, 0.41, 0.21$; the recomputed shifts are $0.848, 0.431, 0.217$ and the rule of thumb $0.43/\varepsilon_0$ gives $0.86, 0.43, 0.215$. The gap is the polynomial prefactor $L D_0\log(qT) \asymp l^4$, whose slope $4/l$ lowers the decay rate from $\lambda\varepsilon_0/8$ to $\lambda\varepsilon_0/8 - 4/l$ (6 percent at $\varepsilon_0 = 0.5$). The printed roots are right; write "to leading order" before the formula.

**F10 — TASTE — l.3435–3440, 3448–3457 (Table 1, A2 and A5 consumers).** A2's row names only the $\lambda > 0$ half; $\lambda < 1$ is consumed at l.1094 ("Because $\lambda \le 1$") and by the fixed-$\lambda < 1$ import convention (l.1447–1456). A5's consumer list omits Prop G3(a) (l.1785), step (R6) (l.1631) and Lemma diag's "void for $X < q$" (l.1163). Neither omission affects a number; the rows say "largest single consumer", not "all".

**F11 — TASTE — l.1574, 1665, 2262 versus Table 1.** Lemma F(iv)'s explicit constant $\bar B_I^2 \le l^2/4$ carries the side condition $l \ge 60$, consumed by Prop G1 inside a $\ll$. It holds from $10^{22.6}, 10^{21.8}, 10^{20.2}$ ($\varepsilon_0 = 0.5, 1, 2$), far below A7, and is not an admissibility condition in the table's sense; the preamble's "parts of the tail estimates still carry implicit $\ll$-constants" covers it. A footnote naming it as an example would help a reader who greps for side conditions.

**F12 — TASTE — l.3506 (round-up convention).** The A5 band end at $\varepsilon_0 = 2$ (l.3478: $10^{13.98}$) and the off-diagonal/buffer crossover at $\varepsilon_0 = 2$ (l.350: $10^{13.98}$) are two different roots, $10^{13.9751}$ and $10^{13.9773}$, that round to the same figure. Both are right; a reader may take the coincidence for a copy error. A parenthetical "(a different root; the crossover of Section 1 at the same $\varepsilon_0$ is $10^{13.9773}$)" at either site would forestall it.

## 3. Summary

Counts: FATAL 0, SERIOUS 0, MINOR 5 (F1–F5), TASTE 7 (F6–F12).

Every printed number in Appendix E, in Section 1's admissibility and crossover
paragraphs, in Corollary 1.2, and in Appendix D.7 recomputes from the
manuscript's own definitions to the printed precision (Section 0 above);
the exact-root/round-up convention is applied consistently, including the
squares for the raw-count corollary. Table 1's "where it is used" points to
the right lemma for A1, A3, A4, A5, A6, A8; for A7 it points to the
derivation site rather than the consumer, and the condition as stated
($\theta_0 \le 1$) is a normalization stronger than what the consumer needs
($\theta_0 = o((Tl)^{1/2})$). A6 as tabulated drops the lower half of the
lemma's hypothesis (implied by A3). A8's fourth term is a placeholder whose
stated "negligible" size fails at $\varepsilon_0 = 2$.

Three worst:
1. F2 — A8's $4q^{-1/2}$ is not Lemma trace's bound; at the $\varepsilon_0 = 2$ root it is 22 percent of the budget as printed (74 percent with the lemma's constants, root $10^{4.69} \to 10^{4.94}$), and "numerically negligible at the roots" is false there. No effect on $q_0$.
2. F3 — A7's "where it is used" names the derivation site; the consumers (Lemma ranktrace Step 4, Section 5) need $\theta_0 = o((Tl)^{1/2})$, so "$\theta_0 \le 1$" is a convention that sets every $q_0$ in the paper without being consumed by any step; Step 4's literal "$= o(1)$" is off by $10^5$ at the root.
3. F5 — Section 9 says Appendix E "evaluates" $D_0/T$ at $0.14$; the appendix evaluates it at $\le 0.035$ and gives $0.14$ as the $\varepsilon_0 = 0$ limit.

T-gate verdict: the three gates cover every T-occurrence I traced in
Sections 3–7 and Appendices A–D except the tail passage
$\widehat A_\chi \to \Ghat_\chi$ (F4), which reads $T$ through
$(Tl)^{1/2}$ outside $l$ — benign, monotone in the right direction in
relative form, and absorbed by $\theta_0 = O((\log q)^{-K})$ with $K$
depending on $A$ — plus two unnamed members of class (b) ((R3)'s
$O(1/T)$-relative parity average, $\int S = T + O(1)$) and trivial lower-side
needs ($T \ge 4$, $T - h \ge 1$). The identity in gate (c) for A5 is exact.
The $cT$ statement holds for A7 as printed and for A8's three T-terms. With
F4's addition to gate (b) the completeness claim stands.
