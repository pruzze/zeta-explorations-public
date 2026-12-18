# Simple and distinct zeros, and pair correlation, in families of L-functions and for zeta (2023-2026)

Compiled 2026-11-20. Verification key used throughout:
- "abstract (API)" = the arXiv export-API record (title, authors, dates, abstract) was retrieved in this session;
- "abs page" = the arXiv abstract page was read in this session;
- "source" = the paper's own text was read (here or in an earlier repo assessment that is named);
- "record page" = Zenodo/GitHub/journal landing page read in this session;
- UNVERIFIED = not confirmed against a primary record in this session.
Nothing below is cited from memory alone. Items that are AI-produced and unrefereed by their own statement are flagged "AI/unrefereed".

Our own result (for orientation, not re-verified here): prime modulus q, average over the q-2 nonprincipal characters, T = (log q)^{2+eps}: >= 2/3 - O(loglog q/log q + (log q)^-eps) simple and on the line; Montgomery-Taylor variant 0.6725007 simple, 0.8362503 distinct.

## Q1. Best-known proportions of simple and distinct zeros, by family, hypothesis and height (as of 20 Nov 2026)

### Takeaway
Since August 2026 the Montgomery pair-correlation route has become unconditional (Alpoge-Furman rank-trace / inertia; Lamzouri's Hilbert-space inequality), and the records moved fast. For zeta the best unconditional values are now 0.67353 simple-and-on-the-line and 0.83900 distinct (Knausgard, Oct 2026, AI-assisted, unrefereed). In the Dirichlet q-aspect the values are: Montgomery-Taylor constant 0.6725 (simple and on the line, unweighted, prime modulus, at any height (log q)^A with A > 1 — Hua-Yang); 0.9322 - eps (weighted conductor average — Johns, Zenodo only); 0.7235 / 0.9059 (unweighted conductor average q <= Q, the latter assuming zero-density estimates — D'Souza, GitHub only). In GL(2) there is one Montgomery-Taylor-constant claim for weight-2 newforms of prime level, Petersson-weighted (Fabbian, Zenodo only). Before 2026 the q-aspect records were mollifier-based: Sono 60.44% simple-and-on-line (conductor average). Under GRH they were pair-correlation based: CLLR 91%, Sono 93.22%.

### Cited Findings

**Zeta, bulk heights (T, 2T], T -> infinity**
- Alpoge-Furman, arXiv:2608.13637 (v1 13 Aug, v2 19 Aug 2026), "More than two thirds of the zeta zeros are simple and on the critical line". Proves unconditionally >= 2/3 simple and on the line and >= 5/6 distinct (previous unconditional records 5/12 and 0.6603). With the Montgomery-Taylor window the values are 0.6725 / 0.8362. Method: rank-trace inequality applied to a finite compression of Weil's Hermitian form, with Sylvester inertia handling off-line pairs; analytic inputs from Aryan and from Baluyot-Goldston-Suriajaya-Turnage-Butterbaugh; formally verified in Lean 4. The text (Theorem B) says: "Theorem A holds verbatim for L(s, χ) in place of ζ(s), for any fixed primitive Dirichlet character χ" (fixed χ, T -> infinity). Remark 7.2 sketches a family average with weights (1 - q/Q)^2 giving ">= 0.811 simple and on the line and >= 0.905 distinct" (a remark, not a theorem). Verified: abstract (API) and source (PDF text, Theorem B and Remark 7.2 read) — [arXiv:2608.13637](https://arxiv.org/abs/2608.13637). Repo rule: cite AF26 at proof level only for Props 5.2 and 5.5 (af-review.md).
- Lamzouri, arXiv:2609.02882 (v2 8 Sep 2026): a new unconditional proof of > 67.25% simple-and-on-line and >= 83.62% distinct, using one Hilbert-space inequality in place of the matrix framework. New estimates: >= 88.76% simple or on the line, and the average of the simple and on-line proportions is >= 83.62%. Verified: abstract (API) — [arXiv:2609.02882](https://arxiv.org/abs/2609.02882).
- B. Wang, arXiv:2609.24167 (v2 6 Oct 2026): refines Lamzouri to C_0 + δ_0 and C_1 + δ_0/2, with δ_0 = 6.66624e-8. Verified: abstract (API) — [arXiv:2609.24167](https://arxiv.org/abs/2609.24167).
- B. Wang, arXiv:2609.07918 (v2 6 Oct 2026): the same bounds in short intervals, via a short-interval unconditional Montgomery theorem following BGST. Verified: abstract (API) — [arXiv:2609.07918](https://arxiv.org/abs/2609.07918).
- Knausgard, arXiv:2609.33043 (v2 7 Oct 2026): >= 0.8369928814 distinct, using a matrix inequality with a clipping parameter. Lean 4 for the combinatorial parts. It relies on an unrefereed computer-assisted local inequality and says it is "primarily an experiment in AI-assisted mathematical research". Verified: abstract (API) — [arXiv:2609.33043](https://arxiv.org/abs/2609.33043).
- Knausgard, arXiv:2610.08965 (v1 6 Oct 2026): distinct >= 1645064/1960733 = 0.83900, hence > 67.80% simple (not restricted to the line); simple-and-on-line >= 0.67353; >= 88.93% simple-or-on-line; average >= 83.67%. Method: unconditional pair-correlation energy, a large sieve for well-separated zeros, and a computer-assisted inequality for 7-8 consecutive zeros. It also proves upper limits on what such inequalities can give with the two main test functions. Lean 4 with three extra axioms, each recording that a search program returned true. AI-assisted by its own statement. It mentions unverified reports of 0.673492 and 0.83805. Verified: abstract (API) — [arXiv:2610.08965](https://arxiv.org/abs/2610.08965). **This is the best zeta value located.**
- Cobeli-Zaharescu, arXiv:2610.23467 (16 Oct 2026): the lower limiting proportion of zeros that are simple or on the line is > 8/9 (= 0.8889, slightly below Knausgard's 88.93%). Verified: abstract (API) — [arXiv:2610.23467](https://arxiv.org/abs/2610.23467).
- Lamzouri, arXiv:2610.26841 (v2 26 Oct 2026): at least 13/20 of zeta zeros are c-isolated for some c > 0 (isolated implies simple and on the line), and more than 1/2 for c = 1/6. Extended to Dirichlet L-functions: >= 31% of the zeros of a linear combination of two primitive Dirichlet L-functions (same conductor and parity) are on the line with odd multiplicity. Verified: abstract (API) — [arXiv:2610.26841](https://arxiv.org/abs/2610.26841).
- O. D'Souza, GitHub Oliverds321/simple-zeros v1.0, zeta paper: simple 0.675158622 and distinct 0.837579311 with no hypothesis (K = 5); 0.6733736895 simple-and-on-line given a displayed certificate CertS8; 0.8879195 simple-or-on-line. The README itself says 0.67337 "is not a record". No arXiv, Zenodo or DOI identifier. Verified: record page — [github.com/Oliverds321/simple-zeros](https://github.com/Oliverds321/simple-zeros). AI/unrefereed.
- Conditional and structural zeta work, 2023-2026:
  - BGST, arXiv:2306.04799: an unconditional Montgomery pair-correlation theorem. If the zeros with T^{3/8} < γ <= T satisfy |β - 1/2| < 1/(2 log T), or under a strong zero-density hypothesis, >= 61.7% are simple. Acta Arith. 214 (2024), per the search snippet. Verified: abstract (API) — [arXiv:2306.04799](https://arxiv.org/abs/2306.04799).
  - BGST, arXiv:2501.14545 (v3 1 Sep 2026): if the zeros in (T, 2T] lie in a box of width b/log T with b = 0.3185, then >= 2/3 are simple and on the line. Verified: abs page — [arXiv:2501.14545](https://arxiv.org/abs/2501.14545).
  - Goldston-Suriajaya, arXiv:2511.20059: removing RH from Montgomery's argument would give 2/3 simple and on the line. Verified: abstract (API) — [arXiv:2511.20059](https://arxiv.org/abs/2511.20059).
  - Goldston-Suriajaya, arXiv:2603.28104: a narrow-box version with b(T) -> 0. Verified: abstract (API) — [arXiv:2603.28104](https://arxiv.org/abs/2603.28104).
  - Goldston-Lee-Schettler-Suriajaya, arXiv:2503.15449 (v4 30 Mar 2026): PCC without RH implies 100% simple and on the line ("horizontal multiplicity"). Verified: abs page — [arXiv:2503.15449](https://arxiv.org/abs/2503.15449).
  - Goldston-Lee-Schettler-Suriajaya, arXiv:2507.06823: the same conclusion under the Alternative Hypothesis. Verified: abstract (API) — [arXiv:2507.06823](https://arxiv.org/abs/2507.06823).
  - BGST, arXiv:2508.10857: under RH and the Alternative Hypothesis, constraints on multiple zeros. Verified: abstract (API) — [arXiv:2508.10857](https://arxiv.org/abs/2508.10857).
  - Carneiro-Milinovich-Ramos, arXiv:2310.01913: under RH, the average of F(α, T) lies in [0.9303, 1.3208]; the abstract notes an analogue for the Dirichlet family. Verified: abstract (API) — [arXiv:2310.01913](https://arxiv.org/abs/2310.01913).

**Dirichlet, a single fixed character χ, t-aspect**
- AF26 Theorem B: 2/3 and 5/6 (0.6725 / 0.8362 with the Montgomery-Taylor window) for any fixed primitive χ — source as above. Earlier mollifier values for a single χ: Wu (Math. Z. 2019), Bauer (2000), Qin-Wu 66.79% distinct (2022). These are from the repo's literature-fixed-modulus.md, which read the primary sources on 2026-08-15; they were not re-verified here.
- Garunkstis-Paliulionyte, "Pair correlation of zeros of Dirichlet L-functions and proportion of simple zeros", Glasnik Mat. 60(2) (2025) 207-227, doi:10.3336/gm.60.2.03. The paper gives a BGST-type unconditional Montgomery theorem for Dirichlet L-functions and a "similar result" on simple zeros, presumably conditional on a thin-box or zero-density hypothesis like BGST's. The proportion and the exact hypothesis are not on the landing page. Verified: record page (abstract) only — [hrcak.srce.hr/342480](https://hrcak.srce.hr/en/342480).
- Banks, arXiv:2410.11605: a hypothesis RH_sim^†[χ] saying the simple zeros lie on the line. Structural, no proportion. Verified: abstract (API) — [arXiv:2410.11605](https://arxiv.org/abs/2410.11605).

**Dirichlet, prime modulus q, unweighted average over χ mod q (our family)**
- Hua-Yang, arXiv:2608.16034 (v1 17 Aug, v2 24 Aug 2026). Setup: q odd prime, Q = log q, (log Q)^{1+η}/Q <= T <= Q^{A_0}, window (T, 2T], unweighted sum over the q-2 nonprincipal characters. Results, unconditional: simple and distinct critical-line zeros >= C_MT - o(1) = 0.672500703679...; all distinct zeros >= C_d = 0.836250351839.... Method: Selberg's family-averaged argument estimate, zero-density deletion, finite Gevrey Gabor compression of Weil's form, local-remote shell decomposition, and an inertia-based rank-trace inequality. "No form of GRH." Verified: abstract (API); also assessed in the repo (hua-yang-assessment.md, hua-yang-v2-assessment.md) — [arXiv:2608.16034](https://arxiv.org/abs/2608.16034).
- Hua-Yang companion, arXiv:2609.27808 (v1, stamped 18 Aug 2026). Assumptions: ℓ^s = o(T) for some s > 1, and λ_bw = min{1, liminf log(q-1)/ℓ} > 0. Bounds: 2 - 1/c*_λ for simple and for distinct critical zeros, and (3 - 1/c*_λ)/2 for all distinct zeros. When log T = o(log q) these give 0.6725007036 / 0.8362503518, covering every T = (log q)^A with A > 1. Verified: abstract (API); repo hua-yang-companion-assessment.md — [arXiv:2609.27808](https://arxiv.org/abs/2609.27808).
- Dickinson, arXiv:2211.06264, Mathematika 70 (2024): >= 38.2% on the line (simple and on the line by the repo's source read) for primitive χ mod a single q, at T >> q^ε. Verified: abstract (API) — [arXiv:2211.06264](https://arxiv.org/abs/2211.06264).

**Dirichlet, conductor-averaged (q <= Q or q ~ Q)**
- N. Johns, "Simple zeros on the critical line for a weighted family of Dirichlet L-functions, from polylogarithmic to polynomial height". Zenodo v1.0.1, 30 Sep 2026; version DOI 10.5281/zenodo.23070760, concept DOI 10.5281/zenodo.23070759; code at github.com/nic410/dirichlet-critical-zeros. **No arXiv ID found** (the Zenodo record lists none, the GitHub README gives only the DOI, and an arXiv full-text search returned nothing).
  - Family: primitive χ with ηQ < q <= Q, weight about Q^2/(q φ(q)).
  - Result, unconditional: >= 0.9322 - ε simple and on the line at T between powers of log Q (in the limit η -> 0; 92.41% certified at fixed η).
  - Polynomial heights: 0.8656 - ε for T <= Q, 0.7641 for T <= Q^5, 0.7274 for T <= Q^10, and above 0.6725 at every fixed power of Q.
  - Lean 4 for Theorems 1.1 and 1.4(a). The README says 0.9322 "equals the constant Sono obtained under GRH for a related, not identical, statistic".
  - AI/unrefereed ("No human mathematician has yet checked the proofs line by line").
  - Verified: record pages — [zenodo.org/records/23070759](https://zenodo.org/records/23070759); [github.com/nic410/dirichlet-critical-zeros](https://github.com/nic410/dirichlet-critical-zeros). Rebuilt and audited in the repo (johns-assessment/README.md).
- O. D'Souza, GitHub Oliverds321/simple-zeros v1.0, "Simple zeros on the critical line of primitive Dirichlet L-functions on average over moduli q ≤ Q: the killed kernel and the Shell kernel". Family: unweighted, primitive χ with conductor q <= Q. Height: T = (log Q)^{r+ε} with r >= 3.
  - Theorem 1′, no hypothesis: >= 0.7235 - c loglog Q/log Q simple and on the line.
  - Shell theorem: >= 0.9059137927 - c (log Q)^{-θ}, given "ZeroDensityInput", that is, the zero-density estimates of Jutila and Montgomery stated as a hypothesis.
  - **No arXiv, Zenodo or DOI identifier exists on the page.** An arXiv search found none.
  - AI/unrefereed.
  - Verified: record page — [github.com/Oliverds321/simple-zeros](https://github.com/Oliverds321/simple-zeros); repo dsouza-assessment/README.md (TeX read at tag v1.0).
- Sono, arXiv:2105.07422 (v3 12 Jun 2024): >= 61.07% on the line and >= 60.44% simple and on the line, averaged over primitive characters and conductors, using Feng's mollifier. This was the pre-2026 unconditional q-aspect record. Verified: abstract (API) — [arXiv:2105.07422](https://arxiv.org/abs/2105.07422).
- Chandee-Lee-Liu-Radziwill, arXiv:1211.6725, Q. J. Math. 65 (2014): under GRH, 91% simple (11/12 in the text, per the repo's source read), via the asymptotic large sieve. Also gives a q-analogue of F(α) for |α| < 2, averaged over primitive χ. Verified: abstract (API) — [arXiv:1211.6725](https://arxiv.org/abs/1211.6725).
- Sono, "A note on simple zeros of primitive Dirichlet L-functions", Bull. Aust. Math. Soc. (2016): under GRH, 93.22% of low-lying zeros are simple "in a proper sense". Verified only via search snippets of the Cambridge record — [Cambridge](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/note-on-simple-zeros-of-primitive-dirichlet-lfunctions/81C4FBD102C0E233CEE7CB867CD1DD2B); exact statement UNVERIFIED.
- Chirre-Goncalves-de Laat, arXiv:1810.08843: semidefinite programming in Montgomery's approach for zeta "and other L-functions". The improvement to 0.9350 for the Dirichlet family is attributed to them by Johns's README and by a search snippet; the abstract itself does not state it. 0.9350: UNVERIFIED against the source — [arXiv:1810.08843](https://arxiv.org/abs/1810.08843).
- Wu, arXiv:1206.1679 (v4): > 80.124% distinct and > 60.248% simple (in the strip) for the CIS family; 83.216% / 66.433% under GRH. The QJM 2016 version is quoted elsewhere as 0.8013 / 0.60261. Verified: abstract (API) — [arXiv:1206.1679](https://arxiv.org/abs/1206.1679).
- Quesada-Herrera, arXiv:2108.10238 (Math. Comp.): under GRH, bounds on the average of the q-analogue of F(α, T) via Fourier optimization. Verified: abs page — [arXiv:2108.10238](https://arxiv.org/abs/2108.10238).

**GL(2) and higher**
- G. Fabbian, "Simple zeros on the critical line for weight two newforms of prime level, on harmonic average, without the Generalized Riemann Hypothesis". Zenodo v1, 29 Sep 2026, doi:10.5281/zenodo.23025218; no arXiv ID. Claims: Petersson-weighted proportion of simple critical zeros >= C_MT ≈ 0.6725 and distinct >= 0.8362, uniformly for (log N)^η <= T <= (log N)^A, N prime -> infinity, no GRH. It adapts AF26 in the Hua-Yang form with the Petersson large sieve and gives no unweighted proportion. AI/unrefereed status unknown; not assessed in the repo. Verified: record page — [zenodo.org/records/23025218](https://zenodo.org/records/23025218).
- de Faveri, arXiv:2109.15311 (v2 Oct 2024; JEMS, doi:10.4171/jems/1559): an individual primitive holomorphic f of any weight and level has Ω(T^δ) simple zeros, δ < 2/27. A count, not a proportion. Verified: abs page — [arXiv:2109.15311](https://arxiv.org/abs/2109.15311).
- Milinovich-Ng, arXiv:1306.0854 (Proc. LMS 109, 2014): under GRH, quantitative counts of simple zeros on the line for individual holomorphic newforms. Verified: abstract (API) — [arXiv:1306.0854](https://arxiv.org/abs/1306.0854).
- Conrey-Kwan-Lin-Turnage-Butterbaugh, arXiv:2607.00282 (1 Jul 2026): Levinson's method for L(s, Π_0 × χ) with χ averaged over conductors up to Q. At least 1/9 of the zeros lie on the line for PGL(3) (unconditional when Π_0 is self-dual); the PGL(2) results are "fully unconditional". The abstract gives no simple-zero proportion. Verified: abs page — [arXiv:2607.00282](https://arxiv.org/abs/2607.00282).
- Liu-Williams-Zaharescu, arXiv:2407.14656 (v2 14 Sep 2026): pair correlation of zeros of a shifted auxiliary L-function for non-CM newforms. Simplicity enters as a hypothesis; no proportion is proved. Verified: abs page — [arXiv:2407.14656](https://arxiv.org/abs/2407.14656).
- Chandee-Kim-Klinger-Logan-Li, "Pair correlation of zeros of Γ1(q) L-functions", Math. Z. (doi:10.1007/s00209-022-03034-3): a GRH pair-correlation function for a GL(2) family. A simple-zero proportion for this family was not confirmed — the "93%" in one snippet appears to belong to Sono's Dirichlet result. Verified: search snippet only; content UNVERIFIED.
- Nguyen, arXiv:2611.20347 (v1 16 Nov, v2 18 Nov 2026): for Artin L-functions of irreducible Galois representations over Q, an appropriate PCC plus "other widely believed conjectures", without GRH, gives 100% simple and on the line. Verified: abs page — [arXiv:2611.20347](https://arxiv.org/abs/2611.20347).

**Number fields**
- W. Zhang, arXiv:2310.07360: under L^6 Lindelöf-on-average for ζ and L(s, χ), a conditional lower bound on the number of simple zeros of ζ_K, K quadratic (improving Wu-Zhao and Conrey-Ghosh-Gonek). Verified: abstract (API) — [arXiv:2310.07360](https://arxiv.org/abs/2310.07360).

**Older baseline (one line each; from the repo's earlier source-read notes, not re-verified here)**
- Montgomery (1973): under RH, >= 2/3 simple (67.9% per BGST's abstract [arXiv:2306.04799](https://arxiv.org/abs/2306.04799)).
- Montgomery-Taylor: the optimised window gives C_MT = 3/2 - (1/√2)cot(1/√2) = 0.6725 (constant as stated in [arXiv:2608.16034](https://arxiv.org/abs/2608.16034)).
- Conrey-Ghosh-Gonek: simple zeros of ζ under RH + GLH (19/27), and of ζ_K for quadratic K (mentioned in [arXiv:1306.0854](https://arxiv.org/abs/1306.0854)).
- Bui-Heath-Brown and Bui-Milinovich: improvements to the simple-zero proportion of ζ under RH (≈ 70.37% and 70.76%). These figures were not re-verified in this session: UNVERIFIED.
- Conrey-Iwaniec-Soundararajan, arXiv:1105.1177 (Crelle 681, 2013): >= 56% (14/25) simple and on the line for the conductor-averaged Dirichlet family, (log Q)^6 <= T <= (log Q)^A (repo literature-fixed-modulus.md, source read).

### Inferences
- The q-aspect, polylogarithmic-height, unconditional Montgomery-Taylor constant for an unweighted prime-modulus family is publicly owned by Hua-Yang on arXiv (Aug 2026). Our 2/3 + Montgomery-Taylor variant shares that constant. Its distinguishing features would have to be the explicit rate, the method components or priority dates, not the constant.
- The record bar in the conductor-averaged family (Johns 0.9322 weighted; D'Souza 0.7235 unweighted) is well above C_MT. The gain comes from the extended Fourier support (bandwidth) that the asymptotic large sieve allows, the same mechanism that gives CLLR/Sono their numbers under GRH. In a single-modulus family the bandwidth is capped at 1, hence C_MT. (Inference from the cited abstracts and AF26 Remark 7.2; the bandwidth is λ_bw in Hua-Yang's companion abstract.)
- Since Aug 2026 much of the record-setting work is AI-produced or AI-assisted and unrefereed (AF26 with Claude; Johns; D'Souza; Knausgard; possibly Fabbian). Refereed status lags.

### Gaps
- Garunkstis-Paliulionyte: the exact Dirichlet proportion and hypothesis were not read (PDF not opened).
- Chirre-Goncalves-de Laat 0.9350 (Dirichlet family, GRH): not confirmed in the source.
- Bui-Heath-Brown and Bui-Milinovich constants: not re-verified this session.
- Google Scholar "cited by" and MathSciNet/zbMATH were not queried (no access); the coverage is arXiv API keyword searches (simple zeros, pair correlation, distinct zeros, multiplicity of zeros) restricted to math.NT, plus web search.
- Fabbian's paper is not assessed in the repo; its correctness and AI status are unknown.

## Q2. Which methods appear

### Takeaway
There are four method families. (i) Montgomery pair correlation plus test-function optimisation: now unconditional via the rank-trace/inertia compression (AF26), a Hilbert-space inequality (Lamzouri), or local consecutive-zero inequalities (Knausgard); in families, with large-sieve bandwidth. (ii) Levinson-Conrey mollifiers with Feng/asymptotic-large-sieve mean values (CIS, Sono, Dickinson, Conrey-Kwan-Lin-Turnage-Butterbaugh). (iii) Conditional "PCC implies 100%" arguments (Goldston et al., Nguyen). (iv) One-level-density and positivity methods for low-lying zeros and central-point vanishing (GRH).

### Cited Findings
- Rank-trace inequality on a finite compression of Weil's Hermitian form plus Sylvester inertia; Lean-verified — [arXiv:2608.13637](https://arxiv.org/abs/2608.13637).
- A single Hilbert-space inequality replacing the matrix framework, with BGST's unconditional pair-correlation theorem — [arXiv:2609.02882](https://arxiv.org/abs/2609.02882); refined in [arXiv:2609.24167](https://arxiv.org/abs/2609.24167).
- An energy-based method: a large sieve for separated zeros plus a computer-assisted 7-8-consecutive-zero inequality, with proven upper limits for the test functions used — [arXiv:2610.08965](https://arxiv.org/abs/2610.08965); a clipping matrix inequality — [arXiv:2609.33043](https://arxiv.org/abs/2609.33043).
- Family version: Selberg's family argument estimate, zero-density deletion, Gevrey Gabor compression, local-remote shell decomposition, inertia rank-trace — [arXiv:2608.16034](https://arxiv.org/abs/2608.16034). An abstract Gevrey localisation theorem, with the bandwidth λ_bw controlling the constant through c*_λ — [arXiv:2609.27808](https://arxiv.org/abs/2609.27808).
- Petersson large sieve in place of the character large sieve (GL(2)) — [zenodo 23025218](https://zenodo.org/records/23025218).
- Feng mollifier + CIS shifted mean square — [arXiv:2105.07422](https://arxiv.org/abs/2105.07422). Uniform twisted second moment for a single q — [arXiv:2211.06264](https://arxiv.org/abs/2211.06264). Levinson with power-saving mean values for GL(3) × χ — [arXiv:2607.00282](https://arxiv.org/abs/2607.00282).
- Gallagher-Mueller + "horizontal multiplicity" (PCC implies 100% simple and on the line, no RH) — [arXiv:2503.15449](https://arxiv.org/abs/2503.15449); for Artin L-functions — [arXiv:2611.20347](https://arxiv.org/abs/2611.20347).
- Thin-box hypotheses replacing RH — [arXiv:2306.04799](https://arxiv.org/abs/2306.04799), [arXiv:2501.14545](https://arxiv.org/abs/2501.14545), [arXiv:2603.28104](https://arxiv.org/abs/2603.28104).
- Fourier optimisation and semidefinite programming for F(α) — [arXiv:2310.01913](https://arxiv.org/abs/2310.01913), [arXiv:2108.10238](https://arxiv.org/abs/2108.10238), [arXiv:1810.08843](https://arxiv.org/abs/1810.08843).
- Positivity technique and one-level density (GRH), low-lying zeros of Dirichlet L-functions, improving Hughes-Rudnick on small first zeros — [arXiv:2503.15832](https://arxiv.org/abs/2503.15832). Higher centred moments of the one-level density for bounds on the order of vanishing (GRH) — [arXiv:2408.09050](https://arxiv.org/abs/2408.09050).

### Inferences
- In the unconditional bulk setting, mollifiers have been overtaken by pair correlation for simple zeros on the line (zeta: 5/12 -> 0.6735; q-aspect: 0.6044 -> 0.72-0.93, the latter unrefereed). Mollifiers remain the only tool in the cited works for GL(3) twists.
- Knausgard proves limits on what the current test functions can give. This suggests the 0.67-0.68 zeta range is near the ceiling of the present inequality class without new input, such as the form factor beyond [-1, 1] (inference from the abstract).

### Gaps
- No one-level-density-based unconditional simple-zero proportion was found (one-level density is used for central-point vanishing, under GRH).

## Q3. Families with NO such result yet (as found)

### Takeaway
No unconditional simple-zero proportion was located for:
- composite (non-prime) fixed moduli at polylogarithmic height;
- quadratic characters;
- Maass forms;
- GL(2) in the weight aspect, or unweighted in the level aspect;
- Hecke characters and Hecke L-functions of number fields other than Q;
- a single Dirichlet character at height polylogarithmic in its own conductor.
All of this is "not found", not "proven absent".

### Cited Findings
- Hua-Yang's theorems are stated for q prime ("q tend to infinity through odd primes") — [arXiv:2608.16034](https://arxiv.org/abs/2608.16034), [arXiv:2609.27808](https://arxiv.org/abs/2609.27808). Dickinson covers every integer q, but only at T >> q^ε, with 38.2% — [arXiv:2211.06264](https://arxiv.org/abs/2211.06264). The repo itself has an experiment on composite moduli (dirichlet_composite.py), not a theorem.
- AF26 Theorem B covers a fixed χ with T -> infinity, not T polylogarithmic in q; the error terms are O_q — [arXiv:2608.13637](https://arxiv.org/abs/2608.13637) (source).
- GL(2) level aspect: only Fabbian's harmonically weighted, prime-level, weight-2 claim (Zenodo, unrefereed), which explicitly gives "no unweighted proportion" — [zenodo 23025218](https://zenodo.org/records/23025218). GL(2) individual forms: counts only (de Faveri, Milinovich-Ng) — [arXiv:2109.15311](https://arxiv.org/abs/2109.15311), [arXiv:1306.0854](https://arxiv.org/abs/1306.0854).
- Quadratic characters: searches surfaced only function-field one-level density and pair correlation work, with simple-zero proportions matching Montgomery's in that setting (the claim comes from the search summary of [arXiv:2211.00076](https://arxiv.org/abs/2211.00076) and is UNVERIFIED in the source). Nothing for number-field quadratic families.
- Number fields: only conditional results for ζ_K, K quadratic — [arXiv:2310.07360](https://arxiv.org/abs/2310.07360). Older pair correlation for abelian Dedekind zeta functions gives > 45% distinct for quadratic fields (from a search summary of arXiv:1908.04876; UNVERIFIED).
- Artin L-functions: conditional only (PCC + conjectures) — [arXiv:2611.20347](https://arxiv.org/abs/2611.20347).

### Inferences
- The natural next targets for the method, in order of apparent difficulty:
  1. Composite q (character orthogonality over (Z/q)^* holds for all q; the issues are imprimitive characters and the diagonal count φ(q)).
  2. Unweighted GL(2) level aspect (needs the Petersson-to-natural-average removal of harmonic weights).
  3. The weight aspect.
  4. Quadratic characters (symplectic family; the off-diagonal is harder, and it is not clear that a pair-correlation diagonal of the needed bandwidth is available unconditionally).
  5. Hecke characters of a fixed number field (large sieve over ray-class characters).

  These are inferences, not checked feasibility claims.

### Gaps
- MathSciNet/zbMATH and Scholar "cited by" (for CLLR and Montgomery-Taylor) were not available; journal-only (non-arXiv) papers on these families could be missed.
- Maass forms: no 2023-2026 source found either way (searches returned nothing relevant).

## Q4. Simple zeros at very low height (near the central point) versus bulk heights

### Takeaway
Unconditionally, the only simple-zero proportion near the low-lying scale is Hua-Yang's 2608.16034, whose range extends down to T >= (loglog q)^{1+η}/log q ("near-microscopic", i.e. just above the mean spacing 1/log q). Everything else at the central-point scale is under GRH: CLLR/Sono-type "simple in a proper sense" for low-lying zeros, one-level-density bounds on the order of vanishing, and positivity-technique results on small first zeros. The only unconditional attempt at low-lying zeros on the line for fixed prime modulus (Ji, arXiv:2605.09282) is withdrawn.

### Cited Findings
- Hua-Yang height range (log Q)^{1+η}/Q <= T <= Q^{A_0}, Q = log q, with the C_MT bound uniform over it — [arXiv:2608.16034](https://arxiv.org/abs/2608.16034).
- Sono (2016): 93.22% of low-lying zeros of primitive Dirichlet L-functions are simple in a proper sense, under GRH (search snippet of the Cambridge record) — [Cambridge](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/note-on-simple-zeros-of-primitive-dirichlet-lfunctions/81C4FBD102C0E233CEE7CB867CD1DD2B).
- Zhao: positivity technique under GRH; improves Hughes-Rudnick on the proportion of χ mod a large prime q with small first zeros — [arXiv:2503.15832](https://arxiv.org/abs/2503.15832).
- Cheek-Gilman-Jaber-Miller-Tome: n-th centred moments of the one-level density (GRH), averaging over the level; better bounds on behaviour near the central point — [arXiv:2408.09050](https://arxiv.org/abs/2408.09050).
- Ji, arXiv:2605.09282: withdrawn 5 Jun 2026 ("serious error in Chapter 4"). It claimed a count, not a proportion, of low-lying critical zeros for χ mod P (repo literature-fixed-modulus.md; withdrawal confirmed by API in literature-sweep-2026-11.md).
- Kandhil-Languasco-Moree, arXiv:2411.19762: under GRH + Dirichlet PCC, #{χ mod q : L(1/2, χ) = 0} << q^{1/2+ε} — [arXiv:2411.19762](https://arxiv.org/abs/2411.19762).

### Inferences
- The low-height regime is where the explicit rate matters. Our O(loglog q/log q) error versus Hua-Yang's o(1), and their extension below T = 1, is the comparison a referee will make.
- An unconditional statement on the multiplicity of the zero at s = 1/2 itself (as opposed to zeros at height ≍ 1/log q) in the full χ mod q family was not found.

### Gaps
- Whether Hua-Yang's lower end is effective (explicit rate) was not checked here; see the repo assessments.
- The low-height results of Sono 2016 and Chirre-Goncalves-de Laat were not read in the source.

## Open gaps (summary list for the report writer)
1. Unconditional simple/distinct proportions for **composite fixed moduli** at polylogarithmic height (prime q only in Hua-Yang; Dickinson covers all q but only at T >> q^ε).
2. A **single character** at T polylogarithmic in its conductor (AF26 Theorem B is fixed χ, T -> infinity).
3. **Unweighted** GL(2) level aspect; GL(2) **weight aspect**; **Maass forms** — nothing located (only Fabbian's Petersson-weighted Zenodo claim).
4. **Quadratic characters** (number-field) and **Hecke characters / ζ_K families** — conditional results only.
5. An explicit-rate, unconditional result **at the low-lying scale** in the unweighted prime-modulus family beyond Hua-Yang's o(1).
6. Refereed confirmation of the August-November 2026 AI-era records (Johns, D'Souza, Knausgard, Fabbian): none is refereed. Johns and D'Souza have no arXiv identifier.
7. Pair correlation beyond [-1, 1] unconditionally (the SDP input of Chirre-Goncalves-de Laat that AF26 says its method "does not enter"; AF26 §1.3 source).
