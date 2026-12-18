# Critical-line proportions, mollifiers, zeros of derivatives, and explicit zero statistics (2023-2026 map)

Compiled 2026-11-20 by a research subagent. Verification standard: every item
below was seen on its arXiv abstract page, in an arXiv search listing, or in a
journal/DOI landing page during this session, unless it is marked
**UNVERIFIED** (from memory or only from a secondary citation). Content claims are
taken from the **abstract** unless stated otherwise. No full paper was read, so
no main-theorem statement has been checked against a paper body. Per project
rules, all numbers below need checking against the papers before they are cited.

## Q1. Current record proportion of zeros on the critical line (zeta; Dirichlet L individually and on average)

### Takeaway
For the plain critical-line proportion of zeta, the Levinson-Conrey record is still Pratt-Robles-Zaharescu-Zeindler (just over 5/12, about 41.7%). In 2026 the record was overtaken through a different route: pair correlation combined with a rank-trace argument gives at least 2/3 simple and on the line (Alpöge-Furman, Aug 2026), and that automatically bounds the critical-line proportion from below. For Dirichlet L-functions, averaged over conductors and characters, the Levinson-type record is Sono's 61.07% (2021). Individually, Wu's 2018 result of 41.72% is the Levinson-type value. The 2026 pair-correlation results also claim extensions to Dirichlet L-functions, including the prime-modulus family (Hua-Yang).

### Cited Findings
**Zeta, Levinson-Conrey line (context):**
- Conrey 1989, more than 2/5 on the line. **UNVERIFIED in this session**, from memory: J. reine angew. Math. 399 (1989).
- Bui-Conrey-Young prove at least 41.05% on the line using a two-piece mollifier (abstract). Their simple-zero figure of 40.58% is **UNVERIFIED** (from memory). — [arXiv:1002.4127](https://arxiv.org/abs/1002.4127)
- Feng gets at least 41.28% with a new mollifier that involves derivatives of zeta (abstract). The simple-zero value is **UNVERIFIED** here. Published in J. Number Theory (2012). — [arXiv:1003.0059](https://arxiv.org/abs/1003.0059); [ScienceDirect](https://www.sciencedirect.com/science/article/pii/S0022314X11002319)
- Pratt-Robles-Zaharescu-Zeindler compute the twisted second moment of zeta with a normalized Dirichlet polynomial unconditionally and raise the proportion to "slightly over five-twelfths" (abstract; the abstract states no simple-zero figure). Res. Math. Sci. 7, art. 2 (2020), DOI 10.1007/s40687-019-0199-8. — [arXiv:1802.10521](https://arxiv.org/abs/1802.10521)
- In arXiv:2610.24612, Arias de Reyna cites the previous unconditional bound as 0.4166, which is consistent with 5/12. Alpöge-Furman describe the previous unconditional records as "5/12 and 0.6603" (abstract). — [arXiv:2608.13637](https://arxiv.org/abs/2608.13637)

**Zeta, 2025-2026 pair-correlation route (new):**
- Baluyot-Goldston-Suriajaya-Turnage-Butterbaugh (2023) prove an unconditional form of Montgomery's pair-correlation theorem. Assuming zeros with T^{3/8} < γ ≤ T lie in a narrow region, at least 61.7% of zeros are simple (listing summary of the abstract). — [arXiv:2306.04799](https://arxiv.org/abs/2306.04799)
- BGST, "Pair Correlation ... I" (Jan 2025): conditional on a box assumption with width b = 0.3185, at least 2/3 of zeros are simple and on the line (listing). — [arXiv:2501.14545](https://arxiv.org/abs/2501.14545)
- Goldston-Lee-Schettler-Suriajaya: the pair correlation conjecture alone, without RH, implies that 100% of zeros are simple and on the line. Part I (Mathematika); Part II covers the alternative hypothesis. — [arXiv:2503.15449](https://arxiv.org/abs/2503.15449); [arXiv:2507.06823](https://arxiv.org/abs/2507.06823)
- Goldston-Suriajaya, "Zeta Zeros on the Critical Line" (Nov 2025): removing RH from Montgomery's simple-zero argument would give 2/3 simple and on the line. "Zeta Zeros in a Narrow Vertical Box" (Mar 2026): if zeros lie in a box of width b/log T with b→0, then at least 2/3 are simple and on the line. — [arXiv:2511.20059](https://arxiv.org/abs/2511.20059); [arXiv:2603.28104](https://arxiv.org/abs/2603.28104)
- **Alpöge-Furman (13 Aug 2026, v2 19 Aug)** prove unconditionally that at least 2/3 of zeros are simple and on the line and at least 5/6 are distinct. With the Montgomery-Taylor window the constants become 0.6725 and 0.8362. The method is a rank-trace inequality on a finite compression of Weil's Hermitian form, with Sylvester inertia, and the inputs come from Aryan and BGST. The abstract says the results are "formally verified in Lean 4" and "extend to primitive Dirichlet L-functions" (abstract). This is the project's AF26. — [arXiv:2608.13637](https://arxiv.org/abs/2608.13637)
- Lamzouri gives a new proof through a single Hilbert-space inequality: more than 67.25% simple and on the line, at least 83.62% distinct, at least 88.76% simple or on the line (abstract). The abstract attributes the earlier argument to "an internal research version of Claude", verified by Alpöge and Furman. — [arXiv:2609.02882](https://arxiv.org/abs/2609.02882)
- Arias de Reyna, "Human Exposition of Claude's 2/3 Theorem" (Oct 2026): N₀*(T) ≥ 0.6725 N(T) (listing). — [arXiv:2610.24612](https://arxiv.org/abs/2610.24612)
- Further 2026 improvements (all abstracts or listings, unrefereed):
  - B. Wang improves C₀ = 0.67250… and C₁ = 0.83625… by δ₀ ≈ 6.67×10⁻⁸. — [arXiv:2609.24167](https://arxiv.org/abs/2609.24167)
  - Knausgård: 0.83900 distinct, 0.67353 simple and on the line, 88.93% simple or on the line. Formalized in Lean 4 with three axioms recording that computer searches returned true, which the kernel does not check. — [arXiv:2610.08965](https://arxiv.org/abs/2610.08965)
  - Cobeli-Zaharescu: more than 8/9 of zeros are simple or on the line. — [arXiv:2610.23467](https://arxiv.org/abs/2610.23467)
  - "More than 83.69% of zeros are distinct" (authors not captured). — [arXiv:2609.33043](https://arxiv.org/abs/2609.33043)
  - B. Wang, the same questions in short intervals. — [arXiv:2609.07918](https://arxiv.org/abs/2609.07918)
- **Current best for zeta, as claimed:** the critical-line proportion is at least the simple-and-on-line proportion, which is at least 0.67353 (Knausgård, Oct 2026). Among peer-reviewed results, the best is still just over 5/12 (PRZZ 2020).

**Dirichlet L-functions:**
- Conrey-Iwaniec-Soundararajan use the asymptotic large sieve with Levinson's method for twists by primitive characters. The commonly quoted figure is at least 56% on the line on average over q and χ; the exact figure comes from a search snippet and was **not re-read on the abstract page**. — [arXiv:1105.1177](https://arxiv.org/abs/1105.1177)
- Sono, using Feng's mollifier: averaged over primitive characters and conductors, at least 61.07% on the line and at least 60.44% simple and on the line (abstract). — [arXiv:2105.07422](https://arxiv.org/abs/2105.07422)
- Wu (2018), individual Dirichlet L-functions: 41.72% on the line and more than 40.74% simple and on the line. This comes from a search summary of the abstract, and Sono quotes κ = 0.4172 and κ′ = 0.4074. — [arXiv:1802.09704](https://arxiv.org/abs/1802.09704)
- Ray's 2025 expository thesis on Levinson's method for Dirichlet L-functions. — [arXiv:2511.06109](https://arxiv.org/abs/2511.06109)
- **Hua-Yang (Aug 2026)**, non-principal characters mod a prime q, unconditional with no GRH: the simple-zero ratio is at least C_MT ≈ 0.6725 and the distinct-zero ratio at least C_d ≈ 0.8363, up to o(1), "from near-microscopic to polylogarithmic heights". A companion paper uses Gevrey localization and gives 0.6725007036… and 0.8362503518… when log T = o(log q) (listing). — [arXiv:2608.16034](https://arxiv.org/abs/2608.16034); [arXiv:2609.27808](https://arxiv.org/abs/2609.27808)
- Lamzouri (Oct 2026): at least 31% of the zeros of certain linear combinations of two Dirichlet L-functions are on the line with odd multiplicity. The previous record was 7.38×10⁻⁹, and Dousselin 2023 gave 2.16×10⁻⁶/(N log N) for N-term combinations. — [arXiv:2610.26841](https://arxiv.org/abs/2610.26841); [arXiv:2311.10285](https://arxiv.org/abs/2311.10285)
- Nguyen (Nov 2026): for Artin L-functions, the pair correlation conjecture together with other conjectures implies almost all zeros are simple and on the line (listing). — [arXiv:2611.20347](https://arxiv.org/abs/2611.20347)

### Inferences
- The Levinson-Conrey mollifier race (2/5 → 41.05 → 41.28 → 5/12) has been overtaken. The 2026 records come from pair correlation, not from mollifiers. A critical-line proportion above 67% is now claimed unconditionally, but only as a byproduct of the "simple and on the line" count. No 2026 paper found here claims a critical-line-only bound larger than the simple-and-on-line bound.
- **Directly relevant to the project:** Hua-Yang's 2608.16034 covers the same family (prime q, all non-principal χ) and the same height regime (up to polylogarithmic) with the same constant 0.6725. The repo already cites the Hua-Yang companion (commit 1df7a6c). Any novelty claim in the project must be positioned against both Hua-Yang papers and AF26's "extends to primitive Dirichlet L-functions".
- Almost all 2026 items are unrefereed preprints, several are AI-assisted, and they appeared within three months of each other. Treat the numbers as claims.

### Gaps
- I did not read AF26's body to see in what form (individual χ, uniformity in q, height range) the Dirichlet extension is stated.
- The authors of arXiv:2609.33043 and the "79.62%" preprint mentioned in a search result were not captured. The 79.62% item is **UNVERIFIED** (no ID found).
- No 2023-2026 improvement of PRZZ's 5/12 by Levinson's method was found.
- No 2023-2026 improvement of Sono's 61.07% (family average) by Levinson's method was found.

## Q2. Simple zeros on the line (records)

### Takeaway
For zeta: more than 0.6735 simple and on the line (Knausgård, Oct 2026, unrefereed), building on Alpöge-Furman's 2/3 (0.6725 with the Montgomery-Taylor window). The Levinson-type value before that was about 40.7%, and a non-Levinson value of 0.6603 is quoted by AF26. For Dirichlet families, Sono has 60.44% (over conductors and characters, Levinson), and Hua-Yang claim about 0.6725 for the prime-modulus family at heights up to polylogarithmic.

### Cited Findings
- Bui-Conrey-Young (2011): simple zeros on the line, about 40.58%. **UNVERIFIED** figure, from memory. — [arXiv:1002.4127](https://arxiv.org/abs/1002.4127)
- AF26: previous record "0.6603" (abstract, with no source named on the abstract page). New record: ≥ 2/3, and 0.6725 with the Montgomery-Taylor window. — [arXiv:2608.13637](https://arxiv.org/abs/2608.13637)
- Lamzouri: 67.25%. — [arXiv:2609.02882](https://arxiv.org/abs/2609.02882). Wang: +6.67×10⁻⁸. — [arXiv:2609.24167](https://arxiv.org/abs/2609.24167). Knausgård: 0.67353. — [arXiv:2610.08965](https://arxiv.org/abs/2610.08965)
- Sono: 60.44% simple and on the line, averaged over conductors and characters. — [arXiv:2105.07422](https://arxiv.org/abs/2105.07422)
- Wu (2018): more than 40.74% for individual Dirichlet L-functions. — [arXiv:1802.09704](https://arxiv.org/abs/1802.09704)
- Wu, "Distinct zeros and simple zeros of Dirichlet L-functions": under GRH, about 83.216% distinct and about 66.433% simple (search summary). — [arXiv:1206.1679](https://arxiv.org/abs/1206.1679)
- Hua-Yang: 0.6725 / 0.8363 for the prime-modulus family, unconditional. — [arXiv:2608.16034](https://arxiv.org/abs/2608.16034)
- Pearce-Crump (Sep 2026): for a degree-2 L-function of arbitrary level, ≫ T^{4/35−ε} simple zeros on the line (listing). — [arXiv:2609.39706](https://arxiv.org/abs/2609.39706)

### Inferences
- The pair-correlation method is the reason "simple and on the line" now exceeds the plain Levinson critical-line record. The 2/3 barrier (Montgomery's simple-zero constant) is the natural ceiling of that method. The small 2026 improvements (Wang, Knausgård) come from optimizing kernels and windows and from computer-assisted inequalities.

### Gaps
- The source of AF26's "0.6603" was not identified (possibly BGST or Aryan). Check AF26's references.
- No source was found on whether the 2026 constants hold uniformly in q for individual characters, as opposed to family averages.

## Q3. Explicit and effective results (explicit Levinson, pair-correlation constants, mollifiers, zero density, zero-free regions, zero counting)

### Takeaway
Explicit and effective work in 2023-2026 is concentrated on zero-free regions, zero density near σ = 1, the argument S(t,χ), low-lying zeros, and Deuring-Heilbronn. **I found no paper that makes a Levinson-type critical-line proportion or a pair-correlation simple-zero proportion explicit (that is, with an explicit T₀ or q₀).** That is a visible gap.

### Cited Findings
- Mossinghoff-Trudgian-Yang: there are no zeros of zeta for σ ≥ 1 − 1/(5.558691 log|t|), |t| ≥ 2, together with bounds for intermediate t. Res. Number Theory 10 (2024), paper 11. The 2015 constant was 5.573412. — [arXiv:2212.06867](https://arxiv.org/abs/2212.06867); [arXiv:1410.3926](https://arxiv.org/abs/1410.3926)
- Bellotti, "Explicit bounds for the Riemann zeta function and a new zero-free region", JMAA 536 (2024). The abstract was not read; title and venue come from a citation. — [arXiv:2306.10680](https://arxiv.org/abs/2306.10680)
- Bellotti (May 2024), explicit log-free zero density N(σ,T) ≤ A T^{B(1−σ)}. The abstract claims the sharpest known explicit estimate for σ ∈ [α₀,1], 0.985 ≤ α₀ ≤ 0.9927, 3·10¹² < T ≤ exp(6.7·10¹²). — [arXiv:2405.12545](https://arxiv.org/abs/2405.12545)
- An explicit form of Ingham's zero-density estimate (2025; authors not captured, title from search). — [arXiv:2507.15184](https://arxiv.org/abs/2507.15184)
- Thorner-Zaman, explicit log-free zero density for Dirichlet L-functions ("TZ24", cited in 2405.12545). **UNVERIFIED**: the arXiv ID was not found. An older related item is the explicit Bombieri log-free density estimate. — [arXiv:2208.11123](https://arxiv.org/abs/2208.11123)
- Benli-Goel-Twiss-Zaman, explicit Deuring-Heilbronn phenomenon for Dirichlet L-functions, improving Thorner-Zaman (listing). — [arXiv:2410.06082](https://arxiv.org/abs/2410.06082)
- Hiary-Zhao (Dec 2025, rev. Apr 2026): unconditional explicit estimates for the argument of Dirichlet L-functions averaged over χ mod a prime q. They contain an explicit zero-density theorem, and the lowest zero height is ≤ 1075·2π/log q for large prime q (listing). Same family as the project. — [arXiv:2512.14907](https://arxiv.org/abs/2512.14907)
- Zhao (2025/26), under GRH, the positivity technique and explicit bounds on low-lying zeros mod a prime q. — [arXiv:2503.15832](https://arxiv.org/abs/2503.15832). The conditional argument estimates are in [arXiv:2508.13301](https://arxiv.org/abs/2508.13301).
- Explicit zero-free regions for automorphic L-functions (2025, title only). — [arXiv:2509.20873](https://arxiv.org/abs/2509.20873)
- Older context: Kadiri's explicit zero-free region for Dirichlet L-functions. — [arXiv:math/0510570](https://arxiv.org/abs/math/0510570)
- Bennett-Martin-O'Bryant-Rechnitzer, "Counting zeros of Dirichlet L-functions", Math. Comp. (2021). Seen only in reference lists; arXiv ID **UNVERIFIED**.
- Kadiri-Lumley-Ng, explicit zero density for zeta (JMAA 2018). **UNVERIFIED** in this session (not found in search results).
- Ramaré, "An explicit density estimate for Dirichlet L-series" (Math. Comp. 2016), seen only in reference lists. **UNVERIFIED** ID.
- Bellotti-Wong (Jun 2026): explicit zero counting for Artin L-functions under Artin holomorphy, and unconditional counting for Hecke L-functions (listing). — [arXiv:2606.31441](https://arxiv.org/abs/2606.31441)
- Conrey-Farmer-Kwan-Lin-Turnage-Butterbaugh (Aug 2025): optimized linear combinations of derivatives in Levinson's method give a positive proportion on the line for any short mollifier, and more than double the known proportions for modular L-functions (abstract). This mollifier advance is relevant to explicit work, because short mollifiers have smaller explicit error terms. — [arXiv:2508.11108](https://arxiv.org/abs/2508.11108)
- Lu-Zaman-Zhao (Feb 2026): computationally verify that quadratic L(σ,χ) ≠ 0 for real σ ≥ 1 − 1/(5 log q), q ≤ 10¹⁰. This is 66 to 25,000 times more moduli than Watkins 2004, Platt 2016 and Languasco 2023 (search snippet). — [arXiv:2602.03626](https://arxiv.org/abs/2602.03626)

### Inferences
- The explicit and effective tools nearest to the project are Hiary-Zhao (explicit zero density and S(t,χ) on average mod a prime q) and Bennett et al. (explicit N(T,χ)). Together they could plausibly supply explicit versions of the counting and zero-density inputs that a family 2/3 theorem at T = (log q)^{2+ε} needs.
- No explicit pair-correlation constant (explicit-error Montgomery theorem) was found for zeta or for the family mod q.

### Gaps
- I did not search specifically for an "explicit Montgomery pair correlation" or an "explicit Levinson" paper beyond the general queries. The absence is suggestive, not proven.
- The author lists for 2507.15184 and 2509.20873 were not captured.

## Q4. Numerical verification of RH/GRH (heights, moduli, certified software)

### Takeaway
GRH for Dirichlet L-functions is rigorously verified (interval arithmetic) for primitive χ with q ≤ 400,000 to height about 10⁸/q (Platt). I found no 2023-2026 extension of that range. RH for zeta is verified to 3·10¹² (Platt-Trudgian 2021). Recent computational work is aimed at narrower targets: real zeros and Siegel zeros of quadratic L, low-height methods, and de Bruijn-Newman constants.

### Cited Findings
- Platt, "Numerical computations concerning the GRH": two algorithms, interval arithmetic. GRH holds for primitive χ mod q ≤ 400,000 up to t₀ = max(10⁸/q, 7.5·10⁷/q + 200) for even q and max(10⁸/q, 3.75·10⁷/q + 200) for odd q. No L(1/2,χ) = 0 for q ≤ 2,000,000. Math. Comp. 85 (2016), DOI 10.1090/mcom/3077 (abstract and search summary). — [arXiv:1305.3087](https://arxiv.org/abs/1305.3087); [DOI](https://www.doi.org/10.1090/MCOM/3077)
- Rumely's earlier verification covered q ≤ 13 up to height 10,000 (as quoted by Platt). — [arXiv:1305.3087](https://arxiv.org/abs/1305.3087)
- Platt-Trudgian verify RH up to height 3,000,175,332,800 with interval arithmetic (MathWorld). Bull. LMS 2021, arXiv:2004.09765 (**ID UNVERIFIED in this session**, from memory). — [MathWorld](https://mathworld.wolfram.com/RiemannHypothesis.html)
- "A method for verifying the generalized Riemann hypothesis" (2024): a Riemann-method style verification at low heights for a broad class of L-functions, including real Dirichlet L, with interval-arithmetic examples. Authors not captured. — [arXiv:2408.00187](https://arxiv.org/abs/2408.00187)
- Lu-Zaman-Zhao (2026): real-zero-free verification for quadratic χ, q ≤ 10¹⁰ (see Q3). It mentions a Languasco (2023) computation, which is **UNVERIFIED** (no ID). — [arXiv:2602.03626](https://arxiv.org/abs/2602.03626)
- Freire et al. (Oct 2026): de Bruijn-Newman constant Λ_L ≤ 953/3200 for real primitive χ with conductor 3 ≤ m ≤ 400 (listing). — [arXiv:2610.27343](https://arxiv.org/abs/2610.27343)
- Helfgott's ternary Goldbach proof used Platt's GRH verification (context). — [arXiv:1404.2224](https://arxiv.org/abs/1404.2224)

### Inferences
- For prime q with q₀ in the range 10⁷¹-10³¹⁴, no numerical GRH verification is relevant: Platt's range ends at q = 4·10⁵. The project's effective thresholds must therefore come from analysis alone.
- Platt's code (Arb/MPFI-based interval arithmetic) is the de facto certified software. The arXiv abstract does not state whether it is public.

### Gaps
- No 2023-2026 paper extending Platt's (q, T) range was found. No public, certified Dirichlet GRH verification software package was located (LMFDB data is not certified in that sense).
- The Platt-Trudgian arXiv ID was not re-verified.

## Q5. Zeros of ζ′ and L′ near the line (brief)

### Takeaway
No 2023-2026 headline result was found. The state of the art is still Levinson-Montgomery (average of β′ − 1/2 is about loglog T/log T), refined by Conrey-Ghosh, Guo, Soundararajan, Zhang and Ki. Under RH a positive proportion of zeros lie within C/log T of the line, and there is an explicit numerical proportion in a note by D. Nguyen.

### Cited Findings
- Ki (2007), Levinson-Montgomery averages and the typical 1/log T scale. — [arXiv:math/0701726](https://arxiv.org/abs/math/0701726)
- Lester (2013), an unconditional asymptotic for the horizontal distribution of ζ′ zeros. — [arXiv:1308.5116](https://arxiv.org/abs/1308.5116)
- Dueñez-Farmer-Froehlich-Hughes-Mezzadri-Phan, ζ′ roots versus characteristic polynomials. — [arXiv:1002.0372](https://arxiv.org/abs/1002.0372)
- D. Nguyen, an explicit lower bound for the proportion of ζ′ zeros near the line, refining Zhang (preprint PDF; no arXiv ID found, so **ID UNVERIFIED**). — [PDF](https://web.math.ucsb.edu/~dnguyen/preprints/NoteOnZetaPrime.pdf)

### Inferences
- An explicit constant C in "a positive proportion of ζ′ zeros lie in σ < 1/2 + C/log T" exists only in a non-arXiv note, so this is a soft target for explicit work.

### Gaps
- L′ for Dirichlet L-functions was not searched specifically. No 2023-2026 results were found.

## Q6. Open effective questions and gaps approachable by a small explicit/effective team

### Takeaway
The 2026 pair-correlation explosion produced asymptotic constants (2/3, 0.6725, 0.6735) with no explicit T₀ or q₀ anywhere in the abstracts surveyed. Making those constants effective is the clearest gap. It matches the project's own partly explicit thresholds q₀ ≈ 10⁷¹-10³¹⁴.

### Cited Findings
- The AF26, Lamzouri, Knausgård, Wang and Hua-Yang abstracts all state liminf or o(1)-type results with no explicit threshold. — [2608.13637](https://arxiv.org/abs/2608.13637); [2609.02882](https://arxiv.org/abs/2609.02882); [2610.08965](https://arxiv.org/abs/2610.08965); [2608.16034](https://arxiv.org/abs/2608.16034)
- Explicit inputs now exist for the family mod a prime q: zero density and S(t,χ) (Hiary-Zhao) and explicit N(T,χ) (Bennett et al., UNVERIFIED ID). — [2512.14907](https://arxiv.org/abs/2512.14907)
- Knausgård's Lean formalization relies on three unchecked "search returned true" axioms, which leaves an opening for certified (kernel-checked or Arb-certified) replacements. — [2610.08965](https://arxiv.org/abs/2610.08965)

### Inferences (candidate gaps, ranked by apparent approachability)
1. **Effective 2/3 for zeta:** an explicit T₀ beyond which N*(T) ≥ c·N(T), with c slightly below 2/3, using the explicit BGST/Aryan inputs, explicit N(T) (Trudgian-type), and Platt-Trudgian's 3·10¹² verification to cover small T. No such paper was found.
2. **Effective family 2/3 mod a prime q** with explicit q₀, the project's own direction. Hiary-Zhao's explicit zero density and argument bounds are the obvious inputs. Lowering q₀ toward Platt's range (q ≤ 4·10⁵) would be a striking target but probably out of reach.
3. **Explicit Levinson for Dirichlet L-functions** (individual χ, Wu's 41.72%): no explicit (q,T) threshold version was found. The short-mollifier theory of Conrey-Farmer-et al. 2025 suggests a short, explicitly controllable mollifier still gives a respectable proportion.
4. **Certified computation:** replace the unchecked axioms in Knausgård's Lean proof with certified interval computations, or certify the numerical constants (0.6725…) in Arb. This fits the project's existing Arb/Lean tooling.
5. **Extend Platt's GRH verification** in q or T, which is computationally heavy. Only quadratic-χ real-zero checks advanced in 2026.
6. **Explicit ζ′ near-line proportion** (Q5), a soft target.

### Gaps
- This map rests on abstracts and arXiv listings only. None of the 2026 preprints was read in full, and their correctness is unverified (most are unrefereed, and several are explicitly AI-assisted).
- No "cited by" crawl was done for PRZZ or Platt (no Google Scholar access was used), so recent Levinson-type citing works may be missed.
