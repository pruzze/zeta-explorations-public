# Port the zeta records into the family

*Literature map and research leads, compiled 20 November 2026 from the four research notes in `repositioning/literature-notes-2026-11/`. Verification tags are carried over from the notes unchanged: "source" / [SRC] = the paper's text was read; "abstract (API)" / [API] / "abs page" / "listing" = only the arXiv record or abstract was seen; "record page" = Zenodo, GitHub or journal landing page; [REPO] = an earlier source-read in this repository; [BG] = background not re-verified; UNVERIFIED = existence or exact claim not confirmed. Unless a tag says "source", a content claim rests on an abstract. Everything labelled "inference" is our judgement, not a statement of a paper.*

Between August and November 2026 the unconditional pair-correlation route to simple zeros went from no results to a crowded field. In our own family (characters mod a prime q, polylogarithmic height) Hua-Yang hold the Montgomery-Taylor constant 0.6725 / 0.8363 over a wider height range than ours. The zeta records have since moved past that constant to 0.67353 simple-and-on-the-line and 0.83900 distinct (Knausgard, AI-assisted, unrefereed), and the conductor-averaged Dirichlet family is at 0.9322 (Johns, weighted, Zenodo only) and 0.7235 (D'Souza, unweighted, GitHub only). No one has yet carried the post-Montgomery-Taylor zeta improvements back into the prime-modulus family, made any of the 2026 constants effective with an explicit threshold, or proved a proportion for composite fixed moduli, for an unweighted GL(2) family, or for the quadratic family. Those gaps are the realistic openings for a two-person team with Lean 4 and Arb. The most valuable and most feasible lead is to port Knausgard's and Lamzouri's improvements into the prime-modulus family, which would beat Hua-Yang's constant in their own family. Next come an explicit q₀ for the family theorem and Arb certification of the unchecked computational axioms in Knausgard's Lean proof. Almost every 2026 result cited here is an unrefereed preprint and several are AI-produced or AI-assisted by their own statement, so the map below records claims, not settled theorems. Nine items the project has not yet read gate most of the leads, and the report lists them first.

## Nine unread papers gate the leads

The project has not assessed the following items. Each one can turn a lead into a non-lead, so each should be read at the source before any work starts. The table says which lead each one gates.

| Item | What the notes record | Tag | Why it matters | Gates |
|---|---|---|---|---|
| Knausgard, [arXiv:2610.08965](https://arxiv.org/abs/2610.08965) | Zeta: 0.83900 distinct, 0.67353 simple and on the line, 88.93% simple or on the line. Method: pair-correlation energy, a large sieve for well-separated zeros, and a computer-assisted inequality for 7-8 consecutive zeros. Proves upper limits for the two main test functions. Lean 4 with three axioms that record "search returned true". AI-assisted by its own statement. | abstract (API) | The best zeta value. Its method is the main candidate for a family port, and its axioms are a certification target. | 1, 3 |
| Knausgard, [arXiv:2609.33043](https://arxiv.org/abs/2609.33043) | Zeta: ≥ 0.8369928814 distinct via a clipped matrix inequality. Relies on an unrefereed computer-assisted local inequality. "Primarily an experiment in AI-assisted mathematical research." | abstract (API) | The earlier step of the same programme. Its computer-assisted step is a second certification target. | 1, 3 |
| Lamzouri, [arXiv:2609.02882](https://arxiv.org/abs/2609.02882) | A new proof of > 67.25% / ≥ 83.62% using one Hilbert-space inequality. ≥ 88.76% simple or on the line. Zeta only. | abstract (API) | A simpler engine than the rank-trace compression and the base that Wang refines. If it carries over to families it also gives "simple or on the line" there. | 1 |
| Lamzouri, [arXiv:2610.26841](https://arxiv.org/abs/2610.26841) | ≥ 13/20 of zeta zeros are c-isolated, > 1/2 for c = 1/6. ≥ 31% of the zeros of a combination of two primitive Dirichlet L-functions are on the line with odd multiplicity. | abstract (API) | Isolation is a new statistic for a family port. Check whether the Dirichlet part already averages over χ. | 1 |
| Fabbian, [doi:10.5281/zenodo.23025218](https://zenodo.org/records/23025218) | Weight-2 newforms of prime level N, Petersson-weighted: ≥ 0.6725 simple critical and ≥ 0.8362 distinct, (log N)^η ≤ T ≤ (log N)^A, no GRH. Gives explicitly "no unweighted proportion". Zenodo only. AI status unknown. | record page | Holds the GL(2) family. Its explicit gap (unweighted) is Lead 7. | 7 |
| Hiary-Zhao, [arXiv:2512.14907](https://arxiv.org/abs/2512.14907) | Unconditional explicit estimates for arg L(s, χ) averaged over χ mod a prime q, an explicit zero-density theorem, and a lowest zero in the family ≤ 1075 · 2π/log q (corrected from 982). | abstract (API), listing | The only explicit family input in the notes. Hua-Yang already use its zero-density estimate (our tex, §1, from reading HY). Its constants decide whether an effective q₀ is reachable. | 2, 5 |
| Nguyen, [arXiv:2611.20347](https://arxiv.org/abs/2611.20347) | Artin L-functions over Q: a suitable PCC plus "other widely believed conjectures", without GRH, gives 100% simple and on the line. | abs page | Conditional and outside our family. Read to confirm it contains nothing unconditional that bears on a family. | none (screen) |
| Garunkstis-Paliulionyte, [doi:10.3336/gm.60.2.03](https://hrcak.srce.hr/en/342480) | Glasnik Mat. 60(2) (2025): an unconditional BGST-type Montgomery theorem for Dirichlet L-functions and a "similar result" on simple zeros. The exact hypothesis and proportion are not on the landing page. | record page (abstract only) | Refereed and earlier than AF26. If its Dirichlet pair-correlation theorem is per-character and q-uniform it is a citable input. PLAN.md already lists it as a pending table row. | 2, 4 |
| Alpoge-Furman's Dirichlet extension, [arXiv:2608.13637](https://arxiv.org/abs/2608.13637) | Theorem B: Theorem A "holds verbatim" for any **fixed** primitive χ, with T → ∞ and O_q errors. Remark 7.2 sketches a conductor average with weights (1 − q/Q)² giving "≥ 0.811 simple and on the line and ≥ 0.905 distinct", stated as a remark, not a theorem. | source (Theorem B and Remark 7.2 read) | The abstract says "extend to primitive Dirichlet L-functions", which is easily read as a family theorem. It is not one. Any novelty statement must quote Theorem B's fixed-χ scope and Remark 7.2's status exactly. House rule: cite AF26 at proof or Lean level only for Props 5.2 and 5.5. | all |

## Pair correlation overtook mollifiers in three months

### Zeta: from 5/12 to 0.6735, nearly all unrefereed

Before August 2026 the unconditional record for zeta zeros on the critical line was "slightly over five-twelfths" (Pratt-Robles-Zaharescu-Zeindler, refereed, Res. Math. Sci. 2020) ([arXiv:1802.10521](https://arxiv.org/abs/1802.10521), abstract). Alpoge-Furman then proved **≥ 2/3 simple and on the line and ≥ 5/6 distinct, 0.6725 / 0.8362 with the Montgomery-Taylor window**. The proof uses a rank-trace inequality on a finite compression of Weil's Hermitian form and Sylvester inertia, takes BGST's unconditional pair-correlation theorem as input, and is verified in Lean 4. The abstract comment says the proof was "discovered autonomously by Claude" ([arXiv:2608.13637](https://arxiv.org/abs/2608.13637), source). Within ten weeks five further preprints followed. Lamzouri gave a one-inequality proof ([arXiv:2609.02882](https://arxiv.org/abs/2609.02882)). B. Wang added δ₀ ≈ 6.67 · 10⁻⁸ ([arXiv:2609.24167](https://arxiv.org/abs/2609.24167)) and proved a short-interval version ([arXiv:2609.07918](https://arxiv.org/abs/2609.07918)). Cobeli-Zaharescu proved > 8/9 simple or on the line ([arXiv:2610.23467](https://arxiv.org/abs/2610.23467)). Knausgard reached **0.67353 / 0.83900** ([arXiv:2610.08965](https://arxiv.org/abs/2610.08965)). All carry the abstract (API) tag, and none is refereed. Two facts set the ceiling. First, Knausgard proves upper limits on what his inequalities can give with the current test functions. Second, the input is still pair correlation on |α| ≤ 1. Our inference from these two abstracts is that the 0.67-0.68 range is near the limit of the present inequality class without information beyond [−1, 1].

The conditional programme of Goldston and collaborators gives context but no competing constant. A thin box of width 0.3185/log T gives 2/3 ([arXiv:2501.14545](https://arxiv.org/abs/2501.14545), abs page). Pair correlation without RH gives 100% ([arXiv:2503.15449](https://arxiv.org/abs/2503.15449), abs page). Under RH the average of F(α) lies in [0.9303, 1.3208] ([arXiv:2310.01913](https://arxiv.org/abs/2310.01913), abstract (API)).

### Dirichlet families: the constant depends on the bandwidth

| Family | Best claim | Hypothesis | Holder and status | Tag |
|---|---|---|---|---|
| χ mod prime q, unweighted, (loglog q)^{1+η}/log q ≤ T ≤ (log q)^{A₀} | 0.6725 simple and on the line, 0.8363 distinct, o(1) | none | Hua-Yang ([arXiv:2608.16034](https://arxiv.org/abs/2608.16034)), arXiv, unrefereed | abstract (API), [REPO] assessed |
| Same, abstract Gevrey version, all T = (log q)^A with A > 1 | 2 − 1/c*_λ, which equals 0.6725007036 when log T = o(log q) | none | Hua-Yang companion ([arXiv:2609.27808](https://arxiv.org/abs/2609.27808)), unrefereed | abstract (API), [REPO] assessed |
| Same, T = (log q)^{2+ε} | 2/3 − O(loglog q/log q + (log q)^{−ε}); MT variant 0.6725 / 0.8363 | none | **ours**, Zenodo ([doi:10.5281/zenodo.21980224](https://doi.org/10.5281/zenodo.21980224)) | own |
| Fixed primitive χ, T → ∞ | 2/3, 5/6 (0.6725 / 0.8362) | none | AF26 Theorem B | source |
| Fixed χ, mollifier | 41.72% on the line, 40.74% simple | none | Wu ([arXiv:1802.09704](https://arxiv.org/abs/1802.09704)) | search summary |
| χ mod q (any q), T ≫ q^ε | 38.2% | none | Dickinson ([arXiv:2211.06264](https://arxiv.org/abs/2211.06264)), Mathematika 2024 | abstract (API) |
| Primitive χ, conductor ηQ < q ≤ Q, weight ≈ Q²/(qφ(q)) | 0.9322 − ε at polylog T; 0.8656 at T ≤ Q | none | Johns ([doi:10.5281/zenodo.23070760](https://zenodo.org/records/23070759)), Zenodo only, AI-produced, "no human mathematician has yet checked the proofs line by line" | record page, [REPO] rebuilt |
| Primitive χ, conductor q ≤ Q, unweighted, T = (log Q)^{r+ε}, r ≥ 3 | 0.7235 (no hypothesis); 0.9059 given Jutila and Montgomery zero-density estimates as a stated hypothesis | none / (J)+(M) | D'Souza ([GitHub](https://github.com/Oliverds321/simple-zeros)), no persistent identifier, AI-produced | record page, [REPO] |
| Conductor-averaged, mollifier | 61.07% on the line, 60.44% simple and on the line | none | Sono ([arXiv:2105.07422](https://arxiv.org/abs/2105.07422)) | abstract (API) |
| Conductor-averaged, GRH | 91% simple | GRH | CLLR ([arXiv:1211.6725](https://arxiv.org/abs/1211.6725)) | abstract (API) |
| Weight-2 newforms, prime level, Petersson-weighted | 0.6725 / 0.8362 | none | Fabbian (Zenodo), **not assessed** | record page |

The pattern in this table is structural. In a single prime-modulus family, character orthogonality caps the pair-correlation bandwidth at 1, and C_MT is the Montgomery-Taylor value at bandwidth 1. The asymptotic large sieve over conductors gives bandwidth up to 2, and that is where Johns's 0.9322 and the GRH-era 91-93% come from. This explanation is an inference from the abstracts and AF26 Remark 7.2 (the companion abstract names the bandwidth λ_bw). Part II was overtaken because it worked in the conductor-averaged lane, where Johns and D'Souza moved first.

The repository's own hostile comparison (`repositioning/HUA-YANG-COMPARISON.md`, one Fable reader, not yet second-read) concludes that every component of our Part I has a counterpart in Hua-Yang v2 or the companion. Our explicit rate follows from the parameter choice and is reproducible from the companion's display. The paper itself calls its printed thresholds q₀(ε₀) = 10³¹⁴ / 10¹⁴⁸ / 10⁷¹ "nominal", not effective (`latex/family-theorem.tex`, lines 365-381). Any lead that rests on "our method" therefore has to name what is new over Hua-Yang, not over the 2025 baseline.

## Low-lying, density and non-vanishing work all turns on averaging over moduli

The unconditional extensions of one-level-density support since 2022 share one idea: the off-diagonal past the diagonal range is a question about primes in arithmetic progressions on average. Drappeau-Pratt-Radziwill reach support **2 + 50/1093** for Dirichlet characters with q ∈ [Q/2, Q], unconditionally, by dispersion and Deshouillers-Iwaniec ([arXiv:2002.11968](https://arxiv.org/abs/2002.11968), [SRC]). The paper says the extra q-average is essential and that it makes "no progress" on the Fiorilli-Miller de-averaging hypothesis. Devin-Fiorilli-Sodergren (holomorphic, Θ₂ ≈ 1.866, [arXiv:2210.15782](https://arxiv.org/abs/2210.15782)) and Cech-Devin-Fiorilli-Matomaki-Sodergren (Maass, 15/8, [arXiv:2505.18712](https://arxiv.org/abs/2505.18712)) feed zero-density estimates for Dirichlet L-functions into the Petersson and Kuznetsov off-diagonals (both [API]). Averaging over the level gives the largest supports, (−4, 4) for GL(2) ([arXiv:2310.07606](https://arxiv.org/abs/2310.07606), [API]; the abstract does not say whether GRH is assumed). For a single prime modulus the notes found nothing beyond the classical (−2, 2) [BG]. Recent fixed-prime work studies first zeros instead: Zhao under GRH ([arXiv:2503.15832](https://arxiv.org/abs/2503.15832), [arXiv:2508.13301](https://arxiv.org/abs/2508.13301)) and Hiary-Zhao unconditionally and explicitly ([arXiv:2512.14907](https://arxiv.org/abs/2512.14907)).

Family zero-density moved in GL(m) (Blomer-Thorner [arXiv:2410.17158](https://arxiv.org/abs/2410.17158); Pascadi-Thorner [arXiv:2508.14888](https://arxiv.org/abs/2508.14888)). For the plain Dirichlet family the hybrid estimates of Jutila and Montgomery are still the working tools [REPO]. Central non-vanishing mod a prime is still **5/13** (Khan-Milicevic-Ngo, [arXiv:1911.10268](https://arxiv.org/abs/1911.10268)). For general moduli it is now 3/8 (Durkan-Pearce-Crump, [arXiv:2609.06167](https://arxiv.org/abs/2609.06167); v3 adds a "missing AI declaration"). Cech-Matomaki prove optimality results for the standard mollifiers ([arXiv:2501.12526](https://arxiv.org/abs/2501.12526)) (all [API]). Taken together, these suggest that a single modulus is saturated for mollifiers and capped for density support. That is the same q-average obstruction that caps our bandwidth at 1, and it is an inference. The practical consequence is that leads which need bandwidth > 1 at a fixed prime q, or de-averaging, are research-hard problems that DPR explicitly flag as open. This report does not rank them as leads for a small team.

## Explicit results, verification and formalization leave a visible gap

**No paper in the notes makes any 2026 pair-correlation proportion effective.** AF26, Lamzouri, Knausgard, Wang and Hua-Yang all state liminf or o(1) results with no explicit T₀ or q₀ (critical-line notes Q6; abstracts only, so absence from the bodies is not confirmed). The explicit literature concentrates on zero-free regions (Mossinghoff-Trudgian-Yang, 1/(5.558691 log|t|), [arXiv:2212.06867](https://arxiv.org/abs/2212.06867)), explicit zero density (Bellotti, [arXiv:2405.12545](https://arxiv.org/abs/2405.12545)), Deuring-Heilbronn (Benli-Goel-Twiss-Zaman, [arXiv:2410.06082](https://arxiv.org/abs/2410.06082)) and the family-averaged explicit argument estimate of Hiary-Zhao. Numerical GRH verification for Dirichlet L-functions still ends at q ≤ 400,000 (Platt, Math. Comp. 2016, [arXiv:1305.3087](https://arxiv.org/abs/1305.3087)), so no explicit q₀ in the 10⁷¹-10³¹⁴ range can lean on computation.

On the formal side, Mathlib has zeta and Dirichlet L-functions, the functional equation, non-vanishing on Re s ≥ 1 and Dirichlet's theorem (Loeffler-Stoll, [arXiv:2503.00959](https://arxiv.org/abs/2503.00959)). The strong PNT exists as an AI-generated Lean formalization ([math-inc.github.io/strongpnt](https://math-inc.github.io/strongpnt)). A machine-checked bounded-gaps-246 proof exists, which one report calls conditional on Bombieri-Vinogradov ([Unite.ai](https://unite.ai/axiom-maths-ai-verifies-the-246-prime-gaps-theorem-in-lean/), secondary and unconfirmed). Isabelle has PNT with an explicit error term and an explicit zero-free region ([AFP](https://isa-afp.org/entries/PNT_with_Remainder.html)). The notes found **no Lean formalization of the large sieve, zero-density estimates, the explicit formula, or Montgomery's F(α)**, but did not check the PNT+ blueprint or `teorth/IEANTN`, so this is unconfirmed. The Lean components of AF26, Knausgard and Johns formalize the deduction, not these analytic layers. Knausgard's three "search returned true" axioms are kernel-unchecked by his own description.

In function fields, 2023-2026 work went to moments (Bergström-Diaconu-Petersen-Westerland [arXiv:2302.07664](https://arxiv.org/abs/2302.07664), with Miller-Patzt-Petersen-Randal-Williams [arXiv:2402.00354](https://arxiv.org/abs/2402.00354)) and to 100% non-vanishing at fixed q (Koymans-Pagano-Shusterman, [arXiv:2609.11855](https://arxiv.org/abs/2609.11855)), not to simple zeros. Perret-Gentil's generic linear independence of Frobenius eigenvalues gives "100%" simplicity statements with monodromy input ([arXiv:1903.05491](https://arxiv.org/abs/1903.05491)). Geometric vanishing at the central point does occur at fixed q ([arXiv:1801.02873](https://arxiv.org/abs/1801.02873), [arXiv:2012.15319](https://arxiv.org/abs/2012.15319)). One search summary says Hua Lin's fixed-q function-field one-level density paper also gives Montgomery-type simple-zero proportions ([arXiv:2211.00076](https://arxiv.org/abs/2211.00076)). That claim is **UNVERIFIED** in the source, and it is a reason to doubt the novelty of a function-field note.

## Nine leads, ranked by expected value times feasibility

The ranking weighs four things: what a successful result would add over the competitors named, the probability that a two-person team with Lean 4, Arb and Fable verification finishes it, the risk of being scooped, and the cost of the gating reads. EV and feasibility are rated on a 1-5 scale. These ratings are judgements, not measurements.

| Rank | Lead | EV | Feas. | Main competitor exposure | Gated by |
|---|---|---|---|---|---|
| 1 | Beat 0.6725 in the prime-modulus family by porting the Knausgard/Lamzouri/Wang improvements | 4 | 3 | Hua-Yang, Knausgard, Johns | Knausgard ×2, Lamzouri ×2 |
| 2 | Effective family theorem with a genuinely explicit q₀ | 3 | 4 | none found | Hiary-Zhao, Garunkstis-Paliulionyte |
| 3 | Arb certificates for Knausgard's computational axioms | 3 | 4 | Knausgard himself | Knausgard ×2 |
| 4 | Composite fixed moduli at polylogarithmic height | 3 | 3 | Hua-Yang (natural next step for them) | Garunkstis-Paliulionyte |
| 5 | Microscopic windows: first zeros simple for a positive proportion of χ mod q | 4 | 2 | Hua-Yang, Zhao, Hiary-Zhao | Hiary-Zhao |
| 6 | Lean: multiplicative large sieve and q-aspect layer for Mathlib or PNT+ | 2 | 4 | PNT+ / IEANTN (unchecked) | PNT+ blueprint |
| 7 | Unweighted GL(2) prime level (remove Fabbian's harmonic weights) | 3 | 2 | Fabbian | Fabbian |
| 8 | Symplectic (quadratic) family, unconditional fallback | 4 | 1 | none found; fast AI teams | repo start condition |
| 9 | Function-field analogue note | 1 | 4 | possibly already in Hua Lin | arXiv:2211.00076 |

### Lead 1: carry the post-Montgomery-Taylor improvements into Hua-Yang's family

**Question.** Is the family proportion of simple critical zeros of L(s, χ), χ mod a prime q, at T = (log q)^A strictly above C_MT = 0.6725007 (and the distinct proportion above 0.8362504)? Do the zeta statistics "simple or on the line" (88.76%, 88.93%, 8/9) and "c-isolated" (13/20) have family analogues?

**What is known.** In the family, Hua-Yang and the companion stop at C_MT / C_d ([arXiv:2608.16034](https://arxiv.org/abs/2608.16034), [arXiv:2609.27808](https://arxiv.org/abs/2609.27808), abstract (API), [REPO]). For zeta at the same bandwidth (|α| ≤ 1), Wang ([arXiv:2609.24167](https://arxiv.org/abs/2609.24167)) and Knausgard ([arXiv:2610.08965](https://arxiv.org/abs/2610.08965), [arXiv:2609.33043](https://arxiv.org/abs/2609.33043)) exceed it, as do Lamzouri ([arXiv:2609.02882](https://arxiv.org/abs/2609.02882)) and Cobeli-Zaharescu ([arXiv:2610.23467](https://arxiv.org/abs/2610.23467)) for the "simple or on the line" statistic. All are abstract (API) only, unrefereed, and the Knausgard papers are AI-assisted.

**What would be new.** The first family constant above C_MT in the prime-modulus family, roughly 0.6735 / 0.839 if Knausgard's argument transfers. That would be a strict improvement on Hua-Yang in their own family, and a contribution that the hostile comparison could not classify as "SAME". The family "simple or on the line" and "isolated" statistics would be new statements as well.

**Feasibility and risk.** Our inference is that these improvements use only the bandwidth-1 pair-correlation information plus local inequalities on configurations of consecutive zeros. If so, the family supplies the same input on average (Hua-Yang's family pair correlation), and the port is mostly bookkeeping inside machinery we already have. The risks are concrete. First, Knausgard's large sieve for well-separated zeros may need a hybrid (χ, γ) version at polylog height, and the ε-losses that the symplectic study found fatal at polylog budget (`symplectic/PRIME-SIDE.md`) could recur. Second, the computer-assisted inequality is unrefereed. Third, Knausgard's proven upper limits mean the gain is about +0.001 at most. Fourth, Hua-Yang, Knausgard or Johns could each do the same port; Johns already discusses Wang (repo sweep notes this from Johns's §8.3). Speed matters.

**Relation to competitors.** It goes directly over Hua-Yang, it borrows from Knausgard and Lamzouri with attribution, and it is orthogonal to Johns and D'Souza (different family).

**First step.** Read 2610.08965, 2609.33043 and 2609.02882 at the source. List every input to the final inequality and mark each one as "pure pair-correlation data", "zeta-specific" or "computational". Then ask a hostile Fable reader one yes/no question: does each zeta-specific input have a family-averaged counterpart at T = (log q)^{2+ε}? Read 2610.26841 alongside for the isolation statistic.

### Lead 2: make the family theorem effective

**Question.** Is there an explicit q₀ such that, for every prime q > q₀, the family proportion at T = (log q)^{2+ε} is at least, say, 0.6? And how small can q₀ be pushed with certified Arb arithmetic?

**What is known.** No 2026 pair-correlation proportion carries an explicit threshold (notes, abstracts of AF26, Lamzouri, Knausgard, Wang and Hua-Yang). Our own q₀ values are nominal: the end-effect (R2) constant is not discharged and the tail lemma's absolute constant is argued, not computed (`latex/family-theorem.tex`, lines 365-381). The explicit family inputs that exist are Hiary-Zhao's averaged argument and zero-density estimates ([arXiv:2512.14907](https://arxiv.org/abs/2512.14907), abstract (API) / listing), explicit zero-free regions ([arXiv:2212.06867](https://arxiv.org/abs/2212.06867)) and, for N(T, χ), Bennett-Martin-O'Bryant-Rechnitzer (Math. Comp. 2021, arXiv ID **UNVERIFIED**, so it cannot be cited from these notes).

**What would be new.** The first effective unconditional simple-zero proportion of any kind in the 2026 line: family first, zeta (with an explicit T₀ covered below by Platt-Trudgian's verification) as a follow-up. This is also the contribution the hostile comparison named as the only basis for an honest short note.

**Feasibility and risk.** Feasibility is good because the remaining implicit constants are in our own lemmas and Arb is the right tool. The risk is that q₀ comes out astronomically large (our nominal values are already 10⁷¹-10³¹⁴), which makes the result a theorem of principle. Novelty depends on Hua-Yang v2's §12 error table, which "quantifies every piece except the three limits" ([REPO] comparison); they could close it quickly.

**First step.** Read Hiary-Zhao in full and tabulate which of its constants are explicit and in what ranges of q and t. Then discharge the (R2) end-effect constant in our Appendix B.6 with Arb. Finally, read Garunkstis-Paliulionyte to see whether it supplies a refereed, citable Dirichlet pair-correlation input with explicit dependence.

### Lead 3: certify the unchecked axioms

**Question.** Can the three axioms in Knausgard's Lean development (each recording that a search program returned true) and the computer-assisted local inequality of 2609.33043 be replaced by Arb-certified computations, ideally checked inside Lean?

**What is known.** Knausgard describes the axioms as kernel-unchecked ([arXiv:2610.08965](https://arxiv.org/abs/2610.08965), abstract (API)). AF26's Lean proof has no such axioms by its own account. Formal verification checks the proof, not the fidelity of the statement, as the Gauss and AlphaProof Nexus experiences show ([arXiv:2605.22763](https://arxiv.org/abs/2605.22763); [Lean Zulip](https://leanprover-community.github.io/archive/stream/219941-Machine-Learning-for-Theorem-Proving/topic/Math.2C.20Inc.2C.20and.20Gauss.20discussion.html)).

**What would be new.** An independent, certified check of the current zeta record, and the same infrastructure Lead 1 needs for its family version. It is a verification contribution, not a new theorem.

**Feasibility and risk.** Feasibility is high if the search is a finite interval-arithmetic check. It is unknown until the paper is read, because a combinatorial search over 7-8-zero configurations can be large. The risks are that Knausgard certifies it himself first, and that the search is too large for in-kernel checking. An external Arb certificate plus a Lean statement of exactly what was checked is the realistic floor.

**First step.** From 2610.08965, extract the precise mathematical statement behind each axiom and the size of the search. Reproduce one axiom in Arb before deciding the scope.

### Lead 4: composite fixed moduli at polylogarithmic height

**Question.** For composite q → ∞ (squarefree first), at T = (log q)^{2+ε}, is a positive proportion, ideally C_MT, of the zeros of the family of primitive characters mod q simple and on the line?

**What is known.** Hua-Yang's theorems take "q tend to infinity through odd primes" ([arXiv:2608.16034](https://arxiv.org/abs/2608.16034), [arXiv:2609.27808](https://arxiv.org/abs/2609.27808)). Dickinson covers every q but only at T ≫ q^ε, with 38.2% ([arXiv:2211.06264](https://arxiv.org/abs/2211.06264), abstract (API)). The conductor averages of Johns and D'Souza include composite conductors but average over them. The repository has a numerical Möbius-collapse experiment (`dirichlet_composite.py`) and a deliberate composite spec `sorry` in `FamilyTheorem.lean` (WORKLOG). Note that an earlier composite-q aside in our draft was found false (WORKLOG, line 4074).

**What would be new.** The first unconditional simple-zero proportion at polylogarithmic height for a fixed composite modulus.

**Feasibility and risk.** Orthogonality holds for every q, so the open issues are imprimitive characters (via the Möbius collapse) and congruence classes mn ≡ ±1 mod q, which have more solutions when q has many prime factors. Our inference is that the bandwidth then depends on how the primitive family size compares with q, so the constant may fall below C_MT for very smooth q. The risk is that this is a routine extension Hua-Yang can state in a remark, so it is valuable only if done quickly and cleanly, and with explicit dependence on ω(q).

**First step.** Write the diagonal and off-diagonal counts for squarefree q with k prime factors, and check them against `dirichlet_composite.py` at q = 45 and q = 105. Then send the derivation for hostile review before any claim.

### Lead 5: simplicity at the microscopic scale

**Question.** Unconditionally, for a positive proportion of χ mod a prime q, is the lowest zero above the real axis simple and on the line? More generally, in a window that holds K zeros on average, what proportion is simple?

**What is known.** Hua-Yang's floor is T ≥ (loglog q)^{1+η}/log q, so the window still holds a slowly growing number of zeros ([arXiv:2608.16034](https://arxiv.org/abs/2608.16034)). Hiary-Zhao put the lowest family zero below 1075 · 2π/log q unconditionally ([arXiv:2512.14907](https://arxiv.org/abs/2512.14907), [API]). Under GRH, Sono reports 93.22% of low-lying zeros simple "in a proper sense" (Cambridge record, exact statement **UNVERIFIED**), and Zhao improves Hughes-Rudnick's small-first-zero proportion ([arXiv:2503.15832](https://arxiv.org/abs/2503.15832)). The one unconditional attempt at low-lying zeros on the line mod a prime (Ji, arXiv:2605.09282) is withdrawn [REPO].

**What would be new.** An unconditional simplicity statement at the scale of the mean spacing, together with a K-dependent proportion. No such statement was found.

**Feasibility and risk.** Feasibility is low. At bounded K, the o(1) losses in Montgomery's argument become O(1/K) losses (our inference), and zero-density deletion has to work at that scale. If the K-dependence comes out explicit, the result is still useful even if the proportion at K = 1 is poor. The EV is high because this is exactly the regime where an explicit-rate approach is distinctive.

**First step.** After reading Hiary-Zhao, write the window-(T, 2T] accounting with T = K · 2π/log q and identify which error term first stops being o(1). That one-page computation decides whether the lead is alive.

### Lead 6: the q-aspect layer in Lean

**Question.** Can we formalize the multiplicative large sieve (and its exact single-modulus case Σ_χ |Σ a_n χ(n)|² = φ(q) Σ_a |Σ_{n≡a} a_n|²), and a q-uniform explicit formula, for Mathlib or PNT+?

**What is known.** Mathlib's L-function layer exists ([arXiv:2503.00959](https://arxiv.org/abs/2503.00959)). No Lean large sieve was found, but PNT+ and IEANTN were not checked. Our Lean project already proves character orthogonality (full, pair and parity). The Mathlib PR we prepared turned out to be already upstream (`mathlib-pr/README.md`), which is a direct lesson about duplication risk.

**What would be new.** Community infrastructure. It also feeds Bombieri-Vinogradov, which may be the missing layer under BGP246. It would be a modest research contribution but a real one.

**Feasibility and risk.** Feasibility is high, because the content is discrete and finite, and an AI-assisted Lean workflow suits it. The risk is duplication.

**First step.** Read the PNT+ blueprint and `teorth/IEANTN` for large-sieve nodes and ask on the PNT+ Zulip stream before writing any code.

### Lead 7: GL(2) without harmonic weights

**Question.** For weight-2 newforms of prime level N with the natural (unweighted) count, is a proportion C_MT of zeros at T = (log N)^A simple and on the line?

**What is known.** Fabbian's Petersson-weighted 0.6725 / 0.8362 explicitly gives no unweighted proportion ([zenodo 23025218](https://zenodo.org/records/23025218), record page, not assessed, AI status unknown). Removing harmonic weights through an L(1, sym² f) expansion is standard in one-level density (ILS-type, [BG]).

**What would be new.** The first unweighted GL(2) level-aspect simple-zero proportion. The weight aspect and Maass forms are also empty cells (notes, "not found").

**Feasibility and risk.** Feasibility is low to medium. The work needs the Petersson and Kuznetsov machinery, which is outside our current toolbox. The weight-removal step may also cost bandwidth, and so cost the constant. Fabbian can extend first.

**First step.** Read Fabbian. Decide whether it is correct and whether its Petersson step leaves room for weight removal at polylogarithmic height.

### Lead 8: the symplectic fallback

**Question.** For quadratic characters χ_d with |d| ≤ D, is a positive proportion of zeros at T = (log D)^{2+ε} distinct, or simple and on the line, unconditionally?

**What is known.** No unconditional on-line or simple proportion was found for number-field quadratic families at any height (simple-zeros notes, Q3; low-lying notes, Q1). The repository's own scoping (`symplectic/PRIME-SIDE.md`, candidate, unverified) concludes that the machine does not avoid the asymptotic-large-sieve wall. It identifies an assemblable fallback of ≥ 5/12 − ε distinct zeros at λ = 1/2 − ε.

**What would be new.** The first window statement of any kind in the number-field symplectic family.

**Feasibility and risk.** Feasibility is low. The fallback is single-pass scoping. The repository's start condition (Paper 1 on arXiv with an expert reader) is not met. The EV is high because the cell is empty and the result would be first-in-family.

**First step.** None now, beyond a hostile Fable pass on PRIME-SIDE §5-6 when the start condition is met.

### Lead 9: the function-field statement

**Question.** For χ mod a prime polynomial P over F_q[t], with q fixed and deg P → ∞, what is the family-averaged simple-zero proportion, and how does the height parameter collapse?

**What is known.** Recent function-field work is on moments and non-vanishing ([arXiv:2609.11855](https://arxiv.org/abs/2609.11855)). The analogue of the Hughes-Rudnick family has 1- and 2-level statistics ([arXiv:1404.2435](https://arxiv.org/abs/1404.2435); authors UNVERIFIED). A search summary claims Montgomery-type simple-zero proportions for fixed-q families ([arXiv:2211.00076](https://arxiv.org/abs/2211.00076), **UNVERIFIED**). Our `experiment-function-field/FF-WALL.md` is candidate work.

**What would be new.** Possibly nothing: since RH is Weil's theorem there, Montgomery's argument applies directly to the 2-level data.

**Feasibility and risk.** Feasibility is high but the novelty is doubtful. At best this is an expository remark.

**First step.** Read 2211.00076 and 1404.2435. If either already derives the simple-zero proportion, drop the lead.

### Directions that are not leads

Raising the conductor-averaged constants past bandwidth 2 with DPR's dispersion is the lane where Johns and D'Souza already lead. The technique (Kloosterman sums, Deshouillers-Iwaniec) is far from our toolbox, and Part II was overtaken there twice. Turning D'Souza's 0.9059 into an unconditional statement by checking that his hypotheses (J) and (M) are published theorems would be D'Souza's result, not ours. Bandwidth beyond 1 at a fixed prime modulus is the de-averaging problem that DPR call "a difficult open problem". Nguyen's Artin result ([arXiv:2611.20347](https://arxiv.org/abs/2611.20347)) is conditional on PCC and further conjectures and suggests no unconditional family target. Extending Platt's GRH verification is computationally heavy and does not reach the q₀ range that matters.

## Conclusion

The field has turned over since August. The constant 0.6725 that defines our family result was a frontier in mid-August, and by November it was a baseline that the zeta literature had passed. Novelty in this area now comes from carrying the newest inequality into a family before the incumbents do, from effectivity, which no 2026 paper attempts, and from certification, which the AI-era papers openly leave undone. The method itself, rank-trace plus Gevrey compression, no longer makes a result new. Leads 1-3 share the same first move: read Knausgard's two papers and Hiary-Zhao in full. One week of source-reading therefore decides three of the top-ranked leads, and if those reads turn up obstacles, the composite-modulus lead remains as a cheaper fallback.

The structural lesson is that every gain beyond C_MT in Dirichlet families has so far come from averaging over moduli, and every attempt to work at a single modulus meets the de-averaging wall. For a prime-modulus team the realistic gains are therefore at bandwidth 1: sharper inequalities, explicit constants, smaller windows and other moduli. More bandwidth at a single modulus is not realistic. Because most of the competing results are unrefereed and several are AI-produced, any claim to beat or match them should be phrased against the stated preprint and its version, and should be accompanied by our own certificates. A cross-check of others' records is itself a contribution that the field currently lacks.
