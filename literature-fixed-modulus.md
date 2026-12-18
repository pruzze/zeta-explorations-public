# Literature check: is the "first nontrivial simple-and-on-line proportion for a fixed modulus" claim safe?

**Date of search:** 2026-08-15
**Method:** adversarial web/arXiv search, primary sources read (PDF text extracted) where the verdict turned on the exact hypotheses.

**Claim under test.** For every sufficiently large fixed prime `q`, at least `2/3 − o(1)` of the zeros in the window `(T, 2T]`, `T ≍ (log q)^{2+ε}`, averaged over the `q−2` non-principal `χ mod q`, are simple and on the critical line — and this is *the first nontrivial simple-and-on-line proportion in the fixed-modulus category*, the stated reason being that established Levinson-type results (CIS, Sono) **require** conductor averaging.

**Headline result of the search: the stated reason is false, and the claim as worded is falsified.** Conductor averaging is *not* required for a fixed-modulus simple-and-on-line proportion. Two independent lines of work already deliver one. What is genuinely new is the **window**, not the category.

---

## The decisive discriminator: height of the window

Every prior fixed-modulus result lives at a height `T` that is at least a **fixed power of `q`** (or worse). The project's window is **polylogarithmic in `q`**. Writing the constraint each paper imposes:

| Work | Constraint on `T` vs `q` | `T` at least |
| --- | --- | --- |
| Hilano 1976/78 | `T → ∞`, `χ` fixed | unbounded in `q` |
| Bauer 2000 | `q = o(log T)` | `exp(c·q)` — exponential in `q` |
| Wu 2018/2019 | `log q = o(log T)`, i.e. `q ≤ T^{o(1)}` | `q^{1/o(1)}` — faster than any power of `q` |
| Dickinson 2022/2024 | `T ≫ q^ε`, `log q ≪ log T` | `q^ε` — a power of `q` |
| **This project** | `T ≍ (log q)^{2+ε}` | **polylog in `q`** |

`(log q)^{2+ε}` is *exponentially smaller* than `q^ε`. So no prior fixed-modulus theorem says anything whatsoever in the project's window. That — and only that — is the defensible novelty.

Note the symmetry worth stressing in the paper: the fixed-modulus results all demand `log q = o(log T)` (or worse), while the conductor-averaged results (CIS, Sono) live at `T ≍ (log Q)^{O(1)}`, i.e. `log T = O(log log Q)`. **These two hypothesis classes are mutually exclusive.** The project sits in the second window with the first window's family — which is precisely the uncovered corner.

---

## Master comparison table (drop-in for the paper)

| Work | Family | Aspect | Window | On-line | Simple & on-line |
| --- | --- | --- | --- | --- | --- |
| Hilano 1976/78 | single fixed `χ` | t | `0<γ<T`, `T→∞` | ≈1/3 (Levinson) | — |
| Bauer 2000 | single fixed `χ`, `q = o(log T)` | t | `0<t<T`, `T→∞` | 0.365815 | **0.356269** |
| Wu 2018/19 (Math. Z. 293) | single fixed `χ`, `log q = o(log T)` | t | `\|t\|≤T`, `T→∞` | 0.4172 | **0.4074** |
| Qin–Wu 2022 | single fixed `χ` | t | `T→∞` | — | (0.6679 *distinct*) |
| **Dickinson 2022/24 (Mathematika 70)** | **avg over `χ*` mod a FIXED `q`** | **q & t, uniform** | **`T ≫ q^ε`, `log q ≪ log T`** | — | **0.382** |
| CIS 2013 (Crelle 681) | avg over `χ*` mod `q` **and** `q ≍ Q` | q | `(log Q)⁶ ≤ T ≤ (log Q)^A` | 0.5865 | 0.56 (14/25) |
| Wu 2016 (QJM 67) | same CIS family | q | `(log Q)⁶ ≤ T ≤ (log Q)^A` | — | 0.60261 *simple in strip*; 0.8013 distinct |
| Sono 2021/24 | same CIS family | q | `(log Q)² ≤ T ≤ (log Q)^A` | 0.6107 | 0.6044 |
| CLLR 2014 (QJM 65) | primitive `χ` mod `q`, `q ~ Q` avg | q | — | **GRH assumed** | 11/12 ≈ 0.917 *simple* (GRH) |
| Hughes–Rudnick 2003 (QJM 54) | **avg over the `q−2` `χ ≠ χ₀` mod a FIXED prime `q`** | q | low-lying, scale `1/log q` | — (density only) | — (multiplicity never treated) |
| Ji 2026 (**withdrawn**) | fixed prime `P`, avg over `χ mod P` | q | `T ∈ [a₁/√log P, 1]` | count only, not a proportion | — |
| **This project** | **avg over `χ ≠ χ₀` mod a FIXED prime `q`** | **q** | **`T ≍ (log q)^{2+ε}`, window `(T,2T]`** | **2/3** | **2/3** (5/6 distinct) |

The two rows that matter: **Dickinson** owns the fixed-modulus family but only at `T ≥ q^ε`; **Sono** owns the polylog window but only with a conductor average. The project's cell — fixed modulus **and** polylog window — is the one nobody has occupied (the sole attempt, Ji, was retracted).

---

## Category (c): genuinely fixed-modulus, on-line / simple-on-line proportions — THE FALSIFIERS

### 1. George Dickinson, "Zeros of Dirichlet L-functions near the critical line" — **FALSIFIES**

- arXiv:2211.06264 (11 Nov 2022); published *Mathematika* **70** (2024), e12239.
- **Family:** primitive characters mod a **single modulus `q`**, normalised by `φ*(q)`. He states this explicitly, in contrast to CIS: *"our result is uniform in q and t, and does not require averaging over q ≤ Q."*
- **Statistic — and this is the killer — it is SIMPLE-and-on-line.** `N₀(T,χ)` is defined verbatim as the number of zeros *"that are simple with β = 1/2"*. In §4 he confirms the mechanism: *"restricting Q(x) to be a linear polynomial restricts N₀(T,q) to only counting simple zeros"*, and *"We shall stipulate that Q is a linear polynomial, in order to determine a lower bound on the proportion of simple zeros on the critical line."*
- **Result (Corollary 1.1):** `lim inf_{qT→∞} N₀(T,q)/N(T,q) ≥ 0.382`, with `N(T,q)`, `N₀(T,q)` the `φ*(q)`-averages over primitive `χ mod q`.
- **Window:** zeros with `0 < γ < T`, subject to Theorem 1.2/1.3's hypothesis `T ≫ q^ε`, and the corollary's own gloss: *"at least 38.2% of zeros up to a large height T … as we vary q such that `log(q) ≪ log(T)`."* With `q` fixed and `T → ∞` this is satisfied, so **the result does apply to a fixed modulus**.
- **Verdict: FALSIFIES the claim as worded.** A fixed-modulus, character-averaged, *simple-and-on-the-critical-line* proportion of 38.2% exists, unconditionally, with no conductor averaging. It does **not** touch the project's window (`T ≥ q^ε` vs `T ≍ (log q)^{2+ε}`), and 38.2% < 2/3.

### 2. Xiaosheng Wu, "The twisted mean square and critical zeros of Dirichlet L-functions" — **FALSIFIES (a fortiori)**

- arXiv:1802.09704 (27 Feb 2018); *Math. Z.* **293** (2019), 825–865.
- **Family:** *every individual* Dirichlet L-function — a single fixed `χ`, no averaging of any kind.
- **Result (Theorem 1.2):** *"for any Dirichlet character χ, κ(χ) > .4172 and κ*(χ) > .4074"* — more than **41.72%** of zeros on the critical line, more than **40.74%** simple and on the critical line (sharper values in §6.1: `.417293`, `.40751`). Mollifier length `y = T^θ`, `θ < 4/7`.
- **Window:** t-aspect, `|t| ≤ T` for sufficiently large `T`. The standing hypothesis is **`log q = o(log T)`**, i.e. `q ≤ T^{o(1)}` — so `T` must grow faster than any fixed power of `q`.
- **Verdict: FALSIFIES the claim as worded, and in the strongest form.** Because it holds for *every* `χ`, it holds for every `χ mod q` separately, so the average over the `q−2` non-principal `χ mod q` trivially inherits ≥ 40.74% simple-and-on-line — for any fixed `q`, with no averaging needed at all. Again: t-aspect only, silent in the project's window.

### 3. Peter J. Bauer, "Zeros of Dirichlet L-series on the critical line" — **FALSIFIES (historically first)**

- *Acta Arithmetica* **XCIII**.1 (2000), 37–52. Full text: http://matwbn.icm.edu.pl/ksiazki/aa/aa93/aa9313.pdf
- **Family:** any single Dirichlet character `χ`. Corollary 1: *"For any Dirichlet character χ, α(χ) > 0.365815 and α_s(χ) > 0.356269"*, where `α_s` is defined via `N_{0,s}(T,χ) = #{s : L(s,χ)=0, L'(s,χ)≠0, σ=1/2, 0<t<T}` — i.e. explicitly **simple and on the line**, 35.6%.
- **Window:** `lim inf_{T→∞}`; the underlying mean-value Theorem 1 requires `1 ≤ q = o(log T)`, i.e. `T` **exponentially large** in `q`.
- Also gives derivative analogues (`α_s^{(1)} > 0.7878`, etc.) and multiplicity/distinct-zero corollaries.
- **Verdict: FALSIFIES the claim as worded.** This is the earliest fixed-modulus simple-and-on-line proportion located. Requires an even higher window than Dickinson.

### 3b. T. Hilano — the 1970s predecessor

- *"On the distribution of zeros of Dirichlet's L-function on the line σ = 1/2"*, Proc. Japan Acad. **52** (1976), 537–540; **(II)**, Tokyo J. Math. **1** (1978), 285–304.
- Bauer's characterisation, verbatim: *"In [16] and [17], Hilano showed that Levinson's original result is also valid for Dirichlet L-series."* So: Levinson's ≈1/3 on the critical line, **single fixed L-series, t-aspect**.
- **Verdict: FALSIFIES the on-line half of the claim, and dates a fixed-modulus critical-line proportion to 1976.** Whether Hilano's version carries the simple-zero refinement was not established; Bauer's and Wu's do.

---

## Category (b): conductor-averaged families — known, do NOT falsify

### 4. Conrey–Iwaniec–Soundararajan, "Critical zeros of Dirichlet L-functions"
- arXiv:1105.1177; *J. reine angew. Math.* (Crelle) **681** (2013), 175–198.
- **Family:** `N*(T,Q) = Σ_q Ψ(q/Q)/φ(q) · Σ*_{χ mod q} N(T,χ)` — averaged over primitive `χ` **and** over moduli `q ≍ Q`, `Ψ` smooth compactly supported. Asymptotic large sieve, mollifier length `q^{1−ε}`.
- **Window:** Theorem 1 holds for **`(log Q)⁶ ≤ T ≤ (log Q)^A`**. They state outright: *"There are two aspects when counting the zeros of L(s,χ); the t-aspect and the q-aspect, however we shall focus only on the latter."*
- **Result:** `N′₀(T,Q) ≥ (14/25) N*(T,Q)` = 56% simple-and-on-line; 58.65% with the optimised mollifier. Also GL2 twists ≥ 7/20, GL3 twists ≥ 1/200.
- **Verdict: adjacent / does not falsify.** Correctly characterised in the draft as conductor-averaged.

### 5. Keiju Sono, "Zeros of Dirichlet L-functions on the critical line"
- arXiv:2105.07422 (v3, 12 Jun 2024).
- Feng's mollifier + the CIS shifted mean square; **averaged over even primitive characters and over conductors**. ≥61.07% on the line, ≥**60.44%** simple and on the line. Current record for the q-aspect family.
- **Window:** `(log Q)² ≤ T ≤ (log Q)^A`, `A > 2` — *the same polylog T-class as the project*, but with the conductor average.
- **Verdict: does not falsify** (conductor-averaged), but it is the **closest comparison** and the draft's existing framing of it is accurate. Note: Sono already occupies the project's *window*; the project's novelty is removing the *conductor average* in that window.

### 5b. Xiaosheng Wu, "Distinct zeros and simple zeros for the family of Dirichlet L-functions"
- arXiv:1206.1679; *Q. J. Math.* **67** (2016), 757–779.
- Same CIS family and window `(log Q)⁶ ≤ T ≤ (log Q)^A`: `N_d ≥ 0.8013 N`, `N_s ≥ 0.60261 N` (under GRH: 0.83216, 0.66433).
- **Important caveat, relevant to the project's 5/6 distinct-zero claim:** here `N_s` counts simple zeros **anywhere in the critical strip**, not restricted to `σ = 1/2`. So 60.261% is *simple*, not *simple-and-on-line*, and is not directly comparable to CIS's 58.65%. The **0.8013 distinct** figure is the honest comparison point for the project's `5/6 ≈ 0.8333` distinct-zero bound — conductor-averaged, same window.
- **Verdict: does not falsify; but it is the nearest rival to the 5/6 distinct claim and must be cited alongside it.**

### 5c. Xin Qin & Xiaosheng Wu, "Proportion of distinct zeros of a Dirichlet L-series"
- *Acta Math. Sci.* **42** (2022), 2367–2376.
- **Single fixed χ**, t-aspect: every Dirichlet L-function has more than **66.7934%** distinct zeros (improving Bauer's 61.347%).
- **Verdict: adjacent.** Fixed-modulus distinct-zero proportions already exist in the t-aspect; cite next to the 5/6 claim.

### 6. Chandee–Lee–Liu–Radziwiłł, "Simple zeros of primitive Dirichlet L-functions and the asymptotic large sieve"
- arXiv:1211.6725; *Q. J. Math.* **65** (2014), 63–87.
- **Proportion of simple zeros ≥ 11/12 ≈ 91.7% — but GRH is assumed throughout**, and the family is primitive `χ` mod `q` with `q ~ Q` averaged (weight `W(q/Q)/φ(q)`, Mellin weight `|Φ̂(iγ)|²`). Asymptotic large sieve; improves Özlük's ≤86%. Also gives the q-analogue of pair correlation `F(α)` for `|α| < 2`.
- **Verdict: does not falsify.** Conditional on GRH — so "on the line" is an assumption, not a conclusion, and "simple" is a multiplicity statement about zeros already known to be on the line — *and* conductor-averaged.

---

## Category (a)/adjacent: nearest miss in the low-lying window

### 7. XinHang Ji, "Low-Lying Zeros on the Critical Line for Families of Dirichlet L-Functions" — **WITHDRAWN**

- arXiv:2605.09282. v1 10 May 2026, v2 17 May, v3 29 May, **v4 5 June 2026 — withdrawn, "a serious error in Chapter 4."**
- **This is the only prior work found that targets the same regime**: fixed large prime `P`, sum over `χ mod P`, low-lying zeros on the critical line in *extremely* short intervals. Explicitly motivated by the fact that *"Levinson's method fails when dealing with the distribution of low-lying zeros for families of L-functions"* — which independently corroborates the project's framing of the obstruction. Claims a high-dimensional Mellin-transform framework to get past Levinson/Selberg mollifier limits.
- **Claimed result:** for `T ∈ [a₁/√log P, 1]`, `Σ_{χ mod P} N₀(T,χ) ≫ T² P √log P`.
- **Why it would not falsify even if correct:** (i) withdrawn as erroneous; (ii) it is a *lower bound on a count*, not a proportion — the total zero count in that window is `≍ T·P·log P`, so `T² P √log P` is a vanishing fraction, not a positive proportion; (iii) it says nothing about **simple** zeros; (iv) its window `T ≤ 1` is far below `(log q)^{2+ε}`.
- **Verdict: adjacent, does not falsify — but cite it.** It is the strongest evidence that this regime is actively contested, and a referee will know about it. Worth a footnote: a 2026 attempt at the same regime was retracted.

### 8. Swapnil Ray, "Levinson's theorem and its generalization for Dirichlet L-functions"
- arXiv:2511.06109 (8 Nov 2025, rev. 15 Jun 2026). Expository report reproving Levinson (via Young's argument) and Wu's ≥2/5 on-line and simple-on-line for Dirichlet L-functions.
- **Verdict: irrelevant (survey), but a convenient secondary citation for Wu's result.**

---

## Adjacent statistic: nonvanishing at the central point for fixed modulus

This block is large, is genuinely fixed-modulus, and will be the first thing a referee asks about — so it must be cited and explicitly distinguished. It concerns the order of vanishing at the **single point** `s = 1/2`, not a proportion of zeros in a window.

### Fixed modulus `q`, average over `χ mod q` — all unconditional, all mollifier method

| Work | Family | Proportion |
| --- | --- | --- |
| Balasubramanian–Murty, *Ann. Sci. ÉNS* **25** (1992) 567–615 | primitive `χ` mod prime `q` | first positive proportion |
| Iwaniec–Sarnak, *Number Theory in Progress* II (de Gruyter 1999) 941–952 | primitive `χ` mod **general `q`** | **1/3 − ε** |
| Michel–VanderKam | general `q` | 1/3 |
| Bui, arXiv:1006.0930, *IJNT* **8** (2012) 1855–1881 | primitive `χ` mod **general `q`** | **0.3411** |
| Khan–Ngo, arXiv:1512.04030, *ANT* **10** (2016) 2081–2091 | primitive `χ` mod **prime `p`** | **3/8** |
| Khan–Milićević–Ngo II, arXiv:1911.10268, *Math. Z.* **300** (2022) 1603–1613 | primitive `χ` mod **prime `p`** | **5/13 − ε** |
| Leung, arXiv:2410.01713, *Ramanujan J.* | square-free **smooth** conductor | 35.9% |
| Qin–Wu, arXiv:2504.11916 (2025) | primitive `χ` mod **general `q`** | **7/19 − ε ≈ 0.3684** (record, general `q`) |

**Correction to a common mis-citation:** the **5/13** figure is for **prime** modulus (KMN *II*), not prime power. The **prime-power** result is the earlier **Khan–Milićević–Ngo, "Non-vanishing of Dirichlet L-functions in Galois orbits", arXiv:1507.00111, *IMRN* 2016:22, 6955–6978**, whose proportion is **1/3** — but achieved *within every Galois orbit* (every order class) for `q = p^k`, a strictly stronger statement in a different direction. Its constants are **ineffective** (p-adic Roth). Follow-up: Bui–Florea–Ngo, arXiv:2507.06609 (2025), simultaneous nonvanishing in orbits, **under GRH**.

**Conditional variants (fixed prime `q`):** Bui–Pratt–Zaharescu, arXiv:2012.04392, *Math. Ann.* — **1/2 − ε** assuming an exceptional character; improved to **1 − ε** (almost all) by Čech–Matomäki, arXiv:2303.05277, *Math. Ann.* 2023.

**Under GRH a fixed modulus gives ≥ 50%** (Balasubramanian–Murty; Sica, McGill thesis 1998; Miller–Takloo-Bighash Ex. 18.2.8), via one-level density with `supp φ̂ ⊆ [−2,2]` plus Fejér-kernel positivity. **Nobody has beaten 50% for a genuinely fixed `q`.**

⚠️ **Do not cite Pratt's 50.073% uncritically.** Pratt, arXiv:1804.01445, *ANT* **13** (2019) 227–249, is conductor-averaged *and* the v2 abstract (17 Sep 2024) now reads: *"The author has been made aware of an error in this work. It seems the error can be fixed, by using a different argument, and the author will present a correction in due course."*

### One-level density for the fixed-prime-modulus family — the project's own family

- **Hughes–Rudnick**, arXiv:math/0208230, *Q. J. Math.* **54** (2003) 309–333. Family verbatim: *"Let q be an odd prime and χ a Dirichlet character modulo q"*, averaged over *"all the q−2 non-trivial characters modulo the prime q"* — **exactly the project's family, including the `q−2` normalisation.** Unconditional: Thm 3.1 (1-level density, `supp f̂ ⊆ [−2,2]`), Thm 4.1 (variance, `[−1,1]`), Thm 5.1 (`m`-th moment Gaussian for `m < 2/α`). They note: *"we don't assume the Generalised Riemann Hypothesis (GRH) since we allow the γ_{χ,j} to be complex."*
  **What they do NOT prove:** (a) no nonvanishing theorem; (b) **nothing about simple zeros** — multiplicity is never mentioned; (c) nothing about zeros being on the line. **Every** §9 conclusion (small first zeros; Thms 9.1/9.3, Cor 9.2) *assumes* GRH, and the proof says why: *"By the assumption of GRH all the x_{χ,j} are real, and so we may conclude that..."*
  **Verdict: ADJACENT, and the single most important citation for the family.** Cite as the predecessor that set up this exact family, and state plainly that it yields distributional/density statistics, never a critical-line or simplicity proportion.
- **Sugiyama–Suriajaya**, arXiv:2201.00326, *Res. Number Theory* **8** (2022), art. 55. Fixed **prime** `q → ∞`, `ℱ_q` = all non-principal `χ mod q`, **unconditional** (GRH not assumed; `γ` need not be real). One-level density weighted by `|L(1/2,χ)|²`, `supp φ̂ ⊂ [−1/3,1/3]`; density becomes `1 − sin²(πx)/(πx)²`, verifying Fazzari's conjecture. **Verdict: adjacent; same family, different statistic. Cite it.**
- **No unconditional extension of the support past 2 exists for a single fixed modulus.** Every extension buys its support from the conductor average — Drappeau–Pratt–Radziwiłł (arXiv:2002.11968, *ANT* **17** (2023) 805–830) reach `2 + 50/1093` unconditionally but say outright: *"This extra averaging over q … play[s] an important role in our arguments"*; Chandee–Lee (arXiv:1706.02848, *Adv. Math.*) reach support 4 but **assume GRH** and average over `q ~ Q` plus a short `t`-average. Chandee–Lee explicitly acknowledge the fixed-modulus baseline: *"previously, Hughes and Rudnick derived the same result … when n = 1 and averaging only over primitive characters of a fixed prime modulus."*
- Also conductor-averaged, for contrast: Fiorilli–Miller (arXiv:1111.3896, *ANT* **9** (2015) 13–52), Basak (arXiv:2409.12474), Cho–Park (*JNT* 2020).

### Why none of this can be turned into an on-the-line proportion

Worth stating in the paper — it is the cleanest justification of the project's novelty:

1. **Mollifier nonvanishing says nothing about zero location.** "`L(1/2,χ) ≠ 0` for ≥ 5/13 of `χ`" asserts the *absence* of a zero at one point that is on the line by construction. It constrains none of the other zeros.
2. **One-level density cannot localise zeros without GRH.** The explicit formula `(1/(q−2)) Σ_χ Σ_j f(x_{χ,j}) = ∫f + O(1/log q)` is unconditional, but if RH fails for some `L(s,χ)` then `x_{χ,j}` is **complex**, and `f` — entire of exponential type by Paley–Wiener, `|f(u+iv)| ≍ e^{2πα|v|}` — contributes terms that are neither nonnegative nor bounded. The Fejér step `(proportion vanishing) ≤ ∫f / f(0)` needs every `x_{χ,j}` real for dropping the non-central zeros to be legitimate. That *is* GRH. Symmetrising over `χ ↔ χ̄` gives `2 Re f(x)`, still not sign-definite.
3. **Levinson's method needs vertical extent.** It counts zeros of a mollified function by the argument principle over a **rectangle**, so it requires a genuine range `T ≤ γ ≤ 2T`. At a fixed `q` looking only at `O(1)` low-lying zeros per `L`-function there is nothing to integrate over — which is why no "56% on the line" analogue exists for low-lying zeros in *any* family, and why the project's window `T ≍ (log q)^{2+ε}` (which does have vertical extent: `≍ (log q)^{3+ε}` zeros per character) is the right place to look.

**Verdict for the whole block: ADJACENT.** Cite to pre-empt "hasn't this been done?", but distinguish sharply: central-point nonvanishing ≠ proportion of zeros in a window that are simple and on the line.

---

## OVERALL VERDICT

### **CLAIM FALSIFIED — by Dickinson (arXiv:2211.06264, Mathematika 70 (2024) e12239), and independently by Wu (arXiv:1802.09704, Math. Z. 293 (2019)) and Bauer (Acta Arith. 93 (2000)).**

Specifically falsified:

1. **The stated reason is wrong.** "The asymptotic large sieve machinery requires conductor averaging" is true of CIS/Sono, but it does not follow that *no* method reaches a fixed modulus. Dickinson reaches a fixed modulus with a twisted second moment uniform in `q` and `t`, and says so in as many words.
2. **"First simple-and-on-line proportion for a fixed modulus" is false.** Dickinson 38.2% (character-averaged, fixed `q`), Wu 40.74% (every individual `χ`), Bauer 35.6% (every individual `χ`) are all unconditional, all simple-and-on-line, none conductor-averaged; Hilano's on-line version dates to 1976. The Wu/Bauer results make the fixed-modulus *character average* trivial to obtain — averaging a bound that holds for each `χ` costs nothing.
3. **The 5/6 distinct-zero claim needs the same treatment.** Qin–Wu 2022 give 66.79% distinct for every individual `χ` (t-aspect), and Wu 2016 gives 80.13% distinct for the conductor-averaged family in the `(log Q)⁶ ≤ T ≤ (log Q)^A` window. `5/6 ≈ 83.33%` is only modestly above the latter, so the distinct-zero claim should be presented with both figures visible.

### What survives, and how to reword

The novelty is real but is **the window**, not the category. A defensible formulation:

> For a fixed modulus `q`, unconditional Levinson-type results do give positive proportions of simple critical zeros — 35.6% (Bauer 2000) and 40.74% (Wu 2019) for each individual `χ`, and 38.2% on average over primitive `χ mod q` (Dickinson 2024) — but all of them require `log q = o(log T)`, i.e. a height `T` growing faster than any fixed power of `q`. In the low-lying range `T ≍ (log q)^{2+ε}` these methods are silent; Levinson's method degenerates for low-lying zeros of a family. In that range the only comparable results (CIS 56–58.65%, Sono 60.44%) average over conductors. To our knowledge Theorem* is the first positive proportion of simple critical zeros for a **single fixed modulus in a polylogarithmic-height window**.

Mandatory additions to the bibliography and comparison table: **Hilano 1976/78, Bauer 2000, Wu 2016 (QJM), Wu 2018/2019 (Math. Z.), Qin–Wu 2022, Dickinson 2022/2024, Hughes–Rudnick 2003, Chandee–Lee–Liu–Radziwiłł 2014**, plus a footnote on the withdrawn **Ji 2026** preprint.

Also drop or heavily qualify the draft's former sentence *"Inom den fixa-modul-familjen är andelen 2/3"* ["within the fixed-modulus family the proportion is 2/3" — since re-scoped, 15/8] if it is meant to imply priority: within the fixed-modulus family the pre-existing figure is 38.2–40.74%, at a different height. The honest contrast is `T ≍ (log q)^{2+ε}` vs `T ≥ q^ε`, and the comparison table above should appear in the paper.

### Methods checked and found silent in the target window

- **Selberg's mollified-`|η|²` method.** Works for Dirichlet L-functions and gives an (unspecified, small) positive proportion, but only in the t-aspect; no version uniform in `q` down to `T ≍ (log q)^{2+ε}` was found. Recent Selberg-method activity is on *linear combinations* of L-functions (arXiv:2311.10285, arXiv:2501.00551, Doklady 2015), a different problem.
- **One-level / n-level density.** Structurally cannot certify zeros as *on the line* without GRH — the explicit formula sums over all zeros `ρ = 1/2 + iγ` with `γ` a priori complex. Yields nonvanishing at `s = 1/2`, not a window proportion.
- **Asymptotic large sieve.** Genuinely does require the conductor average, as the draft says — but it is not the only route to a fixed modulus, which is where the original argument broke down.

### Residual risk

Low but nonzero. No improvement of Dickinson to lower `T` was found (no citing work improves the 38.2% or the `T ≫ q^ε` constraint as of Aug 2026). The regime is demonstrably active, though — the Ji preprint appeared and was retracted within four weeks in mid-2026 — so the window-based claim should stay hedged with "to our knowledge".

## Addendum 19 Aug 2026 — Garunkštis–Paliulionytė RESOLVED (full text read)

The Glasnik Mat. 60 (2025) 207–227 full text was obtained via Hrčak
(bot-check passed manually by Fredrik) and read on screen, pp.
207–209. Verified: Theorem 1.1 is an unconditional pair-correlation
asymptotic for a single fixed primitive χ mod q > 1, uniform for
1 < q ≤ log T (hence requiring T ≥ e^q — height exponential in the
modulus); Theorem 1.2 gives 61.7% simple zeros for an individual
L(s,χ) as T → ∞ with 1 < q ≤ √(log T), conditional on zero-location
hypotheses (13/64 < β < 51/64 up to (qT)^{3/4} plus near-critical
confinement); Theorem 1.3 is the density-hypothesis variant. On-line
proportion not addressed. The earlier "unverified inference" status
of the article's Table-3 row is retired: the row now quotes the
theorems, and the empty-cell claim rests on sourced placements for
every row. (Their intro also cites Sono's GRH-conditional 93.22%
low-lying averaged over primitive characters — the microscopic
Katz–Sarnak sense — distinct from the Sono 2021 entry already in
the table.)
