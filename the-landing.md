# THE LANDING — who else is standing on it

**Date: 24 Aug 2026.**
**Commission:** map every work that carries the mollifier/Levinson machinery — and
now the Weil-explicit-formula + Gabor/certificate architecture — into other
L-function families or other regimes, and adjudicate which cells are genuinely
empty. Compiled from six parallel literature-research agents (primary sources
fetched: arXiv abstract pages and, for load-bearing items, full PDFs), checked
against the project's own audited files (`literature-fixed-modulus.md`,
`hua-yang-assessment.md`, `af-review.md`, Table 3 of `latex/family-theorem.tex`,
`experiment-height-axis/RH-LANDSCAPE.md`).

**Confidence labels.** VERIFIED = the primary source (paper/abstract page) was
fetched and read; PROBABLE = multiple consistent independent sources, primary not
read; UNVERIFIED = could not be confirmed — stated as such. Agent-gathered; not
hostile-Fable-verified (this is literature mapping, not new mathematics — but see
the honesty box, §5).

**The frame.** The Levinson/mollifier programme for zeta is a *staircase*:
Selberg 1942 → Levinson 1974 (~1/3) → Conrey 1989 (>2/5) → BCY/Feng →
PRZZ 2020 (~41.7% on-line) → Alpöge–Furman 2026 (>2/3 simple-and-on-line, by a
*new machine*). The AF manuscript itself computes a ceiling ≈ 0.682 for its own
certificate class (§4 below). This project and Hua–Yang moved *sideways* on the
same landing: same certificate layer, different family/regime cell, ceiling
untouched. The question answered here: who else is on the landing, and which
cells are empty.

---

## 1. Master table

Legend: κ = proportion on the critical line; κ* = simple AND on the line;
N_d = distinct. "Raised" = pushed the number up in an occupied cell;
"sideways" = same machinery, new family/regime cell; "new machine" = new method
family. Conf: V/P/U.

### 1a. Riemann zeta — the staircase proper

| Work | Reference | Regime | Result | Method | Raised/sideways | Conf |
|---|---|---|---|---|---|---|
| Selberg 1942 | Skr. Norske Vid.-Akad. Oslo I (1942) no. 10 | t-aspect | κ ≥ A > 0, A unspecified | Selberg's method (mollified moment on the line) | base of staircase | V (via Feng/AF bibliographies) |
| Levinson 1974 | Adv. Math. 13, 383–436 | t-aspect | κ ≥ 0.3420 | Levinson gen-1, θ=1/2−ε, Q=1−x | new machine + raise | V |
| Levinson 1975 | Proc. Nat. Acad. Sci. 72, 294–297 | t-aspect | κ ≥ 0.3474 | semi-optimal mollifier | raised | V |
| Heath-Brown 1979 (+ Selberg unpub.) | Bull. LMS 11, 17–18 | t-aspect | κ* ≥ 0.3474 | Levinson zeros shown simple | upgrade (same number, stronger count) | V |
| Lou–Yao 1981 | Acta Math. Sinica 24, 390–400 | t-aspect | κ ≥ 0.3484 | extra mollifier piece | raised | P |
| Conrey 1983 (I) | J. Number Theory 16, 49–74 | t-aspect | κ > 0.36581 | general P, deg-5 Q | raised | V |
| Conrey 1983 (II) | J. Number Theory 17, 71–75 | t-aspect | β_0 > 0.3485; ξ^(m): β_1…β_5 > 0.7869…0.9863 | ξ^(m) identity | raised κ*; sideways to ξ^(m) | V |
| Anderson 1983 | J. Number Theory 17, 176–182 | t-aspect | κ* ≥ 0.3532 | ζ + a₁ζ′/log T | raised (κ*) | P |
| BCHB 1985 | Crelle 357, 161–181 | (enabler) | θ → 9/17 | Vaughan + Weil/Kloosterman | length enabler | V |
| Conrey 1989 | Crelle 399, 1–26 | t-aspect | κ ≥ 0.4088, κ* ≥ 0.4013 | θ = 4/7−ε (Deshouillers–Iwaniec) | raised | V |
| Bui–Conrey–Young 2011 | Acta Arith. 150, 35–64; arXiv:1002.4127 | t-aspect | κ ≥ 0.4105, κ* ≥ 0.4058 | two-piece mollifier | raised | V |
| Feng 2012 | J. Number Theory 132, 511–542; arXiv:1003.0059 | t-aspect | κ ≥ 0.4128 (gap found; repaired by Pratt–Robles, Res. Number Theory 4 (2018), θ_F = 6/11) | Λ-convolution mollifier | raised (after repair) | V |
| PRZZ 2020 (Pratt–Robles–Zaharescu–Zeindler) | Res. Math. Sci. 7, Paper 2; arXiv:1802.10521 | t-aspect | κ ≥ 0.417293962; κ* ≥ 0.407511457 | twisted 2nd moment, ratios technique | raised — pre-2026 record | V |
| Wu 2015 | Quart. J. Math. 66, 759–771; arXiv:1206.3737 | t-aspect | N_d ≥ 0.66036 | mollifier | raised (distinct) | V |
| Montgomery 1973 | PSPM 24, 181–193 | t-aspect, **RH** | 2/3 simple | pair correlation | conditional sideways | V |
| Montgomery–Taylor 1975 | ICM Vancouver 1974, vol. 1, 379–381 | t-aspect, **RH** | 0.6725 simple | optimal window | raised (cond.) | V |
| Cheer–Goldston 1993 | Proc. AMS 118, 365–372 | t-aspect, **RH** | 0.672753 simple | pair correlation | raised (cond.) | P (digits) |
| Chirre–Gonçalves–de Laat 2020 | Adv. Math. 361, 106926; arXiv:1810.08843 | t-aspect, **RH** | 0.6792 simple | semidefinite programming; support beyond [−1,1] | raised (cond.) | V |
| CGG 1998 / Bui–Heath-Brown 2013 | Proc. LMS 76, 497–522; Bull. LMS 45, 953–961 | t-aspect, **RH(+GLH)** | 19/27 ≈ 0.7037 simple | discrete mollified ζ′(ρ) moments | raised (cond.) | V |
| BGSTB 2024 (Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh) | Acta Arith. 214, 357–376; arXiv:2306.04799 | t-aspect, narrow-box hypothesis | ≥ 61.7% simple | unconditional Montgomery pair correlation | sideways (weaker-than-RH hypothesis) | V |
| BGSTB 2025 | arXiv:2501.14545 (v2 Nov 2025) | t-aspect, narrow-box | ≥ 2/3 simple; ≥ 2/3 on-line; ≥ 1/3 both | pair correlation, first horizontal use | raised (cond.) | V |
| Goldston–Suriajaya 2026 | arXiv:2603.28104 (30 Mar 2026) | t-aspect, narrow-box | ≥ 2/3 simple-and-on-line | double sum over zeros | AF's headline, conditionally, 5 months earlier | V |
| GLSS 2025/26 (Goldston–Lee–Schettler–Suriajaya) | arXiv:2503.15449; :2507.06823 | t-aspect, **PCC (not RH)** | 100% simple + on-line | Gallagher–Mueller + horizontal multiplicity | conditional ceiling-of-programme | V |
| **Alpöge–Furman 2026** | arXiv:2608.13637 (v1 13 Aug, v2 19 Aug) | t-aspect, (T,2T], unconditional | **κ* ≥ 2/3; N_d ≥ 5/6** (MT window: 0.6725/0.8362) | Weil explicit formula, Gabor compression, rank–trace + Sylvester inertia; Lean 4; *no mollifier* | **new machine; largest jump on record** | V |

### 1b. Dirichlet L-functions (unitary family) — the project's home turf

(Full falsifier analysis in `literature-fixed-modulus.md`; rows repeated here for completeness of the landing.)

| Work | Reference | Regime | Result | Method | Raised/sideways | Conf |
|---|---|---|---|---|---|---|
| Hilano 1976/78 | Proc. Japan Acad. 52; Tokyo J. Math. 1 | single fixed χ, t-aspect | on-line ≈ 1/3 | Levinson ported | sideways (first Dirichlet port) | V (local audit) |
| Bauer 2000 | Acta Arith. 93, 37–52 | single χ, T exp. in q | κ 0.3658, κ* 0.3563 | Levinson | raised in cell | V (local audit) |
| Wu 2019 | Math. Z. 293, 825–865; arXiv:1802.09704 | every single χ, q ≤ T^{o(1)} | κ 0.4172, κ* 0.4074 | twisted mean square | raised — PRZZ-strength off ζ | V |
| Qin–Wu 2022 | Acta Math. Sci. 42, 2367–2376 | single χ, t-aspect | 0.6679 distinct | mollifier | raised (distinct) | V (local audit) |
| Garunkštis–Paliulionytė 2025 | Glasnik Mat. 60, 207–227 | single χ, T ≥ e^q, conditional | 61.7% simple | pair correlation | sideways (conditional) | V (local audit, full text read) |
| Dickinson 2024 | Mathematika 70, e12239; arXiv:2211.06264 | avg χ* mod one q, T ≫ q^ε | κ* ≥ 0.382 | twisted 2nd moment uniform in q,t | sideways (fixed-modulus average) | V |
| CIS 2013 | Crelle 681, 175–198; arXiv:1105.1177 | conductor-avg q ≍ Q, (log Q)^6 ≤ T ≤ (log Q)^A | κ* ≥ 14/25 = 0.56 (0.5865 optimised) | **Asymptotic Large Sieve** + Levinson, mollifier q^{1−ε} | sideways — opened the polylog family cell | V |
| Wu 2016 | Quart. J. Math. 67, 757–779; arXiv:1206.1679 | CIS family, same window | 0.8013 distinct; 0.6026 simple-in-strip | ALS + mollifier | raised (distinct) | V (local audit) |
| Sono 2021/24 | arXiv:2105.07422 (v3; **still unpublished**) | conductor-avg, (log Q)^2 ≤ T ≤ (log Q)^A | κ ≥ 0.6107, κ* ≥ 0.6044 | Feng mollifier over CIS | raised — polylog-window record | V |
| CLLR 2014 | Quart. J. Math. 65, 63–87; arXiv:1211.6725 | conductor-avg, **GRH** | 11/12 simple | asymptotic large sieve | conditional | V (local audit) |
| Hughes–Rudnick 2003 | Quart. J. Math. 54, 309–333 | χ ≠ χ₀ mod one prime q, microscopic | density only (no on-line, no simplicity) | one-level density | sideways (set up the exact family) | V (local audit) |
| Ji 2026 | arXiv:2605.09282 — **WITHDRAWN v4, 5 Jun 2026**; no successor as of 24 Aug | fixed prime P, T ≤ 1 | (claimed count, not proportion) | high-dim. Mellin | n/a | V |
| AF 2026, Thm B | arXiv:2608.13637 | single fixed primitive χ, t-aspect, O_q errors | 2/3 / 5/6 verbatim from ζ | certificate (6-line port) | sideways (does not reach polylog-in-q cells) | V |
| **Hua–Yang 2026** | arXiv:2608.16034 (17 Aug 2026) | χ ≠ χ₀ mod one prime q, **mesoscopic height → 0**: ((log q)^{−α}, 2(log q)^{−α}] | κ* ≥ 0.6725; 0.8363 distinct | Gabor/inertia certificate (Anthropic-manuscript layer) + Hiary–Zhao denominator | sideways — first external adopter of the certificate architecture | V (local audit, full read) |
| **This project (v2.4-draft)** | doi:10.5281/zenodo.21980224 | χ ≠ χ₀ mod one prime q, **polylog height** (log q)^{2+ε} ≤ T ≤ (log q)^A | κ* ≥ 2/3; 5/6 distinct (MT variant 0.6725/0.8363) | certificate + character orthogonality + congruence counting; Lean arm | sideways — fixed prime modulus IN the polylog window | (own work) |
| Dousselin 2025 | Forum Math. 37, 1871–1912; arXiv:2311.10285 | linear combinations of N same-modulus Dirichlet L, t-aspect | κ ≥ 2.16·10⁻⁶/(N log N) | Selberg's method made explicit | sideways (non-Euler-product) | V |
| Banks–Loftus 2026 | arXiv:2607.22930 (24 Jul 2026) | t-aspect, short windows | no L(s,χ) shares all zeros of another (unconditional) | twisted discrete moments over zeros in short windows | adjacent — technique relevant | V |

2025–26 delta, central-point nonvanishing (adjacent statistic; the project's
existing block in `literature-fixed-modulus.md` stands): Qin–Wu arXiv:2504.11916
(7/19, general q — still unpublished, v2 cosmetic); Bui–Florea–Milinovich
arXiv:2604.11941 (simultaneous nonvanishing of four L-functions); Earnst
arXiv:2603.22124 (even characters, prime conductor); Gao–Wu–Zhao
arXiv:2509.24690 (**mollified fourth moment, length q^{1/22−ε} — the plausible
engine for beating Wu's 41.72% fixed-modulus figure; watch**). All VERIFIED.

### 1c. GL(2): holomorphic and Maass cusp forms

| Work | Reference | Regime | Result | Method | Raised/sideways | Conf |
|---|---|---|---|---|---|---|
| Hafner 1983 | Math. Ann. 264, 21–37 | fixed holo. form (level 1), t-aspect | positive proportion, **no explicit constant** | Selberg's method, degree 2 | sideways — opened GL(2) | V |
| Hafner 1987 | Crelle 377, 127–158 | fixed even Maass form (level 1), t-aspect | positive proportion, no constant | Selberg's method | sideways | V |
| Rezvyakova 2010 | Math. Notes 88; arXiv:1212.2948 | Hecke eigenforms on Γ₀(D) | positive proportion, no constant | Selberg's method | extended | V |
| (Farmer 1994, implicit) | J. Number Theory 49, 209–245 | fixed holo. form, t-aspect | 1.65% (retro-extracted by Bernard) | Levinson | first implicit number | V (via Bernard §4) |
| Bernard 2015 | Acta Arith. 167, 201–237; arXiv:1404.6432 | fixed holo. form, squarefree level, t-aspect | κ ≥ 2.97% (6.93% on Selberg conj.) | Levinson via Young; θ = 7/64 input | first explicit constant | V (full text) |
| Kühn–Robles–Zeindler 2019 | Math. Z. 291, 661–709; arXiv:1609.03738 | same | 2.97607% / 6.93872% | two-piece mollifier | raised (barely) | V |
| **Andersen–Thorner 2021** | Forum Math. 33, 477–491; arXiv:2004.03581 | **any** holo. or Maass newform, any level, t-aspect | **κ ≥ 6.96%** (8.96% on GRC) — standing record | Blomer–Harcos shifted convolutions, longer mollifier | raised + widened scope | V |
| CFKLT 2025 | arXiv:2508.11108 | fixed modular form, t-aspect | 6.32% / 8.54% from unoptimised P(x)=x | short-mollifier variational method | method demo (κ ≥ 2θ/3 for all θ) | V |
| Conrey–Ghosh 1988 | Invent. Math. 94, 403–419 | Δ, t-aspect | ≥ T^{1/6−ε} **simple** zeros (i.o.) | discrete moments | sideways (simplicity) | V |
| Milinovich–Ng 2014 | Proc. LMS 109, 1465–1506; arXiv:1306.0854 | fixed newform, **GRH** | ≥ T(log T)^{−ε} simple | discrete moments | raised (cond.) | V |
| Booker 2016 / Booker–Cho–Kim 2019 | JEMS 18, 813–823; Compositio 155, 1224–1243 | any GL(2) cuspidal, t-aspect | infinitely many simple zeros, unconditional (qualitative) | converse theorem | sideways | V |
| de Faveri 2021/24 | arXiv:2109.15311, JEMS to appear | any holo. newform | Ω(T^δ) simple, δ < 2/27 (level 1: < 1/5) | sixth-moment input | raised (quantitative simplicity) | V |
| **CIS 2013, Thm 3 (GL(2) twists)** | Crelle 681, Thm 3 | GL(2)×χ, conductor-avg, **(log Q)^6 ≤ T ≤ (log Q)^A** | **κ* ≥ 7/20 = 0.35** | ALS, GL(2) mollifier length Q^{1−ε} (eff. θ = 1/2) | sideways — GL(2) twists AT POLYLOG HEIGHT | V (verbatim) |
| **CKLT 2026** | arXiv:2607.00282 (1 Jul 2026), 80 pp. | GL(2)×χ (any cuspidal Π on PGL₂), conductor-avg, heights Q^ε … Q^{1/2−ε} | **κ* ≥ 1/3 − O(ε), fully unconditional** (36.58% w/ Conrey's mod.) | refined uniform ALS (no GRC) + Levinson | sideways — lifted the height regime | V (full PDF) |
| Cantillo 2014 (PhD thesis, **unpublished, uncited**) | Rutgers diss., advisor Iwaniec, doi:10.7282/T3ZC81BH | Hecke family, **weight aspect** k ≍ K, Petersson-weighted, (log log K)^A ≤ T = o(K) | κ ≥ 0.35 family-averaged | weight-aspect ALS + Levinson | sideways — weight-aspect cell, below-polylog height; **never refereed, cited by nobody** | V as document, U as refereed math |

### 1d. Maass spectral aspect and other GL(2) family axes

| Cell | Status | Conf |
|---|---|---|
| Spectral-aspect (Kuznetsov-weighted) family, on-line proportion | **EMPTY** — nothing found; nearest is Blomer–Thorner arXiv:2410.17158 (zero-*density* near the line, GL(m) families) | V (absence, documented searches) |
| Level-aspect GL(2) family, on-line proportion | **EMPTY** — nothing found | V (absence) |
| Weight-aspect GL(2) family | occupied only by Cantillo's unpublished thesis (above) | V |
| Fixed GL(2) form, positive proportion of **simple** zeros | **OPEN** — stated open by Bernard (Rem. 1), de Faveri (§1.1), Cantillo (p. 18) | V |

### 1e. Higher rank: GL(3), GL(4), Rankin–Selberg

| Work | Reference | Regime | Result | Method | Raised/sideways | Conf |
|---|---|---|---|---|---|---|
| CIS 2013 (GL(3) twists) | Crelle 681, Thm 3 | GL(3)×χ, conductor-avg, polylog window | κ* ≥ 1/200 (eff. θ = 1/6) | ALS (remark-level; details "not previously in the literature" per CKLT) | sideways — opened GL(3) | V |
| **CKLT 2026** | arXiv:2607.00282 | GL(3)×χ, Π self-dual on PGL₃, conductor-avg, heights Q^ε … Q^{1/3−ε} | **κ ≥ 1/9 − O(ε)** (0.114663 unrounded), **unconditional** (self-dual: Jiang–Lü input); "first unconditional positive proportion for a PGL₃ family" (their Rem. 1.2) | refined ALS avoiding GRC + short-mollifier optimisation (κ(1/6) = 0.1147 from CFKLT) | raised GL(3) 0.005 → 0.1147 AND lifted height regime | V (full PDF) |
| CKLT Rem. 1.15 | ibid. | GL(3) twists, **simple** | still 1/200 — linear-Q obstruction | — | open cell flagged | V |
| Sono 2023 | Math. Z.; arXiv:2110.01783 | GL(4)×χ, char+conductor avg | second moment asymptotic — **no mollifier, no proportion extracted** | CIS-family shape one rung up | enabling ingredient only | V |
| Individual GL(3), t-aspect | — | — | **EMPTY**: "at least as difficult as the sixth moment of ζ" (CKLT, verbatim); Selberg's method never pushed past degree 2 | — | — | V (absence) |
| GL(4)+, Rankin–Selberg GL(2)×GL(2), individual sym² — any proportion | — | — | **EMPTY** (all searches negative; sym² note: CKLT's Cor. 1.1 *should* apply to L(s, sym²f × χ) via Gelbart–Jacquet — inference, not stated by CKLT) | — | — | V (absence) / P (sym² inference) |

### 1f. Symplectic: quadratic characters and quadratic twists — THE LOAD-BEARING CELL

| Work | Reference | Regime | Result | Method | Conf |
|---|---|---|---|---|---|
| Özlük–Snyder 1993/1999 | BAMS Austral. 47; Acta Arith. 91 | quadratic family, microscopic, **GRH** | ≥ 15/16 = 93.75% nonvanishing at 1/2 | one-level density, support (−2,2) | V (content, via Soundararajan §1) |
| Soundararajan 2000 | Ann. of Math. 152, 447–488; math/9902163 | χ_{8d}, d odd squarefree, central point | ≥ 87.5% nonvanishing, **unconditional** | mollified 1st/2nd moments | V (verbatim) |
| Conrey–Soundararajan 2002 | Invent. Math. 150, 1–44; math/0111013 | χ_{−8d}, real segment + microscopic rectangle | ≥ 20% of the family: L(σ,χ_{−8d}) > 0 on all of [0,1]; rectangle σ∈[0,1], \|t\| ≤ c/log x **zero-FREE** | mollified moments | V (verbatim) — **corrects RH-LANDSCAPE entry 1's paraphrase** |
| Baluyot–Pratt 2018→ | Crelle; arXiv:1809.09992 | χ_p, p ≡ 1 (mod 8) prime, central point | **> 9% nonvanishing** — nothing about windows, lines, or simplicity | moments | V — **corrects the "~94% Baluyot–Pratt" conflation** (94% belongs to Özlük–Snyder, GRH) |
| Andrade–Baluyot 2020 | Res. Number Theory 6; arXiv:1802.03413 | χ_p prime moduli, microscopic, **GRH** | 75% nonvanishing | one-level density, support ⊂ (−1,1) | V |
| Fiorilli–Parks–Södergren 2017 | Compositio; arXiv:1601.06833 | quadratic family, microscopic, **GRH** | lower-order terms, support ⊂ (−2,2); phase transition at 1 | one-level density | P |
| Conrey–Rodgers 2022/25 | arXiv:2208.01783 | quadratic twists of long Dirichlet polynomials | CFKRS-matching averages, length < 2 — **only under Lindelöf for quadratic L** | moment asymptotics | V |
| Ono–Skinner 1998 | Invent. Math. 134, 651–660 | quadratic twists of a form, central point | ≫ X/log X nonvanishing (NOT a proportion) | Galois/mod-ℓ | V (verbatim) |
| Iwaniec–Sarnak 2000 | Israel J. Math. 120, 155–177 | **level aspect** (not quadratic twists — common misattribution) | ≥ 50% central nonvanishing | mollifier | P |
| On-line window proportion, quadratic family, ANY height | — | — | **NOTHING EXISTS.** Zero hits across 7 targeted arXiv queries (documented in §2.6) | — | V (absence) |

### 1g. Function fields F_q[t] — RH is Weil's theorem; live statistics are simplicity/symmetry

| Work | Reference | Regime | Result | Method | Conf |
|---|---|---|---|---|---|
| Katz–Sarnak 1999 | AMS Colloq. Publ. 45; BAMS 36, 1–26 | families over F_q, q → ∞ | all scaled statistics = classical compact group (USp/O/U); symmetry type is the invariant | Deligne equidistribution + monodromy | V |
| Chavdarov 1997 | Duke Math. J. 87, 151–180 | curve families, q → ∞, genus fixed | generic irreducibility of P_C(u) ⇒ all zeros simple (generically) | monodromy | V (paper) / P (inference as attributed) |
| Kowalski 2006/2008 | Crelle 601, 29–69; arXiv:0807.2118 | explicit hyperelliptic pencils | quantitative: no Q-linear/multiplicative relations among zeros outside ≪ q^{1−1/γ} log q exceptions | large sieve + monodromy | V (existence) / P (exponents) |
| **Bui–Florea 2016** | arXiv:1605.07092 | quadratic Dirichlet over F_q[x], hyperelliptic ensemble, q fixed, g → ∞ | **simple zeros ≥ 0.6725** (the Montgomery–Taylor constant!); nonvanishing ≥ 0.9427; Ratios-conjecture-violating secondary terms | 1-level density (support (1/3,1)) + pair correlation — *not* a mollifier | V (existence/abstract) / P (closed forms) |
| Andrade–Miller–Pratt–Trinh 2014 | arXiv:1404.2435 | Dirichlet over F_q(T) | 1- and 2-level, periodic test functions, unitary | densities | V |
| Lin 2024 | J. Number Theory; arXiv:2211.00076 | order-ℓ characters | 1-level, unitary, RMT-invisible lower-order terms | densities | V |
| Andrade–Shamesaldeen 2026 | arXiv:2607.06022 (7 Jul 2026) | hyperelliptic + prime, symplectic | n-level densities (Mason–Snaith ported) | densities | V |
| David–Florea–Lalin 2025 | arXiv:2506.07815 | ℓ-th order, deg c → ∞ | positive proportion nonvanishing; ℓ=3: ≥ 1/6 | moments | V (P on 1/6) |
| Andrade–Best 2022/24 | arXiv:2201.11005 | quadratic, F_q[t] | mollified 1st+2nd moments → nonvanishing of Λ^{(2k)}(1/2); proportion 1 + O(k^{−2}) | **the mollified-moment half of Levinson exercised in F_q[t]** | V |
| Levinson-architecture stress test | — | — | **ABSENT** — no paper uses F_q[t] to stress-test the proof machinery (RH-LANDSCAPE entry 2's purpose-gap claim UPHELD) | — | V (absence) |

### 1h. The rest of the zoo

| Work | Reference | Object | Result | Conf |
|---|---|---|---|---|
| Potter–Titchmarsh 1935 | Proc. LMS | Epstein zeta | ≫ T^{1/2−ε} zeros on line (infinitude) | V (ref) / P (exponent) |
| Davenport–Heilbronn 1936 | — | deg-1 combination, mod 5 | RH false for it; infinitely many on-line zeros | V |
| Karatsuba 1990 | Izv. AN SSSR; Math. USSR-Izv. 36, 311– | Davenport–Heilbronn | N₀(T) ≫ T(log T)^{1/2−ε} — **NOT a positive proportion** (corrects a common belief) | V |
| Steklov 2017 improvement | Proc. Steklov Inst., doi:10.1134/S0081543817010060 | Davenport–Heilbronn | ≫ T(log T)^{1/2+1/16−ε} | V (result) / **U (author — do not cite an author without checking)** |
| Selberg 1998–99, **unpublished** | IAS lecture transparencies (Hong Kong 1998, MSRI 1999) | linear combinations of deg-1 L | positive proportion on the line | V (lectures exist) / P (statement) |
| Bombieri–Hejhal 1995 | Duke Math. J. 80, 821–862 | linear combinations, **GRH + pair-correlation hypothesis** | 100% of zeros on the line | V (citation) / P (hypothesis wording) |
| **Rezvyakova 2024/26** | Izv. Math. 90:2, 311–386; arXiv:2411.18492 | Epstein zeta, binary positive definite integral form | positive proportion on the line, **unconditional**, N₀ ≫ T log T — **no explicit constant** | V |
| Rezvyakova 2016/24 | Izv. Math. 80, 602–622; arXiv:2501.00551 | Selberg's method for degree-2 combinations, general Selberg-class setup | carried through in degree 2 only | V |
| Conrey–Ghosh–Gonek 1986/87 | Invent. Math. 86, 563–576; Progr. Math. 70 | Dedekind zeta, quadratic field | ≫ T^{6/11} simple zeros unconditional; positive-proportion-type under RH+Lindelöf | V (ref) / P (exponent) |
| Wu–Zhao 2019 | Mathematika 65, 851–861 | same | ≫ T^{6/7−ε} simple | V |
| Mukhopadhyay–Srinivas–Rajkumar 2008 | Funct. Approx. 38, 121–130; arXiv:0804.0715 | Selberg class, degree 2, conditions | infinitude on the line (no proportion) | V |
| Selberg class, axiomatic proportion | — | — | **EMPTY** — no axiomatic theorem exists at any degree | V (absence) |
| Elliptic curve L (fixed E), t-aspect | — | degree 2 via modularity | subsumed in GL(2): 6.96% (Andersen–Thorner); **no paper headlines the elliptic-curve case** | V |

---

## 2. Per-family state of the art and open cells

### 2.1 Zeta

Two machines now coexist. The mollifier staircase topped out at PRZZ
(0.41729 on-line / 0.40751 simple-and-on-line) and had NOT moved 2020–2026 —
every 2021–26 source still cites PRZZ as the record. The pair-correlation track
(Montgomery 1973 → BGSTB → Goldston–Suriajaya) had the 2/3 target explicitly in
print: arXiv:2511.20059 states that removing RH from Montgomery's proof "would
also give a proof that 2/3 of the zeros are simple and on the critical line",
and arXiv:2603.28104 (30 Mar 2026) delivers exactly ≥ 2/3 simple-and-on-line
under a narrow-vertical-box hypothesis. **AF 2026 is the unconditional
completion of that publicly stated programme by a new route** (Weil form +
inertia instead of F(α)); its own §1 credits BGSTB's analytic inputs.
Correction ledger for the project's frame: Conrey 1989 is 0.4088/0.4013 (the
"40.77%" figure appears nowhere); the pre-AF simple-and-on-line record is
0.4075 (PRZZ), not 5/12 (AF's own intro is generous on this); "Farmer's
0.9866" could not be found anywhere and is almost certainly a misremembering of
Conrey 1983-II's β₅ > 0.9863 for ξ^(5).

Open in this family: nothing cheap. The conditional ladders (HL*(4) → 13/18,
PCC → 100%) mark where the certificate class goes with more input (§4).

### 2.2 Dirichlet (unitary)

The project's map was already the best in existence and survived the delta
sweep almost intact. Genuinely new to the map: the Goldston–Suriajaya
programme (§2.1 — relevant to the outreach letters); Banks–Loftus
(arXiv:2607.22930, short-window discrete moments — technique adjacent to the
mesoscopic cell); Dousselin's explicit Selberg constant for linear
combinations. Corrected companion number: Sono is 61.07% on-line alongside
60.44% simple. Status confirmations: Ji still withdrawn with no successor;
Dickinson uncited and unimproved; Sono still unpublished after five years;
**nobody anywhere cites AF26 or Hua–Yang yet** (Semantic Scholar, OpenAlex,
trackbacks, and a manual sweep of all 45 Aug-2026 math.NT abstracts containing
"zeros" — all empty). Hua–Yang remains the only external adopter of the
certificate architecture. Open cells adjacent to the project: Zone D
(intermediate heights between Hua–Yang's mesoscopic and the project's polylog —
already the project's own frontier), and the fixed-modulus t-aspect raise via
Gao–Wu–Zhao's fourth moment (someone else's natural project).

### 2.3 GL(2), holomorphic

Individual forms: 6.96% (Andersen–Thorner 2021) is the standing record; the
sequence Hafner (positive) → Bernard (2.97%) → AT21 (6.96%) is a *slow*
staircase — degree 2 pays for its short mollifiers (θ ≈ 7/64 inputs). Simple
zeros for a fixed form: qualitative infinitude only (Booker; Booker–Cho–Kim),
best quantitative Ω(T^{2/27}) (de Faveri); positive proportion OPEN and stated
open in print three times. Twists: 7/20 at polylog height (CIS Thm 3) and
1/3 unconditional up to Q^{1/2−ε} (CKLT 2026). Weight aspect: 35% in
Cantillo's unpublished 2014 Rutgers thesis — invisible to the literature (cited
by nobody, grep-verified against CIS/AT/KRZ/CFKLT/CKLT bibliographies) but it
exists, at height (log log K)^A, below polylog. **Any "first family GL(2)
proportion at low height" claim must reckon with both CIS Thm 3 and this
thesis.**

### 2.4 Maass / spectral aspect

Fixed Maass forms are covered (Hafner 1987 positive; AT21 6.96% includes
Maass). The **spectral-aspect family average (Kuznetsov-weighted) has no
on-line proportion result at all** — the nearest is Blomer–Thorner's
zero-density near the line (arXiv:2410.17158). Level-aspect family: also
empty. These are the two genuinely empty GL(2)-family cells.

### 2.5 Higher rank

CKLT (arXiv:2607.00282) now owns the GL(3)-twist cell: 1/9 unconditional
(self-dual), heights to Q^{1/3−ε} — both a raise (0.005 → 0.1147, powered
purely by CFKLT's short-mollifier optimisation at the same effective θ = 1/6)
and a height-regime lift over CIS's polylog window. Simple zeros for GL(3)
twists are stuck at 1/200: simplicity detection forces the mollifier's Q linear,
which forfeits the optimisation gain (CKLT Rem. 1.15). Individual GL(3) is
blocked by the sixth-moment barrier (CKLT, verbatim). GL(4)+ has an
unmollified second moment (Sono 2023) and nothing else. This group —
Conrey, Kwan, Lin, Turnage-Butterbaugh (+ Farmer) — is the most active
*institutional* presence on the landing, working the ALS/Levinson route.

### 2.6 Symplectic — adjudicated in §3

State of the art is entirely central-point/real-axis: 87.5% nonvanishing
(Soundararajan, unconditional), 15/16 (Özlük–Snyder, GRH), 20% real-zero-free
(Conrey–Soundararajan), >9% prime-conductor (Baluyot–Pratt). The documented
zero-hit queries: `abs:"quadratic Dirichlet" AND abs:"critical line"` (3 hits,
all irrelevant); `abs:"quadratic twists" AND abs:"critical line"` (0);
`abs:"quadratic characters" AND abs:"critical line"` (0); `abs:"fundamental
discriminants" AND abs:"critical line"` (0); `abs:"symplectic" AND
abs:"critical line" AND abs:"proportion"` (0); `all:"quadratic Dirichlet" AND
all:"proportion of zeros"` (0); `abs:"quadratic Dirichlet" AND abs:"simple
zeros"` (1 — Bui–Florea, function field).

### 2.7 Function fields

Statistics are done (Katz–Sarnak and its descendants); architecture
stress-testing is not — RH-LANDSCAPE entry 2's claim UPHELD (verified
absence). Standout fact: Bui–Florea's simple-zero bound in the hyperelliptic
ensemble is **0.6725 — the Montgomery–Taylor constant — obtained from 1-level
density + pair correlation in the family where RH is free**, unimproved since
2016. The "100% simple as q → ∞" consequence of Katz–Sarnak (degenerate locus
has Haar measure zero) appears to be written down nowhere.

### 2.8 The zoo

The Epstein/Davenport–Heilbronn cluster is the landing's oldest lesson:
positive-proportion-on-line survives losing the Euler product (Selberg
unpublished; Dousselin explicit; Rezvyakova unconditional for Epstein, 2026),
while density-one does not (Bombieri–Hejhal remains conditional; DH provably
has off-line zeros). Dedekind: nothing beyond ≫ T^{6/7−ε} simple for quadratic
fields; degree ≥ 3 completely empty. Selberg class: no axiomatic theorem.

---

## 3. Verdict: which cells are genuinely empty, ranked for THIS machinery

The project's machinery: family-averaged Weil-explicit-formula certificate
(Gabor compression, rank–trace + inertia, Gevrey windows), verified pipeline,
Lean arm. Its native outputs are *simple-and-on-line and distinct* counts —
precisely the statistic where mollifier methods pay extra (linear-Q penalty).

**#1. The symplectic on-line cell — CONFIRMED EMPTY, and wider than claimed.**
RH-LANDSCAPE entry 1's claim ("the polylog-height floor question in the
symplectic family is unclaimed") is **UPHELD, with corrections**. In fact the
result of the hard test is stronger than the claim: *no on-line window
proportion exists for the quadratic family at ANY height* — microscopic
(all low-lying "on-line" statements assume GRH), mesoscopic, polylog, or
t-aspect-averaged. The first symplectic on-line proportion in any growing
window would simultaneously be first-in-family. Two corrections to the entry's
supporting citations (both falsified verbatim, see §1f): the
Conrey–Soundararajan paraphrase and the implicit ~94% attribution. One
structural warning that doubles as the opportunity: the cell is empty *for a
reason* — there is no unconditional asymptotic large sieve for quadratic
characters (Conrey–Rodgers need Lindelöf and reach length < 2). The
project's machine does not use the ALS (its prime side is orthogonality +
congruence counting), so the blocking lemma for everyone else is not
automatically blocking here — but its replacement (Poisson/Jutila character
sums over d; the Lemma-4.4 case anatomy under quadratic reciprocity) is
exactly the one new module RH-LANDSCAPE entry 1 already identified. A referee
will ask "what replaces the ALS"; the answer must be in the paper's
introduction. Confidence in emptiness: HIGH (documented zero-hit queries,
two independent structural explanations). Attractiveness: highest — different
Katz–Sarnak symmetry type, so it is a genuinely different theorem, not a
corollary; unitary precedent (CIS/Sono) must be cited as the occupied
neighbour, framing novelty as "the symplectic analogue", never "first at
polylog height".

**#2. GL(2) family axes: spectral aspect (Maass/Kuznetsov) and level aspect —
EMPTY.** No on-line proportion exists for either. The certificate layer is
family-generic; the trace-formula module swaps orthogonality for
Petersson/Kuznetsov (Kloosterman off-diagonals — the project has fresh Weil-bound
expertise). RH-LANDSCAPE entry 3's claim needs one amendment: the *twist*
family at polylog height is occupied (CIS Thm 3, 7/20), and the *weight*
aspect is shadowed by Cantillo's unpublished thesis (35%, height
(log log K)^A) — verify/cite it before any "first" claim in the weight aspect.
Confidence in emptiness (spectral + level): HIGH. Attractiveness: high but
expensive (Bessel/Kloosterman analysis is not a perturbation — entry 3's own
"hard" rating stands).

**#3. Function-field cells — cheap, decisive, on-brand.** (i) The
"Katz–Sarnak ⇒ 100% simple as q → ∞" observation: unwritten, one paragraph,
zero risk — a citable note. (ii) Beating Bui–Florea's 0.6725 in the
hyperelliptic ensemble: stale since 2016, their inputs are weaker than current
technology, and the target constant is *the project's own MT constant* — a
poetic and publishable raise. (iii) The distinct-zeros analogue (nothing
corresponds to Wu's 0.8013): empty. (iv) The Levinson/certificate
architecture stress test (does Wall 2 exist over F_q[t]?): absent from the
literature, exactly as entry 2 claimed — and it is the entry with the
Lean-friendliest objects (finite, decidable). Confidence: HIGH on all four.

**#4. Simple zeros for GL(3) twists beyond 1/200 — EMPTY and flagged open by
CKLT themselves (Rem. 1.15).** The mollifier route pays the linear-Q penalty
for simplicity; the rank–trace certificate does not — simplicity is its native
output. If the certificate layer can be married to the CKLT/CIS twist family
(character orthogonality is already the project's prime side), the 1/200 →
something-honest jump is plausibly the highest-prestige target on this list.
Risk: the family's arithmetic (GL(3) coefficients without GRC) is the hard
part CKLT spent 80 pages on. Confidence in emptiness: HIGH (CKLT state it).

**#5. Fixed GL(2) form, positive proportion of simple zeros — OPEN, stated
open three times in print.** t-aspect, no family average to exploit — the
certificate needs the family average to restore Λ* = 1, so this is NOT a
natural fit for the current machine. Listed for completeness; skip.

**#6. GL(4)+ (Sono's unmollified second moment), Dedekind degree ≥ 3, Epstein
explicit constant, axiomatic Selberg class — EMPTY but graveyard-adjacent** for
this project's toolkit: each needs new arithmetic input the certificate layer
does not supply.

**Who else is standing on the landing, RIGHT NOW (24 Aug 2026):**
(a) **Hua–Yang** — the only external adopter of the certificate architecture;
mesoscopic cell taken; race note from `hua-yang-assessment.md` stands
(regime-portable pipeline, they know the polylog cell exists).
(b) **CKLT/CFKLT (Conrey, Farmer, Kwan, Lin, Turnage-Butterbaugh)** — the
ALS/Levinson institutional heirs, moving *up* the GL ladder and *up* the height
axis; not using certificates, not in the project's cells, but the natural
referees/competitors for any twist-family move.
(c) **Goldston–Suriajaya (+ Baluyot, Turnage-Butterbaugh, Lee, Schettler)** —
the conditional pair-correlation programme whose target AF made unconditional;
they own the narrative context and are already among the contacted researchers.
(d) Nobody else: zero citations of AF26/HY26 anywhere as of this date.

---

## 4. The ceiling — what the ~68% barrier actually is

**Provenance (precise).** The ceiling is internal to AF26 §7.2 (verified
against the paper and the project's own `af-review.md` §"Task item 4"). AF
define a **bandwidth-one certificate**: any function p of a zero configuration
that (a) depends on it only through the first two trace moments against test
functions of Fourier support in [−1,1], plus the on-line/off-line partition,
and (b) satisfies p ≤ N₀^s/N configuration-by-configuration. For this class
they prove a ceiling by *exhibiting one explicit hard instance* — a
256-periodic configuration law that is the optimum of a finite programme — and
averaging: **p₀ ≤ 0.6818287** ("ceiling ≈ 0.682"); Theorem A's 2/3 is "within
0.016 of the ceiling of its own method." Lean theorem
`Zeta23.PairCeiling.ceiling_law256`; at repo tag v1.0 the enclosures are
interval-arithmetic-certified, NOT kernel-checked (the 255 near-CUE row
inequalities, the edge bound |D(1)| ≤ 0.82395317, and the stability inequality
ARE kernel-checked given the enclosures); the averaging step is done on paper,
not in Lean.

**Classification: a theorem about a precisely defined method class, obtained
by a computation, and definitely not folklore.** No independent literature on
a 0.68-ish barrier exists — every search for it returns only AF, Anthropic's
materials, and popular coverage. It is NOT a barrier for mollifier methods,
pair-correlation-with-more-input, or anything outside the bandwidth-one class.

**Why the class is stuck at bandwidth one, unconditionally:** higher trace
moments would raise the ceiling (Chebyshev–Markov–Stieltjes route), but the
prime side of tr G̃^k is only available in the Rudnick–Sarnak range
X^k ≤ T^{2−ε}, and X ≍ T allows only k = 1 — "unconditionally, higher moments
add nothing" (AF verbatim). Conditional ladder: HL*(4) ⇒ ≥ 13/18; HL*(k₀) for
all k₀ ⇒ proportion 1; "RH itself is out of reach of the mechanism."

**Window sublayer:** Montgomery–Taylor is *provably optimal among windows*
(Carneiro–Chandee–Littmann–Milinovich, Crelle 725 (2017), Cor. 14) — which is
why 0.6725 recurs across the whole landing (AF, Hua–Yang, this project,
BGSTB's conditional version, and even Bui–Florea's function-field bound).
Chirre–Gonçalves–de Laat's RH-conditional 0.6792 escapes it only by using form-
factor positivity outside [−1,1] — "a regime the present method does not
enter" (AF).

**The mollifier side has NO numerical ceiling.** The relevant theorems:
- Farmer 1993 (Mathematika 40, 71–87): the θ = ∞ conjecture implies κ = 1.
  The Levinson method's formal ceiling is 100%, gated by mollifier length.
- Bettin–Gonek 2017 (Mathematika 63, 29–33): θ = ∞ (even as an upper bound
  I_N ≪ T^{1+ε}) implies **RH itself**. The mollifier "ceiling" is not a
  number; it is RH.
- Radziwiłł, arXiv:1207.6583 (unpublished): I(M_θ) ≥ c/θ unconditionally, and
  the classical Levinson mollifier is essentially optimal at each fixed length.
  Constrains the family; attaches NO number to κ. (A follow-up on Levinson
  implications was promised and never appeared.)
- CFKLT 2025 (arXiv:2508.11108): κ ≥ 2θ/3 for arbitrarily short mollifiers —
  the method has no *floor* either, refuting Farmer 1994's belief.
- The documented critique of Levinson limits is Feng's §1 (Zhang Duke 110 /
  Feng Acta Arith. 120: a positive proportion of ζ′ zeros hug the line, so the
  Levinson perturbation cannot push everything left; plus the optimisation
  intractability). No Bombieri critique exists — Bombieri's relevant work
  (Lincei 2000, Weil's quadratic functional) sits on the *certificate* side.

**Bottom line for the frame's metaphor:** "the staircase's top step is a known
ceiling" is accurate only for the bandwidth-one certificate class — the
staircase AF actually climbed. Everyone moving sideways with the certificate
layer (Hua–Yang, this project) inherits the same ≈ 0.682 ceiling because they
inherit the class; the constants 2/3 and 0.6725 across the landing sit just
under it, which is what "the landing" looks like in numbers.

---

## 5. Honesty box

- **Provenance.** All content was gathered by six research subagents on
  22–24 Aug 2026 and cross-checked against the project's audited local files.
  Items marked V were read from primary sources by the agents; nothing here
  has been through the project's hostile-Fable protocol. Before any of this
  enters `family-theorem.tex`, the load-bearing rows (CKLT, CIS Thm 3,
  Goldston–Suriajaya, Cantillo, Rezvyakova 2026) should get the standard
  verify-against-the-source pass.
- **Could not verify / do not cite without checking:** the 2017 Steklov
  Davenport–Heilbronn improvement's *author* (paywalled; possibly Korolev);
  Bombieri–Hejhal's exact hypothesis wording (reconstructed from citing
  papers); Selberg's unpublished linear-combination statement (lecture
  transparencies only); Cheer–Goldston's six digits; Lou–Yao (Chinese
  original unread); Özlük–Snyder journal coordinates; the closed forms in
  Bui–Florea (ar5iv extraction); Kowalski's exponents; CGG 1986's 6/11
  (secondary sources agree, PDF paywalled); whether Hilano's result carries
  simplicity.
- **Known ambiguities.** (i) CKLT's GL(2) 1/3 vs CIS's 7/20: not a
  regression (unoptimised mollifier vs optimised; height range and
  unconditionality are the gains) but no like-for-like table exists — the
  comparison is PROBABLE. (ii) The sym²f × χ application of CKLT Cor. 1.1
  is an inference (Gelbart–Jacquet), not stated by CKLT. (iii) Cantillo's
  35% is a dissertation approved by Iwaniec but never refereed or cited;
  its evidentiary status is genuinely unclear. (iv) AF26 moved v1 → v2 on
  19 Aug 2026; this map cites v2, but the project's proof-level imports were
  audited against earlier states — the diff has not been done and is a
  standing action item. (v) The "who cites AF/HY" answer (nobody) has a
  ~1-week indexing lag risk; Semantic Scholar/OpenAlex coverage of Aug-2026
  preprints is thin.
- **Where the map is thin.** Chinese- and Russian-language journals
  (Lou–Yao, Karatsuba school) reached only through secondary sources;
  PhD-thesis space searched only where a lead existed (the Cantillo find
  suggests more unpublished theses may occupy "empty" cells — the level- and
  spectral-aspect emptiness claims are strong for the *published* literature,
  weaker for gray literature); no systematic sweep of conference proceedings
  or Oberwolfach reports; nonvanishing-at-center literature deliberately
  compressed (the project's own block in `literature-fixed-modulus.md` is the
  fuller map and was not re-verified here).
- **Corrections this map makes to earlier project documents** (to be applied
  where those documents are next touched, not silently): RH-LANDSCAPE entry 1's
  Conrey–Soundararajan paraphrase and Özlük–Snyder/Baluyot–Pratt attribution;
  RH-LANDSCAPE entry 3's "no polylog GL(2) proportion" (CIS Thm 3; Cantillo);
  the frame's "Conrey 1989 = 2/5 (40.77%)" (actual: 0.4088/0.4013); any use of
  "5/12" as the prior simple-and-on-line record (actual: 0.40751, PRZZ); any
  attribution of "0.9866" to Farmer (unfound; likely Conrey 1983-II β₅ >
  0.9863).


---

## CORRECTION (25 Aug 2026) — the ALS-sidestep claim of §3 #1 is REFUTED

§3's verdict on the symplectic cell recorded that "the project's
machine does not use the ALS (its prime side is orthogonality +
congruence counting), so the blocking lemma for everyone else is not
automatically blocking here." The dedicated prime-side feasibility
study (`symplectic/PRIME-SIDE.md`, 25 Aug) refutes this.

Paper 1's ALS-free prime side is an artifact of the FIXED-MODULUS
group structure — characters mod q form a group and orthogonality is
exact — not a property of the certificate architecture. In the
quadratic family the average is over discriminants, real characters
carry χ_d(mn) so the effective modulus is X², and the machine's reach
stops at λ = 1/2 while the certificate needs λ > 3 − √6 ≈ 0.5505. The
gap requires ALS-grade input for real characters.

**The cell remains empty, and the emptiness is now better explained:
it is empty because the wall is real for everyone, including us.**
What remains available is the unconditional 5/12-distinct-zeros
fallback at λ = 1/2 − ε and a GRH-conditional 2/3 — see PRIME-SIDE
§§5-6. The ranking in §3 should be read with this correction: the
symplectic cell is still the most attractive target, but for a
smaller theorem than §3 implied.
