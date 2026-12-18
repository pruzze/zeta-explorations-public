# Low-lying zeros, n-level density beyond classical support, zero-density in families, central non-vanishing (2023-2026)

Compiled 20 November 2026. Verification standard: every item marked
**[API]** was confirmed to exist by the arXiv export API in this session
(id, title, authors, date, abstract). **[SRC]** means the paper's own text
was read (PDF or repo file). **[REPO]** means the claim comes from this
project's own earlier source-reads (files named). **[BG]** means one-line
background from general knowledge, not re-verified this session: do not cite
from these notes without a source read. **UNVERIFIED** means existence or
the exact claim could not be confirmed. Unless stated otherwise, content
claims rest on the **abstract** only.

Search method: arXiv export API queries (math.NT, sorted by date) on
"one-level density", zero-density/density-theorem AND family,
non-vanishing/n-level/two-level/simple zeros, Dirichlet L-functions AND
(low-lying | level density | non-vanishing | density estimate), pair
correlation/quadratic in families; id_list lookups for the named papers;
two web searches. "Cited by" lists (ILS, Hughes-Rudnick, DPR) were NOT
walked (no citation-index access used); this is the main coverage gap.

## Q1. Current record supports for one-, two- and n-level density by family, holders and methods

### Takeaway
The 2023-2026 frontier is about pushing support past the "diagonal" range
**unconditionally**, by feeding in information about primes the trace formula
alone does not give: dispersion/Kloosterman sums (DPR, Dirichlet,
2 + 50/1093), zero-density estimates for Dirichlet L-functions inside the
Petersson/Kuznetsov off-diagonal (DFS: holomorphic, Theta_2 ~ 1.866; CDFMS:
Maass, 15/8), and averaging over the level (Baluyot-Chandee-Li: (-4,4);
Chandee-Li-Milinovich GRH (-3,3) for even/odd split). n-level progress past
classical support is thin and mostly GRH-conditional or for centered moments.

### Cited Findings

**Dirichlet characters, all moduli q in [Q/2, Q] (unitary)**
- Drappeau-Pratt-Radziwill, *One-level density estimates for Dirichlet
  L-functions with extended support*, Alg. Number Th. 17 (2023) 805-830,
  doi:10.2140/ant.2023.17.805, arXiv:2002.11968 **[SRC: Theorem 1, Cor. 2,
  intro read]**. Theorem 1: primitive chi of conductor q in [Q/2, Q], weight
  Phi(q/Q), supp phi-hat in (-2 - 50/1093, 2 + 50/1093), **unconditional**
  (zeros allowed off the line). First family where support is extended
  unconditionally past the diagonal range given by orthogonality. Method:
  primes in APs on average over moduli by a variant of Fouvry /
  Bombieri-Friedlander-Iwaniec (Linnik's dispersion), GRH avoided by working
  with characters of large conductor (as in Drappeau 2015); relies ultimately
  on Deshouillers-Iwaniec bounds for sums of Kloosterman sums. Paper states:
  (-2,2) is unconditional "from minor modifications of [Hughes-Rudnick 2003,
  CLLR 2014]"; Fiorilli-Miller (2015, Thm 2.8) get (-2-delta, 2+delta) for
  any delta in (0,2) under a "de-averaging hypothesis" on which DPR "make no
  progress"; the asymptotic "is expected to hold true without the extra
  averaging over q". Corollary 2 (under GRH for Dirichlet L-functions):
  proportion of L(1/2, chi) != 0 is at least 1/2 + 25/2236 - eps > 0.51118.
  — [arXiv:2002.11968](https://arxiv.org/abs/2002.11968)
- Fixed prime modulus q (no q-average): support (-2,2) is classical
  (Hughes-Rudnick n-level "mock-Gaussian" behaviour, Math. Res. Lett. / JNT
  2003) **[BG, UNVERIFIED this session]**. Recent work at fixed prime q
  concentrates on first zeros rather than support: Zhao (GRH, positivity
  technique, improves a Hughes-Rudnick proportion of small first zeros;
  to appear J. Number Theory) **[API]** —
  [arXiv:2503.15832](https://arxiv.org/abs/2503.15832); Zhao (GRH, mean and
  mean square of arg L; positive proportion with first zero below beta times
  the mean spacing for any beta > 1/4) **[API]** —
  [arXiv:2508.13301](https://arxiv.org/abs/2508.13301); Hiary-Zhao
  (unconditional, explicit Selberg: lowest zero in the family below
  1075 * 2pi/log q for large prime q; constant corrected from 982) **[API]** —
  [arXiv:2512.14907](https://arxiv.org/abs/2512.14907).
- Short averages over q: Basak, one-level density and non-vanishing with q
  in short intervals/APs; > 1/2 - delta unconditionally, > 1/2 under GRH
  **[API]** — [arXiv:2409.12474](https://arxiv.org/abs/2409.12474).
- Weighted one-level density (weights L(s0, chi) values): Sugiyama-Suriajaya
  [arXiv:2201.00326](https://arxiv.org/abs/2201.00326); Inumaru-Sugiyama
  (twisted second moments, stability of weighted density)
  [arXiv:2610.41394](https://arxiv.org/abs/2610.41394) **[API]**.

**Holomorphic newforms, prime level N, fixed weight k (ILS family, orthogonal)**
- ILS 2000: (-1,1) unconditional, (-2,2) under GRH, (-22/9, 22/9) under an
  extra hypothesis on sums of e(2 sqrt(p)/c) over primes in APs — as
  summarised by DPR's introduction **[SRC via DPR]**; DPR also note (citing
  DFS) that GRH only for Dirichlet L-functions suffices for (-2,2).
- Devin-Fiorilli-Sodergren, *Extending the unconditional support in an
  Iwaniec-Luo-Sarnak family*, Alg. Number Th. 19 (2025) 1621-1635,
  doi:10.2140/ant.2025.19.1621, arXiv:2210.15782 **[API, abstract]**:
  harmonically weighted, unconditional support (-3/2,3/2) -> (-Theta_k,
  Theta_k), Theta_2 ~ 1.866, Theta_k -> 2 as k -> infinity; "main novelty is
  the use of zero-density estimates for Dirichlet L-functions" (in the
  Petersson off-diagonal, the Kloosterman/Bessel terms become sums over
  primes in APs, controlled by the zeros of Dirichlet L-functions) —
  [arXiv:2210.15782](https://arxiv.org/abs/2210.15782). Note: the
  "(-3/2,3/2)" they improve is itself an unconditional ILS-type range;
  ILS's own unconditional statement as quoted by DPR is (-1,1) for weight
  aspect averaging; the two refer to different setups — check the paper
  before citing either number.
- CDFMS (below) state that their techniques "also give an unconditional
  improvement for holomorphic forms" (number not in abstract) **[API]**.

**Holomorphic newforms averaged over level q ~ Q (large orthogonal families)**
- Baluyot-Chandee-Li, *Low-lying zeros of a large orthogonal family of
  automorphic L-functions*: newforms of level q averaged over q asymp Q,
  support (-4,4); abstract does not state GRH (check paper) **[API]** —
  [arXiv:2310.07606](https://arxiv.org/abs/2310.07606).
- Chandee-Li-Milinovich, *One-level densities of large even and odd
  orthogonal families*: square-free level, even and odd sign separately,
  support (-3,3) under GRH; "strongest known" conditional non-vanishing for
  these families and their derivatives **[API]** —
  [arXiv:2605.17012](https://arxiv.org/abs/2605.17012).
- Chandee-Lee-Li, n-th centered moments of one-level densities for the same
  q-averaged family: Katz-Sarnak verified when the sum of supports is in
  (-4,4) **[API]** — [arXiv:2510.07647](https://arxiv.org/abs/2510.07647).
- Paul, Gamma_1(q) family (unitary): support (-8/3, 8/3) under GRH, giving
  >= 62.5% non-vanishing **[API]** —
  [arXiv:2512.20066](https://arxiv.org/abs/2512.20066).
- Thin subfamily (twists): Kroesche, support 1 under GRH, slightly less
  unconditionally **[API]** — [arXiv:2308.06359](https://arxiv.org/abs/2308.06359).

**Maass forms, prime level N**
- Cech-Devin-Fiorilli-Matomaki-Sodergren, *Low-lying zeros in families of
  Maass form L-functions: an extended density theorem*, arXiv:2505.18712
  (v1 24 May 2025; no journal ref in API) **[API]**: unconditional support
  (-3/2,3/2) -> (-15/8, 15/8); under the "Grand Density Conjecture" (-2,2).
  "Extended density theorem" in the title: zero-density input for Dirichlet
  L-functions in the Kuznetsov off-diagonal, extending DFS —
  [arXiv:2505.18712](https://arxiv.org/abs/2505.18712).

**Two-level / n-level density**
- Cheek-Gilman-Jaber-Miller-Tome (large automorphic family, GRH): n-th
  centered moments for support sigma = min{3/(2(n-1)), 4/(2n-1)} (odd n;
  3/4 for n = 3); two-level density for supports 3/2 and 5/6 **[API]** —
  [arXiv:2408.09050](https://arxiv.org/abs/2408.09050).
- Mauro-Miller-Miller: 1- and 2-level support for level-1 cusp forms extended
  under a square-root cancellation hypothesis on exponential sums over
  primes (no number in abstract) **[API]** —
  [arXiv:2305.15293](https://arxiv.org/abs/2305.15293).
- Amit et al. (Miller group): 1- and 2-level densities of newforms with
  error O(log^-5 R) and O(log^-2 R); universality broken at order 1/log R
  **[API]** — [arXiv:2508.21691](https://arxiv.org/abs/2508.21691).
- Dillon et al.: centered moments of weighted one-level densities, support
  (-1/(2n), 1/(2n)) **[API]** — [arXiv:2509.05810](https://arxiv.org/abs/2509.05810).
- Function fields: Andrade-Shamesaldeen, n-level density for hyperelliptic
  (symplectic) family via Mason-Snaith **[API]** —
  [arXiv:2607.06022](https://arxiv.org/abs/2607.06022).
- Dirichlet n-level: Hughes-Rudnick 2003 (mock-Gaussian, total support
  sum |supp| <= 2) is the classical result **[BG]**; no 2023-2026 paper
  extending Dirichlet n-level support (n >= 2) unconditionally was found.

**Quadratic / higher-order characters and other families (2023-2026)**
- Elliptic curves y^2 = x^3 - dx (David-Devin-Fazzari-Waxman): GRH,
  (-3/5, 3/5), average analytic rank <= 13/6; (-1,1) and 3/2 under a quartic
  Gauss sum conjecture **[API]** — [arXiv:2608.06286](https://arxiv.org/abs/2608.06286).
- Cubic fields (Ahlquist): under GRH support (-sigma, sigma), sigma < 1 (as
  stated), >= 75% non-vanishing **[API]** —
  [arXiv:2610.01837](https://arxiv.org/abs/2610.01837).
- Fixed-order characters over F_q(t) (David-Florea-Lalin): beat the (-1,1)
  barrier; >= 1/6 non-vanishing for cubic **[API]** —
  [arXiv:2506.07815](https://arxiv.org/abs/2506.07815).
- Ratios-conjecture one-level densities for cubic/quartic/quadratic Hecke
  families (Gao-Zhao, GRH): [arXiv:2311.08626](https://arxiv.org/abs/2311.08626),
  [arXiv:2402.17198](https://arxiv.org/abs/2402.17198),
  [arXiv:2404.05081](https://arxiv.org/abs/2404.05081) **[API]**.
- Quadratic Dirichlet (Ozluk-Snyder / Rubinstein / ILS-type (-2,2) under GRH,
  Katz-Sarnak symplectic) **[BG]**; no 2023-2026 arXiv paper extending the
  quadratic-character support over Q past 2 was found by these queries.

### Inferences
- The decisive 2022-2025 idea, common to DPR, DFS and CDFMS, is that the
  obstruction past the diagonal is a statement about primes in arithmetic
  progressions on average, and it can be attacked either by dispersion (DPR)
  or by zero-density estimates for Dirichlet L-functions (DFS, CDFMS). The
  latter is exactly the type of input (hybrid zero density near sigma = 1)
  that D'Souza's 0.9059 theorem carries as hypotheses (see Q2), which suggests
  a shared toolbox between "support extension" and "simple-zero kernel beyond
  bandwidth 1" in the Dirichlet family.
- Averaging over the level (or modulus) is what buys the largest supports
  ((-4,4) for q-averaged GL(2); 2 + 50/1093 for q in [Q/2,Q] Dirichlet).
  For a single prime modulus, nothing beyond (-2,2) unconditional is known
  to me, and DPR say their extra q-average is essential.

### Gaps
- Symmetric-square families: no 2023-2026 support record located by these
  queries (classical ILS-type results only) — UNVERIFIED gap.
- Holomorphic weight aspect (k ~ K averaged): current record not verified
  this session (ILS (-2,2)-type under GRH known [BG]).
- The exact numeric "unconditional improvement for holomorphic forms" in
  CDFMS needs the paper, not the abstract.
- Whether Baluyot-Chandee-Li (-4,4) is unconditional needs the paper.
- "Cited by" walks of ILS / Hughes-Rudnick / DPR not done; probable missed
  items in the n-level area.

## Q2. Zero-density estimates for families (near sigma = 1 and elsewhere), and post-2023 improvements

### Takeaway
Post-2023 progress in *family* zero-density is mostly in GL(n)/automorphic
families (Blomer-Thorner via relative trace formula; Pascadi-Thorner large
sieves for GL_n independent of Ramanujan) and in fixed-order or twisted
Dirichlet families (Corrigan-Zhao, Corrigan, Sun-Wang-Yu). For the plain
Dirichlet family the classical hybrid estimates (Montgomery 1969 /
Bombieri Theoreme 20; Jutila 1977 near sigma = 1; Huxley-Jutila) remain the
tools in use, e.g. in D'Souza.

### Cited Findings
- Classical Dirichlet family estimates, as read at the source by this
  project **[REPO: dsouza-assessment/README.md lines 85-148]**:
  (J) Jutila, Math. Scand. 41 (1977), Theorem 1: sum_{r <= R} sum*_chi
  N(sigma, H, chi) << (R^2 H)^{(2+eps)(1-sigma)} for 4/5 <= sigma <= 1;
  (M) Montgomery 1969 in Bombieri, Asterisque 18, Theoreme 20:
  << (H R^2)^{3(1-sigma)/(2-sigma)} (log HR)^A for 1/2 <= sigma <= 1.
- D'Souza (GitHub only, Oliverds321/simple-zeros v1.0, 3 Oct 2026; no arXiv
  or Zenodo id found) **[REPO]**: unweighted family of primitive chi of
  modulus q <= Q at T = (log Q)^A, A > 3: 0.7235 simple-on-the-line with no
  hypothesis (Thm 1.1); 0.9059137927 assuming (J) and (M) as displayed
  hypotheses (Thm 1.2). Zero-density input used to handle the kernel for
  1 < |alpha| <= 5/3 - 1/500. AI-produced by its own statement. **UNVERIFIED
  as a publication** (no persistent identifier).
- Blomer-Thorner, *Zeros of L-functions in families near the critical
  line*: relative trace formula + analytic methods -> zero density for
  GL(m) automorphic families; average analytic rank bounds; equidistribution
  of ordinates **[API]** — [arXiv:2410.17158](https://arxiv.org/abs/2410.17158).
- Pascadi-Thorner, *Large sieves for GL_n and applications*: GL_n large
  sieve not depending on Ramanujan; improved zero density near Re s = 1,
  log-free estimates for Rankin-Selberg families, improved density theorem
  for Langlands parameters **[API]** — [arXiv:2508.14888](https://arxiv.org/abs/2508.14888).
- Sun-Wang-Yu: unconditional Selberg-type (near sigma = 1/2) zero density for
  L(s, f x chi), chi mod prime; applied to moments and CLT of the argument
  **[API]** — [arXiv:2505.23573](https://arxiv.org/abs/2505.23573).
- Sun-Wang: level analogue of Selberg on S(t) for weight-2 newforms of prime
  level **[API]** — [arXiv:2407.14867](https://arxiv.org/abs/2407.14867).
- Corrigan-Zhao, zero-density for Dirichlet families with sparse moduli /
  fixed order, Bull. Aust. Math. Soc. 108 (2023) 224-235,
  doi:10.1017/S0004972722001617 **[API]** —
  [arXiv:2211.00260](https://arxiv.org/abs/2211.00260); Corrigan,
  fixed-order improvement via Weyl bound, Bull. Aust. Math. Soc. 110 (2024)
  252-261 **[API]** — [arXiv:2310.16518](https://arxiv.org/abs/2310.16518).
- Harcos-Thorner, new zero-free region for Rankin-Selberg L-functions,
  Crelle 822 (2025) 179-201, doi:10.1515/crelle-2025-0009 **[API]** —
  [arXiv:2303.16889](https://arxiv.org/abs/2303.16889).
- Dickinson: zero-density upper bound very close to the critical line via a
  twisted second moment, with a simple-zero proportion result (from search
  snippet only) — [arXiv:2211.06264](https://arxiv.org/abs/2211.06264)
  **UNVERIFIED content (snippet only)**.
- Kowalski-Michel (1999), Thorner-Zaman (log-free GL(n) family density,
  ~2017-2021) **[BG, ids not verified this session]**.

### Inferences
- For the Dirichlet family at polylog height the relevant inputs are
  hybrid estimates in (R^2 H); since H = (log q)^{2+eps} is tiny, the
  height aspect is free and the question is purely the q^2-exponent near
  sigma = 1 (Jutila's (2+eps)(1-sigma) is the "density hypothesis" exponent
  in the q-aspect for 4/5 <= sigma). Any improvement would have to come in
  the middle range 1/2 < sigma < 4/5, where Montgomery's 3/(2-sigma) is used.
- Over a single prime modulus (our setting) the family has q terms, not Q^2;
  the analogous large-sieve density estimates are weaker by the loss of the
  modulus average. This is the same q-average obstruction as in Q1.

### Gaps
- No post-2023 improvement of the hybrid Dirichlet-family exponent near
  sigma = 1 was found. Not confirmed absent: the Guth-Maynard (2024)
  large-value estimate for Dirichlet polynomials and its Dirichlet-character
  extensions were not searched in this session.

## Q3. Recent non-vanishing proportions at the central point

### Takeaway
Dirichlet, prime modulus: 5/13 (Khan-Milicevic-Ngo) still the record;
general moduli now 3/8 (Durkan-Pearce-Crump 2026); averaged over q:
> 0.51118 under GRH (DPR). Pratt's unconditional > 0.50073 is a claim
whose published proof has a reported error (status note under Cited
Findings, added 23 Nov 2026). GL(2)/GL(3)
and symmetric squares saw notable 2026 gains (Balkanova-Frolenkov 76.69%;
GL3 prime level 1/2 - eps).

### Cited Findings
- Khan-Milicevic-Ngo, *Nonvanishing of Dirichlet L-functions, II*: >= 5/13
  for primitive chi mod large prime, improving 3/8 (Khan-Ngo) **[API]** —
  [arXiv:1911.10268](https://arxiv.org/abs/1911.10268) (published 2022 per
  web sources; journal not confirmed this session).
- Durkan-Pearce-Crump, *Central non-vanishing of Dirichlet L-functions*
  (v3 26 Oct 2026, "missing AI declaration now included"): >= 3/8 - o(1)
  for all large q not = 2 mod 4; stronger under arithmetic conditions on q
  **[API]**; per a web snippet they extend 5/13 to some squarefree moduli
  (UNVERIFIED detail) — [arXiv:2609.06167](https://arxiv.org/abs/2609.06167).
- Bui 0.3411 for general moduli (prior record, per search summaries) **[BG]**.
- Leung: >= 35.9% for large squarefree smooth conductors, to appear
  Ramanujan J. **[API]** — [arXiv:2410.01713](https://arxiv.org/abs/2410.01713).
- Cech-Matomaki, *On optimality of mollifiers*: Michel-Vanderkam mollifier
  optimal among balanced two-piece; Iwaniec-Sarnak optimal among one-piece
  **[API]** — [arXiv:2501.12526](https://arxiv.org/abs/2501.12526).
- Cech-Matomaki, Math. Ann. (2023), doi:10.1007/s00208-023-02667-x:
  assuming an exceptional character, L(1/2, chi) != 0 for almost all chi mod
  q in a range of primes **[API]** —
  [arXiv:2303.05277](https://arxiv.org/abs/2303.05277).
- Averaged over q in [Q/2, Q]: Pratt [Pra19] 0.50073 unconditional; DPR
  0.51118 under GRH **[SRC: DPR p. 4]**. Pratt's arXiv id **UNVERIFIED**
  this session.
  **Status of the 0.50073, added 23 Nov 2026.** Pratt, arXiv:1804.01445,
  Algebra Number Theory 13 (2019) 227-249. The abstract of arXiv v2
  (17 Sep 2024) carries the author's notice of an error in the work and
  announces a correction; v2 is the latest version on 23 Nov 2026
  **[abs page read 23 Nov 2026]**. Cech-Matomaki, arXiv:2501.12526, p. 5
  **[SRC]**: the published argument contains a calculation mistake. A
  corrected proof posted elsewhere was not searched for. The figure is
  therefore not an established result at present, and DPR's comparison
  on their p. 4 predates the notice. The same warning is in
  literature-fixed-modulus.md. Found by an external source review
  (after-grh/paper/codex-referee-critique.md, last addendum).
- Earnst: positive proportion with root number in shrinking angular sectors
  (even chi, prime conductor) **[API]** —
  [arXiv:2603.22124](https://arxiv.org/abs/2603.22124).
- Bui-Florea-Milinovich: simultaneous non-vanishing of four twisted
  Dirichlet L-values, positive proportion under GRH **[API]** —
  [arXiv:2604.11941](https://arxiv.org/abs/2604.11941).
- Munsch-Shparlinski: non-vanishing over thin character subgroups **[API]** —
  [arXiv:2309.10207](https://arxiv.org/abs/2309.10207).
- Quadratic: Soundararajan (Annals 2000) 7/8 for d = 8k-type family **[BG]**;
  no 2023-2026 improvement over Q found. Related: Radziwill-Soundararajan,
  one-level-density non-vanishing upgraded to Keating-Snaith-size lower bounds
  **[API]** — [arXiv:2308.00169](https://arxiv.org/abs/2308.00169);
  Lesesvre-Suriajaya, explicit link between Rudnick-Sarnak density support and
  Keating-Snaith lower bounds **[API]** —
  [arXiv:2605.12688](https://arxiv.org/abs/2605.12688).
- Cubic Hecke (David-de Faveri-Dunn-Stucky): unconditional positive
  proportion, q = 1 mod 9 squarefree **[API]** —
  [arXiv:2410.03048](https://arxiv.org/abs/2410.03048).
- GL(2)/GL(3): Balkanova-Frolenkov sym^2, weight aspect, 70.37% -> 76.69%
  [arXiv:2609.09942](https://arxiv.org/abs/2609.09942); Maass sym^2 short
  intervals (7beta-2)/8 [arXiv:2609.11119](https://arxiv.org/abs/2609.11119);
  Wang-Wang, GL3 prime level, harmonic proportion >= 1/2 - eps
  [arXiv:2611.17891](https://arxiv.org/abs/2611.17891); Ye-Zhuang, ray class,
  >= 1/3 - o(1) [arXiv:2609.18220](https://arxiv.org/abs/2609.18220); Ghosh-Mitra
  GL3 x GL1 joint non-vanishing [arXiv:2610.20792](https://arxiv.org/abs/2610.20792)
  **[all API]**. GRH one-level-density non-vanishing: Chandee-Li-Milinovich
  (Q1), Paul 62.5%.

### Inferences
- The Dirichlet mollifier route seems saturated near 3/8-5/13 for a single
  modulus (Cech-Matomaki optimality results point the same way); exceeding
  1/2 currently needs either q-averaging (Pratt) or GRH + extended support
  (DPR). That mirrors the support picture of Q1.

### Gaps
- Iwaniec-Sarnak 1/3 and Bui 0.3411 not re-verified at the source here.
- Quadratic non-vanishing post-2023 over Q: none found; not proof of absence.

## Q4. Results combining one-level density with pair correlation or simple zeros

### Takeaway
Direct combinations are rare. The 2026 burst is on the simple-zero side
(Alpoge-Furman for zeta and primitive Dirichlet L-functions; Hua-Yang for the
prime-modulus family; Johns, D'Souza for conductor-averaged families), using
pair-correlation/Montgomery-Taylor kernels whose admissible bandwidth plays
the role that "support" plays in one-level density.

### Cited Findings
- Alpoge-Furman, *More than two thirds of the zeta zeros are simple and on
  the critical line* (v2 19 Aug 2026): >= 2/3 simple on the line, >= 5/6
  distinct; 0.6725 / 0.8362 with the Montgomery-Taylor window; extends to
  primitive Dirichlet L-functions; Lean 4; comment says proof "discovered
  autonomously by Claude" **[API]** — [arXiv:2608.13637](https://arxiv.org/abs/2608.13637).
  Project rule: cite at proof/Lean level for Props 5.2, 5.5 (af-review.md).
- Hua-Yang, prime-modulus family, heights (loglog q)^{1+eta}/log q up to
  (log q)^A, unconditional, C_MT ~ 0.6725, C_d ~ 0.8363 **[API]** —
  [arXiv:2608.16034](https://arxiv.org/abs/2608.16034); companion
  *Gevrey localization...* (API date 2026-08-18 despite 2609 id) **[API]** —
  [arXiv:2609.27808](https://arxiv.org/abs/2609.27808).
- Lamzouri, new proof of > 2/3 for zeta via a Hilbert-space inequality and the
  Baluyot-Goldston-Suriajaya-Turnage-Butterbaugh pair-correlation theorem
  **[API; REPO literature-sweep-2026-11.md]** —
  [arXiv:2609.02882](https://arxiv.org/abs/2609.02882); Knausgard, 83.9%
  distinct / 67.35% simple on the line for zeta **[API]** —
  [arXiv:2610.08965](https://arxiv.org/abs/2610.08965).
- Carneiro-Milinovich-Ramos, Fourier optimization for Montgomery's F(alpha,T):
  average in [0.9303, 1.3208] under RH; improves the analogous Dirichlet-family
  problem **[API]** — [arXiv:2310.01913](https://arxiv.org/abs/2310.01913).
- Bober-Ge-Milinovich, biased zero gaps in a density-zero subfamily of
  Dirichlet L-functions **[API]** — [arXiv:2610.31744](https://arxiv.org/abs/2610.31744).
- Classical background: Chandee-Lee-Liu-Radziwill, 91% simple zeros of
  primitive Dirichlet L-functions under GRH via asymptotic large sieve,
  Q. J. Math. 65 (2014) **[search result + REPO]** —
  [arXiv:1211.6725](https://arxiv.org/abs/1211.6725); DPR state their (-2,2)
  baseline comes from "[HR03, CLLR14]" **[SRC]**.
- Carneiro-Chirre-Milinovich: one-level density -> proportion of non-vanishing
  at low heights on the line, RKHS framework for all five symmetry types
  [arXiv:2109.10844](https://arxiv.org/abs/2109.10844) **[API, 2021]**.

### Inferences
- The Dirichlet q-averaged pair-correlation sum and the one-level density
  share the same off-diagonal: primes in APs averaged over moduli. DPR's
  dispersion bound (2 + 50/1093) and DFS/CDFMS zero-density inputs are thus
  candidate tools for extending the pair-correlation bandwidth in the
  conductor-averaged family (Johns/D'Souza setting); for a single prime
  modulus the q-average is missing.

### Gaps
- No paper found that proves an *unconditional* pair-correlation asymptotic
  for the Dirichlet family past bandwidth 2 (or past 1 at a fixed prime
  modulus); not confirmed absent.

## Q5. Explicitly flagged open problems, and approachable leads

### Takeaway
Papers flag: removing the q-average (DPR), the Fiorilli-Miller
de-averaging hypothesis (DPR), reaching (-2,2) unconditionally for Maass
(CDFMS: needs the Grand Density Conjecture), and reaching support 2 for
weight 2 holomorphic (DFS: Theta_2 ~ 1.866).

### Cited Findings
- DPR: "We make no progress on the de-averaging hypothesis (3) of
  Fiorilli-Miller, which remains a difficult open problem"; Theorem 1 "is
  expected to hold true without the extra averaging over q" **[SRC]** —
  [arXiv:2002.11968](https://arxiv.org/abs/2002.11968).
- CDFMS: (-2,2) for Maass conditional on the Grand Density Conjecture
  **[API]** — [arXiv:2505.18712](https://arxiv.org/abs/2505.18712).
- DFS: Theta_k -> 2 only as k -> infinity **[API]** —
  [arXiv:2210.15782](https://arxiv.org/abs/2210.15782).
- Lesesvre-Suriajaya relate support length to Keating-Snaith bounds
  **[API]** — [arXiv:2605.12688](https://arxiv.org/abs/2605.12688).

### Inferences (approachable leads, our judgement, not claims of the papers)
1. **Pair correlation for q in [Q/2,Q] past bandwidth 2 via DPR dispersion.**
   The off-diagonal is the same weighted prime sum; the q-averaged
   simple-zero families (Johns, D'Souza) could take a bandwidth boost of
   order 50/1093 without hypotheses. Check whether DPR's Theorem 1 machinery
   (Lemma 3 large-sieve + dispersion) applies with the extra height
   variable at T = (log Q)^{A}.
2. **Replace D'Souza's (J)+(M) hypotheses by DFS/CDFMS-style usage** — they
   are already theorems (the project's own reading: published statements);
   a careful audit could turn 0.9059 into an unconditional statement in the
   averaged family. (REPO says both match published statements; status of
   that being "unconditional" should be re-examined.)
3. **Fixed prime modulus, support beyond 2 or bandwidth beyond 1:** flagged
   as open by DPR (no q-average). Likely hard; any partial result here would
   directly feed our Part I setting.
4. **n-level / two-level density for Dirichlet past Hughes-Rudnick's total
   support 2** using dispersion: no recent paper found; plausibly within
   reach for q-averaged families by combining DPR with the combinatorics of
   Hughes-Rudnick/Hughes-Miller.
5. **Explicit first-zero bounds (Hiary-Zhao, Zhao)** combine with our
   simple-zero localization at near-microscopic heights (Hua-Yang range);
   a low-lying simple-zero statement (first zero simple for a positive
   proportion of chi) looks approachable.

### Gaps
- No systematic "open problems" section was read beyond DPR's introduction;
  the CDFMS, DFS and Baluyot-Chandee-Li introductions should be read for their
  own flagged problems.
- Items to verify before any citation in the article: Pratt 2019 id, Bui
  0.3411, Hughes-Rudnick ids, Soundararajan 7/8, Thorner-Zaman, Kowalski-Michel.
