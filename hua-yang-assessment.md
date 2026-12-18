# Assessment: Hua–Yang, arXiv:2608.16034v1

**Paper.** Zhixu Hua and Xiufan Yang, *Simple and distinct zeros in a prime-modulus
Dirichlet family at mesoscopic shrinking height*, arXiv:2608.16034v1 [math.NT],
posted 17 Aug 2026, 32 pp.

**File.** `external-review/hua-yang-2608.16034.pdf`,
md5 `88bfe0c24c4776ab4b0cf5c0158a7afb`, downloaded and read 19 Aug 2026.

**Our reference point.** `latex/family-theorem.tex` v2.4-draft: same family
(the $q-2$ nonprincipal characters mod a growing prime $q$, unweighted average),
windows $(T,2T]$ at polylogarithmic height
$(\log q)^{2+\varepsilon} \le T \le (\log q)^A$, main constant $2/3$ ($5/6$
distinct), MT-variant $0.6725007/0.8362503$ (Appendix D).

**One-line verdict.** Same family, same certificate layer, same constants —
**disjoint height regime** (their height $\to 0$, ours $\to \infty$). Nothing in
the paper reaches, claims, or sketches any $T \to \infty$ window. Not a scoop.

---

## 1. Regime disjointness

- **Exact window** (§1, eq. (2.1); Theorem 2.1, p. 3): $Q = \log q$,
  $T = Q^{-\alpha}$, $I = (T, 2T] = ((\log q)^{-\alpha}, 2(\log q)^{-\alpha}]$,
  for **fixed** $0 < \alpha < 1$, $q \to \infty$ through odd primes. Physical
  height tends to **zero**; $I$ contains $\asymp (\log q)^{1-\alpha}$ local mean
  spacings (abstract; §1). "Throughout, $\alpha$ and every auxiliary parameter
  are fixed before $q \to \infty$; the endpoint $\alpha = 1$ is not part of the
  theorem" (end of §1, p. 2).
- **Results** (Theorem 2.1, eqs. (2.4)–(2.5), p. 3):
  $\liminf \mathcal N^s_{0,q}/\mathcal N_q \ge C_{\mathrm{MT}} = \tfrac32 -
  \tfrac1{\sqrt2}\cot\tfrac1{\sqrt2} = 0.672500703679\ldots$ (simple
  critical-line), the same bound for distinct critical-line points
  $\mathcal N^*_{0,q}$, and $\liminf \mathcal N_{d,q}/\mathcal N_q \ge C_d =
  (1+C_{\mathrm{MT}})/2 = 0.836250351839\ldots$ (all distinct zero points, no
  location restriction), plus $\mathcal N_q = \frac{q(\log q)^{1-\alpha}}{2\pi}
  \{1+o_\alpha(1)\}$. Unconditional, family-level only ("No conclusion for an
  individual character follows", Remark 2.2, p. 4).
- **Anything above their regime?** No. There is no $T \to \infty$ statement, no
  constant-height statement, no polylog statement, no remark sketching an upward
  extension. §12 ("The endpoint $\alpha = 1$", p. 30) discusses only the
  **downward** boundary $T = Q^{-1}$ and explicitly says the analysis "neither
  proves nor disproves the corresponding fixed-normalized-window theorem" there.
  §13 (Conclusion, p. 31) restates the theorem with no further-work section.
- **Is our cell mentioned?** Once, in the introduction (p. 2), attributed to the
  superseded Anthropic version: "A superseded official version remarked that
  character averaging might permit heights that are powers of $\log q$, but did
  not carry out that regime [17, 19]. The present work supplies the mesoscopic
  one-prime-modulus implementation…". So the polylog cell is **mentioned as an
  uncarried-out remark of someone else's**, not claimed, not reached, not
  sketched. Our cell ($T \to \infty$ polylog) is untouched.

## 2. Mechanism overlap

- **Their Dirichlet-polynomial length**: $X = e^L = q^\lambda$ with $L = \lambda Q$
  and $0 < \lambda < 1$ **fixed** (eq. (2.7), p. 4; §5, p. 13). Since $X < q$,
  full-modulus character orthogonality is *exactly diagonal* for the
  $\chi\bar\chi$-classes: eq. (4.17)/(5.13),
  $\sum_{\chi \bmod q} |D_\chi(t)|^2 = (q-1)\sum_{n \le X} \Lambda(n)^2/n \ll qL^2$.
- **Congruence classes do appear** — the same four as our Lemma 4.4: table (7.3)
  (p. 19) lists $n \equiv m$, $nm \equiv \pm 1 \pmod q$. But at shrinking
  height they are dispatched cheaply:
  - $n \equiv m \pmod q$ with $n, m \le X < q$ forces $n = m$ → diagonal PNT
    term $\tfrac12(\log y)^2 + O(\log y)$ (Lemma 7.1, p. 18, via
    Johnston–Yang explicit PNT [3]) → the $\lambda^2\mathcal J(v)$ piece of the
    second moment (eq. (7.8)).
  - $nm \equiv \pm 1 \pmod q$: $nm \ge q+1$, so the phase integral obeys
    $|\int e^{-iu\log(nm)}du| \le 2/\log(nm) \ll Q^{-1}$ (eq. (7.9), p. 20);
    inversion mod $q$ on $[2,X]$ is a partial permutation, Cauchy–Schwarz
    (7.10) gives $\ll L^2$; total $O_\lambda(qL^2)$, negligible. Note (7.9) is
    height-independent — the ease comes from $X<q$ and normalization, not from
    the window being short.
- **The only PNT input** to the moments is Lemma 7.1 (they say so explicitly,
  §7 opening). No large sieve, no mean-value theorem, no genuine off-diagonal
  analysis. Everything height-specific lives elsewhere: the **denominator**
  (Hiary–Zhao argument bound $|{\rm avg}\,S(t,\chi)| < 1075$ for $|t| \le 1$,
  eq. (3.3), and the endpoint-safe count (3.4)) and the **bad-character
  deletion** (zero-density shells near the real axis, Lemma 3.4:
  $|\mathcal B_q| \ll q/Q^2$) are $|t| \le 1$ statements with no meaning at
  polylog height.
- **Shared vs. distinct layers vs. ours**: shared — Gabor lattice compression of
  Weil's Hermitian form (§5: Poisson–Gabor identity (5.6), $aL^2$
  normalization), the inertia rank–trace certificate (Lemma 8.2, Prop 8.3), and
  the window optimization $c_\lambda(v) = \lambda a(v)^2/(b(v)+\lambda^2
  \mathcal J(v))$ with extremizer $\cos(\sqrt2\lambda s)$ (§11). Distinct — the
  entire counting/denominator layer (theirs: Hiary–Zhao at $|t|\le 1$ + shell
  deletion; ours: polylog-height counting) and the prime-side weight analysis
  (theirs: diagonal + trivially bounded reciprocal class; ours: Lemma
  4.4/Lemma F with the $\min(T, 2/|\log(m/n)|)$ weights and the endgame
  $X < q/2$ case analysis). So: **certificate/window layer shared; prime-side
  class decomposition shared in form but not in analytic content; height layers
  disjoint.**

## 3. Provenance

- **Alpöge–Furman arXiv:2608.13637 is NOT cited.** The bibliography ([1]–[24],
  pp. 31–32) contains no Alpöge and no Furman. Instead the method is credited
  directly to the Anthropic manuscripts:
  - [17] Anthropic, *Learning more about Claude's mathematical capabilities*,
    research page, 10 Aug 2026, updated 13 Aug 2026 (accessed 16 Aug 2026);
  - [18] Claude, *More than two thirds of the zeros of the Riemann zeta function
    are simple and on the critical line*, Anthropic manuscript dated 11 Aug 2026,
    current revision linked 13 Aug 2026 (accessed 16 Aug 2026);
  - [19] Claude, the superseded 10 Aug 2026 version (historical official PDF).

  Intro (p. 2): "The finite compression of Weil's Hermitian form, the treatment
  of off-line orbits by inertia, and the rank–trace certificate follow the
  official Anthropic manuscript attributed to Claude … [18]."
- **AI-assistance disclosure**: none. Declarations (p. 31) cover funding
  ("no specific funding"), data ("not applicable"), and code ("no numerical
  computation or computer-assisted proof is a logical input"). Nothing about
  authorship assistance.
- **Authors/affiliations** (p. 32): Zhixu Hua, Changkong College, Nanjing
  University of Aeronautics and Astronautics (`hzx001@nuaa.edu.cn`); Xiufan
  Yang, School of Science, Nanjing University of Posts and Telecommunications
  (`B25100020@njupt.edu.cn`). Footnote p. 1: "contributed equally."
- **Our Zenodo deposit (doi:10.5281/zenodo.21980225)**: not cited — consistent
  with timing (their post 17 Aug 03:01 UTC precedes our deposit ~15:30 UTC).
  Nothing else of ours cited.
- Other notable citations: Hiary–Zhao [10] (arXiv:2512.14907v2), Zhao [4], [24],
  Bennett–Martin–O'Bryant–Rechnitzer [1], Montgomery [13], Conrey–Ghosh–Gonek
  [6], plus the classical Dirichlet-family literature ([5], [8], [15], [23], …).

## 4. Window profile / constant / certificate

- **Profile**: literally Montgomery–Taylor. Euler equation $v + \lambda^2 Kv = C$
  reduces to $v'' + 2\lambda^2 v = 0$; even extremizer
  $v^*_\lambda(s) = \cos(\sqrt2\lambda s)$ (eq. (11.2), p. 28).
- **Optimality**: **proved**, not just cited — global optimality within the
  variational class via a conditional-negative-definiteness identity plus an
  inline Dirichlet–Wirtinger inequality, giving strict convexity for
  $0 < \lambda \le 1$, hence the Euler solution is the unique global minimizer
  (§11, p. 28). Constant attributed to Montgomery [13] and Conrey–Ghosh–Gonek
  [6] (p. 29).
- **Certificate functional**: same $H(\lambda)$-type quotient,
  $c_\lambda(v) = \lambda a(v)^2/(b(v)+\lambda^2\mathcal J(v))$ (eqs.
  (2.10)/(7.15)); optimum $c^*_\lambda = \frac{\sqrt2\tan(\lambda/\sqrt2)}
  {1+(\lambda/\sqrt2)\tan(\lambda/\sqrt2)}$ (11.3); fixed-$\lambda$ bound
  $2 - 1/c^*_\lambda$ (Prop 11.1, p. 28).
- **Bandwidth / endgame**: $L = \lambda Q$, $\lambda < 1$ fixed. **No
  $\lambda(q) \to 1$ endgame** — explicitly excluded: "We never take
  $\alpha = \alpha(q)$, $\lambda = \lambda(q)$, $\theta = \theta(q)$, or a
  $q$-dependent window" (p. 4). They recover the $\lambda = 1$ constant by
  taking $\sup$ over fixed $\lambda < 1$ *after* the fixed-$\lambda$ theorem
  (p. 29), using continuity of $c^*_\lambda$. (Contrast: our v2.4 uses the
  endgame $\lambda(q)$, $X < q/2$.)

## 5. Correctness spot-check (hostile triage, not a full audit)

Nothing broken found. Checks performed:

- **Numerics**: $C_{\mathrm{MT}} = 3/2 - \cot(1/\sqrt2)/\sqrt2 = 0.67250\ldots$,
  $C_d = 0.83625\ldots$ — verified. Shell bookkeeping in Lemma 3.4
  ($\delta_0 = 24\log Q/Q$, $H_0 = Q$, $q^{-\delta_0/8} = Q^{-3}$, sum
  $\ll q/Q^2$) — verified line by line.
- **Second-moment bookkeeping**: (7.2) + (7.8) → (7.17) $\frac{qSLQ^2}{2\pi}
  \{b + \lambda^2\mathcal J(v)\}$; normalization by $a^2L^2$ → (7.16)
  $\frac{1-2\theta}{c_\lambda(v)}\mathcal N_q$ — dimensional analysis checks.
- **Rank–trace** (Lemma 8.2): $\|P+R\|_F^2 \ge 2\,{\rm tr}P - r + 4\,{\rm tr}R -
  4b$; verified on edge cases ($P = I_r, R = 0$ gives equality; $P = 0$,
  $R = {\rm diag}(1)$ holds) and the eigenvalue-pairing minimization
  $(p-1)^2 + x^2 + (4-2p)x$ / $(s-2)^2 + 1$ is correct.
- **Certificate arithmetic** (Prop 8.3): $M_\chi \le 3s_1 + 4s_2 + 4p$ against
  the four counting identities (8.5) — all three implications
  ($\mathcal N^s \ge M - 2\mathcal N$, etc.) verified directly using
  $m_j \ge 2$, $n_\ell \ge 1$.
- **Assembly** (10.7): coefficient $(1-2\theta)(4 - 1/c_\lambda(v)) - 2 \to
  2 - 1/c^*_1 = C_{\mathrm{MT}}$ as $\theta \downarrow 0$, $v \to v^*$,
  $\lambda \uparrow 1$ — consistent. Deletion cost $d|\mathcal B_q| \ll
  qQ^{-1-\alpha} = o(\mathcal N_q)$ — fine. Eigenvalue cap (10.4)
  $4x - x^2 \le 4$ is an identity — fine.
- **Error table** (§12, p. 30): each entry re-derived at order-of-magnitude
  level; all relative errors are negative powers of $Q$ or $q$ for fixed
  $\alpha < 1$. The table honestly identifies exactly which entries blow up at
  $\alpha = 1$.
- **External inputs I could not verify**: Hiary–Zhao's explicit constants
  (their (3.3) bound 1075 and Theorem 3.3's 4.79/4.12/1.73), and
  Bennett–Martin–O'Bryant–Rechnitzer's 0.22737-form (Lemma 3.6). Usage of both
  is hypothesis-checked in the text with explicit verification of every
  condition (p. 8), which is a good sign.

**Things BETTER than our treatment (worth learning):**

1. **Endpoint-safe extraction** (Lemma 3.2, p. 6): a common right shift
   $\eta_q$ of both window endpoints so neither is a zero ordinate — kills all
   endpoint half-weight conventions in one move. Cleaner than any endpoint
   discussion we have.
2. **Explicit exceptional-character deletion** (§3, Lemma 3.4): zero-density
   shells with fully explicit numeric constants ($\varepsilon = 1/5$,
   $\kappa = 1/12$), every hypothesis of the imported theorem checked inline.
3. **Self-contained rank–trace** (Lemma 8.2): the Ky Fan prefix inequality is
   proved inline in ten lines — no external matrix-analysis citation.
4. **Complex-sampling trace-norm tail** (§9, Lemma 9.1): exterior zeros removed
   in trace norm via genuine Fourier decay of $\widehat\phi$ at complex
   arguments, with an explicit warning against the "false finite-grid equality"
   (p. 22) and against naive complex polarization (p. 24) — two subtle bug
   classes named and dodged.
5. **Proved MT-optimality** (§11): convexity argument (conditional negative
   definiteness + Wirtinger) showing $\cos(\sqrt2\lambda s)$ is the unique
   global minimizer — we cite optimality; they prove it in half a page.
6. **Order-of-limits discipline + error-scale table** (§2.2, §12): "first
   $q \to \infty$ …, then $\theta \downarrow 0$, then smooth approximation,
   finally $\sup$ over fixed $\lambda < 1$" stated up front, and a table of
   every error term normalized by $\mathcal N_q$. A model for our §"uniformity"
   rewrite.
7. **Fixed-$\lambda$-then-sup instead of $\lambda(q)$ endgame** (p. 29): they
   never need a $q$-dependent bandwidth; continuity of $c^*_\lambda$ delivers
   the $\lambda = 1$ constant. Whether this works at polylog height depends on
   our case-(iv) endgame, but it is worth checking if it would simplify
   Appendix D.
8. **Complex Weil formula without parity/reality assumptions** (Prop 4.1,
   p. 10): polarized form proved once for the whole non-even complex test
   class, so no polarization convention hides in the matrix entries.

Minor stylistic quibbles only: the Hiary–Zhao constant 1075 is used as a
black box; Lemma 3.6 detours through an explicit-formula paper where a softer
classical bound would do; the paper's insistence on fixed parameters means the
$o_\alpha(1)$ rates are nowhere quantified (acknowledged in §12).

## 6. Taxonomy: Table 3 row and comparison paragraph

**Table 3 row** (our 4-column format: work / family / window / simple & on-line):

```latex
Hua--Yang 2026 \cite{HY26} & $\chi \ne \chi_0$ mod one prime $q$ &
$((\log q)^{-\alpha}, 2(\log q)^{-\alpha}]$, fixed $0 < \alpha < 1$;
height $\to 0$, $\asymp (\log q)^{1-\alpha}$ spacings &
$0.6725$ ($0.8363$ distinct) \\
```

**Comparison paragraph** (for §Relation to prior work):

> Hua and Yang \cite{HY26} treat the same family — the $q-2$ nonprincipal
> characters modulo a growing prime $q$, averaged without weights — in the
> window $I = ((\log q)^{-\alpha}, 2(\log q)^{-\alpha}]$ for fixed
> $0 < \alpha < 1$, and prove unconditionally the family lower bounds
> $C_{\mathrm{MT}} = 0.6725007\ldots$ for simple and for distinct critical-line
> zero points and $C_d = (1+C_{\mathrm{MT}})/2 = 0.8362503\ldots$ for all
> distinct zero points. Their cell is mesoscopic: the physical height tends to
> zero while the window contains $\asymp (\log q)^{1-\alpha}$ mean spacings —
> strictly between the Katz--Sarnak microscopic scale $1/\log q$ and constant
> height, and on the opposite side of $T \asymp 1$ from the polylogarithmic
> windows $(\log q)^{2+\varepsilon} \le T \le (\log q)^A$ of this article,
> where the height tends to infinity. Neither result contains the other, and no
> statement of theirs reaches any window with $T \to \infty$; their §12
> discusses only the downward endpoint $\alpha = 1$. The certificate constants
> coincide because the window/certificate layer is shared: both proofs run a
> finite Gabor compression of Weil's Hermitian form, an inertia-based
> rank--trace certificate, and the variational quotient whose extremizer is the
> Montgomery--Taylor profile $\cos(\sqrt2\lambda s)$ — a layer both works trace
> to the same source. The prime sides differ: both open the four congruence
> classes $m \equiv \pm n$, $mn \equiv \pm 1 \pmod q$ with polynomial length
> $q^\lambda < q$, but at shrinking height the off-diagonal classes reduce to a
> height-independent phase bound with a partial-permutation Cauchy--Schwarz,
> the diagonal PNT term being the only prime-side content, whereas the
> growing-height weights of Lemma~4.4 have no analogue there; conversely their
> denominator and deletion layers (argument bounds at $|t| \le 1$, zero-density
> shells near the real axis) are specific to height $\to 0$. They keep every
> auxiliary parameter fixed before $q \to \infty$ and take the supremum over
> fixed $\lambda < 1$ only afterwards; no $\lambda(q) \to 1$ endgame appears.

## Scoop verdict and race note

**SCOOP VERDICT: NO.** Nothing in the paper reaches or claims our
polylog-window result. Their theorem lives entirely at $T = (\log q)^{-\alpha}
\to 0$, $0 < \alpha < 1$ fixed; the only appearance of our cell is a citation
of the superseded Anthropic remark that character averaging "might permit
heights that are powers of $\log q$", flagged by them as "not carried out"
(p. 2). No secondary result, remark, or further-work item points upward.

**RACE NOTE: moderate, real.** Three signs they could head toward our cell:
(1) they have read the superseded Anthropic version closely enough to quote the
polylog remark — they know the cell exists and is open (they do not know it is
taken, our Zenodo deposit postdating their submission); (2) they frame their
paper as "the mesoscopic one-prime-modulus implementation" of the Anthropic
program, language that invites companion implementations in other regimes;
(3) most of their pipeline is regime-portable — the Gabor/certificate/
variational layers (§§5, 8, 11) carry over verbatim, and even their
reciprocal-congruence bound (7.9) is height-independent. What they would still
need for polylog height is exactly our hard part: the denominator counting and
character deletion at growing $T$ (their §3 is an $|t| \le 1$ construction)
and the off-diagonal weight analysis of our Lemma 4.4/Lemma F. Two-author
team, fast turnaround (they posted 4–7 days after the Anthropic manuscripts
they cite), explicit-constant fluency. Priority for us: get v2.4 posted.

## Addendum, 7 September 2026: what this file already contained, and what the article said

Section 2 above (25 August) recorded their (7.9)–(7.10) — "inversion
mod q on [2,X] is a partial permutation, Cauchy–Schwarz" — as the
mechanism for the classes nm ≡ ±1, and the paragraph quoted at the end
said "the prime sides differ ... the growing-height weights of Lemma 4.4
have no analogue there", written when their theorem was at shrinking
height. Version 2 extends their range to polylogarithmic height with
the same Section 7, so their prime-side second moment covers our
window by the same mechanism as our Sections 4–6. The article's
positioning through 2.4.7 ("their prime side proceeds by different
means: Selberg's family-averaged argument estimate and a zero-density
deletion in place of the congruence counting") compressed this
wrongly: Selberg and Hiary–Zhao are their denominator and good–bad
decomposition, not their second moment. And the involution argument
that replaced our fiber-count route on 5 September (2.4.4 remark,
2.4.6 proof) is their (7.10), public since 24 August and recorded in
this very file. Corrected in 2.4.8 with attribution (abstract,
Introduction, Section 2, Remark 4.5(iii), the proof of Lemma 4.4).
