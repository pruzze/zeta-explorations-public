# SCOPE — the symplectic port (Paper 3 scoping)

**Date: 24–25 Aug 2026.**

> **STATUS: SCOPING ONLY.** The project's standing start condition
> (NEXT-PAPER.md) is that Paper 3 does not begin before Paper 1 is on
> arXiv with at least one human expert reading behind it. Nothing in
> this file is a commitment; every mathematical claim below is
> CANDIDATE until it survives hostile verification. The hand
> computations in §4–§8 were done by a single agent in one scoping
> pass and have not been through the adversarial protocol.

**Commission.** Enumerate and evaluate variants of the prospective
quadratic-family (symplectic) paper along four axes — family, window,
statistic, prime-side engine — recommend one combination, and outline
it (OUTLINE.md in this directory). Inputs read: NEXT-PAPER.md,
the-landing.md (§1f, §2.6, §3), experiment-height-axis/RH-LANDSCAPE.md
entry 1 (corrected 24 Aug), latex/family-theorem.tex (the machine),
experiment-height-axis/MAP.md (the wall). Literature findings below are
from a dedicated research pass (confidence labels V/P/U as in
the-landing.md; see §12 honesty box).

**Confidence labels used below.** [V] verified against a primary
source; [P] probable (consistent secondary sources); [U] unverified;
[C] candidate — this scoping pass's own computation, sketch-level,
not hostilely verified.

---

## 1. The cell and why it is believed empty

From the-landing.md §1f/§3 (HIGH confidence, documented zero-hit
queries): **no on-line window proportion exists for the quadratic
family at any height** — not microscopic (all low-lying "on-line"
statements assume GRH), not mesoscopic, not polylog, not t-aspect.
The research pass re-attacked the emptiness claim and CONFIRMED it
with two further full-text negatives [V]: the strings "quadratic",
"symplectic", "real character" occur nowhere in CIS (Crelle 681,
2013), and "symplectic" occurs zero times in the July-2026
Conrey–Kwan–Lin–Turnage-Butterbaugh survey (arXiv:2607.00282);
fresh arXiv API sweeps returned zero hits, and the one near-miss
(arXiv:2605.09282, all characters mod P) remains withdrawn.
The structural reason doubles as the opportunity: there is no
unconditional asymptotic large sieve for quadratic characters
(Conrey–Rodgers need Lindelöf and reach Dirichlet-polynomial length
below 2), and every mollifier/Levinson route to such a theorem goes
through an ALS — CIS themselves state that their averaging is used
SOLELY to kill off-diagonal terms via orthogonality plus Möbius
sign-randomness, exactly the mechanism the quadratic family lacks
[V]. This project's machine does not use an ALS: its prime
side is a family average plus congruence-class counting. The blocking
lemma is not automatically blocking here — but its replacement is the
one genuinely new module, and this file's job is to say precisely what
that module must do and what it costs.

Framing discipline (NEXT-PAPER.md): cite the unitary precedent
(CIS 2013, Sono 2021, this project) as the occupied neighbour and
frame novelty as "the symplectic analogue" — never "first at polylog
height".

## 2. The machine, split into portable and non-portable parts

Paper 1 (latex/family-theorem.tex) factors cleanly:

**Family-blind (ports verbatim, conductor q ↝ conductor of χ_d):**
- the Weil explicit formula per lattice state (tex 1438–1476);
- the Gabor compression and the block/rank–trace certificate
  (lem:blocks tex 930, lem:ranktrace tex 956) — Sylvester inertia and
  the c = 2 counting inequality are symmetry-type-agnostic;
- the Gevrey window, strip bound and tail machinery (lem:gevrey
  tex 1150, lem:tail tex 1190, Appendix A tex 3003–3069) — stated
  per character with conductor-uniform constants;
- the window theory and the wall (MAP.md): D₀ ≍ l² (published) resp.
  D₀ ≍ l (K-box, verified pending integration), the two-sided
  linear-D₀ wall, the tail/buffer accounting;
- the assembly inequality and endgame (tex 1993–2114);
- the Lean certificate cores (RH-LANDSCAPE entry 1: the H₂ arithmetic
  is symmetry-type-agnostic up to the kernel).

**Family-specific (must be rebuilt):**
- Lemma "character sums" (lem:chars tex 1589): exact orthogonality
  mod q — replaced by a discriminant-average lemma (Poisson/Jutila);
- Lemma "averaged trace" Step 3 (tex 1502–1546): the congruence
  classes n ≡ ±1 (mod q) — replaced by the class n = perfect square;
- Lemma 4.4 (lem:offdiag tex 1757): the four congruence classes
  m ≡ ±n, mn ≡ ±1 (mod q) — replaced by a new class anatomy on
  mn = perfect square, plus a genuinely new non-square residual;
- step (R1)/(R6) of the reduction (tex 2115–2263): the orthogonality
  split and parity resolution — replaced by the Poisson split; the
  parity resolution *disappears* for the recommended family (§5);
- Lemma F / the (R2) majorant (tex 3070–3811): freestanding in
  Paper 1 by orthogonality; its quadratic analogue is NOT free and is
  a second consumer of the new engine (§8.4 — a finding of this pass).

## 3. Notation for what follows

Family 𝔉(D): χ_{8ℓ} for ℓ odd squarefree, smoothly weighted
Φ(8ℓ/D), Φ ∈ C_c^∞ supported in [1,2] — Soundararajan's family; all
characters even, conductor exactly 8ℓ. ⟨·⟩ denotes the Φ-weighted
family average. T = (log D)^{2+ε₀}; l = log(DT/2π) (per-character
conductors vary by O(1) across supp Φ — absorbed); λ ∈ (0,1) the
bandwidth; L = λl; X = e^L, so X = D^{λ(1+o(1))} at polylog T.
E(v; D) := ⟨χ_{8ℓ}(v)⟩ − σ(v)·1_{v=□} is the discriminant-average
error at frequency v, where σ(v) = ∏_{p|v} p/(p+1) is the standard
arithmetic factor (the density, within the family, of ℓ coprime
to v). H(λ) = 2 − m(λ), m(λ) = 1/λ + λ/3 (flat profile);
m*(λ) = (cot θ + θ)/√2, θ = λ/√2 (Montgomery–Taylor profile).

## 4. The structural findings of this pass [C]

These five observations organize everything; each was computed by
hand in this pass and needs hostile verification before any of them
is believed.

**4.1 Real characters merge the two product types into one class
condition.** In Paper 1 the χχ̄- and χχ-products produce distinct
congruence classes (m ≡ ±n vs mn ≡ ±1). For real χ_d both products
average to ⟨χ_d(mn)⟩: a single class condition, **mn = perfect
square**, with the two frequency types (m/n)^{iτ} and (mn)^{iτ}
retaining their distinct kernel weights (min(T, 2/|log(m/n)|) resp.
2/log(mn), exactly the (R5) weights of tex 2198–2226). This is the
precise sense in which "the diagonal is structurally different" —
and it is why the symmetry type is symplectic: the square class is
the χ_d(p)² = 1 phenomenon.

**4.2 The trace survives untouched.** The new class in the averaged
trace is n = p^{2k} ≤ X. Each single frequency n enters the trace
with kernel weight ≪ min(T, 2/log n) (same mechanism as the (R5)
weight extraction; checked against the Gabor geometric-sum structure,
including the near-X resonance, which the autocorrelation zero of
φ ⋆ φ at |x| ≥ L kills). Hence the square class costs
Σ_p Σ_k (log p/p^k)·O(1/(k log p)) = O(log log X) — utterly
negligible against the main term T·l/2π. The non-square single
frequencies n ≤ X ≤ D^{λ(1+o(1))} sit BELOW the conductor scale for
every fixed λ < 1, where the smooth discriminant average is
essentially exact (§7, engine tier 0): trace = ⟨N⟩(1 + o(1)) exactly
as in Paper 1 (lem:trace tex 1417).

**4.3 The certificate constants do not change.** The true diagonal
m = n enters with coefficient σ(n²) = ∏_{p|n} p/(p+1) instead of
Paper 1's exact 1. The deviation Σ_p (log p)²/(p(p+1))·(weights) is
O(1) absolute against a main term of scale L² — relative O(1/l²).
So the diagonal functional is m(λ)(1 + O(1/l²)) and the constant is
**the same H(λ)** — the pair 2/3 and 5/6 at λ → 1, 0.6725/0.8363
under the MT profile. The symplectic symmetry type does NOT alter
the certificate constants at polylog height: symplectic repulsion is
a central-point phenomenon at zero-spacing scale, and the window
(T, 2T] at T → ∞ sees a unitary-looking local density. The symmetry
type lives in the error anatomy (the square classes), not in the
constants. This answers, in advance, the referee question "should
the symplectic density not change 2/3?" — no, and the paper should
exhibit the square-class terms and their decay to prove it.

**4.4 The free range and the positivity threshold do not overlap —
there is no free theorem.** With a smooth discriminant weight, the
Poisson dual sum at frequency v is empty (error O_A(D^{−A})) for
v ≤ D^{1−ε}. Pairs have frequency mn ≤ X² = D^{2λ(1+o(1))}: the
entire prime side is orthogonality-for-free **iff λ < 1/2**. But the
certificate yields a positive proportion iff H(λ) > 0, i.e.
**λ > 3 − √6 = 0.5505…** (flat; MT: 0.5502 — the threshold is
profile-robust, since the 1/λ diagonal-normalization term dominates
at small λ for every profile). The gap (1/2, 0.5505] is real and
narrow: the whole paper reduces to an engine that beats the trivial
discriminant-average bound on non-square pair frequencies
v ∈ (D^{1−ε}, D^{2λ}] — power-saving territory, not log-savings
(Pólya–Vinogradov pair-by-pair gives the off-diagonal
≪ D^{2λ−1+o(1)}, a positive power of D over budget for λ > 1/2).

**4.5 The constant is a dial on the engine's reach.** Define
[C, this pass]:

> **Hypothesis J(σ)** (the dual estimate; "J" for Jutila). For
> X² = D^σ, with c_n = Λ(n)/√n and the (R5) kernel weights
> w(m,n) ≤ 2πbL·[min(T, 2/|log(m/n)|) + 2/log(mn)]:
>   Σ_{m,n ≤ X, mn ≠ □} c_m c_n w(m,n) E(mn; D) = o(Tl),
> together with its pointwise-in-τ companion for the (R2) majorant
> (§8.4). [Refined in OUTLINE.md after the §8.1 dual-structure
> finding: the estimate is demanded of the remainder AFTER the
> square-index dual term J_□ is extracted, and J_□ is computed
> separately — see the restated hypothesis there.]

Then the theorem delivered is H(σ/2), and the dial reads
(dist = (3 − m(λ))/2, the distinct-zeros certificate; MT variants in
parentheses; computed and checked numerically this pass):

| σ (pair-frequency reach) | λ₀ = σ/2 | H(λ₀) flat (MT) | dist flat (MT) |
|---|---|---|---|
| 1 − ε (free tier) | < 1/2 | negative — **no theorem** | — |
| 1.1010 = 2(3−√6) | 0.5505 | 0 (0.0009) | 1/2 threshold |
| 6/5 | 3/5 | **2/15 ≈ 0.133** (0.135) | 17/30 ≈ 0.567 |
| 4/3 | 2/3 | **5/18 ≈ 0.278** (0.280) | 23/36 ≈ 0.639 |
| 3/2 | 3/4 | **5/12 ≈ 0.417** (0.419) | 17/24 ≈ 0.708 |
| 8/5 | 4/5 | 29/60 ≈ 0.483 (0.486) | 89/120 ≈ 0.742 |
| 2 − ε | → 1 | **2/3 (0.6725)** | 5/6 (0.8363) |

Sanity check: σ → 2 reproduces Paper 1's constants exactly, in both
profiles. Note λ₀ is FIXED in this paper (no λ → 1 endgame dance),
so H(λ₀) is attained without the O(1/log log) endgame loss — the
o(1) rate is set by the engine and by l/T alone.

**Calibration against the frontier [V, research pass]:** the only
asymptotic-quality average of long quadratic Dirichlet polynomials
is Conrey–Rodgers (arXiv:2208.01783): length exponent η < 2 ONLY,
and under the Lindelöf Hypothesis for the L(s, χ_d), with η ≥ 2
unreachable even conditionally. Unconditional J(σ) at σ → 2 would
outstrip that — strong evidence that the 2/3 constant is NOT the
honest first target. Two counterweights keep σ → 2 from being
declared impossible: J(σ) needs only o(1)-quality bounds for
Λ-supported kernel-weighted coefficients, not CFKRS-quality
asymptotics for divisor coefficients; and Shen–Stucky
(arXiv:2402.01497) have an UNCONDITIONAL fourth-moment asymptotic
for the family via a fourth-moment variant of the quadratic large
sieve with diagonal/off-diagonal cross-cancellation — proof that
unconditional technology at comparable depth exists. The honest
first target remains the smallest viable dial setting, with the
constant stated as H(λ₀) and improved by anyone who can push σ.

## 5. AXIS 1 — the family

**(a) All fundamental discriminants |d| ≤ D.** The maximal claim.
Costs: parity blocks return (d > 0 even, d < 0 odd — two subfamilies,
(R6) analogue needed), the fundamental-discriminant condition is a
μ²-sieve on top of everything. The Poisson engine is identical.
Verdict: correct GENERALIZATION REMARK, wrong first theorem.

**(b) d = 8ℓ, ℓ odd squarefree (Soundararajan's family).**
All characters even (positive prime-to-2 fundamental discriminants
of this shape) — the parity resolution (R6) disappears; conductor
exactly 8ℓ; the discriminant-average lemma is literally
Soundararajan 2000's **Lemma 2.6** (an EXACT identity, not an
estimate — the research pass corrected an earlier "Lemma 2.2"
reference and verified the statement verbatim) [V].
The family occupying the state-of-the-art central-point results
(87.5% nonvanishing) — the natural "same family as the neighbours"
choice. Verdict: **RECOMMENDED.** State the theorem here; remark
that other shapes differ by bookkeeping (a second parity block).

**(c) Prime discriminants (Conrey–Soundararajan setting, or
Baluyot–Pratt's p ≡ 1 mod 8).** Often technically easier for
MOMENTS (μ²-condition trivial, mollifier support clean). For THIS
machine it is strictly worse, and the research pass makes the
rejection decisive [V]: Poisson summation over a sparse (prime)
discriminant set does not exist; Baluyot–Pratt (JEMS 24 (2022)
369–460 — NOT Crelle; nonvanishing ≥ 9.64%, effective) buy it back
by inserting an upper-bound SIEVE by positivity — which is why
their second moment is an order of magnitude (two-sided within a
factor 4), never an asymptotic, and their asymptotic needs RH+GRH.
A certificate that consumes the second moment as m(λ)(1 + o(1))
cannot absorb a sieve's constant-factor loss: the sieve route is
STRUCTURALLY fatal here, not merely harder. Their prime-sum engine
(Page's theorem / Jutila's zero-density / Vaughan + Heath-Brown
large sieve in three regimes, θ < 1/2 forced by the large sieve's
Q-term) confirms the difficulty pricing. Verdict: not this paper;
revisit only if a loss-free prime-discriminant average appears.

**(d) Quadratic twists of a fixed GL(2) object.** Orthogonal
symmetry type, GL(2) coefficients in every prime sum, central-point
vanishing subtleties (root numbers). the-landing ranks GL(2)-family
cells expensive. Verdict: out of scope for Paper 3.

**(e) Function-field analogue (hyperelliptic ensemble).** The cell
is OCCUPIED for the native statistic: Bui–Florea (arXiv:1605.07092,
Trans. AMS 370 (2018)) have simple zeros ≥ 3/2 − cot(1/√2)/√2 =
0.672501… — exactly the Montgomery–Taylor constant, obtained by
solving Montgomery's extremal problem at support (−1,1); their
nonvanishing 0.9427 = (19 − cot(1/4))/16 sits at support (−2,2)
[V — closed forms verified by the research pass]. Corrections
adopted from that pass: degree 2g+1 only; the "(1/3, 1)" is a
support-parameter range for lower-order terms, INSIDE Rudnick's
range, not an extension; no n-level densities; unimproved since
2016 (41-citing-paper sweep). One actionable inference [U, the
research pass's own]: the Chirre–Gonçalves–de Laat SDP optimisation
of the same extremal problem (0.6792) should transfer to the
ensemble with no new arithmetic input — a cheap raise candidate for
the SEPARATE companion note. A port of THIS machine there is a
"raise/stress-test" project (the-landing #3), already queued in
NEXT-PAPER's cheap-items list; it is ALSO the natural laboratory to
test §4.4's free/positive gap where every object is a finite
computation (the FF-WALL protocol). Verdict: companion note, not
Paper 3 — but run the FF pilot of J(σ) BEFORE committing to the
number-field paper (§11, the go/no-go night).

## 6. AXIS 2 — the window

Decided by the verified wall theory, not by taste (MAP.md):

- **Polylog height T = (log D)^{2+ε₀}, window (T, 2T].**
  Direct analogue of Paper 1; the tail/buffer accounting, the A5–A8
  admissibility table shape, and the D₀ ≍ l² envelope import
  verbatim with q ↝ 8ℓ. If v2.5+ integrates the K-box window, the
  floor (log D)^{1+ε} is inherited for free. **RECOMMENDED.**
- **Mesoscopic shrinking height (Hua–Yang analogue).** The wall
  says the plain certificate dies below T ≍ log D (buffer D₀·l vs
  budget Tl, two-sided theorem); entering it requires zero-density
  deletion — Hua–Yang's §3 mechanism, their signature regime. Also
  the low-height square-class terms grow (the symplectic deviation
  becomes live as T → 0). Doable-looking but strictly harder AND
  politically adjacent to the one external adopter of the
  architecture. Verdict: no.
- **Fixed height.** Same wall (buffer/budget at T fixed vs l → ∞
  fails); the window would still contain ~ Tl/2π → ∞ zeros per
  character, but the certificate architecture cannot pay the buffer.
  Verdict: no — blocked by the same two-sided theorem.
- **t-aspect, d fixed.** No family average, so ⟨χ_d(mn)⟩ never
  appears and the machine has no prime side at all (a single L needs
  the AF route, which is Theorem B territory, already occupied).
  Verdict: not this machine's cell.

## 7. AXIS 3 — the statistic

The certificate natively outputs **simple-and-on-line** (s₁ ≥ H·N)
and **distinct** (N_d ≥ (3−m)/2·N) in one pass — exactly the
statistics where mollifier methods pay the linear-length penalty
(CKLT Rem. 1.15 is the same phenomenon one family over). In the
quadratic family even the GRH-conditional low-lying literature has
NO simplicity statement (densities give nonvanishing, not
simplicity) [V-absence, the-landing §1f]. So:

- **Simple-and-on-line + distinct: RECOMMENDED** (native, maximally
  differentiated from what a future ALS-based competitor would get).
- On-line only: strictly weaker than what the machine outputs;
  state as corollary, not headline.
- Low-lying density statement: different cell (microscopic), whole
  literature is GRH-conditional there; the machine's window cannot
  reach it (AXIS 2). Do not claim.
- A remark quantifying §4.3 (the symplectic square-class terms decay
  at polylog height) is worth a subsection: it is the paper's
  "where the symmetry type went" explanation.

## 8. AXIS 4 — the prime-side engine (the crux)

The options, with the honest assessment. The object to control is
E(v; D) at non-square v, linearly summed against Λ-supported,
kernel-weighted pair coefficients (Hypothesis J(σ) of §4.5).

**8.1 Smoothed Poisson/Jutila over d.** The base engine, and not
optional: Möbius-split the squarefree condition (truncated at Y,
cost D/Y), Poisson-summate ℓ mod v under the smooth weight. This is
Soundararajan 2000 **Lemma 2.6** — an exact identity [V]. The dual
sum has a verified THREE-TIER structure [V, research pass]:
- **k = 0:** nonzero iff v = □ (G₀(p^β) = φ(p^β) for β even, 0 for
  β odd) — the diagonal, with the σ(v) density factor;
- **generic k ≠ 0:** negligible, because (k|·) is non-principal —
  and for v ≤ D^{1−ε} the Φ̂-decay kills the whole dual (tier 0:
  free orthogonality below the conductor);
- **k = perfect square:** a GENUINE additional off-diagonal main
  term, not error — Soundararajan isolates it in his §5.3, and
  Fiorilli–Parks–Södergren's phase transition at support 1 is the
  same phenomenon in density language. Soundararajan notes these
  terms do NOT arise for non-quadratic twists (ψ(·)(k|·) stays
  non-principal) — this is THE structural symplectic/unitary
  difference, quotable in the introduction.
Consequence for this paper: Hypothesis J must be stated for the
dual remainder AFTER the k = □ term is extracted, and the k = □
term itself must be computed and charged to the certificate budget
— it is main-term-sized in moment computations, its size under our
Λ-supported kernel-weighted coefficients is UNKNOWN, and its sign
matters (the second moment enters the certificate negatively, so an
uncancelled positive secondary term would reduce H). This is a
go/no-go computation (§11). What the base engine does NOT do by
itself: reach any σ > 1.

**8.2 Sharp discriminant cutoff.** Pólya–Vinogradov per frequency
(≪ √v log v, D-independent) is enough for the TRACE (single
frequencies ≤ X < D) even unsmoothed, but for pairs it is exactly
the trivial bound §4.4 shows fails. The cost of sharpness is
exactly quantified in the literature [V]: Soundararajan's
second-moment error degrades from D^{1/2+ε} (smooth) to D^{5/6+ε}
(sharp, via the Y = Z = D^{1/6} approximation — re-derived by the
research pass), i.e. a 1/2-power saving collapses to a 1/6-power.
Verdict: smooth weight in the theorem statement, as the entire
density literature does; sharp-cutoff variant declared a
corollary-grade gap.

**8.3 The dual range σ > 1: Gauss sums, reciprocity, and the
quadratic large sieve.** The genuinely new module (M2 in
OUTLINE.md). Structure found in this pass [C]:

- **The named off-the-shelf frontier is Jutila's mean-value
  bound** [V]: Σ_{n ≤ N, n ≠ □} |Σ_{d ≤ D} χ_d(n)|² ≪ N·D·log¹⁰N
  (Jutila 1981, eq. (3.4)) — unconditional, and the reason
  single-frequency sums (hence the trace, and the one-level density
  at support < 1) are free for all σ < 1. Applied to J(σ) by
  grouping pairs by v = mn and Cauchy–Schwarz [C, this pass]:
  Σ_v |b_v|² ≈ T·l⁵ (the near-diagonal T-capped pairs dominate) and
  Σ_{v ≤ D^σ, v ≠ □} |E(v)|² ≪ D^{σ−1} log¹⁰, giving a total
  ≈ T^{1/2} l^{5/2} D^{(σ−1)/2} polylog against budget o(Tl):
  **deficit D^{(σ−1)/2 + o(1)}, i.e. ≈ D^{0.0505} at the minimum
  viable dial** — a hair, but a power-of-D hair. (An earlier
  Gauss-sum-trivial route in this pass gave D^{0.15}; the CS+Jutila
  route supersedes it.) J(σ) for σ > 1 sits exactly at the frontier
  BEYOND Jutila's bound — that is the precise "what must be new".
- Structure available to beat it [C]: the oppositely-signed kernel
  weight factorizes under the τ-integral (min(T, 2/|log(m/n)|)
  arises from ∫_T^{2T}(m/n)^{iτ}dτ), so the weighted pair sum
  against any fixed dual frequency is a POSITIVE quadratic form in
  τ-twisted prime sums; after reciprocity, Heath-Brown's 1995
  quadratic large sieve applies on the DUAL side, where its (MN)^ε
  loss is affordable because the dual side is an error term. Trap
  noted [V]: the clean ‖a‖² form of Heath-Brown is the
  squarefree-supported Corollary 1 (the general Corollary 2 carries
  the square-detecting bilinear RHS Σ_{n₁n₂=□}|a a|); our
  coefficients live on prime powers — apply Corollary 1 to the
  prime part, split prime powers off trivially. Candidate imports
  for the missing cancellation: Shen–Stucky's cross-cancellation
  between diagonal and off-diagonal (their unconditional fourth
  moment, arXiv:2402.01497) [V-existence]; Wilson's neutralised
  large sieve (arXiv:2506.22667 — though its gain regime N² ≪ M is
  the wrong way around for us) [V-existence]. Feasibility of
  closing D^{0.05+} at the threshold: UNKNOWN — a real research
  risk, narrow enough to be testable in a bounded experiment (§11).
- **Why not Heath-Brown on the whole second moment** (the referee
  will ask): the certificate needs the second moment as an
  asymptotic upper bound with constant 1 + o(1) (H(λ) is a
  difference of exact constants); the large sieve's (MN)^ε loss
  multiplies the main term and destroys it. The large sieve is
  usable only on the residual AFTER the Poisson main term is
  extracted — which is exactly the "generality traded for
  unconditionality" answer to "what replaces the ALS", and belongs
  in the introduction (NEXT-PAPER framing note).

**8.4 A finding: the (R2) majorant is a second consumer of the
engine [C].** Paper 1's Lemma F proves ⟨ν²⟩ ≪ l² freestanding from
orthogonality. The quadratic analogue expands into the same
non-square pair residual WITHOUT the oscillation weights (pointwise
in τ), needing only O(l²) — a comparable budget to J(σ)'s o(Tl) at
polylog T. At λ₀ < 1 the single frequencies are all sub-conductor,
so the square part gives O(l²) cleanly; the residual again needs the
dual range. Consequence: J(σ) must be stated with a pointwise-in-τ
companion (it is in §4.5), and the (R2) decoupling argument of
Paper 1 (acyclicity, tex 2227–2251) must be re-audited in the port —
the decoupling that made Lemma F freestanding is NOT free here. This
is the second-hardest step after 8.3 and was invisible before this
pass.

**8.5 Multiple Dirichlet series (Čech; Diaconu–Whitehead
technology).** Settled NEGATIVELY by the research pass [V]: MDS
buy moments, secondary terms, and error quality — they do NOT
extend the range of individual character-sum averages. Four
verified evidence lines: (i) Čech's MDS-based one-level density
stops at exactly the same support-2 wall as Poisson (two unrelated
methods, identical threshold); (ii) Čech names the bottleneck as
meromorphic continuation of a TRIPLE Dirichlet series in ℂ³, not
character sums; (iii) the MDS object sums the discriminant variable
into an L-function from the outset — no operation returns
Σ_d χ_d(n₀) for fixed n₀; (iv) Čech's own bare character-sum lemma
is the classical one, in a heuristic appendix. (Also: the
unconditional MDS continuations cover moments k ≤ 4; ratios/long
polynomials need GRH/GLH.) The one honest opening: a future
several-complex-variables advance on the triple-DS continuation
could move the wall — not something this paper waits for. Verdict:
not an engine for M2; cite in the introduction as the third
independent confirmation that the wall at σ = 1-per-frequency is
real.

**8.6 Prime discriminants as engine simplification.** Rejected —
see §5(c): it simplifies the sieve, not the character sum; for this
machine the character sum is everything.

## 9. Variant combinations seriously considered

Notation: [family | window | statistic | engine].

### V1 — 𝔉(D) = {χ_{8ℓ}} | polylog | simple+distinct | Poisson + dual (RECOMMENDED)

- **Transfers verbatim:** certificate layer, Gevrey/tail/window
  theory, assembly inequality, admissibility-table discipline, Lean
  certificate cores; trace Steps 1–2; diagonal evaluation shape
  (m(λ) via the source's §5.4 import, unchanged constants §4.3).
- **Newly built:** M1 the discriminant-average lemma (standard [V],
  low risk); the square-class anatomy replacing Lemma 4.4 (new but
  elementary — five classes, §OUTLINE 6; Brun–Titchmarsh is the one
  new classical import; medium-low risk [C]); the trace square-class
  bound (routine-shaped [C]); M2 = Hypothesis J(σ) for some
  σ > 1.101 (the crux, UNKNOWN feasibility — §8.3); the (R2)
  majorant re-derivation (§8.4).
- **Expected difficulty:** weeks-to-months, dominated by M2; all
  other modules together are comparable to one Paper-1 revision
  round.
- **Occupancy risk:** LOW for the cell (verified-absence sweep,
  §1); MODERATE race risk — Hua–Yang know the architecture and the
  symplectic cell is the obvious next move for them too.
- **Theorem it yields:** see §13 (the candidate statement, constant
  H(λ₀) on the dial of §4.5).

### V2 — prime discriminants | polylog | simple+distinct | prime-sum engine

Transfers the same; the engine becomes character sums over primes
(reciprocity + bilinear methods). No free tier at all, and the only
known unconditional restoration of Poisson over primes — the
Baluyot–Pratt sieve-positivity device — is an upper-bound sieve
whose constant-factor loss the certificate's m(λ)(1 + o(1))
requirement cannot absorb (§5c): structurally blocked as things
stand, not merely harder. The theorem statement would be the same
shape in a thinner family. Risk of occupancy: none found
[V-absence]. NOT recommended; revisit only if a loss-free
prime-discriminant average appears.

### V3 — 𝔉(D) | mesoscopic | simple+distinct | Poisson + dual + zero-density deletion

Everything in V1 plus Hua–Yang's §3 deletion mechanism to pass the
wall, plus live symplectic deviation terms at low height. Strictly
a superset of V1's difficulty; steps on the only external adopter's
signature regime. NOT recommended (revisit as a possible JOINT
object — MAP.md already flags Zone D shells as the natural
collaboration frontier).

### V4 — hyperelliptic ensemble | g → ∞ | simplicity | exact FF orthogonality

The cell's native statistic is simplicity (RH is Weil's theorem) and
it is occupied at 0.6725 (Bui–Florea) — a port would be a raise
attempt, not first-in-family. Cheap, decisive, Lean-friendly, and
the right PILOT for the free/positive gap (§11) — but it is the
companion note / experiment, not Paper 3. (If the certificate beats
0.6725 there, that is a fine bonus paper; its ceiling is the same
0.682 class ceiling.)

### V5 — quadratic twists of a fixed newform | any | any | —

Orthogonal type, GL(2) arithmetic, root-number strata. Graveyard-
adjacent for this toolkit (the-landing §3 pricing). Rejected.

## 10. Recommendation

**V1**, with the dial honesty of §4.5 built into the paper's
structure from day one: the paper states Hypothesis J(σ) as a named,
self-contained estimate, proves it for the largest σ the M2 campaign
can reach, and states the theorem with constant H(σ/2). Planned
fallback ladder: σ ≥ 6/5 → H = 2/15 (already first-in-family and
publishable); σ ≥ 3/2 → 5/12 (PRZZ-strength constant, symplectic);
σ → 2 → 2/3 (NOT expected — beyond the conditional ALS frontier,
§4.5 calibration; treat as the programme's ceiling, not the paper's
promise). If M2 stalls below σ = 1.101: **no theorem exists on this
route** — declare the failure honestly in a memo and stop; the
free-tier λ < 1/2 machinery alone yields nothing (H < 0), and no
amount of window shopping changes the threshold (§4.4,
profile-robust; consistent with MAP.md's "stop shopping for
windows").

Reasons for V1 over the field: it is the only combination that is
simultaneously (i) in a verified-empty cell, (ii) supported by the
already-verified wall/tail theory with zero new window work,
(iii) equipped with a free base engine (tier 0) so that every module
except M2 can be built and verified independently, and (iv) honest
about exactly one concentrated research risk, which is testable
cheaply (§11) before commitment.

## 11. The go/no-go criterion (one bounded night, before any commitment)

NEXT-PAPER.md priced "a single scoping night" to convert the cost
estimate from guess to number. This pass sharpens what that night
must decide — it is exactly the M2 feasibility question:

1. **FF pilot:** run the J(σ) analogue in the hyperelliptic ensemble
   (exact Gauss sums, finite dual), where the free/positive gap of
   §4.4 is a finite computation. If the gap cannot be crossed THERE
   (with exact character sums!), the number-field M2 is dead on
   arrival — the cheapest possible falsification.
2. **Number-field skeleton:** write the dual sum at λ₀ = 0.5505 + δ
   explicitly (Möbius split, Poisson via Soundararajan Lemma 2.6,
   reciprocity), run the bilinear/large-sieve accounting of §8.3
   with real constants, and see whether the D^{(σ−1)/2} ≈ D^{0.05}
   deficit [C — this pass's CS+Jutila number] closes, shrinks, or
   grows under one honest pass.
3. **The k = □ secondary term:** compute the square-index dual
   contribution to the weighted pair sum at σ slightly above 1
   (§8.1). Three possible outcomes, all informative: it is o(Tl)
   (Hypothesis J stands as stated); it is main-term-sized with
   known sign (the dial constant acquires a computable correction
   and H(λ₀) must be re-derived); it is main-term-sized and
   uncontrolled (the route needs restructuring before any
   commitment).
4. Hostile-verify §4.2–§4.4 of this file (the trace weight claim,
   the threshold, the merged-class structure) — they are the load-
   bearing candidates everything above sits on.

Both files in this directory are inputs to that night, not
replacements for it.

## 12. Honesty box

- Everything labelled [C] is single-agent scoping mathematics:
  the merged-class structure (§4.1), the trace square-class weight
  (§4.2), the O(1/l²) diagonal deviation (§4.3), the λ < 1/2 free
  tier and the 3−√6 threshold (§4.4), the dial table (§4.5 —
  numerics re-computed and checked against Paper 1's constants at
  σ = 2), the square-class anatomy sizes (OUTLINE §6), the
  τ-factorization idea and the CS+Jutila deficit accounting
  D^{(σ−1)/2} (§8.3 — in particular the Σ|b_v|² ≈ Tl⁵ estimate),
  and the (R2)-majorant finding (§8.4). None has been hostilely
  verified. The deficit exponent could move in either direction.
- Literature claims are labelled V/P/U. The [V] labels in §§1, 5,
  8 come from a dedicated six-question research pass (24 Aug) that
  read the primary sources (Soundararajan 2000 in full; Heath-Brown
  1995 from the journal scan; Baluyot–Pratt; Bui–Florea source
  LaTeX; Fiorilli–Parks–Södergren; Čech; Conrey–Rodgers) and
  additionally verified numerically: the (19 − cot(1/4))/16 =
  0.94273 closed form (settling a number two earlier project
  documents flagged as uncertain — it is simultaneously
  Katz–Sarnak's constant, the GRH-optimal support-2 value, and
  Bui–Florea's constant; Özlük–Snyder's published 15/16 is the
  naive-Fejér value at the same support), the −½φ(0) symplectic
  term as literally the n = p² diagonal, and the smooth/sharp
  D^{1/2} vs D^{5/6} error optimization. Citation traps recorded by
  that pass and adopted here: Sound's Poisson lemma is 2.6 (2.2 is
  the AFE); Baluyot–Pratt is JEMS 24 (2022) 369–460, not Crelle;
  Heath-Brown's Theorem 2 is the FOURTH moment; a paper
  "CIS, mean value of L(1/2,χ) for real characters" does not exist
  (conflation of Jutila 1981 with Conrey–Farmer–Soundararajan);
  Sono has no quadratic-family moment paper. The research pass is
  itself agent work, not hostile-Fable-verified.
- The load-bearing absences (no on-line proportion in the family at
  any height; no unconditional quadratic ALS) are the-landing's,
  HIGH confidence, now with three independent confirmations (§1).
- No constant appears above without a computation: H-values and
  thresholds from the dial script (recorded in the session; re-run:
  the three-line computation in §4.5's caption), Paper-1 line
  numbers from the 24 Aug working tree.
- What is genuinely UNKNOWN and stated as such: the reachable σ
  (§8.3); MDS transferability (§8.5); whether the (R2) decoupling
  can be restructured to dodge §8.4 (three candidate routes listed
  in OUTLINE §8).

## 13. Pointer

The recommended paper's section-by-section outline, import map with
tex line ranges, and the full candidate theorem statement are in
OUTLINE.md in this directory.
