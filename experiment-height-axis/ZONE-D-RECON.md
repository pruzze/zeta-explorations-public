# ZONE D RECONNAISSANCE — shells at intermediate heights, 1 ≪ T ≪ log q

**Date:** 23–24 Aug 2026 (night session).
**Author:** Claude (research session, zeta-explorations), for Fredrik Prüzelius.

> **STANDING RULE FOR THIS MEMO.** These findings are COLLABORATION
> MATERIAL for the open channel with Hua and Yang (letters/yang-reply.md
> records the invitation, sent 23 Aug). If this reconnaissance leads
> anywhere, the findings are to be shared into that channel, not raced
> to solo publication. The memo is reconnaissance for a joint attack,
> and it is written to be shareable with the collaborators.

**Epistemic status.** Candidate mathematics throughout (house rule: no
claim below is citable before it survives a hostile Fable
verification). Every quantitative claim carries a confidence label and
a derivation or a pointer to one; constants are computed, not guessed.
This is a map of requirements and available technology, not a proof.

**Inputs read for this memo:** MAP.md, VERDICT-V2.md (incl. the 23 Aug
addendum), VERDICT-W1.md, hua-yang-assessment.md, Hua–Yang
arXiv:2608.16034 §§2–3 (pp. 5–9, read from the PDF on file),
latex/family-theorem.tex (lem:gevrey / lem:tail / cor:tail, lem:trace,
the case-(iv) block and Table 4), plus the literature survey in §3.2
below.

---

## 0. The question, and the answers in one screen

The verified map (MAP.md, revised 23 Aug): certificate territory is
T ≥ (log q)^{1+ε} (pending integration); Wall 2 at T ≍ log q is
two-sided for the present architecture (linear-D₀, log-integral
budget, VERDICT-V2); Hua–Yang (HY) live at |t| ≤ 1 and do **not**
crush off-line zeros by envelope decay — they **delete** bad
characters via zero-density shells (their Lemma 3.4) and control the
denominator by averaged argument bounds (Hiary–Zhao). Zone D is the
band 1 ≪ T ≪ log q. Question: what would a deletion-based treatment
need at T ≍ (log q)^θ, 0 < θ < 1?

Writing Q := log q, l := log(qT/2π) = Q(1 + O(θ log Q/Q)), the six
findings:

1. **Counting survives all of Zone D** [HIGH]. The denominator remains
   avg N = (T/2π)(l + 2log2 − 1)(1+o(1)); the per-character
   argument-principle error is O(Q) against a count ≍ TQ/2π, so the
   relative error is ≈ 1.43/T (explicit, via
   Bennett–Martin–O'Bryant–Rechnitzer). The threshold is **T → ∞**,
   i.e. θ = 0, not any positive θ. Family-averaged argument bounds
   (Hiary–Zhao/Selberg) are needed only at T = O(1). §2.

2. **Deletion technology already covers Zone D** [HIGH]. Hiary–Zhao's
   explicit Selberg-type density estimate (HY's Theorem 3.3 import) is
   valid for heights up to q^{1/4−ε} — five orders of structure beyond
   anything Zone D needs — and down to σ − 1/2 ≍ 1/log q, with the
   window length outside the power of q. HY's Lemma 3.4 construction
   ports essentially verbatim; in fact at Zone D heights a single flat
   deletion level δ₀ = 48 log Q/Q protecting heights up to Q² suffices
   (no shell grading needed), deleting ≪ q/Q⁵ characters. §3.

3. **Deletion genuinely relaxes the wall** [MEDIUM-HIGH]. It abandons
   exactly premise (2) of the V2 lower-bound argument (the blind strip
   charge e^{L/2}), replacing it by a polylog charge Q^{48λ} in a near
   zone. The tail then needs only polylog suppression, and the buffer
   collapses from D₀ ≍ L to D₀ ≍ (log log q)² (Gevrey/Ingham) or
   ≍ log log q (K-box, pending its ‖φ''‖₁ audit). §4.1–4.2.

4. **The wall telescopes; it does not vanish** [MEDIUM]. Every known
   density estimate near σ = 1/2 has the shape
   count ≪ q^{1−cδ}·(window)·(log powers), which forces deletion width
   δ ≫ log log q / log q; hence a residual strip charge ≥ Q^{c'},
   hence (by re-running V2's own Poisson-budget lower bound at the
   weaker suppression level) D₀ ≳ log log q. The shell method's
   natural floor is **T / log log q → ∞**; the sliver
   1 ≪ T ≲ log log q is the new wall, one exponential level down. §4.2, §5.

5. **The prime side is the real open front** [the key finding]. In our
   verified bookkeeping the case-(iv) class (mn ≡ ±1 mod q) costs
   ≈ 210 Q² absolute against the budget o(Tl) — a criterion rate
   ≈ 1.3·10³·Q/T (VERDICT-W1), i.e. a prime-side floor T ≫ Q that
   deletion does not touch. In HY's verified bookkeeping the **same
   congruence class with the same height-independent phase bound**
   costs O(1) per character relative to their moment normalization —
   nonbinding at every height. The two hostile-verified accountings of
   the same object differ by a factor Q². Reconciling them is the
   single most valuable — and cheapest — joint work item: it decides
   whether Zone D's prime side is free or walled. §4.3.

6. **Verdict** [MEDIUM]: contingent on finding 5 resolving in the
   HY-direction, a shells-at-intermediate-heights theorem at the full
   constant 2/3 looks assemblable from known technology for **every**
   fixed θ ∈ (0,1) — indeed for all T with T/(log log q)² → ∞ — with
   grotesque but finite thresholds q₀ at small θ. If finding 5
   resolves the other way, deletion alone opens nothing below T ≍ Q
   and the joint attack must rebuild the certificate's moment slot
   first. Division of labor in §5.3.

---

## 1. Setting and notation

Family: the q−2 nonprincipal characters mod a growing prime q,
unweighted average. Window I = (T, 2T], T = Q^θ, 0 < θ < 1 the target
regime. Bandwidth L = λl, X = e^L, endgame λ = λ(q) → 1⁻ (article
convention) or fixed λ < 1 then sup (HY convention). Window class as
in the article: 0 ≤ φ ≤ 1, plateau, ramps of width ≤ 2w, supp ⊆
[−L/2, L/2]. D₀ = buffer between the certificate window I' and the
counting window I. A zero is ρ = 1/2 + δ_ρ + iγ (so δ_ρ is its
distance off the critical line; HY's δ). Strip charge: an off-line
zero at |δ_ρ| = y costs e^{L y} in the tail (article lem:gevrey /
lem:tail Step 2; identical mechanism in HY §9).

Throughout, "HZ" = Hiary–Zhao, *Unconditional estimates on the
argument of Dirichlet L-functions with applications to low-lying
zeros*, arXiv:2512.14907 (the paper HY import as their (3.3) and
Theorem 3.3).

---

## 2. The counting / denominator side

### 2.1 What replaces avg N ≍ Tl/2π: nothing — the same formula, verified down to bounded T

The Riemann–von Mangoldt shape is uniform in the conductor. Per
character, with N^sym_χ(U) the symmetric count to height U, the
explicit Bennett–Martin–O'Bryant–Rechnitzer theorem (as quoted and
hypothesis-checked in HY Lemma 3.6, p. 9, which we have verified
line-by-line against their PDF) gives, for primitive nonprincipal χ
and ℓ(U) = log(q(U+2)/2π) > 1.567,

  |N^sym_χ(U) − (U/π)log(qU/2πe) + χ(−1)/4|
    ≤ 0.22737·ℓ(U) + 2log(1+ℓ(U)) − 0.5.

Differencing at U = 2T and U = T and pairing χ with χ̄ (HY Lemma 3.1
— conjugation reverses ordinates), the one-sided window count per
conjugate pair is

  N_χ(T,2T] + N_χ̄(T,2T] = (T/π)(l + 2log2 − 1) + E,
  |E| ≤ 2·[0.22737·ℓ(2T) + 2log(1+ℓ(2T)) − 0.5] = 0.455·Q·(1+o(1)).

**Cross-check** [HIGH]: the main term (T/π)(l + 2log2 − 1) is exactly
2× the per-character (T/2π)ℓ₁ with ℓ₁ = l + 2log2 − 1 of
lem:trace Step 2 — the two derivations agree.

So the denominator at T = Q^θ is

  avg N = (T/2π)(l + 2log2 − 1)·(1 + O(1.43/T)) ≍ Q^{1+θ}/2π,

and the **relative counting error is ≈ 1.43·Q^{−θ}** [HIGH; constant
1.43 = 0.455π from the display above]. The brief's threshold question
has a clean answer:

- the window holds ≍ TQ/2π zeros; the per-character error is
  ≈ 0.46 Q;
- the error eats the count iff T = O(1) — the **exact threshold is
  T ≍ 2π·0.455 ≈ 3, an absolute constant**, and *every* θ > 0
  survives with room ≍ Q^θ.
- Hua–Yang's heavier tool — the family-averaged argument bound
  |avg S(t,χ)| < 1075 (HZ, valid |t| ≤ 1), which buys an O(1)
  *averaged* error — is required only for T = O(1), i.e. for the
  sliver below Zone D. At intermediate heights the classical
  per-character bound is already affordable. (HZ "also recall
  Selberg's broader O_ε(1) estimate in a larger height range" — HY
  p. 6. Pinning that range is joint work item **J3**: it is the
  natural tool for the residual sliver T ≍ 1..log log q.)

### 2.2 The certificate's trace calibration [MEDIUM-HIGH, needs hostile re-derivation]

The article's denominator is not the raw count but the family-averaged
trace, calibrated by lem:trace: avg tr Ĝ = avg N·(1 + O(𝒯_q)),
𝒯_q ≪ l/T + q^{−1/2+o(1)}. **As stated**, l/T = Q^{1−θ} blows up in
Zone D and the calibration dies at θ ≤ 1.

But inspection of the proof (Step 2, tex ~1480–1500) shows the chain
actually produces an **absolute** error O(l): the Riemann-sum end
effect is O(h·μ_κ(2T)) = O(1), the per-entry Stirling variation sums
to O(1) absolute, the archimedean integral–count gap is
∫μ_κ − N_χ = O(log qT) = O(l). Against avg N ≍ Tl/2π that is relative
O(1/T), not O(l/T); the stated l/T is lossy bookkeeping that the
θ > 1 regime never needed to sharpen. The prime half of the trace
(Step 3–4) is ≪ l·(√X/q + q^{−1/2}) relative, and √X/q ≤ √(T/2π)/√q
at λ ≤ 1 — harmless at every polylog T.

**Claim C-TRACE** (candidate): 𝒯_q ≪ 1/T + q^{−1/2+o(1)}, uniformly
in λ, hence the trace calibration survives all θ > 0.
*Work item O1 (our side): re-derive lem:trace Step 2 with the
absolute-error accounting and put it through hostile review; this is
a rewrite of one display, no new mathematics expected.*

---

## 3. The deletion side

### 3.1 What deletion must deliver in Zone D

Delete every χ that has a zero at distance ≥ δ off the line anywhere
the tail can see it — i.e. at heights up to the far-zone cutoff H₀
where blind envelope decay takes over (§4.1: H₀ ≈ 0.14 Q² for
Gevrey-2). Requirements: (a) the density estimate must be nontrivial
at σ = 1/2 + δ with δ as small as possible; (b) valid at heights
covering [0, 2T + H₀] ⊂ [0, Q²·O(1)]; (c) the number of deleted
characters must be o(q/Q^{1+θ}·q)-negligible after weighting by
per-character certificate cost (§4.4).

### 3.2 The technology shelf (best known q-aspect zero density, evaluated near σ = 1/2)

Let N(σ,T,χ) count zeros with β ≥ σ, |γ| ≤ T. Write σ = 1/2 + δ.

- **Montgomery** (Topics in Multiplicative Number Theory, 1971,
  Thm 12.1): Σ_{χ mod q} N(σ,T,χ) ≪ (qT)^{3(1−σ)/(2−σ)} log⁹(qT) for
  1/2 ≤ σ ≤ 4/5. Near the line the exponent is
  3(1−σ)/(2−σ) = 1 − (4/3)δ + O(δ²): saving factor (qT)^{−(4/3)δ}
  against a log⁹ overhead. Nontrivial deletion needs
  (qT)^{(4/3)δ} ≫ T log⁹(qT), i.e. **δ ≥ (3/4)(θ + 9 + ε)·log Q/Q**.
  Usable in Zone D, constants inexplicit.
- **Huxley** (1972–75): (qT)^{(12/5)(1−σ)} log^A. A large-values
  refinement whose gain lives at σ ≥ 4/5-ish; near 1/2 it is *weaker*
  than Montgomery's 12.1 (exponent 12/5·(1/2 − δ) = 6/5 − (12/5)δ > 1
  for small δ — trivial there). Not a Zone D tool.
- **Jutila** (1970s, density-hypothesis-range results): quality
  (qT)^{(2+ε)(1−σ)} for σ near 1. Same verdict: the near-1 technology
  does not see the near-1/2 regime.
- **Log-free / Linnik-type** (Linnik 1944; Gallagher, Invent. Math.
  1970; later Motohashi, Heath-Brown):
  Σ_{q≤Q₀} Σ*_χ N(σ,T,χ) ≪ (Q₀²T)^{C(1−σ)}, no log factors. Decisive
  near σ = 1 (Linnik's theorem, exceptional characters); **useless
  near 1/2** — at σ = 1/2 + δ the bound is (Q₀²T)^{C/2}·(qT)^{−Cδ}
  with C/2 ≫ 1, far above the trivial count qT·Q. Their only Zone D
  role: reassurance that Siegel-type characters (δ_ρ near 1/2, γ near
  0) are inside any deleted set — which the shell definition below
  covers anyway.
- **Selberg-type, near the line** — the right family. Selberg (1946,
  for ζ): N(σ,T) ≪ T^{1−(σ−1/2)/4} log T, uniformly down to
  σ = 1/2: nontrivial for δ ≫ log log T/log T. The modern *explicit
  q-aspect* version is **Hiary–Zhao Theorem 2** (arXiv:2512.14907; =
  HY Theorem 3.3, verified against their PDF p. 7): for
  0 < ε ≤ 1/4, 0 < κ < ε/2, q ≥ q₀(κ), if

    σ ≥ 1/2 + 5/(8κ log q),  |t₁|,|t₂| ≤ q^{1/4−ε},
    t₂ − t₁ ≥ 1.73/(κ log q),

  then

    Σ_{χ≠χ₀} N(σ; t₁,t₂; χ)
      < (4.79κ + 4.12/(2(t₂−t₁)log q − 1.73/κ))
        · q^{1−2κ(σ−1/2)} (t₂−t₁) log q.

  Three structural virtues, each load-bearing for Zone D:
  (a) valid down to δ ≍ 1/log q — arbitrarily near the line;
  (b) heights to q^{1/4−ε}: Zone D needs heights O(Q²) —
  **the height range is a non-issue by a margin of
  exp((1/4−ε)Q) / Q²**;
  (c) the window length (t₂−t₁) multiplies *outside* the power of q,
  so short windows at any height are proportionally cheap.
- **Not applicable**: Dickinson (Mathematika 2024) improves Montgomery
  for σ ∈ (1/2, 69/128] via mollified twisted second moments, but in
  the regime T > q — the t-aspect-dominant world, disjoint from
  polylog heights. Cited here so nobody re-derives the wrong hope.
- **Conjectural ceiling**: even the q-analogue Density Hypothesis
  (Σ_χ N ≪ (qT)^{2(1−σ)+ε}) only improves the constant in front of
  δ (4/3 → 2); it does not change the δ ≍ log Q/Q scale. Only a
  quasi-GRH zero-free strip of width ≫ log Q/Q near the line would.
  **The deletion-width floor δ ≫ log log q / log q is structural for
  all known and all conjectured-short-of-GRH technology.** [HIGH]

**Answer to "is nontrivial deletion possible at all near σ = 1/2":
yes — at width δ ≍ log log q / log q and no narrower.** [HIGH]

### 3.3 The trade-off, computed (δ vs deleted count vs certificate loss)

Port HY's Lemma 3.4 with our height parameters. In Zone D the shells
simplify: take a **single flat level**

  δ₀ = 48 log Q / Q  (i.e. HY's A = 2 in δ₀ = 24A log Q/Q),
  protection height H* = q^{δ₀/24} = Q².

*Definition.* χ is **bad** iff L(s,χ) has a zero with |δ_ρ| ≥ δ₀ and
|γ| ≤ Q². (Functional-equation symmetry ρ ↦ 1 − ρ̄ makes one-sided
witnesses suffice, as in HY p. 7–8.)

*Count.* HZ Theorem 2 at κ = 1/12, σ = 1/2 + δ₀, t₂ = −t₁ = Q²:
hypotheses hold for large q (δ₀ = 48 log Q/Q ≥ 15/(2Q) ✓;
Q² ≤ q^{1/20} ✓; 2Q² ≥ 20.76/Q ✓); the parenthetical prefactor is
bounded (≈ 0.40 + o(1)); and q^{−2κδ₀} = q^{−δ₀/6} = Q^{−8}. Hence

  |B_q| ≪ q^{1−δ₀/6} · Q² · Q ≪ **q · Q^{−5}**.   [HIGH — same
  arithmetic as HY's verified Lemma 3.4, one substitution]

*What survives.* Every good χ has all its zeros up to height Q²
within δ₀ = 48 log Q/Q of the critical line. The strip charge for any
tail zero in the near zone is

  e^{L|δ_ρ|} ≤ e^{λ l δ₀} = Q^{48λ(1+o(1))} — polynomial in log q,

in place of the blind e^{L/2} = q^{λ/2}. That single substitution is
the entire mechanism. (HY need graded shells H_j = q^{δ_j/24} because
at A = 1 their protection height is only Q; at A = 2 the flat level
already protects to Q², which covers the whole near zone of §4.1 —
Zone D is *simpler* than their construction, not harder.)

*Cost.* Deleted characters are removed from numerator and denominator
of the family average. With the per-character weight of §4.4
(≤ C·Q^{1+θ}), total deletion cost ≪ q Q^{−5}·Q^{1+θ} ≪ q Q^{−3+θ},
relative to the family total q·TQ/2π: **relative loss ≪ Q^{−4}**.
Nothing at leading order. If more room is ever needed, δ₀ = 24A logQ/Q
gives |B_q| ≪ qQ^{1−3A} at strip-charge price Q^{24λA} — every extra
unit of A costs a fixed extra power of log q in the charge and buys
three powers in the deleted count. The trade is linear-for-linear on
the log Q/Q scale; there is no cliff. [MEDIUM-HIGH]

---

## 4. The certificate side after deletion

### 4.1 The two-zone tail (the lemma that must be written)

Post-deletion, lem:tail splits at H₀:

- **Near zone, D ∈ [D₀, H₀]** (heights ≤ 2T + H₀ ≤ Q²): every
  surviving zero has |δ_ρ| < δ₀, charge ≤ Q^{48λ}. Shell density is
  the same conductor-uniform A₀ log(q(2T+t+3)) ≤ A₀·(1+o(1))·Q as
  today. Requirement (Gevrey-2, c_ϱ = 2/3):

    C·Q^{48λ+1}·D₀·e^{−(4/3)√(wD₀)} ≤ Q^{−K}
    ⟺ (4/3)√D₀ ≥ (49 + K + o(1))·log log q
    ⟺ **D₀ ≈ (9/16)(49+K)²(log log q)²** — e.g. ≈ 1520(log log q)²
    at K = 3 ((9/16)·52² = 1521). With the K-box window (suppression e^{−wD₀/e},
    VERDICT-V2 — pending the ‖φ''‖₁ consumer audit, PHIPP-AUDIT):
    **D₀ ≈ e(49+K)·log log q ≈ 140 log log q**. The Ingham safe
    window sits between the two, D₀ ≍ (log log q)^{1+o(1)}.
- **Far zone, D > H₀**: blind strip charge q^{λ/2} exactly as today,
  paid by envelope decay at distance H₀:
  (4/3)√H₀ ≥ λl/2 + K log log q ⟹ **H₀ ≈ (3λl/8)² ≈ 0.14 Q²** — the
  *same* quantity that is currently the buffer D₀ of cor:tail,
  relocated to a cutoff that costs nothing: H₀ carries no budget term
  because the zeros in [D₀, H₀] are charge-capped by deletion, and
  the zeros beyond H₀ are killed by the envelope alone. Consistency:
  2T + H₀ ≤ Q² for large q ✓ (this is what fixes A = 2).

The j > T / j ≤ T split of lem:tail Step 4 and hypothesis A6
(D₀ ≤ T) go through with the new D₀ ≪ T. [MEDIUM — the lemma is a
rewrite of an existing verified proof with one new case split; this is
work item **O2** and precisely the growing-T analogue of HY's §9
("complex-sampling trace-norm tail"), which realizes the identical
two-zone logic at |t| ≤ 1. Their §9 is the template; our
conductor-uniform density input and Gevrey envelope are the
ingredients.]

### 4.2 Does deletion relax the linear-D₀ wall? Yes — and the wall telescopes

The V2 lower bound (VERDICT-V2 addendum, audited) rests on three
premises: (1) pointwise suppression at adversarial zero positions,
(2) the blind strip charge e^{L/2}, (3) the Paley–Wiener window
class. Deletion abandons **premise (2) and only premise (2)**: the
adversarial off-line zeros near the window are no longer in the
family. The wall's inference then reruns at the weaker suppression
level: the certificate still needs |φ̂| ≤ Q^{−c'} ≈ e^{−c'·log log q}
on [D₀, 2D₀], and the *same* Poisson–Nevanlinna budget argument
(TV(φ) = 2, φ̂(i) ≥ e^{L/2−2w}/2, negative-log mass ≤ π(2w+1)+3)
yields

  (c'·log log q)/(8D₀)·2·(1/2) ≤ π(2w+1) + 3
  ⟹ **D₀ ≥ c'·log log q / (8π(2w+1) + 24)** — at w = 1, ≈ c'·loglog q/100.

[MEDIUM — this is V2's own derivation with e^{−L/4} replaced by
Q^{−c'}; it needs the same independent audit the original got.]

So the new two-sided situation is **D₀ ≍ log log q** (up to the
Gevrey square): the wall does not vanish, it *telescopes one log
level down*. Combined with the budget D₀·l = o(Tl) — equivalently,
paying a fixed buffer fraction and removing it in a second limit, HY
style — the shell method's natural domain is

  **T / log log q → ∞** (K-box) or **T/(log log q)² → ∞** (safe
  windows),

which contains every fixed θ ∈ (0,1). The residual sliver
1 ≪ T ≲ log log q is the new wall for this method class, and its
premises are now: (1) pointwise suppression [kept], (2') a strip
charge that cannot go below Q^{c} because the deletion width cannot
go below ≍ log Q/Q (§3.2, structural), (3) the PW class [kept].
Breaking *it* would require yet another premise to fall.

### 4.3 THE OPEN FRONT: the prime side, and a Q² discrepancy between two verified bookkeepings

Deletion fixes the zero side. It does nothing for the prime side, and
here the reconnaissance found the sharpest — and most collaboration-
shaped — open question.

**Our verified account** (VERDICT-W1, article Table 4 row 3): the
mn ≡ ±1 (mod q) class enters with per-pair weight ≤ 2πbL·2/log(mn) ≤
4πbL/log(q−1) and pair structure S = Σ Λ(m)m^{−1/2}r(m)^{−1/2} ≤
(8+6√2)(1+o(1))·Q (Prop W1); assembled: off-diagonal ≈ 4πb·16.5·Q² ≈
**210 Q² absolute, against the budget o(Tl)** — criterion rate
≈ 1.3·10³·Q/T. In this bookkeeping the prime side *alone* forces
T ≫ Q: Zone D is shut regardless of deletion.

**Hua–Yang's verified account** (their (7.9)–(7.10), p. 20; verified
in hua-yang-assessment §5): the *same* class, with the *same*
height-independent phase bound |∫ e^{−iu log(nm)} du| ≤ 2/log(nm) ≪
1/Q, is dispatched by partial-permutation Cauchy–Schwarz at total
O_λ(qL²) unnormalized — per character ≈ 2πbλ³Q², the **same absolute
size as ours** — but measured against their second-moment
normalization it is O(1) per character relative, i.e. ≈ 1/(TQ) of the
main term: **nonbinding at every height**, including T → 0.

Same object, same size, two verified verdicts differing by exactly
the ratio of the two budget conventions: our o(Tl) (count-normalized)
versus their o(N_q·(b+λ²𝒥)) after the a²L² moment normalization — a
factor ≍ L² = λ²Q². Both cannot be the operative truth for a Zone D
certificate. Two resolutions, with opposite consequences:

- **(R-a)** Our o(Tl) requirement is lossy: the case-(iv) term
  actually enters the final criterion through the moment slot
  (Frobenius/second-moment side), where the natural budget carries
  the extra L², and the correct Zone D rate is ≍ 1/(TQ). Then the
  prime side is free everywhere in Zone D and finding 6's assembly
  goes through. Things to check on our side: the exact slot of the
  4πb per-pair weight (tex ~1871), the pair-count convention flagged
  in VERDICT-V1, and whether lem:44's o(Tl) target was inherited from
  the trace budget out of convenience rather than necessity.
- **(R-b)** The trace-based certificate genuinely charges the
  off-diagonal against the count (e.g. because our certificate
  consumes ‖Ĝ‖_F² whose main term is ≍ count, not ≍ count·L²). Then
  no deletion helps below T ≍ Q, and a Zone D theorem requires
  adopting HY's moment-quotient certificate c_λ(v) =
  λa(v)²/(b(v)+λ²𝒥(v)) wholesale at growing T — a rebuild of our
  §§4–5, not a patch.

**This is joint work item J1, and it is cheap**: each team knows its
own normalization cold; one exchange of the two budget lines,
side by side, resolves it. Confidence that one of (R-a)/(R-b) is the
full story: HIGH. No position is taken here on which. [We note,
without weight, two soft hints toward (R-a): HY's certificate
delivers the same constants 0.6725/0.8363 from the same layer with
the O(1)-cost bookkeeping; and the empirical flatness W(q) ≈ 2.4 of
case_iv_numeric.log sits far below the 210 Q² ceiling.]

Everything else on the prime side *improves* as T decreases: the
m ≡ ±n classes are empty at the X < q/2 endgame (A5 is easier at
smaller T: (1+ε₀)(log log q)² < log q relaxes); the trace's prime
half shrinks (§2.2); and at θ < 1 one can even afford
λ = 1 − c·θ log Q/Q with X < q/2 and constant loss O(log Q/Q) → 0.

### 4.4 Deletion-compatibility of the family average [MEDIUM]

A worry we checked and retired: deleting B_q breaks exact character
orthogonality, and orthogonality with error O(|B_q|) applied naively
inside the prime-side sums would cost q^λ·Q^{O(1)} — fatal. HY's
assembly (their §10) shows the correct pattern: **all moments are
computed over the full family** (orthogonality exact), and deletion
enters only at the final linear certificate inequality, where each
bad character's contribution is bounded by per-character quantities —
counts via the argument principle (≤ C·Q^{1+θ} in Zone D, no
q-power) and positivity/Cauchy–Schwarz for the moment terms
(Σ_bad |D_χ|² ≤ Σ_all |D_χ|²; |Σ_bad first-moment| ≤
|B_q|^{1/2}(Σ_all|D_χ|²)^{1/2} ≪ q·λQ·Q^{−5/2}). Their verified
deletion cost is d·|B_q| = o(N_q) at their height; the Zone D
analogue is |B_q|·C·Q^{1+θ} ≪ qQ^{−3}, relative ≪ Q^{−4} (§3.3).
Porting this assembly at growing T is work item **J2** — mechanical
in outline, but it is the place where a per-character matrix bound on
a *bad* character must never be needed (no such bound exists: a bad
character's trace can carry e^{L/2}). The restructure is exactly what
their §10 already does at |t| ≤ 1.

---

## 5. The honest verdict

### 5.1 Which θ survive

Contingent on J1 resolving as (R-a), and on the O1/O2 rewrites
passing hostile review:

| regime | counting | deletion | tail/buffer | prime side | verdict |
|---|---|---|---|---|---|
| T ≥ Q^{1+ε} (Zones A–C) | ✓ | not needed | ✓ (verified) | ✓ (W1) | **theorem territory** (pending integration) |
| T = Q^θ, any fixed θ ∈ (0,1) | ✓ rel. err 1.4·Q^{−θ} | ✓ flat δ₀, \|B_q\| ≪ qQ^{−5} | ✓ D₀ ≍ (loglog q)^{1..2} ≪ T | **open = J1** | **provable-looking with known technology** [MEDIUM] |
| T/(loglog q)² → ∞ (below every θ > 0... down to the sliver) | ✓ | ✓ | ✓ boundary of method | J1 | same, thresholds worsen |
| 1 ≪ T ≲ loglog q | ✓ (T→∞ suffices) | ✓ | ✗ **new wall** (§4.2) | J1 | closed to this method class |
| T ≍ 1 | ✗ per-char; need averaged S (Selberg/HZ) | ✓ | ✗ | — | HY-side methods territory (J3) |
| T = Q^{−α} (HY) | their §3 | their Lemma 3.4 | their §9 | their (7.9) | **their theorem** |

Constants honesty [HIGH]: the Zone D statements are asymptotic with
brutal thresholds at small θ. The binding requirement T ≥ 2D₀ with
D₀ ≈ 1520(loglog q)² (Gevrey, K=3) needs, at θ = 1/2,
Q^{1/2} ≥ 3050(loglog q)² — i.e. log q ≳ 10⁷·(loglog q)⁴,
q₀ ≈ exp(10⁹⁺): far beyond even this project's A7 culture
(10²⁷–10⁴⁰). At θ = 0.9 with the K-box (D₀ ≈ 140·loglog q):
Q^{0.9} ≥ 280·loglog q gives log q ≈ 10⁴, q₀ ≈ 10⁴³⁴⁰ — grotesque
but of the project's familiar order. The ε-level statements are the
deliverable; thresholds to be computed exactly at integration, as
always.

### 5.2 The single hardest missing ingredient

**J1 — the Q² reconciliation of the reciprocal-class budget (§4.3).**
Not the deletion (solved technology, HZ reaches q^{1/4−ε}), not the
two-zone tail (a rewrite of a verified lemma along their §9
template), not the assembly (their §10 pattern). If J1 resolves as
(R-a), the rest is engineering plus hostile review. If it resolves as
(R-b), the hardest ingredient becomes rebuilding the certificate's
moment slot at growing T — genuinely new work, and exactly the piece
where their §§5–7 moment machinery plus our growing-T weights
(Lemma 4.4/Lemma F, W1) would have to merge rather than merely
coexist.

### 5.3 Division of labor in a joint attack

Their natural contributions (all demonstrated in their paper):
- the deletion layer: Lemma 3.4-style shell/flat constructions with
  fully explicit constants, and fluency with the HZ import (they
  checked its every hypothesis inline);
- the assembly-with-deletion pattern (§10) and the endpoint-safe
  extraction (Lemma 3.2) — both port to any height;
- the moment bookkeeping of the reciprocal class ((7.9)–(7.10)) —
  one half of J1;
- the §9 complex-sampling trace-norm tail — the template for the
  two-zone lemma, including the two named bug classes it dodges.

Our natural contributions (all in the repo, most hostile-verified):
- conductor-uniform counting and trace calibration at growing T
  (lem:trace + O1), the Gevrey/Ingham/K-box window menu with the
  two-sided D₀ theory (VERDICT-V2) — the other half of the two-zone
  lemma;
- the growing-T prime-side weights (Lemma 4.4/Lemma F, the X < q/2
  endgame, Prop W1 with its two classical citations) — the other
  half of J1;
- the wall theory itself (V2's Poisson-budget lower bound and its
  telescoped Zone D version, §4.2) — the map of what is and is not
  possible, which is what makes a joint attack targeted rather than
  exploratory;
- the Lean arm (certificate layer already partially formalized;
  rank–trace W5 proved) if the joint paper wants machine-checked
  certificates.

The meeting object, concretely: **one theorem, family mod a prime q,
windows (T, 2T], stated for all T from Q^{−1+ε} (their edge) through
Q^A (our ceiling), with the sliver T ∈ [1, loglog q] either bridged
by Selberg's averaged argument bound (J3) or honestly excluded and
named as the residual wall.** Both constants (0.6725/0.8363 MT-layer)
already agree across the two papers because the certificate layer is
shared; what a joint proof would add is one uninterrupted height axis.

### 5.4 Work items (recap)

- **J1** (joint, first, cheap): reconcile the Q²-discrepant budgets
  for the mn ≡ ±1 class. Decides everything.
- **J2** (joint): port the §10 deletion-compatible assembly to
  growing T; verify no bad-character matrix bound is ever needed.
- **J3** (joint, small): pin the height range of Selberg's averaged
  |S| estimate (HZ recall it); it governs the sliver T ≍ 1..loglog q.
- **O1** (ours): re-derive 𝒯_q ≪ 1/T (§2.2), hostile review.
- **O2** (ours): write the two-zone tail lemma (§4.1) on the §9
  template; re-run the A6/A7/A8 admissibility table with
  D₀ ≍ loglog-scale; K-box only after PHIPP-AUDIT closes.
- **O3** (ours): re-run the V2 lower bound at suppression level
  Q^{−c'} (§4.2) and have the telescoped wall audited.

---

## References (as used above)

- Hua & Yang, arXiv:2608.16034 (PDF on file, md5-verified;
  assessment: hua-yang-assessment.md). §3, §§5–11 cited by page.
- Hiary & Zhao, *Unconditional estimates on the argument of Dirichlet
  L-functions with applications to low-lying zeros*, arXiv:2512.14907
  (Theorem 2 = HY Theorem 3.3; the |avg S| < 1075 bound; the 982
  lowest-zero corollary).
- Bennett, Martin, O'Bryant, Rechnitzer — explicit N_χ formula
  (0.22737 constant), as quoted in HY Lemma 3.6.
- Montgomery, *Topics in Multiplicative Number Theory* (1971),
  Thm 12.1; Huxley (1972–75); Jutila (1970s); Gallagher, Invent.
  Math. (1970) log-free; Linnik (1944); Selberg (1946) — §3.2.
- Dickinson, Mathematika 70 (2024) — near-1/2 density at T > q;
  checked and found inapplicable to Zone D.
- Repo: MAP.md, VERDICT-V1/V2/W1, PHIPP-AUDIT.md,
  latex/family-theorem.tex (lem:gevrey, lem:tail, cor:tail,
  lem:trace, lem:chars, case-(iv) block, Table 4).

*House rule restated: every claim above is a candidate until it
survives hostile Fable verification; confidence labels are the
author's, not a referee's.*
