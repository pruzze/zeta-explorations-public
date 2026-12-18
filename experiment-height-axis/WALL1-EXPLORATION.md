# WALL 1 exploration — can the case-(iv) Cauchy–Schwarz step be beaten?

**Date:** 23 Aug 2026.
**Status:** CANDIDATE mathematics throughout. Nothing below is citable in the
article until it survives a separate hostile Fable verification. Every claim
carries a confidence label; every constant is computed, not asserted.
**Companion documents:** MAP.md (the height-axis map; WALL 1 is its
"(log q)^{3/2} CS wall"), INVENTORY.md (F1/F2 bookkeeping), VERDICT-V1.md
(the referee's remark "3/2 is sharp against THIS proof ... beating the CS
step ... is new mathematics (the Weil avenue)"), and the case-(iv) proof at
`latex/family-theorem.tex` lines 1861–1955.

---

## 0. Executive summary

**The wall falls — and much more cheaply than MAP.md predicted.** The
expected price ("bilinear/Fouvry–Michel-type prime Kloosterman technology;
heavy imports; genuinely new analysis") is not what the problem charges.
The candidate result of this memo:

> **Proposition W1 (CANDIDATE).** Let q be prime, 2 <= X < q/2, and for
> m in [1,X] coprime to q let r_+(m), r_-(m) be the least positive residues
> of +m^{-1} and -m^{-1} (mod q). Then, uniformly in X,
>
>     S := Sum_{m <= X} Lambda(m) m^{-1/2} [ r_+(m)^{-1/2} + r_-(m)^{-1/2} ]
>        <= 17 log(2X) (1 + o(1))  <=  17 (1+o(1)) log q ,
>
> with an explicit error schedule (Section 3.5) and an effectivizable q_0.

The only imports are (i) the **Weil bound for complete Kloosterman sums to
prime modulus**, |S(a,b;q)| <= 2 sqrt(q), and (ii) the **explicit maximal
divisor bound** (Wigert; explicit form Nicolas–Robin 1983). No
Fouvry–Michel, no bilinear Kloosterman fractions, no prime-supported
exponential sums at all. The mechanism (Section 3): dyadically decompose in
(m, r); the region m·r < (q-1)/4 is **empty by exact arithmetic** (the
paper's own class lower bound m·r >= q-1); the near-bottom "lens"
m·r <= q·polylog(q) is **divisor-rigid** — all its pairs divide the
polylog-many integers kq±1, k <= polylog(q), so the divisor bound wins
against a margin of size q^{1/2}/polylog; and the bulk m·r > q·polylog(q)
is **Weil-accessible** by classical double completion, because there the
completion error sqrt(q)·log^2(q) is smaller than the block's geometric
mean by a factor >= polylog. The surviving log q is exactly the price of
replacing Lambda(m) by its sup on each dyadic block — the primality
blindness of the bulk count — and removing it (Fouvry–Michel at
M >= q^{3/4+eps} covers the dominant blocks) would give S = O(1), matching
the empirical S ≈ 5.3 (Section 4), **but buys nothing for the theorem**,
because WALL 2 binds first.

**Consequence for the floor** (Section 6): the endgame congruence
off-diagonal drops from C_b (log q)^{5/2} to <= 17(1+o(1)) (log q)^2, so
F1's demand relaxes from T >> (log q)^{3/2} to **T >> log q** — F1 stops
binding altogether. The floor of the (repaired) theorem is then set by
F2'/WALL 2 (the linear-D_0 / Beurling log-integral side): the **entire
prize window (1, 3/2) is claimed**, i.e. floor exponent 1 + epsilon
(precisely: whatever the K-box audit certifies for F2', between l and
l·(loglog q)^2), CONTINGENT on hostile verification of Proposition W1 and
on the still-open K-box audit item recorded in MAP.md.

**Costs** (Section 7): the paper-side imports are Rosser–Schoenfeld-grade
citable. The real costs are (a) the Lean arm — the Weil bound is not in
Mathlib (to be confirmed) and is a major formalization item; per standing
rule it would enter as a named hypothesis-carrying lemma; (b) the explicit
q_0: a naive accounting gives q_0 ~ e^{250} ≈ 10^{108}; a smoothed
accounting should land near 10^{40}, comparable to the existing A7
thresholds, but this is unverified arithmetic (Section 7.3).

---

## 1. Setup, notation, and the two exact constraints

q prime and large; X < q/2 with X = (qT/2pi)^lambda, lambda =
1 - 1/loglog q, T polylog in q — so X = q^{1-o(1)}. All of Section 3 is
uniform in 2 <= X < q/2 and never uses the endgame shape of X; this
uniformity is a feature (the divisor repair (b) of the printed proof is
NOT uniform — its X^{o(1)} loss kills it at the endgame — and Proposition
W1 replaces it without that defect).

For m in [1, X] (automatically coprime to q since m < q), and eps in
{+1, -1}, write r_eps(m) for the least positive residue of eps·m^{-1}
(mod q); note r_+(m) + r_-(m) = q, so the two are distinct and at most one
is < q/2. The object is

    S = Sum_{m <= X} Lambda(m) m^{-1/2} [ r_+(m)^{-1/2} + r_-(m)^{-1/2} ].

This is precisely the quantity the printed case-(iv) proof feeds to
Cauchy–Schwarz (tex:1882–1892), which yields
S <= (Sum Lambda^2/m)^{1/2} (Sum r^{-1})^{1/2} << (log X)(2+log q)^{1/2}
≍ (log q)^{3/2}; with the inner-sum factor log X in front, the congruence
off-diagonal becomes (log q)^{5/2} and the floor T >= (log q)^{3/2+eps}.

**Constraint A (exact arithmetic; confidence HIGH — this is the paper's
own class lower bound, tex:1867).** For every m in [2, X] and eps = ±1:

    m · r_eps(m) >= q - 1 .

Proof: m·r_eps(m) ≡ eps (mod q) and m·r_eps(m) >= 1; equality m·r = 1
forces m = 1. Otherwise m·r = kq + eps with k >= 1, so m·r >= q - 1.
(m = 1 carries Lambda(1) = 0.) Numerically confirmed: min over prime
powers of m·r_+(m) equals q + 1 at q = 10^4+7, 10^5+3, 10^6+3.

**Constraint B (injectivity; confidence HIGH).** m -> eps·m^{-1} mod q is
injective on [1, X] for each eps, so each residue value v is r_eps(m) for
at most one m per sign class: at most 2 pairs (m, eps) per value v.

## 2. The dyadic landscape: what each constraint alone is worth

Write the dyadic decomposition: for M, R powers of 2 with M <= X, R <= q,

    N(M,R) := #{ (m, eps) : m in [M,2M) a prime power, r_eps(m) in [R,2R) },
    T(M,R) := contribution of the block to S
            <= log(2M) · M^{-1/2} R^{-1/2} · N(M,R).

**2.1 Injectivity alone reproduces (log q)^{3/2} — CS is sharp against it
(confidence HIGH; this sharpens VERDICT-V1's "3/2 is sharp against this
proof").** With only Constraint B, an adversary may assign to the k-th
smallest prime power the value r ≈ k. Then
S ≈ Sum_k (log k)^{1/2}/k ≈ (2/3)(log X)^{3/2}. So no rearrangement of
the CS step, and no per-block use of N <= min(#pp(M), 2R), can beat
exponent 3/2: **the missing information is the correlation between the
size of m and the allowed sizes of r(m)** — which is exactly Constraint A.

**2.2 Constraint A alone is worthless (confidence HIGH).** An adversary
respecting only m·r >= q-1 puts r(m) ≈ q/m for every m and gets
S ≈ sqrt(2) psi(X)/sqrt(q) ≈ q^{1/2 - o(1)}. It is the *conjunction* that
has power: r ≈ q/m for all m ~ M requires M values in an interval of
length ≈ q/M, which injectivity caps at ≈ q/M values — for M > sqrt(q)
fewer than the number of m's.

**2.3 The two together, plus Chebyshev, give C·log q as the adversarial
optimum — and locate the enemy (confidence MEDIUM-HIGH, derivation
below).** The optimal adversarial configuration concentrates
min(M, q/M) pairs at r ≈ q/M for each dyadic M; the block value is
log(2M)·min(M, q/M)/sqrt(q), maximized at M ≈ sqrt(q) where it is
≈ (1/2) log q, with geometric decay in |log(M/sqrt(q))|. Total ≈ C log q.
So **log q is the natural barrier for any argument using only
(A) + (B) + Chebyshev, and the extremal configuration is ≈ sqrt(q) prime
powers m ~ sqrt(q) all having m·r(m) = kq ± 1 with k = O(1)** — i.e. all
dividing O(1) specific integers. That configuration is absurd: an integer
kq ± 1 <= 8q has at most d(kq±1) = q^{o(1)} divisors. This observation —
**near the hyperbola bottom, pairs are divisors of very few integers** —
is the divisor-rigidity mechanism, and it is what the printed proof's
repair (b) almost was: repair (b) applied divisor counting to the whole
range k <= X^2/q, where the X^{o(1)} loss is fatal; applied only to
k <= polylog(q), the loss faces a q^{1/2} margin and is harmless.

**2.4 The technology-to-exponent ladder (confidence MEDIUM; each rung
derived in Section 3 or by the block bookkeeping of 2.1–2.3).**

| inputs | provable bound on S |
|---|---|
| injectivity only (= the CS step) | ≍ (log q)^{3/2}, sharp |
| + Constraint A + divisor bound, no Weil | << (log q)^{3/2}/loglog q (the crossover mass at M in [q e^{-2L/llL}, X], R ≈ M/log M sits above the divisor-affordable zone; only ≈ L/llL of the L dyadic scales survive) |
| + Weil (complete sums, prime modulus) | <= 17(1+o(1)) log q  — **Proposition W1** |
| + Fouvry–Michel (primes, M >= q^{3/4+eps}) | O(1) (Section 5.4) — matches empirics, useless for the theorem |

## 3. Proposition W1: derivation

Fix the lens parameter W := (2 + log q)^9 (any exponent > 8 works with the
error schedule below; > 4 with smoothing). Split every pair (m, eps),
m in [2, X], by the size of the product P := m · r_eps(m) = kq + eps,
k >= 1:

* **Lens:** P <= qW, i.e. k <= W.
* **Bulk:** P > qW.

By Constraint A there is nothing below P = q - 1.

### 3.1 Lens: divisor rigidity (confidence HIGH modulo the cited divisor bound)

Every lens pair (m, eps) determines k <= W with m | kq + eps, and the map
(m, eps) -> (k, eps, m) is injective. Hence

    #lens pairs <= Sum_{eps = ±1} Sum_{k <= W} d(kq + eps) <= 2 W D(2qW),

where D(y) := max_{n <= y} d(n) <= exp( 1.5379 · log 2 · log y / loglog y )
(Nicolas–Robin 1983; Wigert asymptotically). Each lens pair contributes
Lambda(m) (m r)^{-1/2} <= log(X) (q-1)^{-1/2}, so

    S_lens <= 2 W D(2qW) · log X / sqrt(q-1) = q^{-1/2 + o(1)} = o(1),

since log D(2qW) ~ 1.07 (1+o(1)) log q / loglog q = o(log q) while the
margin is (1/2) log q in the exponent. Note this needs **no dyadic
decomposition and no counting at all** beyond "a divisor is a divisor".

Numerics (Section 4): at q = 10^6+3 with the weaker W = log^3 q ≈ 2637,
the lens holds 3501 pairs against the bound
Sum_{k <= W} d(kq±1) = 114662 — bound valid, two orders of magnitude of
slack in the count and a factor ≈ sqrt(q)/log-powers in the contribution.

### 3.2 Bulk: classical Weil completion (confidence HIGH modulo constant-checking)

Sub-lemma (incomplete Kloosterman; classical, derivation included so the
article need cite only Weil). For (a, q) = 1 and an interval J of length
|J| <= q contained in [1, q-1]:

    | Sum_{n in J} e(a n^{-1} / q) |
      = | (1/q) Sum_{h mod q} ( Sum_{v in J} e(-hv/q) ) S(a, h; q) |
      <= 2 sqrt(q) · (1/q) [ |J| + Sum_{h != 0} (2 ||h/q||)^{-1} ]
      <= 2 sqrt(q) (2 + log q),

using |S(a,h;q)| <= 2 sqrt(q) (Weil; the h = 0 term is a Ramanujan-type
sum of modulus 1) and Sum_{h != 0} (2||h/q||)^{-1} <= q(1 + log(q/2)).

Sub-lemma (hyperbola in a box). For I = [M, 2M) ∩ [1, X],
J = [R, 2R) ∩ [1, q-1], eps = ±1:

    N_eps(I, J) := #{ (m,n) in I×J : mn ≡ eps (mod q) }
      = (1/q) Sum_{h mod q} ( Sum_{u in I} e(-hu/q) ) ( Sum_{n in J} e(h eps n^{-1}/q) )
      <= MR/q + (1/q) · q(1 + log(q/2)) · 2 sqrt(q)(2 + log q)
      <= MR/q + 2 sqrt(q) (2 + log q)^2 .

(Confidence note: the double appearance of the harmonic factor has been
kept explicitly; the numeric check of Section 4 bounds every dyadic block
by 2(MR/q + 3 sqrt(q) log^2 q) with max ratio 0.13, consistent.)

Dropping primality (N(M,R) <= Sum_eps N_eps, valid since each (m, eps)
with r_eps(m) in [R, 2R) supplies the witness n = r_eps(m), distinct
pairs giving distinct witnesses):

    T(M,R) <= log(2M) (MR)^{-1/2} [ 2MR/q + 4 sqrt(q)(2+log q)^2 ].

**Main part.** Summing 2 log(2M) (MR)^{1/2} / q over all dyadic M <= X,
R <= q, with Sum_{M dyadic <= X} M^{1/2} <= (2+sqrt2) sqrt(X) ≈
3.415 sqrt(X) and likewise for R:

    Sum_main <= 2 log(2X) · (3.415)^2 · sqrt(Xq)/q
             <= 23.33 · log(2X) · sqrt(X/q)
             <= 16.5 · log(2X)            [X < q/2]

**Error part.** Bulk blocks satisfy MR > qW/4 (since P = m r <= 4MR).
Sum over dyadic pairs with MR > A of (MR)^{-1/2} is at most
(#M-values) · (1/(1 - 2^{-1/2})) · 2 A^{-1/2} <= 10 log(2X) (qW/4)^{-1/2}
· ... <= 20 log(2X) q^{-1/2} W^{-1/2}, so

    Sum_err <= 4 sqrt(q)(2+log q)^2 log(2X) · 20 log(2X) q^{-1/2} W^{-1/2}
            <= 80 (2 + log q)^4 W^{-1/2}
            <= 80 (2 + log q)^{-1/2}     [W = (2+log q)^9]
            = o(1).

### 3.3 Assembly

    S <= S_lens + Sum_main + Sum_err
      <= 16.5 log(2X) + o(1)  <=  17 (1+o(1)) log q .

Uniform in 2 <= X < q/2; no endgame hypothesis used. QED (candidate).

### 3.4 Why this does not contradict the sharpness of CS

CS is sharp against the information it uses (Section 2.1). Proposition W1
uses two facts CS cannot see: the *pointwise* lower bound m·r >= q-1
(which converts "small r" into "m near the hyperbola of a specific integer
kq±1"), and cancellation in complete Kloosterman sums (which controls how
often the hyperbola family meets a dyadic box once the box is large enough
that its geometric mean exceeds sqrt(q)·polylog). The lens/bulk threshold
qW is exactly where the second mechanism's error term (sqrt(q) log^2 q)
falls below the block's geometric mean (MR)^{1/2} ~ sqrt(qW) by the
polylog margin the summation needs.

### 3.5 Error schedule and residual o(1)

- Lens: 2 W D(2qW) log X / sqrt(q-1), superpolynomially small in the
  margin exponent; dominates the q_0 question (Section 7.3).
- Bulk error: 80 (2+log q)^4 W^{-1/2}; with W = (2+log q)^9 it is
  <= 80 (2+log q)^{-1/2}. A smooth partition of unity in R and a Selberg
  majorant for the interval indicator should reduce the needed W to
  (log q)^{4+delta}; not required for the asymptotic statement.
- The constant 16.5 is crude (sharp dyadic sums, Lambda <= log(2M),
  X < q/2 used only as sqrt(X/q) <= 2^{-1/2}); no attempt to optimize.

## 4. Numerical corroboration (confidence HIGH as numerics; script in scratchpad, `wall1_check.py`)

X = 0.45 q, both sign classes, all prime powers:

| q | S (empirical) | 17 log(2X) | max block ratio N_int / [2(MR/q + 3 sqrt(q) log^2 q)] | lens pairs (W = log^3 q) | Sum_{k<=W} d(kq±1) |
|---|---|---|---|---|---|
| 10007 | 5.179 | 154.8 | 0.032 | 711 | 25058 |
| 100003 | 5.265 | 193.9 | 0.041 | 1685 | 57944 |
| 1000003 | 5.341 | 233.1 | 0.126 | 3501 | 114662 |

S is flat ≈ 5.2–5.3 (the repository's case_iv_numeric.log figure ≈ 2.4 is
the one-class/λ-endgame normalization; same phenomenon). The slow drift
(+0.08 per decade against log q's +2.3) is consistent with S = O(1); the
provable statement remains C log q without prime detection. Every dyadic
block obeys the Weil-completed bound with at least a factor 8 of room;
min m·r_+ = q + 1 confirms Constraint A.

## 5. Question 1 — the technology survey, honestly

### 5.1 (i) Trivial / individual Weil via completion

For the *integer* count, completion gives
N_R = (R/q)·#{m <= X} + O(sqrt(q) log^2 q) per interval — Section 3.2's
sub-lemma, usable exactly when the block's geometric mean exceeds
sqrt(q)·polylog, i.e. MR >= q·polylog. For the *prime* count
N_R = (R/q) pi(X) + O(sqrt(q) log^2 q) one would need prime-supported
incomplete Kloosterman sums (5.2); Proposition W1 shows this is
unnecessary — dropping primality costs exactly the one factor log q that
survives in the final bound.

### 5.2 (ii) Prime-supported Kloosterman sums (Fouvry–Michel and successors)

State of the art (attribution-level confidence; verified against the
sources listed at the end, not at full-statement depth):

- Fouvry–Michel (Ann. Sci. ENS 31, 1998): power-saving bounds for
  Sum_{p <= x} e(f(p)/q), f rational (Kloosterman case f = a/X), for
  x >= q^{3/4+eps}.
- Bourgain (2005), Baker (2012), Fouvry–Shparlinski (2011): intermediate
  ranges/improvements.
- Korolev (2018–2020) and Korolev–Changa: nontrivial bounds down to
  x >= q^{1/2+eps} (prime and composite moduli), with sub-power savings.

For our problem these are *not* needed (Proposition W1), and would in any
case not suffice on their own: the dyadic mass of S lives at all scales
M in [sqrt(q), X], and any technology with a fixed threshold q^{1/2+eps}
leaves a sliver [q^{1/2}, q^{1/2+eps}] contributing ≍ eps (log q)^{3/2} —
a constant improvement, not an exponent improvement — unless its saving
degrades gracefully down to M = sqrt(q)·exp((log q)^{1/2+delta}), which no
published prime-supported bound does (would need saving (log q)^{3/2+delta}
uniformly there). **The prime-supported route, alone, cannot cross
(log q)^{3/2}. The resolution is that primality is only needed where the
scales are large (M ≈ X, covered by Fouvry–Michel — and only if one wants
O(1) rather than log q), while at the difficult scales
M in [sqrt(q), q^{3/4}] the integer count suffices** — the two
technologies' weak zones are complementary to where they are needed. This
complementarity is the structural finding of the memo.

### 5.3 (iii) Vaughan/Vinogradov bookkeeping at X = q^{1-delta}

Carried out at sketch level (confidence MEDIUM): with Vaughan parameters
U = V = q^{1/3}, type-I sums have smooth inner variable of length
>= X/U = q^{2/3-delta}, completed with error sqrt(q) log q per outer
divisor — total q^{5/6+delta'}, nontrivial against X = q^{1-delta} for
delta < 1/6. Type-II sums M'N' = X with q^{1/3} <= M' <= q^{2/3}: Cauchy
in the long variable and completion of the resulting
Sum_m e(h(n_1^{-1} - n_2^{-1}) m^{-1}/q) gives the classical q^{3/4+eps}
threshold overall — consistent with Fouvry–Michel's range; at
X = q^{1-o(1)} the type-II ranges are non-empty and power saving follows.
So the top scale is fine; the bookkeeping confirms 5.2's verdict that the
*bottleneck scales are M in [sqrt(q), q^{3/4}]*, where Vaughan's type-II
rectangles cannot be built inside a single dyadic m-block of the sum S
(the n-variable of S is not a free summation variable — it is r(m),
pinned by m). This is why the bilinear route never engages our actual
object, and why the hyperbola/divisor route is the right one.

### 5.4 Reaching O(1) (not needed)

Replacing, in the bulk main term, the crude Lambda <= log(2M) by genuine
prime counting in residue classes requires cancellation in
Sum_{m ~ M} Lambda(m) e(h m^{-1}/q) for M ≈ X = q^{1-o(1)}, h <= q/R —
squarely Fouvry–Michel territory (5.2), giving main term
Sum (MR)^{1/2}/q · (density) = O(1) and total S = O(1) after the smaller
scales are closed with W1's own regions. Rating: a heavy import for a
cosmetic gain — the theorem's floor is set elsewhere (Section 6). Recorded
only so a future reader knows the O(1) empirics are explainable, not
mysterious.

### 5.5 Short-sum technologies (for the record)

Karatsuba's method (1993–95) bounds incomplete Kloosterman sums over
integers nontrivially for lengths >= q^{eps}, with logarithmic-type
savings; Bourgain–Garaev (2014) refined it (multilinear forms, better
savings in some regimes). Duke–Friedlander–Iwaniec bilinear Kloosterman
fractions (1997) and Bettin–Chandee (2018) give cancellation in bilinear
forms with e(a m^{-1}/n) — the natural tool had we needed the reciprocity
switch (Section 3.4's count in the variable k). None are needed: the lens
is closed by the divisor bound alone, and savings of logarithmic type
could not have closed it (the lens needs, and gets, a q^{1/2-o(1)}
saving — from rigidity, not cancellation).

## 6. Question 2 — assembled bound, crossover, and the new floor

**Best provable bound on S (candidate):** S <= 17(1+o(1)) log q
(Proposition W1). The "crossover" R* of the task prompt materializes as a
crossover in the product variable P = m·r rather than in R alone:

- P < q - 1: empty (exact arithmetic).
- q - 1 <= P <= q (log q)^9: divisor-rigid lens, contribution o(1).
- P > q (log q)^9: Weil bulk; equidistribution main term totals
  <= 16.5 log(2X), completion errors o(1).

In the (M, R) plane the old CS mass sat on the diagonal band
R ≈ M / (log q)^{0..2}, M in [sqrt(q), X]; Constraint A deletes everything
below the hyperbola MR ≈ q, the lens eats the hyperbola's bottom polylog
layers, and Weil handles the rest.

**Effect on the off-diagonal and the floor.** In the endgame regime
(X < q/2, cases (i)–(iii) empty — VERDICT-V1 C1), the congruence
off-diagonal becomes

    << log X · [ 2 sqrt(X)/q part: X (log X)^3 / q = o(1) ]
       + log X · S + same-sign diagonal ( << (log q)^2 q^{-1/2} )
    <= 17 (1 + o(1)) (log q)^2 .

Dividing by the budget T·l (l = (1+o(1)) log q): the demand is
T >> log q, with rate 17 (log q)^{-eps} at T = (log q)^{1+eps}. **F1's
floor drops from (log q)^{3/2} (post-V1 restatement) to log q — i.e. F1
stops binding**, since F2' (K-box window: D_0 ≍ l, demand T >> l up to
the loglog-power the pending audit settles) and WALL 2 (Beurling
log-integral: no window reaches T ≍ log q) sit at the same height. New
combined floor, if everything verifies: **T >= (log q)^{1+eps}** — the
full prize window (1, 3/2) of the task prompt, down to the WALL 2
boundary. Hua–Yang adjacency: the remaining gap to their regime is
entirely WALL 2's, exactly as MAP.md's ZONE C/D analysis predicted; this
memo removes WALL 1 from the map (subject to verification).

## 7. Question 3 — imports and their cost

### 7.1 What must be imported

1. **Weil's bound |S(a, b; q)| <= 2 sqrt(q), q prime, (a b, q) != 0
   allowed on one side** (the h = 0 completion term is elementary).
   Requirements: none beyond q prime. Citable from Iwaniec–Kowalski
   (Cor. 11.11/11.12) or Estermann's classical treatment; elementary
   (Stepanov-method) proofs exist for prime modulus. Citability grade:
   universally accepted black box — a step above Rosser–Schoenfeld in
   depth, but equally standard to cite; no reviewer will blink.
2. **Explicit maximal divisor bound**: d(n) <= n^{1.5379 log 2 / loglog n}
   (Nicolas–Robin 1983), applied to n <= 2 q (log q)^9. Citability grade:
   Rosser–Schoenfeld-grade exactly.

Explicitly NOT imported: Fouvry–Michel, Korolev, Bourgain–Garaev,
Karatsuba, DFI/Bettin–Chandee, Irving, Blomer–Milicevic, any zero-density
or bilinear machinery. The proof of Proposition W1 is four pages of the
paper's own style (dyadic decomposition, two completions, one divisor
count) and is *simpler* than the cycling-engine it partially replaces.

### 7.2 Lean cost (flag: HIGH)

The current sharp case-(iv) lemma (`same_sign_pairs_sum_le_sharp`, wired
per the week-one campaign) implements the CS route and stays valid — the
article can state both bounds. But formalizing W1 requires the Weil bound,
which is believed absent from Mathlib (to be confirmed at integration
time); formalizing it is a project in itself (finite-field curve counting
or Stepanov). Per the standing rule, W1's Lean skeleton would carry Weil
as a named hypothesis-carrying lemma (`kloosterman_weil_hyp`), with the
divisor bound (also nontrivial to formalize in explicit form) either
hypothesized or replaced by a weaker provable bound at the price of a
larger q_0. **Recommendation: keep the CS-based floor (log q)^{3/2+eps}
as the Lean-certified statement, and state the W1 floor (log q)^{1+eps}
as paper-only with its imports flagged — mirroring how AF26 is cited at
proof level, never statement level.**

### 7.3 Explicit q_0 (flag: MEDIUM, unverified arithmetic)

The lens demand W·D(2qW)·log q <= delta·sqrt(q) with W = (log q)^9 and
Nicolas–Robin gives, writing L = log q: L/2 >= 1.07 L/loglog... L/llL +
10 llL + log(1/delta). Naive evaluation: satisfied from L ≈ 250, i.e.
q_0 ≈ 10^{108} — a regression against the current A7 ladder (10^{27}).
With the smoothed error accounting (W = (log q)^{4+delta}) the same
computation lands near L ≈ 100, q_0 ≈ 10^{43}, comparable to the
pre-K-box A7 threshold. If W1 is integrated, this arithmetic must be done
exactly and entered into the admissibility table; there may be room via a
sub-lens split (divisor bound only for k <= (log q)^2, Weil-with-larger-
error for the rest of the lens).

## 8. Question 4 — honesty: what remains a wall, and what could sink this

**No wall at (log q)^{3/2} was found — the opposite.** The obstruction
map after this memo:

1. **The surviving log q in S is real for this method**: it is the price
   of primality-blindness in the bulk, removable only by prime-supported
   technology at M ≈ X (Fouvry–Michel), and *worthless to remove*
   (WALL 2 binds first). If a future architecture ever pushes WALL 2
   below log q, S = O(1) via 5.4 is the ready follow-up.
2. **WALL 2 is untouched** and is now the unique floor-setter. All
   height-axis effort should transfer there (zero-density deletion /
   Hua–Yang §3 shells — the "meeting point" of MAP.md).
3. **Failure modes for the hostile referee to probe** (ranked by my own
   unease):
   a. The hyperbola-in-a-box completion constant (3.2): the double
      harmonic factor (2+log q)^2 and the interval truncations
      (J ⊂ [1, q-1], I ⊂ [1, X], top block 2R > q) — checked here and
      numerically, but this is where sign/counting slips live.
   b. The claim that the off-diagonal assembly consumes exactly S with an
      O(1) per-pair weight — this rests on the printed proof's own O(1)
      same-sign weight (tex:1870–1877, verified in V1); if any consumer
      needs the r^{-1/2}-part with an L-weight instead, a log q returns.
   c. Uniformity of Lambda-vs-integer dropping across both sign classes
      and prime powers (believed trivial; stated in 3.2).
   d. The o(1) error schedule at small q (Section 7.3) — asymptotically
      safe, explicitly delicate.
   e. Constraint A for m = 1 and the (m, q) = 1 hypothesis — handled
      (Lambda(1) = 0; m < q), but the Lean formalization will be the
      real check.
4. **What this memo does not do**: integrate into the article (Lemma 4.4
   restatement, A6/A7/A8 recomputation, consistency checker, mirrored
   envs), rerun the V1/V2-style verification, or decide the Lean
   presentation question of 7.2. Integration is gated on a fresh hostile
   Fable verification of Proposition W1 (suggested brief: refute the
   three sub-lemmas of Section 3 independently, then the assembly
   constants, then the off-diagonal consumption path b above).

## 9. Suggested verification protocol

1. Hermetic hostile review of Proposition W1 (stance REFUTE), with the
   numeric script rerun independently and extended to q ≈ 10^7 and to
   adversarial X near q/2 and near sqrt(q).
2. Constant audit of 3.2 against a from-scratch completion (different
   normalization of e(·), both sign classes, truncated top block).
3. Explicit q_0 computation (7.3) before any admissibility-table entry.
4. Only then: article integration plan (the Lemma 4.4 display would carry
   the W1 bound with the CS bound retained as the Lean-certified
   fallback), per the standing release rules.

---

### Sources consulted (literature attribution only; no import rests on them)

- Fouvry–Michel, "Sur certaines sommes d'exponentielles sur les nombres
  premiers", Ann. Sci. ENS 31 (1998): https://www.numdam.org/item/ASENS_1998_4_31_1_93_0/
- Korolev, "New Estimate for Kloosterman Sums with Primes" (Math. Notes
  2020): https://link.springer.com/article/10.1134/S0001434620070081 ;
  "Short Kloosterman Sums with Primes" (Math. Notes 2019):
  https://link.springer.com/article/10.1134/S0001434619070095 ;
  "Elementary Proof of an Estimate for Kloosterman Sums with Primes"
  (Math. Notes 2018): https://link.springer.com/article/10.1134/S0001434618050085
- Korolev–Changa, Kloosterman sums with primes to composite moduli:
  https://arxiv.org/abs/1911.09981
- Korolev, Kloosterman sums with primes and solvability of a congruence
  with inverse residues (Steklov Proc. 2021):
  https://link.springer.com/article/10.1134/S0081543821040064
- Bourgain–Garaev, "Sumsets of reciprocals in prime fields and
  multilinear Kloosterman sums":
  https://www.semanticscholar.org/paper/75318bd2149e109f9363c8e03f95e0b1069b967d
- Karatsuba's method for short Kloosterman sums (survey context):
  https://www.researchgate.net/publication/226466905_New_estimates_of_short_Kloosterman_sums
- Shparlinski, "Open Problems on Exponential and Character Sums":
  https://web.maths.unsw.edu.au/~igorshparlinski/CharSumProjects.pdf

Numeric script: scratchpad `wall1_check.py` (session-local; to be
committed with the verification round, not with this memo).

---

## POST-VERIFICATION ERRATA AND STRENGTHENINGS (23 Aug, after the hostile round — see VERDICT-W1.md)

Applied per the referee's 8-item list; the memo above is otherwise left
as submitted for the record:

1. §0/§6 CONSTANTS CORRECTED: the consequence chain must carry the
   same-sign per-pair weight 4πb (tex:1871) and ⟨N⟩ = Tl/2π — the
   off-diagonal is ≈ 4πb·16.5(1+o(1))(log q)² ≈ 210(log q)² and the
   criterion rate ≈ 8π²b·16.5(log q)^{-ε} ≈ 1.3·10³(log q)^{-ε}
   (pair-count convention to be pinned against VERDICT-V1's C_b at
   integration). Floor exponent claims unaffected.
2. §0 WORDING: the empty region is m·r < q−1; the /4 belongs to the
   block-level statement MR < (q−1)/4.
3. §7.1 CITATION: prime-modulus Kloosterman bound is Weil (IK Cor.
   11.11) or Stepanov–Bombieri — not Estermann (prime-power).
4. §3.5/§7.3 q₀: the corrected criterion rate is now the binding
   component of q₀ (≈ 77^{1/ε} inflation); exact computation required
   before any admissibility-table entry.
5. §4: "factor 8 of room" is q ≤ 10⁶-specific (0.30 at 10⁷; main-term
   dominance, expected).
6. §6 CONTINGENCY WEAKENED: the V2-verified Ingham window suffices for
   the (log q)^{1+ε} floor; the K-box audit only sharpens
   loglog-refinements.
7. STRENGTHENINGS licensed by the referee's re-derivation: constant
   8+6√2 ≈ 16.49; bulk error constant 39.41 (rounded UP per round-2 external review — 39.4053... is the sharp figure and an upper constant must not round down); absolute statement
   S ≤ 17 log 2X for q ≥ q₀.
8. Lean/explicit arm: the D(y) monotone-envelope step needs its
   one-line small-n check.


---

## KERNEL STAMPS (24 Aug) — `lean/ZetaGap/ZetaGap/HeightAxis.lean`

The elementary half of W1 is now machine-verified (31 declarations,
build green, sorry-free):

- **Empty bottom, both classes**: `w1_plus_lower` (q+1 ≤ m·r₊(m) for
  m ≥ 2), `w1_minus_lower` (q−1 ≤ m·r₋(m)), collected as
  `w1_empty_bottom`; sharpness certified by `w1_minus_attained`
  (2·r₋(2) = q−1 for odd prime q). The residues are defined via
  `ZMod.val` with `residPlus_pos/lt` justifying "least positive
  residue", and the congruences proved outright.
- **Divisor lens, structural half**: `lens_witness_plus/minus` (the
  injection into divisors of kq ± 1), `lens_card_le_plus/minus`,
  `lens_count_le` (≤ 2WD under a hypothesis-carried divisor bound —
  Nicolas–Robin stays a paper citation, and Weil is deliberately
  absent per VERDICT-W1's Lean-arm recommendation).

Kernel-contact precision notes (no errors found): the minus class needs
no m ≥ 2 hypothesis (q ∤ m already excludes m = 0, and the bound holds
from m = 1 on — only the plus class needs m ≥ 2); and the Lean lens set
{m : m·r_ε(m) ≤ qW} is one integer narrower than the memo's "k ≤ W"
set, with the same count bound.
