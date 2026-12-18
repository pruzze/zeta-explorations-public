# The near-vanishing |L(½, χ₁₅ mod 101)|

*Follow-up on the curiosity box left open by the Hughes–Rudnick
cross-validation (`hughes-rudnick-crossval.md` §5(ii), 15 Aug 2026). All
code in `lvalue_mystery.py`, full output in `lvalue_mystery.log`. No
existing file or data set is touched. 2026-08-19.*

**VERDICT: real, reproduced to 60 digits, and — once the family is put on
an RMT yardstick and the sweep is widened — ordinary.** The value is
|L(½, χ₁₅ mod 101)| = 1.4007522013568579347 × 10⁻⁴, confirmed by two
independent evaluators agreeing to 10⁻⁶¹ relative, and it is
*comfortably nonzero*. The mechanism is the trivial one: a single simple
zero of Λ(s, χ₁₅) sits at γ₁ = −5.5425 × 10⁻⁵, i.e. 4 × 10⁻⁵ of a mean
spacing from the central point, and one zero at that height accounts for
Z(0) to 3 parts in 10⁵. It is not a pinch (the next zero is 2.9 × 10⁴
times farther out), and it is not a small-order effect (the eight
order-20 characters mod 101 are otherwise unremarkable; median 1.46).
Against the CUE small-value law the observed minimum is a
**1-in-320 fluctuation for a single family** — but a sweep of all 301
primes 5 ≤ q ≤ 1999 finds a *smaller* one at **q = 971**
(|L(½, χ₃₆₆)| = 1.3218 × 10⁻⁶, x₁ = −7.1 × 10⁻⁷), puts q = 101 at
**rank 2 of 301**, and gives P(some family in a 301-family scan is at
least this extreme) = **0.61**. q = 101 is exactly what a scan of that
size is supposed to throw up. This is the Hughes–Rudnick §8 phenomenon
(their Thm 8.1/8.3: infinitely many, and a positive proportion of, small
first zeros) appearing on schedule, not an anomaly.

---

## 1. What was actually observed, and in which convention

The 15 Aug low-zero rescan (`hr_crossval.lowscan`) recovered 64 zeros
with γ < 0.02 that the generators had never scanned. One of them was
extreme, and `hughes-rudnick-crossval.md` §5(ii) recorded:

> **χ₁₅ and χ₈₅ mod 101** (primitive root 2, character order 20):
> |L(½, χ₁₅)| = 1.40075 × 10⁻⁴ (mpmath, 30 dps; family median 1.05),
> … locating a zero at γ₁ = 5.543 × 10⁻⁵.

**Indexing.** Throughout the repo (`dirichlet_sweep.family`,
`hr_crossval.lowscan`, `fejer_deficit_calc`) characters mod a prime q are
indexed by

  χ_j(a) = exp(2πi · j · ind_g(a) / (q−1)),  j = 0, …, q−2,

with g the *smallest* primitive root and ind_g the discrete logarithm;
j = 0 is principal, j = 1…q−2 are the q−2 non-principal (all primitive,
q prime). Parity is κ_j = j mod 2 and the order is (q−1)/gcd(j, q−1).
For q = 101 the smallest primitive root is g = 2 and j = 15 gives order
100/gcd(15,100) = 20 and κ = 1 (odd), conjugate χ₈₅ — which is precisely
the "(primitive root 2, character order 20)" of the 15 Aug note. So
"χ₁₅" there is j = 15 in this convention, and everything below uses it.

One sign note: the zero generators only ever scanned γ > 0, so the
quoted 5.543 × 10⁻⁵ is a magnitude. The zero belongs to χ₈₅ at
γ = +5.5425 × 10⁻⁵ and to χ₁₅ at γ = −5.5425 × 10⁻⁵.

## 2. Reproduction at high precision

Two independent evaluators, both in mpmath at 50 dps (65 dps working):

**(H) Hurwitz.** L(s, χ) = q^{−s} Σ_{a=1}^{q−1} χ(a) ζ(s, a/q). Exact,
but its terms are O(√(q/a)) while the answer here is 10⁻⁴, so it burns
about five digits on cancellation. Used as the reference.

**(A) Completed / incomplete-gamma.** With
Λ(s,χ) = (q/π)^{(s+κ)/2} Γ((s+κ)/2) L(s,χ) and ε(χ) = τ(χ)/(i^κ √q),
splitting the theta integral at x = 1 gives the *identity* (not an
approximation)

  Λ(s,χ) = A(s,χ) + ε(χ) A(1−s, χ̄),
  A(s,χ) = Σ_{n≥1} χ(n) n^κ (q/πn²)^{(s+κ)/2} Γ((s+κ)/2, πn²/q).

The terms decay like e^{−πn²/q}, so ~√(qD ln10/π) of them give D digits
— 64 terms for 50 digits at q = 101. This route needs no cancellation
beyond the final A + εĀ, and it delivers Λ (hence the Z-function)
directly. Both A(s, χ_j) and τ(χ_j), *as functions of j*, are DFTs of
length q−1 over the discrete-log ordering, which is what makes §5 cheap.

**Validation** (`lvalue_mystery.py` §0):

| check | result |
| --- | --- |
| L(½, χ₋₄), literature 0.667691457189609167 | (H) and (A) both 0.6676914571896091766586909; agreement between methods **exactly 0** at 65 dps, both within 9.7 × 10⁻¹⁸ of the 18-digit reference constant |
| (H) vs (A) over j = 1, 2, 15, 30, 50, 85, 99 mod 101 | worst relative difference **5.5 × 10⁻⁶¹** |
| functional equation, max_j \|Λ − ε·conj Λ\|/\|Λ\| | 7.5 × 10⁻⁶² |
| \|ε(χ_j)\| − 1, max over j | 9.5 × 10⁻⁶⁶ |
| max_j \|Im Z\|/\|Z\| (Z must be real) | 3.8 × 10⁻⁶² |

Deriving (A) turned up the two errors worth recording, both caught by the
validation before any conclusion was drawn: the n^κ factor in A(s,χ) is
easy to drop (it is invisible for even χ, and χ₋₄ is odd, which is what
exposed it), and the root number in the split identity is ε(χ), not
ε(χ̄) — the naive Poisson bookkeeping delivers the conjugate.

**The value.**

> **|L(½, χ₁₅ mod 101)| = 1.400752201356857934657202963637710118636 × 10⁻⁴**
>
> L(½, χ₁₅) = −1.11787410551941012384 × 10⁻⁴ + 8.4407595263415850736 × 10⁻⁵ i
> Λ(½, χ₁₅) = 2.31752130311676203598 × 10⁻³ in modulus
> Z(0) = −2.31752130311676203598 × 10⁻³

The 15 Aug figure 1.40075 × 10⁻⁴ was right to every digit it quoted.
The minimum over the family is attained exactly at the conjugate pair
χ₁₅ / χ₈₅ and nowhere else.

**The rest of the family mod 101** (all 99 non-principal characters):

| quantity | value |
| --- | --- |
| median \|L(½,χ)\| | 1.05148061218 |
| mean \|L(½,χ)\| | 1.24181944557 |
| mean \|L(½,χ)\|² | 2.37848607831 |
| min / median | 1.33217 × 10⁻⁴ |
| second smallest **distinct** value | 0.0559323670693 (χ₄₉, order 100) — **399×** the minimum |
| distinct \|L\| values | 50 (conjugates share the modulus) |
| largest | 4.134596304528865680 (χ₃/χ₉₇) |

That "distinct values" line matters for §3: L(½, χ̄) = conj L(½, χ), so
the 99 characters supply only 1 + (q−3)/2 = **50** independent moduli,
not 99. Using 99 would overstate the family's chance of a small value by
a factor of two.

## 3. Is it small? The CUE yardstick

{L(½,χ) : χ mod q} is the standard unitary (CUE) family. Model
|L(½,χ)| by |Λ_A(1)|, A ∈ CUE(N). The moments

  E |Λ_A(1)|^{2s} = ∏_{j=1}^{N} Γ(j)Γ(j+2s)/Γ(j+s)²

have their first pole at s = −½, coming from Γ(1+2s). Since
E|Λ|^{2s} = ∫ x^{2s} ρ(x) dx ~ ρ(0)/(2s+1) as 2s+1 → 0⁺, the density of
|Λ_A(1)| at the origin is finite and equals the residue:

  **ρ_N(0) = (1/π) ∏_{j=2}^{N} Γ(j)Γ(j−1)/Γ(j−½)².**

So the small-value law is **linear**, P(|L| < ε) ~ ρ_N(0)·ε — as it must
be on geometric grounds: Λ_A(1) vanishes when one eigenangle hits 0,
which is codimension one, and |Λ| ~ |θ| there. (Note this is *not* the
quadratic law one would get from treating L(½,χ) as a generic complex
number; under GRH the zeros are on the line and only the height moves.)
With M independent draws,

  P(min < ε) ≈ 1 − exp(−M ρ_N(0) ε),  E[min] ≈ 1/(M ρ_N(0)),

so **u := M · ρ_N(0) · min** should be ≈ Exp(1): u ≈ 1 typical, u ≪ 1
small. With M = 50:

| matching of N | N | ρ_N(0) | E[min] | observed/E[min] | P(min ≤ observed) |
| --- | --- | --- | --- | --- | --- |
| N = log(q/2π) (zero density) | 2.7772 | 0.44621 | 0.044822 | 0.00313 | 0.00312 ≈ 1 in 320 |
| N = log q | 4.6151 | 0.51785 | 0.038622 | 0.00363 | 0.00362 ≈ 1 in 276 |
| N from mean\|L\|² = N+1 | 1.3785 | 0.34878 | 0.057342 | 0.00244 | 0.00244 ≈ 1 in 410 |

The verdict is insensitive to how N is matched: **the q = 101 minimum is
a fluctuation of order 1-in-300 for a single family** — genuinely on the
small side, roughly 300× below the expected family minimum, but nowhere
near the "this should not happen" range. §5 shows what that means once
you remember how many families were looked at.

## 4. Structure: one low-lying zero, and nothing else

Zeros of Λ(s, χ₁₅ mod 101) on the critical line nearest s = ½, from sign
changes of the real Z-function Z(t) = ε(χ)^{−½} Λ(½+it, χ) refined by
bisection at 40 dps. (For complex χ the zeros are *not* symmetric about
t = 0; the functional equation relates χ to χ̄.)

| γ | x = γ log q / 2π |
| --- | --- |
| **−5.54250644356829379 × 10⁻⁵** | **−4.0710776 × 10⁻⁵** |
| −1.59165187158353267 | −1.169098928 |
| −3.38353540416166627 | −2.485271864 |
| +3.42753703061227732 | +2.517591906 |

Our γ₁ agrees with the 15 Aug value to 4.9 × 10⁻⁹.

**Single zero, not a pinch.** Z(0) = −2.317521303 × 10⁻³ and
Z′(0) = −41.8148220862, so the one-zero model gives
γ₁ ≈ −Z(0)/Z′(0) = −5.5423440481 × 10⁻⁵ — the true root to **3 parts in
10⁵**. A pinch would need two zeros straddling the central point at
comparable distance; the second nearest is at γ = −1.5917, i.e.
**28 717×** farther out, and sits at x = −1.17, i.e. about one mean
spacing away — entirely normal. The whole of the small central value is
the single factor (s − ρ₁).

**Not a small-order effect.** Minimum and median of |L(½,χ)| by exact
character order mod 101:

| order | #χ | min | median |
| --- | --- | --- | --- |
| 2 | 1 | 0.5442777346 | 0.54427773 |
| 4 | 2 | 1.252956821 | 1.2529568 |
| 5 | 4 | 0.1285584935 | 1.1963798 |
| 10 | 4 | 0.7522771948 | 1.7660874 |
| **20** | **8** | **1.400752 × 10⁻⁴** | **1.4602342** |
| 25 | 20 | 0.174387106 | 1.0514806 |
| 50 | 20 | 0.4739254202 | 1.039997 |
| 100 | 40 | 0.05593236707 | 1.4614905 |

Eight characters mod 101 have exact order 20; seven of them are
unremarkable and their median is *above* the family median. Order is not
the mechanism. Neither is parity — the sweep of §5 finds record-small
values at both parities, and the q = 971 record holder is even.

So the "structural explanation" is real but tautological: |L(½,χ)| is
small because a zero is close, and it is close because low-lying zeros of
this size occur at a computable rate. That rate is what §5 measures.

## 5. The wider sweep: 301 families, 5 ≤ q ≤ 1999

`part4` computes the family minimum for every prime q in that range: the
coefficient vector once per parity in mpmath, then the two length-(q−1)
transforms by FFT in float64 to *locate* the minimum, then an mpmath
recomputation of the winner. 301 families, 69 s. Each minimum is then
rescaled to u = M ρ_N(0) min with M = 1 + (q−3)/2 and N = log(q/2π).

**Trend.** Fitting the raw minima, log min = **−0.9910** log q + 1.0836,
against the model's own log(1/(M ρ_N(0))) = **−1.1062** log q + const.
The power of q predicted by the linear small-value law is confirmed;
essentially min ~ q⁻¹, as it should be, since M ~ q/2 and ρ_N(0) drifts
only from 0.45 to 0.55 across the whole range.

**Distribution.** u should be Exp(1):

| sample | n | mean u | median u | KS D | crit. (0.05) |
| --- | --- | --- | --- | --- | --- |
| all q | 301 | 1.4026 | 1.1072 | 0.1721 | 0.0783 |
| q ≥ 100 | 278 | 1.4390 | 1.1336 | 0.1854 | 0.0814 |
| q ≥ 500 | 208 | 1.4030 | 1.1248 | 0.1864 | 0.0942 |
| Exp(1) | — | 1.0000 | 0.6931 | — | — |

Honest reading: **the shape is right, the constant is not.** Observed
family minima run about 40 % *larger* than the CUE prediction, stably
across the q-range, so the KS test rejects Exp(1) — but that is a
calibration offset, not a failure of the linear law (the trend fit
above, and the fact that the offset does not drift with q, both say so).
Three known reasons, none of which the present computation controls for:
N = log(q/2π) is only the leading term of the effective matrix size;
ρ_N(0) is being log-interpolated between integer N; and the L-values in
a family are *not* independent — they are tied by exactly the
orthogonality/moment identities this repository uses elsewhere
(`lean/ZetaGap/ZetaGap/DecouplingLemma.lean`), so the minimum of M
family values is not the minimum of M independent draws. Any of the
three can move a constant by tens of percent.

**Where q = 101 sits.** The ten smallest rescaled minima:

| q | χ_j | order | min \|L(½,χ)\| | u |
| --- | --- | --- | --- | --- |
| **971** | χ₃₆₆ | 485 | **1.3217585 × 10⁻⁶** | 0.00034 |
| **101** | **χ₁₅** | **20** | **1.4007522 × 10⁻⁴** | **0.00313** |
| 811 | χ₃₅₄ | 135 | 4.3004248 × 10⁻⁵ | 0.00916 |
| 73 | χ₃₂ | 9 | 8.7977207 × 10⁻⁴ | 0.01358 |
| 1097 | χ₃₂₀ | 137 | 4.8659895 × 10⁻⁵ | 0.01426 |
| 853 | χ₁₄₁ | 284 | 7.4554807 × 10⁻⁵ | 0.01675 |
| 167 | χ₆₄ | 83 | 6.2296029 × 10⁻⁴ | 0.02427 |
| 1399 | χ₃₉₅ | 1398 | 6.4634365 × 10⁻⁵ | 0.02445 |
| 197 | χ₇₂ | 49 | 6.9223519 × 10⁻⁴ | 0.03229 |
| 1259 | χ₄₃₃ | 1258 | 9.8927539 × 10⁻⁵ | 0.03350 |

- q = 101 is **rank 2 of 301**.
- P(a single family is at least this extreme) = 0.00312.
- **P(some q among the 301 swept is at least this extreme) = 0.61.**

That last line is the answer to "is q = 101 special?" No. Looking at 301
families and reporting the most striking one is a multiple-comparison
setup, and a 1-in-320 event is *more likely than not* to appear
somewhere in 301 tries. The original observation surfaced from a 49-family
scan, where the same calculation gives ≈ 14 % — already not surprising.
Nothing in the character order, the parity, or the arithmetic of 101
distinguishes it; the smallest u in the sweep belongs to q = 971 and
beats it by an order of magnitude.

**The new record holder, q = 971.** Independently re-verified against the
Hurwitz evaluator (`part5`):

> |L(½, χ₃₆₆ mod 971)| = 1.3217584828402356607 × 10⁻⁶
> (method (A) vs method (H): relative difference 3.6 × 10⁻⁵⁰)
> γ₁ = −6.4962235527911 × 10⁻⁷, x₁ = γ₁ log q/2π = **−7.11 × 10⁻⁷**
> −Z(0)/Z′(0) = −6.4962307819111 × 10⁻⁷ (ratio to γ₁: 1.0000011)

A zero seven ten-millionths of a mean spacing off the central point, and
again a single simple zero explains the whole value. All six record
holders were re-derived by both methods and all six show the same
one-zero structure (agreement of −Z(0)/Z′(0) with the true γ₁ between
1.1 × 10⁻⁶ and 3.2 × 10⁻⁴ relative).

## 6. What would be needed to say more

Three things, in increasing order of difficulty. **(i) External
verification.** Our two evaluators are independent in their analytic
route but share a character table, a primitive root, and a Gauss sum;
a genuinely external check of |L(½, χ₁₅ mod 101)| and of γ₁ — Pari/GP's
`lfun`, Rubinstein's `lcalc`, or the LMFDB's own Dirichlet L-data —
would close that loop cheaply, and would matter more for q = 971, where
the value is 10⁻⁶ and nothing outside this repository has looked at it.
**(ii) A calibrated prediction.** The 40 % offset in §5 is the only
quantitative result here that does not check out, and it is fixable
rather than mysterious: the honest version of the yardstick is the
CFKRS moment recipe with its arithmetic factor a_k, an effective matrix
size fitted rather than set to log(q/2π), and a small-value law derived
for the *dependent* family rather than for M independent CUE draws.
Doing that would turn "the shape is right and the constant is 1.4" into
a measurement with an error bar, and would say whether the offset is
arithmetic or an artefact of the CUE matching. Extending the sweep to
q ~ 10⁴–10⁵ (the evaluator is O(q^{3/2}) per family, so this is hours,
not weeks) would supply the 10³–10⁴ families such a fit needs.
**(iii) The thing no computation can do.** Nonvanishing of L(½, χ) is
conjectured, not known, and no finite-precision evaluation can decide
it — 60 digits of nonzero is 60 digits of nonzero, not a proof. What
this computation *can* say, and does, is that at q = 101 the small
central value is entirely accounted for by one low-lying zero whose
height is measured, and that low-lying zeros of that height occur at the
rate Hughes–Rudnick's §8 leads one to expect.

## 7. Reproducing

```bash
python3 lvalue_mystery.py            # full run, ~12 min, writes nothing
python3 lvalue_mystery.py --quick    # validation + q = 101 only, ~5 min
python3 lvalue_mystery.py --qmax=500 # shorter sweep
```

Output of record: `lvalue_mystery.log` (the `--qmax=2000` run). Only
numpy and mpmath; no data files are read or written, and no existing
script is imported.
