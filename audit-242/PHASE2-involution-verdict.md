# PHASE 2 -- hostile verification of the involution bound for the same-sign congruence classes

Date: 2026-09-05 (Sat Sep 5 00:13 CEST). Verifier: a separate Fable
instance, blind to the candidate's write-up until its own attack was
formed. Files read, in this order: (a) nothing; own attack on steps
(1)-(6) formed from the task summary alone; (b)
latex/family-theorem.tex lines 1400-1562 only (the lemma, its scope
paragraph, proof and remark); (c) numerics; (d)
audit-242/PHASE2-reproof-B.md, Part 1 only. Script:
scratchpad/involution_check.py (brute-force pair enumeration by an
X-by-X product table mod q, independent of the residue formula) and
scratchpad/bigq.py (residue-based enumeration to q <= 100000).

Mandate: break the argument; if it cannot be broken, say exactly what
was checked. It could not be broken. Every step holds as stated; the
only corrections are to wording, not to mathematics.

## Verdicts per step

### (1) At most one partner across both signs -- HOLDS

For 1 <= m <= X < q/2 < q, gcd(m, q) = 1. With r+ in [1, q-1] the
least positive residue of the inverse of m, the least positive residue
of minus the inverse is q - r+, which lies in [1, q-1]; so
r+ + r- = q. Since q is odd, r+ != r- (r+ = r- would need 2 r+ = q),
so exactly one of r+, r- is < q/2, hence <= (q-1)/2. A partner n <= X
with mn = +1 (mod q) satisfies n = r+ (mod q) and 1 <= n <= X < q, so
n = r+; likewise n = r- for the sign -1. Since max(r+, r-) > q/2 > X,
only min(r+, r-) can be <= X. So m has at most one partner in
[1, X] across both signs, namely min(r+, r-) when that is <= X.

Edge cases attacked. m = 1: r+ = 1, r- = q-1 > X; partner is 1
itself, the pair (1,1). Pairs (1, n): n = +-1 (mod q) with n <= X < q/2
forces n = 1. q = 1 mod 4 versus 3 mod 4: irrelevant to (1) (it only
decides whether m^2 = -1 is solvable). q | m: impossible for m < q.
r+ = r-: needs q even, excluded. Non-integer X in [(q-1)/2, q/2):
n <= X iff n <= (q-1)/2, same as the integer case. The two classes
mn = +1 and mn = -1 are disjoint (else q | 2). Sharpness: at
X = (q+1)/2 the element m = 2 has the two partners (q+1)/2 (sign +)
and (q-1)/2 (sign -); the numerics confirm this for q = 5, 7, 11, 13,
17, so X < q/2 is exactly the hypothesis that step (1) needs.

### (2) The pairs form the graph of an involution -- HOLDS

Let M = {m <= X : m has a partner} and sigma(m) that partner. If
sigma(m) = n then mn = +-1 (mod q) and m <= X, so m is a partner of n;
by (1) applied to n, n is in M and sigma(n) = m. So sigma is an
involution of M, fixed points being the m with m^2 = +-1 (mod q). The
set P of ordered pairs (m, n) in [1, X]^2 with mn = +-1 (mod q) is
exactly {(m, sigma(m)) : m in M}: the inclusion "P is contained in the
graph" is the uniqueness in (1). The worry "the partner of m has a
different partner than m" cannot occur: it would give n two partners.

The candidate's sums are over ordered pairs, which is the larger
count; if the article's reduced second moment counts unordered pairs
the bound is simply twice too generous. Either way an upper bound.

### (3) mn >= q-1 off (1,1), and the weight is <= 4 pi b -- HOLDS

mn = +1 (mod q) with mn > 1 forces mn >= q+1; mn = -1 (mod q) forces
mn >= q-1. Only mn = 1, i.e. (m, n) = (1, 1), escapes, and it carries
Lambda(1) = 0. So log(mn) >= log(q-1) >= log 4 > 0 on every other
pair, and the weight 2 pi b L * 2/log(mn) <= 4 pi b L/log(q-1). Since
X < q/2 < q-1 for q > 2, L = log X < log(q-1) and the weight is
< 4 pi b. Both bounds are used below; the first is the sharper.

Fidelity to the article (block lines 1400-1562): the lemma states the
same-sign weight as 2 pi b L * 2/log(mn) via the 2/|log(.)| branch of
min(T, 2/|log(.)|), the scope paragraph says every pair weight is
bounded "through its 2/|log(.)| branch alone" uniformly in T >= 1,
and the proof applies the same weight to the diagonal ("applies
unchanged"). The candidate uses nothing beyond this. The weight bound
itself (source (5.10)) is a premise of the article's own bound and is
not re-derived here.

### (4) S <= 4 pi b L(L+2) -- HOLDS

Chain, each step checked:
S <= sum over P minus (1,1) of a_m a_n * 4 pi b L/log(mn)
  <= (4 pi b L/log(q-1)) * sum_{m in M} a_m a_{sigma(m)}         [(2),(3)]
  <= (4 pi b L/log(q-1)) * sum_{m in M} (a_m^2 + a_{sigma(m)}^2)/2 [AM-GM, a_n >= 0]
   = (4 pi b L/log(q-1)) * sum_{m in M} a_m^2                    [sigma bijective on M]
  <= (4 pi b L/log(q-1)) * sum_{m <= X} Lambda(m)^2/m
  <= (4 pi b L/log(q-1)) * L * sum_{m <= X} Lambda(m)/m           [Lambda(m) <= log m <= L]
  <= (4 pi b L/log(q-1)) * L(L+2)                                 [sum Lambda(m)/m <= log x + 2]
   < 4 pi b L(L+2).
The diagonal needs no separate treatment: a fixed point contributes
a_m^2 to the middle sums and is covered. The inequality
sum_{m <= x} Lambda(m)/m <= log x + 2 (x >= 2), taken by the summary
from the article's Appendix B.3, is far from tight: the write-up's
Lemma C proves sum <= log x + c0 with c0 = sup psi(x)/x, elementarily
(verified line by line: log n = sum_{d|n} Lambda(d); floor(x/d) >=
x/d - 1; sum_{n <= N} log n <= N log N - N + 1 + log N; (1+log x)/x
<= 1), and Rosser-Schoenfeld give sum < log x - gamma + 1/(2 log x).
Numerically sum_{m <= x} Lambda(m)/m - log x lies in [-0.626, -0.347]
for 2 <= x <= 10^6 (max at x = 2, min at x = 40).

### (5) S << (log X)^2, one log-power better, uniform in T -- HOLDS

With T-uniformity: the bound uses only the 2/log(mn) branch, so it
holds for every T >= 1 (the article's scope paragraph says the same of
its own counting bound). Rate: normalized by avg N ~ Tl/(2 pi) as the
block does (rate = 2 pi S/(Tl)), and with L = lambda l <= l,
  2 pi S/(Tl) <= 8 pi^2 b L(L+2)/(Tl) = 8 pi^2 b lambda (lambda l + 2)/T.
At T = (log q)^{2+eps0} and l = log q + (2+eps0) log log q - log(2 pi),
this is 8 pi^2 b lambda^2 (1+o(1)) (log q)^{-1-eps0} -- against the
article's 16 pi (log q)^{-eps0}(1+o(1)), one full power of log q
better (the ratio new/old is (pi lambda^2 b/2)/log q). The candidate's
explicit constant 4 pi b (1 + 2/L) for S/L^2 is correct; the sharper
constant 4 pi b (1 + 2/L) * L/log(q-1) is available from the same
chain, and L/log(q-1) is about lambda at the parameter choice.
One wording point (write-up 1.2): "the total contribution does not
depend on T at all" overstates -- the coefficients depend on T
through the tau'-integral, it is the bound that is T-free; the
article's phrase "uniformly in T >= 1" is the right one.

### (6) The classes m = +-n (mod q), m != n, are empty -- HOLDS

m = n (mod q), m != n: q | (m - n) with 0 < |m - n| < X < q/2.
m = -n (mod q): q | (m + n) with 2 <= m + n <= 2X < q. Both
impossible; the second is impossible even for m = n (q | 2m). This
matches the block's scope paragraph ("the classes of cases (i)-(iii)
are empty").

## Numerical results

Every prime 5 <= q <= 3000, b = 1, S_q = sum over Lambda-weighted
ordered pairs of a_m a_n * 4 pi L/log(mn). Pairs enumerated by brute
force from the full X-by-X table of mn mod q and compared with the
residue prediction min(r+, r-) for every m (including "no partner").

| X rule | pairs (diag.) | m without partner | violations | max L/log(mn) | max S_q/(4 pi L(L+2)) | max S_q/L^2 | max S_q/(4 pi c0 L^3/log(q-1)) |
|---|---|---|---|---|---|---|---|
| floor((q-1)/2) | 11650 (48) | 0 | 0 | 0.9134 (q=2999, (1499,2)) | 0.1339 (q=11) | 3.969 (q=7) | 0.4959 (q=7) |
| floor((q-1)/2)-7 | 11284 (44) | 2918 | 0 | 0.9128 | 0.0871 (q=223) | 1.566 (q=223) | -- |
| floor(q/3) | 5973 (35) | 65883 | 0 | 0.8627 | 0.0747 (q=59) | 1.604 (q=13) | -- |
| floor(sqrt q)+1 | 18 (2) | 14498 | 0 | 0.6131 | 0.1120 (q=7) | 3.969 (q=7) | 0.4959 (q=7) |

Checks that returned zero violations in every row: r+ + r- = q and
r+ != r-; exactly one residue < q/2; brute-force partner count <= 1
for every m and equal to the predicted partner (or none); sigma an
involution on M; the pair set equal to the graph of sigma; mn >= q-1
on every pair other than (1,1); L/log(mn) < 1; the three ratios
S_q/(4 pi (L/log(q-1)) sum_M a_m^2), sum_M a_m a_sigma(m)/sum_M a_m^2
and S_q/(4 pi sum_{m <= X} Lambda(m)^2/m) all <= 1. The first two of
these ratios attain exactly 1.000000 at q = 5 (X = 2, sole pair (2,2),
4 = q-1) and q = 17 (X rule sqrt, sole pair (4,4), 16 = q-1): a fixed
point of sigma sitting at mn = q-1 makes AM-GM and the weight bound
both sharp, as expected, and nothing exceeds 1. The last column
reproduces the write-up's own reported 0.496 independently.

Only "violation" seen: the sqrt rule at q = 5 gives X = 3 >= q/2, and
there m = 2 and m = 3 each have two partners and sigma fails to be an
involution -- the hypothesis X < q/2 is what protects (1) and (2), and
the run with the hypothesis enforced is clean.

Larger q (residue-based enumeration, X = (q-1)/2, primes to 100000):
max S_q/(4 pi L(L+2)) = 0.1339 (still q = 11), max S_q/L^2 = 3.969
(still q = 7), max L/log(mn) = 0.9398 at (q, m, n) = (99929, 8, 12491)
with mn = q-1; at q near 10^5 the ratio S_q/L^2 is about 0.24-0.29,
so the bound 4 pi L(L+2) is loose by a factor 52-62 there
(ratios 0.0161-0.0194), consistent
with the write-up's heuristic that the truth is much smaller. The
ratio L/log(q-1) tends to 1 from below as q grows (X ~ q/2), so
step (3)'s "< 1" is asymptotically tight but never violated.

Article's route: for both signs, m -> r_sigma(m) is injective on
[1, X] and sum_{m <= X} 1/r_sigma(m) <= 1 + log q in every case; the
maximum of the ratio is 0.629 (q = 359, sign +, sum 4.331 against
1 + log 359 = 6.883); restricted to prime powers m the maximum ratio
is 0.300. The article's own bound (X/q + 1)(2 + log q) is larger
still. So the article's Cauchy-Schwarz step is correct as printed; it
is merely lossy by the factor (log q)^{1/2} that the involution
removes.

## Sharpest fully verified statement

Under q prime, q >= 5, 2 <= X < q/2, b in (0, 1], with the lemma's
per-pair same-sign weight, and S the total (ordered-pair) contribution
of the classes mn = +-1 (mod q), diagonal included:

  S <= (4 pi b L / log(q-1)) * sum_{m <= X} Lambda(m)^2/m
    <= (4 pi b L / log(q-1)) * min{ L(L+2),  c0 L^2 }
    <  4 pi b L (L+2),          c0 = 1.03883 (Rosser-Schoenfeld, psi(x) <= c0 x).

The L(L+2) branch uses only sum Lambda(m)/m <= log x + 2; the c0 L^2
branch is the write-up's Lemma B (Abel summation against (log t)/t,
verified). Two further sharpenings of the write-up (1.5) also check
out: for X >= sqrt(q-1), sum_{m in M, m > 1} a_m^2 <= L * sum_{(q-1)/X
<= m <= X} Lambda(m)/m <= L (log(2X^2/(q-1)) + c0 + 1 + 1/e), giving
S <= 4 pi b L^2 (log(2X^2/(q-1)) + c0 + 1 + 1/e)/log(q-1), of size
about 4 pi b (2 lambda - 1) L^2 at X = q^lambda; and S = 0 for
X < sqrt(q-1). The opposite-sign classes contribute 0. The bound is
uniform in T >= 1 and in b <= 1.

Not checked (outside the two permitted files): the derivation of the
per-pair weight from the source's (5.10), the normalization
avg N ~ Tl/(2 pi), and the exact text of Section 1's error display and
condition A8. The verdict is conditional on the lemma's stated weight
in exactly the way the article's own (log qX)^3 bound is.

## Closing verdict on (5): VERIFIED

What it changes, on the evidence of the block:

1. Lemma (congruence off-diagonal), under its own hypothesis X < q/2:
   the three-term display can be replaced by S <= 4 pi b L(L+2)
   (equivalently << (log X)^2, explicit constant 4 pi b (1 + 2/L)),
   with the diagonal absorbed as the fixed points of sigma and no
   separate (log q)^2 q^{-1/2} term. Cases (i)-(iii) are empty there;
   case (iv)'s Cauchy-Schwarz against sum 1/r(m) is replaced by the
   involution identity sum_M a_{sigma(m)}^2 = sum_M a_m^2.
2. The rate paragraph: "o(Tl) at rate O((log q)^{-eps0}), derived
   constant 16 pi" becomes rate <= 8 pi^2 b lambda (lambda l + 2)
   /(log q)^{2+eps0} = 8 pi^2 b lambda^2 (1+o(1)) (log q)^{-1-eps0}.
   The specialization eps0 = 1 gives <= 8 pi^2 b lambda (lambda l + 2)
   /(log q)^3, i.e. about 79 b lambda^2/(log q)^2 (1+o(1)) in place of
   16 pi/log q. Wherever Section 1's error display and condition A8
   quote 16 pi/log q for this term, the replacement is that quantity
   (with b <= 1, lambda < 1: at most 8 pi^2 (l+2)/(log q)^3), one
   log-power smaller; the thresholds that depend on it loosen
   accordingly. Whether A8 has other sources for its constant could
   not be read under the mandate.
3. For this lemma alone, o(Tl) needs only T/log q -> infinity, not the
   (2+eps)-window; whether the window is needed elsewhere is not
   assessed here.
