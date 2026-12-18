# PHASE 2 -- blind re-proof B: the congruence off-diagonal lemma

Date: 2026-09-04. Protocol: Part 1 was written from the statement
alone, before any repository file was opened. Part 2 (Comparison) was
appended afterwards, after reading only the indicated block of
latex/family-theorem.tex. Sanity script (elementary enumeration, sieved):
scratchpad/reproof_b_check.py (session scratchpad; results in 1.8).

## Part 1 -- proof from the statement

### 1.0 Setting, conventions, one interpretive point

- q prime, q >= 5 (so q is odd). X real, 2 <= X < q/2, L = log X.
  T >= 1, 0 < b <= 1, a_n = Lambda(n)/sqrt(n).
- (*) Since q is odd and X < q/2, every integer n in [1, X] satisfies
  n <= (q-1)/2.
- Classes of ordered pairs (m, n), 1 <= m, n <= X:
  O+ = {m = n mod q, m != n}, O- = {m = -n mod q, m != n},
  S+ = {mn = 1 mod q, m != n}, S- = {mn = -1 mod q, m != n},
  Delta = {m = n, m^2 = +-1 mod q}.
  C := S+ u S- u Delta = {(m, n) in [1, X]^2 : mn = +-1 mod q}.
- Coefficients c(m, n): |c| <= a_m a_n 2 pi b L min(T, 2/|log(m/n)|)
  on O+-, and |c| <= a_m a_n 2 pi b L 2/log(mn) on C.
- Interpretive point. The pair (1, 1) lies in Delta (1^2 = 1), and for
  it the same-sign bound reads a_1^2 (...) 2/log 1 = 0 * infinity. I
  take (1, 1) to contribute 0, because the coefficient carries the
  factor Lambda(1)Lambda(1) = 0. Flagged for Part 2. C' := C \ {(1,1)}.
- Ordered vs unordered pairs: everything below bounds the sum over
  ordered pairs; over unordered pairs the bounds halve.
- Constant: c0 := sup_{x >= 1} psi(x)/x < infinity (Chebyshev). Only
  finiteness is used, except in the numeric evaluations, where
  c0 = psi(113)/113 < 1.04 (Rosser-Schoenfeld) is quoted. Also
  c0 >= psi(3)/3 = (log 6)/3 > 1/2, used once in Lemma B.

### 1.1 Elementary lemmas

Lemma A (residue classes in [1, X]). Every residue class mod q contains
at most one integer of [1, X], because X < q (any interval of length
< q). In general a class has at most X/q + 1 elements; here that is
< 3/2, i.e. at most one.

Lemma B. For x >= 2: sum_{m <= x} Lambda(m)^2/m <= c0 (log x)^2.

Proof. Lambda(m) <= log m, so the sum is at most
sum_{m <= x} Lambda(m) f(m), f(t) = (log t)/t, f'(t) = (1 - log t)/t^2.
Partial summation: sum_{m <= x} Lambda(m) f(m)
= psi(x) f(x) - int_1^x psi(t) f'(t) dt.
For 2 <= x < e the sum is Lambda(2)^2/2 = (log 2)^2/2
<= (1/2)(log x)^2 <= c0 (log x)^2. For x >= e: on [1, e] the integrand
psi(t) f'(t) is >= 0, so that part of -int may be dropped; on [e, x],
f' <= 0 and 0 <= psi(t) <= c0 t, so
-int_e^x psi f' <= c0 int_e^x (log t - 1)/t dt
= c0 [ (log x)^2/2 - log x + 1/2 ].
With psi(x) f(x) <= c0 log x the total is
<= c0 ((log x)^2 + 1)/2 <= c0 (log x)^2, as (log x)^2 >= 1. QED

Lemma C (two-sided Mertens, explicit). For x >= 1:
log x - (1 + 1/e) <= sum_{m <= x} Lambda(m)/m <= log x + c0.

Proof. sum_{n <= x} log n = sum_{d <= x} Lambda(d) floor(x/d)
(log n = sum_{d | n} Lambda(d)). Put N = floor(x), g(t) = t log t - t.
Upper: floor(x/d) >= x/d - 1 gives
x sum_{d <= x} Lambda(d)/d <= sum_{n <= x} log n + psi(x)
<= g(N) + 1 + log N + c0 x <= x log x - x + 1 + log x + c0 x
(g increasing on [1, inf), sum_{n <= N} log n <= int_1^N log t dt + log N).
Divide by x and use (1 + log x)/x <= 1 for x >= 1.
Lower: floor(x/d) <= x/d gives
x sum_{d <= x} Lambda(d)/d >= sum_{n <= N} log n >= g(N) + 1
>= g(x) - log x + 1 (g(x) - g(N) = int_N^x log t dt <= log x).
Divide by x: sum >= log x - 1 + (1 - log x)/x >= log x - 1 - 1/e. QED

Corollary C'. For real Y, X with 1 <= Y <= X:
sum_{Y <= m <= X} Lambda(m)/m <= log(2X/Y) + c0 + 1 + 1/e.
Proof. If Y >= 2, apply Lemma C at X and at Y/2 >= 1:
sum_{Y/2 < m <= X} <= (log X + c0) - (log(Y/2) - 1 - 1/e).
If Y < 2: sum_{m <= X} <= log X + c0 <= log(2X/Y) + c0. QED

### 1.2 The opposite-sign classes are empty

(m, n) in O+ would give q | (m - n) with 0 < |m - n| <= X - 1 < q/2:
impossible. (m, n) in O- would give q | (m + n) with
2 <= m + n <= 2X < q: impossible. Hence O+ = O- = {} under X < q/2.
The parameter T enters only through the coefficients on O+-. So the
total contribution does not depend on T at all, and uniformity in
T >= 1 is automatic (indeed the total is the same for every T > 0).

Remark (why X < q/2 is exactly the threshold). For q/2 <= X < q the
class O- contains (m, q - m), and there min(T, 2/|log(m/n)|)
~ min(T, q/|2m - q|) is not bounded uniformly in T.

### 1.3 Structure of the same-sign classes

(a) At most one partner per m. Fix an integer m in [1, X]; gcd(m, q)
= 1. Let r in [1, q-1] be the least positive residue of m^{-1}; then
-m^{-1} = q - r mod q. Since q is odd, r != q - r, and exactly one of
r, q - r is <= (q-1)/2 (they sum to q); call it n0(m). By (*) an
integer n in [1, X] with mn = +-1 mod q lies in [1, (q-1)/2] and is
= r or = q - r mod q, so n = n0(m). Hence
|{n <= X : (m, n) in C}| <= 1 for every m, and |C| <= floor(X).
(The naive count "one per sign, so two" is off by a factor 2.)

(b) Involution. Let D := {m in Z, 1 <= m <= X : n0(m) <= X} and
sigma(m) := n0(m) on D. If (m, n) in C then (n, m) in C (the
condition mn = +-1 is symmetric), and by (a) applied to n, m =
sigma(n). So sigma : D -> D is an involution and
C = {(m, sigma(m)) : m in D}. Note 1 in D, sigma(1) = 1.

(c) Lower bound for mn. Let (m, n) in C'. Then mn >= 2 and
mn = +-1 mod q: if mn = 1 mod q then mn >= q + 1; if mn = -1 mod q
then mn >= q - 1. So mn >= q - 1 >= 4, log(mn) >= log(q-1) >= log 4.
Since n <= X < q/2, m >= (q-1)/X > 2(q-1)/q >= 8/5, so m >= 2;
likewise n >= 2. Consequently D \ {1} is a subset of [(q-1)/X, X] and
sigma permutes D \ {1} (sigma(m) = 1 forces m = sigma(1) = 1).

(d) The diagonal. m^2 = 1 mod q iff m = +-1 mod q (q prime) iff
m in {1, q-1} n [1, X] = {1}: the only diagonal element with
m^2 = +1 is (1, 1), which contributes 0 (1.0). m^2 = -1 mod q is
solvable iff q = 1 mod 4, with exactly two residues +-m1, exactly one
of which is <= (q-1)/2; so Delta \ {(1,1)} has at most one element
(m1, m1), present iff q = 1 mod 4 and m1 <= X, and then
m1 >= sqrt(q-1) by (c). It needs no separate treatment: it is the
fixed point of sigma and is covered by the chain in 1.4 (its bound
2/log(m1^2) is the same-sign bound at n = m). Its own contribution is
<= (Lambda(m1)^2/m1) 2 pi b L / log m1 <= 2 pi b (log X)^2/sqrt(q-1).

(e) Emptiness threshold. By (c), C' = {} unless X^2 >= q - 1. For
2 <= X < sqrt(q-1) the total contribution of all four classes is 0.

### 1.4 The bound

Total = sum_{O+ u O-} c + sum_C c = 0 + sum_{C'} c(m, n). Hence

|Total| <= sum_{C'} a_m a_n 2 pi b L 2/log(mn)
        <= (4 pi b L / log(q-1)) sum_{C'} a_m a_n                    [1.3(c)]
         = (4 pi b L / log(q-1)) sum_{m in D\{1}} a_m a_{sigma(m)}    [1.3(b)]
        <= (4 pi b L / log(q-1)) sum_{m in D\{1}} (a_m^2 + a_{sigma(m)}^2)/2
         = (4 pi b L / log(q-1)) sum_{m in D\{1}} a_m^2               [sigma permutes D\{1}]
        <= (4 pi b L / log(q-1)) sum_{m <= X} Lambda(m)^2/m
        <= (4 pi b L / log(q-1)) c0 (log X)^2                         [Lemma B, X >= 2]
         = 4 pi c0 b (log X)^3 / log(q-1).                             (1)

(Cauchy-Schwarz gives the same: (sum_D a_m a_{sigma(m)})^2 <=
sum_D a_m^2 sum_D a_{sigma(m)}^2 = (sum_D a_m^2)^2.)
Since q -> log(q-1)/log q is increasing, log(q-1) >= (log 4/log 5)
log q > 0.8614 log q for q >= 5, so

|Total| <= 14.59 c0 b (log X)^3 / log q  (<= 15.2 b (log X)^3/log q).  (2)

Finally b <= 1, log X < log q and log(qX) >= log 10 > 1 give
(log X)^3/log q < (log X)^2 < (log qX)^2 < (log qX)^3
<= X (log X)^3/q + sqrt(X) (log X)^3/sqrt(q) + (log qX)^3,
so |Total| <= 14.59 c0 * [three-term bound], with an absolute
constant, uniformly in T >= 1 (T is absent) and in b <= 1. QED

### 1.5 Sharpest bound I can prove

All from the chain in 1.4, replacing the last two steps.

(i) Range restriction (uses D \ {1} in [(q-1)/X, X] and Cor. C'):
sum_{m in D\{1}} a_m^2 <= log X sum_{(q-1)/X <= m <= X} Lambda(m)/m
<= log X (log(2X^2/(q-1)) + c0 + 1 + 1/e), hence for X >= sqrt(q-1)

|Total| <= 4 pi b (log X)^2 (log(2X^2/(q-1)) + c0 + 1 + 1/e)/log(q-1). (3)

(ii) Trivial partner size: sum_{C'} Lambda(m)Lambda(n)/sqrt(mn)
<= (log X/sqrt(q-1)) sum_{m <= X} Lambda(m) <= c0 X log X/sqrt(q-1), so

|Total| <= 4 pi c0 b X (log X)^2 / (sqrt(q-1) log(q-1)).               (4)

(iii) |Total| = 0 for X < sqrt(q-1).

Combined: |Total| <= (4 pi b (log X)^2/log(q-1)) *
min{ c0 log X, log(2X^2/(q-1)) + c0 + 1 + 1/e, c0 X/sqrt(q-1) },
and 0 below sqrt(q-1). In every case << b (log X)^3/log q <= (log X)^2;
no term of the shape X/q, sqrt(X)/sqrt(q) or (log qX)^3 arises.
(Heuristically the truth is of order b X log X/(q log q) << b, and the
numerics -- S <= 42 for q < 700, b = 1 -- agree; the remaining
(log X)^2 loss is what elementary tools give without Brun-Titchmarsh.)

### 1.6 Answers to the specific questions

- Empty classes under X < q/2: both opposite-sign classes, O+ and O-
  (1.2). The same-sign classes are also empty when X < sqrt(q-1).
- Elements of a residue class in [1, X]: at most one (X < q; in
  general <= X/q + 1). Sharper and decisive: each m has at most ONE
  partner n in S+ u S- u Delta together (1.3(a)), so |C| <= X.
- Lower bound for mn on the same-sign classes: mn >= q - 1 (attained by
  mn = q - 1 = -1 mod q), mn >= q + 1 on the +1 class; m, n >= 2; the
  sole exception is (1, 1), which contributes 0.
- Diagonal: exactly (1, 1) [0 by Lambda(1) = 0; the coefficient bound
  is formally 0 * infinity] and at most one (m1, m1) with m1^2 = -1
  (q = 1 mod 4, m1 >= sqrt(q-1)); absorbed as the fixed point of the
  involution, no separate estimate needed.
- Where (log qX)^3 comes from: nowhere in this proof. The argument
  yields (log X)^3/log q; the passage to (log qX)^3 is the trivial
  inequality (log X)^3/log q < (log X)^2 < (log qX)^3. Sharpest:
  (2), (3), (4), and 0 below sqrt(q-1).
- Is the three-term bound attained? No. Under X < q/2,
  X (log X)^3/q < (log X)^3/2 and sqrt(X)(log X)^3/sqrt(q)
  < (log X)^3/sqrt 2, so the three-term expression lies between
  (log qX)^3 and (1 + 1/2 + 1/sqrt 2)(log qX)^3 = 2.21 (log qX)^3:
  under X < q/2 it is equivalent to (log qX)^3 alone, which is
  therefore an upper bound by itself. It is moreover lossy: the true
  contribution is <= 14.59 c0 b (log X)^3/log q, smaller than
  (log qX)^3 by a factor exceeding 8 log q (since
  log(qX)/log X > 2). The first two terms would matter only in a
  regime X >= q, where residue classes have ~ X/q elements -- outside
  the hypothesis.

### 1.7 The consequence o(Tl)

l = log(qT/2 pi). By (2), |Total|/(Tl) <= 15.2 b (log q)^2/(T l).
For q >= 40, l >= log(q/2 pi) >= (1/2) log q, so
|Total|/(Tl) <= 30.4 b (log q)/T -> 0 as soon as T/log q -> infinity:
in particular for T >= (log q)^{2+eps} (the stated consequence), and
already for T >= (log q)^{1+eps}. With the lemma's own third term and
implied constant 1: (log qX)^3 < (2 log q)^3 = 8 (log q)^3, and with
T = (log q)^{2+eps}, l = (log q)(1 + o(1)):
(log qX)^3/(Tl) <= 8 (log q)^{-eps}(1 + o(1)) -> 0. Consistent.

### 1.8 Numerical sanity check (scratchpad/reproof_b_check.py)

Primes 5 <= q < 700, X on a grid including 2, 3, floor(sqrt q),
floor(sqrt q)+1, q/4, (q-1)/2 and steps of about q/23; classes
enumerated by brute force. Zero violations of: O+ = O- = {}; at most
one partner per m; mn >= q - 1 and min(m, n) >= 2 on C'; symmetry of
C; diagonal = {(1,1)} plus at most one (m1, m1) with q = 1 mod 4;
C' = {} for X < sqrt(q-1). With b = 1: S/(bound (1), c0 = 1.04)
<= 0.496; S/(bound (3)) <= 0.173; S/(three-term bound) <= 0.162;
max S = 42.1 (q = 643, X = 321). Also sup_{x <= 4000} psi(x)/x =
1.03882 (at x = 113); sum_{m <= x} Lambda(m)^2/m <= 0.512 * 1.04
(log x)^2; R(x) = sum_{m <= x} Lambda(m)/m - log x in [-0.63, 0] for
x <= 4000, inside the proved [-(1 + 1/e), c0].

## Part 2 -- Comparison with latex/family-theorem.tex, lines 1400-1562

Read after Part 1 was saved: the lemma (1400-1417), the scope
paragraph, the rate paragraph, the proof (cases (i)-(iv), diagonal
paragraph), Remark rem:offdiag. Nothing else was opened. Line numbers
below refer to the file as read on 2026-09-04.

### (a) Steps I cannot verify, or that are false (with quotes)

A1. Case (ii), FALSE-BY-ONE-LOG intermediate, correct end result.
"(ii) \ll \psi(X)(1 + \log X)\,(\log X)/q \ll X(\log X)^3/q". The
chain gives (ii) <= (8 pi b L/q) log(2X) psi(X) (1 + log X); the
displayed intermediate omits the factor log(2X) from Lambda(m) <=
log(2X) (or equivalently the factor L), so it is << X (log X)^2/q,
not what follows the second <<. The final X (log X)^3/q is right.
Vacuous under X < q/2 (the class is empty).

A2. Case (ii), CANNOT VERIFY. "the resulting explicit constant is
\log 4 + 4". No normalization is stated; the chain as written yields
the constant 8 pi b c0 for L log(2X)(1 + log X) X/q, where c0 =
sup psi(x)/x. If log 4 + 4 denotes an explicit Chebyshev constant
(psi(x) <= (log 4 + 4) x is true but not derived here) it is
harmless; the text does not say. Vacuous under X < q/2.

A3. Case (iii), FALSE AS WRITTEN. "so the weight is $\le 4n/j$
uniformly". The weight of the lemma is 2 pi b L min(T, 2/|log(m/n)|)
<= 8 pi b L n/j; the bound 4n/j holds for the min-factor alone. The
case total "at most $4\log(2X)[\log X (X/q{+}1)(2{+}\log q) +
(1{+}\log X)(\log 4{+}4)X/q]$" therefore lacks the factor 2 pi b L.
Restoring it, the first bracket term is 8 pi b L log(2X) log X
(X/q+1)(2 + log q), which for X < q is of size (log X)^3 log q, up to
(log q)^4 -- not "a $(\log q)^3$-term", and NOT o(Tl) at
T = (log q)^{2+eps_0}, eps_0 <= 1, when X is of order q. The
inconsistency is internal: the second bracket term is called
"X(\log X)^3/q", which needs the L factor, while the first is called
"(\log q)^3", which needs its absence. Vacuous under X < q/2 (the
class m = -n mod q is empty), so it does not affect the lemma as
stated; it does affect the scope paragraph's sentence "Cases
(i)--(iii) of the proof are written for general $X$" -- case (iii) as
written is wrong for general X by one log factor.

A4. Case (iv), UNNECESSARY AND AT ODDS WITH THE SCOPE PARAGRAPH.
"since $L = \lambda\log(qT/2\pi) \le (1+o(1))\log q$ for $T \le
(\log q)^{O(1)}$, so $L/\log(mn) \le L/\log(q-1) = O(1)$". This
invokes an upper bound on T and an asymptotic in q, while the scope
paragraph claims the display "is proved uniformly in $T \ge 1$". The
hypothesis X < q/2 gives it directly and explicitly for every T:
L = log X < log q, so 4 pi b L/log(q-1) < 4 pi b log 5/log 4
< 14.6 b (Part 1, (1)-(2)). The uniformity claim is true; the line
that justifies the O(1) in the proof is not the reason.

A5. Case (iv), ASSERTED WITHOUT PROOF (true). "$(\sum_m
\Lambda(m)^2/m)^{1/2} \ldots \ll (\log X)^{2}$" uses sum_{m <= X}
Lambda(m)^2/m << (log X)^2. Standard; Part 1 Lemma B gives it with
constant c0.

A6. Diagonal paragraph, INACCURATE (harmless). "is not covered by the
counting above". It is: the inner sum over the residue class of
+-\bar m includes n = m, and nothing in case (iv) used m != n. The
separate treatment is an over-count, not a repair.

A7. Scope paragraph and Remark (i), DANGLING LABEL. "case~(iv)(a)"
(twice). The proof has no sub-label (a) in case (iv).

A8. Statement, INCOMPLETE WEIGHT HYPOTHESIS (vacuous here). The
weight hypothesis names only "$m \equiv n \ (q)$" as opposite-sign;
the class m = -n mod q of case (iii) receives no weight hypothesis in
the statement, though the proof uses the same weight for it. Under
X < q/2 that class is empty.

A9. Statement, b unconstrained. The absolute "\ll" needs b bounded
(b <= 1 in the setting handed to me); the statement does not say so.

A10. CANNOT VERIFY FROM THE BLOCK (outside references, accepted as
hypotheses): "(5.10)" of the source and "step (R5)" as the origin of
the weights; "$\avg N \asymp Tl/2\pi$ (Lemma~\ref{lem:trace},
Step~4)"; "Appendix~B.4". The arithmetic of the Appendix-B.4 claim I
did check: with X = (qT/2 pi)^lambda, lambda = 1 - 1/loglog q,
T = (log q)^{2+eps_0}, the condition X < q/2 is equivalent to
log q > (2+eps_0)(loglog q)^2 - (2+eps_0) loglog q - (log pi) loglog q
+ log 2 pi, and "log q > (2+eps_0)(loglog q)^2 suffices" holds for
q >= 7. Correct.

Everything else in the proof I verified: the weight bound O(L) for
m >= 2n; the partial-summation bound sum_m a_m <= log X (2 sqrt X/q +
(q+1)^{-1/2}) over a class starting at m >= q+1; log(1+u) >= u/2 for
u <= 1 in (ii) and (iii); j = (q-2)n mod q in (iii); mn >= q-1 on the
same-sign class with (1,1) excluded by Lambda(1) = 0 (identical to my
1.0/1.3(c)); the fiber count sum_m r(m)^{-1} <= (X/q+1)(2 + log q)
per sign; the Cauchy-Schwarz step; the diagonal count (four residues,
at most one Lambda-weighted representative under X < q/2) and its
bound << (log q)^2 q^{-1/2}; the o(Tl) passage. Remark (i)'s
examples: 2^2 = 4 = -1 mod 5, 4^2 = 16 = -1 mod 17, 9^2 = 81 = -1
mod 41 -- correct.

### (b) Divergences, and which is sharper

D1. Opposite-sign classes. Article: general-X estimates (cases
(i)-(iii)), emptiness under X < q/2 stated only in the scope
paragraph, not in the proof. Mine: emptiness proved inline (|m - n|
< q/2 and m + n < q). Mine is exact; the article's general-X text is
lossy in (i) (sum_n a_n << sqrt X log X where << sqrt X holds),
sloppy in (ii) (A1), wrong by a log in (iii) (A3) -- all vacuous.

D2. Partner count. Article: per sign one residue class of n, each
<= X/q + 1 elements, "the two signs together at most twice that".
Mine: exactly one partner per m for both signs together (the
representatives of \bar m and -\bar m sum to q; only one is
<= (q-1)/2). Sharper by a factor 2, and it makes the class the graph
of an involution.

D3. The same-sign off-diagonal sum. Article: split into a 2 sqrt X/q
part and an r(m)^{-1/2} part, fiber count of sum_m 1/r(m), then
Cauchy-Schwarz: << X (log X)^3/q + (log X)^2 ((X/q+1)(2 + log q))^{1/2},
i.e. (log X)^2 (log q)^{1/2} under X < q/2. Mine: sum_m a_m a_{sigma(m)}
<= sum_m a_m^2 <= c0 (log X)^2, hence 4 pi c0 b (log X)^3/log(q-1).
Mine is sharper by a factor >= (log q)^{3/2}/log X >= (log q)^{1/2},
has no X/q term, and carries an explicit constant. The article's
extra (log q)^{1/2} comes from bounding a_{r(m)} by log X/sqrt(r(m))
for every m and summing 1/v over all residues v, which discards that
the partner map is a bijection.

D4. The O(1) weight. Article: via an asymptotic in q with T <= (log
q)^{O(1)} (A4). Mine: 4 pi b L/log(q-1) < 14.6 b from L = log X <
log q, uniform in T. Mine is what the scope paragraph needs.

D5. Diagonal. Article: separate paragraph, << (log q)^2 q^{-1/2}.
Mine: the fixed point of sigma, absorbed by the same chain
(individually <= 2 pi b (log X)^2/sqrt(q-1), same order). Same
strength; the article's separation is unnecessary (A6).

D6. The pair (1,1). Identical: Lambda(1) = 0. Agreement; my
interpretive flag in 1.0 is resolved the same way by the article.

D7. sum Lambda(m)^2/m << (log X)^2. Article asserts; mine proves with
constant c0 (Lemma B). Same bound.

D8. The third term. Article: (log qX)^3 absorbs (log X)^3 from (i),
the "(log q)^3" of (iii), and (log X)^2 (log q)^{1/2} from (iv).
Mine: no such term arises; sharpest (log X)^3/log q, refined by (3)
and (4), and exactly 0 for X < sqrt(q-1). Mine is sharper by a
factor exceeding 8 log q.

D9. Emptiness threshold X < sqrt(q-1). Mine only; the article's
Remark (ii) discusses divisor-pair counting instead.

D10. The o(Tl) passage. Article: needs T >= (log q)^{2+eps}. Mine:
o(Tl) whenever T/log q -> infinity (T >= (log q)^{1+eps} suffices),
because of D3/D8. Mine is sharper; the article's claim is correct.

### (c) Does the proof prove the statement as written?

Hypotheses: q prime, 2 <= X < q/2 (which forces q >= 5). Yes, with
the caveats A8 (m = -n mod q has no weight hypothesis in the
statement) and A9 (b).
"Diagonal included": yes -- (1,1) by Lambda(1) = 0, the residues
+-m1 by the diagonal paragraph; both correct.
The display: yes. Under the hypothesis cases (i)-(iii) are empty
(stated in the scope paragraph; the proof body itself never says so
and instead offers general-X bounds, one of which, (iii), is wrong by
a log -- irrelevant to an empty sum). Case (iv) gives
<< X (log X)^3/q + (log X)^2 ((X/q+1)(2+log q))^{1/2} + (log q)^2
q^{-1/2}, and under X < q/2 this is << (log qX)^3. The display's
first two terms are never needed (Part 1, 1.6).
Uniformity in T >= 1: true for the display (T is absent under
X < q/2), but the proof's own justification of the O(1) weight
invokes T <= (log q)^{O(1)} (A4); the proof as written supports the
scope paragraph only after replacing that line by L = log X < log q.
"= o(Tl) (T >= (log q)^{2+eps})": yes, for q large enough that
l > 0; the third term is < 8 (log q)^3 and Tl >= (log q)^{3+eps}
(1+o(1)).

### (d) The rate paragraph

Arithmetic correct: log(qX) = (1 + lambda) log q + lambda((2+eps_0)
loglog q - log 2 pi) = (1+lambda) log q + O(loglog q); with lambda =
1 - 1/loglog q the ratio to 2 log q is 1 - 1/(2 loglog q) + O(loglog
q/log q), so (log qX)^3 = 8 (log q)^3 (1 + o(1)), the o(1) being
-3/(2 loglog q) + ..., negative and slowly decaying. With T = (log
q)^{2+eps_0} and l = log q (1 + O(loglog q/log q)):
2 pi 8 (log q)^3/(Tl) = 16 pi (log q)^{-eps_0}(1 + o(1)); eps_0 = 1
gives 16 pi/log q. Correct. In fact the (1+o(1)) can be dropped: log
qX < 2 log q under X < q/2 and l >= log q for T >= 2 pi, so
2 pi (log qX)^3/(Tl) < 16 pi (log q)^{-eps_0} outright.
Two caveats. (1) "with derived constant $16\pi$": the constant is
that of the display's third term taken with implied constant 1; it is
not extracted from the proof, whose case-(iv) constants are untracked
(the Cauchy-Schwarz step carries 4 pi b/log(q-1) times unspecified
Chebyshev constants). (2) By Part 1 the actual contribution is
<= 14.59 c0 b (log X)^3/log q, whose relative size against Tl/2 pi is
<= 91.7 c0 b (log q)^{-1-eps_0}(1+o(1)) <= 95.3 b (log q)^{-1-eps_0}
(1+o(1)), below 16 pi (log q)^{-eps_0} for q >= 7: the stated rate
holds a fortiori, with one log to spare.

### (e) Verdict

PROVED-AS-STATED, on the hypothesis X < q/2: the display and the
o(Tl) consequence follow from case (iv) (off-diagonal and diagonal)
together with the emptiness of the classes of cases (i)-(iii), which
the scope paragraph records. Defects, none of which reaches the
statement: the general-X text of case (iii) is wrong by one log
factor (A3) and case (ii)'s intermediate display is off by one log
(A1) -- both bound empty sums here and should be cut or repaired;
"log 4 + 4" is unexplained (A2); the O(1) weight is justified through
T <= (log q)^{O(1)} where L = log X < log q is the reason (A4); the
label (iv)(a) does not exist (A7); the statement's weight hypothesis
omits the class m = -n mod q (A8). The lemma's three-term display is
never attained under X < q/2: (log qX)^3 alone is an upper bound, and
so is 14.59 c0 b (log X)^3/log q (<= 15.2 (log X)^2), zero for
X < sqrt(q-1).
