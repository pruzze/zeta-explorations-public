# Hostile review of the TwinPrime certificates C1, C2, C3

Reviewer: a Claude session of the zeta-explorations project that did not write the
certificates. Written Tue 17 Nov 2026, 23:17 CET.

Files reviewed (read only, not modified): `/Users/pruzze/Dev/TwinPrime/zeta_certs/`
README.md, cert_c1_c3.py, cert_c2.py, float_check.py, log_c1_c3.txt, log_c2.txt,
log_float_check.txt. Scripts were re-run from a copy in the scratchpad
(`/private/tmp/claude-501/-Users-pruzze-Dev-zeta-explorations/cccc8fef-d683-4dab-ab8c-84e4a374968f/scratchpad/certcheck/`,
my logs `my_log_*.txt` and checks `my_mpmath_check.py`, `my_mpmath_check2.py` there).

## Verdicts

| claim | verdict | certified enclosure (reproduced) |
|---|---|---|
| C1 I_b in [7.0298584066e-3, 7.0298584067e-3) | RIGOROUS | [0.00702985840660965623925 +/- 8.79e-24] |
| C1 C_rho^2 <= 6.56e8 | RIGOROUS | [655869104.03041798181 +/- 1.13e-12] |
| C1 1.05^2 C_rho^2 <= 7.24e8 | RIGOROUS | [723095687.19353582495 +/- 4.83e-12] |
| C1 e^{-4}/I_b in [2.6054, 2.6055) | RIGOROUS | [2.6054065145200277248 +/- 2.53e-20] |
| C2 sup F_kappa(tau) <= 0.02981, kappa in {0,1}, abs(tau) >= 1 | RIGOROUS | compact [1,20]: <= 0.029809997; tail >= 20: <= 0.01189 |
| C3 a(6,1) in [0.7636, 0.76363) | RIGOROUS | [0.763627445927, 0.763627454924] |
| C3 1/a(6,1) <= 1.31 | RIGOROUS | [1.3095391 +/- 1.32e-8] |
| C3 a(2.3745,1) >= 1/2 | RIGOROUS | lower end 0.500004890225 |

No fix is needed for any claim. The non-blocking remarks in section 7 are
documentation inaccuracies and a loose (but valid) constant, not gaps.

## 1. Environment and reproduction

No interpreter on this machine had python-flint; a fresh uv venv was created with
python-flint 0.9.0 (reports `__FLINT_VERSION__ = 3.6.0`), mpmath 1.4.1, scipy 1.18.1,
Python 3.13.12. All three scripts were run from the scratchpad copy. Both Arb logs are
byte-identical to the TwinPrime logs after stripping timestamps (diff empty); the float
check reproduces to all printed digits.

Semantics of python-flint primitives on which the rigour rests, verified empirically:

- `arb <, <=, >, >=` have "certainly" semantics: `arb(0,1) <= arb(1)` is False,
  `arb(0,1) < arb(2)` is True. Every acceptance test in the scripts therefore holds for
  all points of the balls.
- `arb.lower()` / `arb.upper()` return exact arbs (radius 0) that bound the ball; the
  decimal constants `arb("0.02981")` etc. are balls of radius ~1e-50, which the certain
  comparison handles conservatively.
- `arb(mid, rad)` with `rad` itself a ball adds an upper bound of `rad` to the radius
  (the [0, tail] construction `arb(tail/2, tail/2)` contains 0 and contains tail).
- `arb.union` returns a ball containing both arguments (hence the whole interval
  between them); `arb.max` of exact values is exact.
- Division by an acb ball containing 0 returns a non-finite value (`nan`), and the
  integrand `exp(-1/x - 1/(1-x))` evaluated on such a ball returns `nan`. `acb.integral`
  of the integrand directly over [0,1] returns `nan` (it does not silently produce a
  finite wrong enclosure).
- `acb.integral` with ball endpoints widens the result: int_0^{1 +/- 0.1} x dx gave
  [+/- 0.637], containing the true range [0.405, 0.605]. So ball endpoints (d = 1/50 and
  the grid points are inexact in binary) are handled rigorously.
- A `nan` enclosure never passes `bool(v.upper() <= BOUND)` (returns False), so a
  bisection piece on which Arb's digamma overflows (for example the whole [19, 20])
  is always subdivided, never accepted.

## 2. The FLINT 3.6.0 bug

python-flint 0.9.0 ships stock FLINT 3.6.0, which lacks fix 7ad753d. The TwinPrime diary
(DAGBOK.md, lines 114-118 and 297) identifies the bug as wrong `fmpz_poly` products
with large mixed-sign coefficients (hundreds of bits), i.e. the fft_small multiplication
path. Nothing in the certificates can reach that path: all arithmetic is scalar arb/acb
at 128-160 bits (2-3 limbs, far below any FFT threshold); `acb.digamma` uses the
Stirling series and tiny rising-factorial products (classical `acb_poly` mullow of
length 2, not `fmpz_poly`); `acb.integral` evaluates the integrand pointwise on balls
and computes Gauss-Legendre nodes by scalar routines; `fmpq.bernoulli(2k)` for
k <= 40 comes from FLINT's Bernoulli cache (zeta-based, modest precision). The bug does
not matter here. Independent of this argument, the mpmath spot checks in section 6
agree with every Arb number to the printed digits.

## 3. C1

Integrand `g(x) = exp(-1/x - 1/(1-x))` is coded on acb balls without using the
`analytic` flag. This is acceptable: g is holomorphic on C minus {0, 1} (essential
singularities only at the two points), and whenever a ball contains 0 or 1 the division
produces a non-finite value, which is exactly the signal `acb.integral` requires. So
"finite output implies holomorphic on the ball" holds and Petras' Gauss-Legendre error
bound is valid on every subinterval of [1/50, 49/50]. The imaginary part is checked to
be ~0 (sanity only; the real part is a rigorous enclosure of the real integral).

End pieces: on [0, d], 0 <= g(t) = e^{-1/t} e^{-1/(1-t)} <= e^{-1/t} <= e^{-1/d}
(e^{-1/t} is increasing), so int_0^d g lies in [0, d e^{-1/d}]; by the symmetry
g(t) = g(1-t) the same holds at 1. tail = d e^{-1/d} is 3.86e-24; the true piece is
2.68e-26 (mpmath). Ib = mid + 2 [0, tail]. Correct.

Derived constants: computed as balls from the Ib ball; comparisons
`Ib.lower() >= lo`, `Ib.upper() < hi`, `C2.upper() <= 6.56e8`,
`(1.05^2 C2).upper() <= 7.24e8`, `q.lower() >= 2.6054`, `q.upper() < 2.6055`, all in
the conservative direction. Note that `arb(4.5)` and `arb(-4)` are exact and
`arb("1.05")` is a ball; fine.

mpmath (40 digits): I_b = 0.007029858406609656239241270530, C_rho^2 =
655869104.03041798181, 1.05^2 C_rho^2 = 723095687.19353582495, e^{-4}/I_b =
2.6054065145200277248. All inside the Arb balls.

## 4. C2, compact part [1, 20]

`F_ball(alpha, a, b)`: T = union(a, b) is a ball covering [a, b]; z = alpha + i T/2;
D = Re digamma(z) - log(T/2); F = T^2/(2 pi) |D|. Each operation is inclusion-monotone
on balls (`acb.digamma` on a complex ball encloses the range, T^2 for a positive ball,
log of a positive ball, `abs` of a ball), so `v` encloses F on [a, b] and `v.upper()`
bounds sup F there. Checked against mpmath on [1, 1.001], [1.5, 1.6]: the ball contains
all 11 sampled point values; on [19, 20] Arb returns nan, which is rejected and split.

Coverage: the stack starts with (1, 20); a popped piece is either accepted or split at
its midpoint into (a, m), (m, b). The accepted pieces form the leaves of a binary tree
whose union is [1, 20]; ball endpoints cannot create gaps because each piece's T is the
union of its endpoint balls (adjacent pieces share the endpoint ball). The script aborts
if a piece narrower than 2^-40 cannot be certified; it did not abort. Pieces: 338 914
(kappa 0), 296 194 (kappa 1), maximal upper bound 0.0298099970 (kappa 0), compared
with the certain `<=` against `arb("0.02981")`. The extra condition `(b - a) < 1` only
forces refinement, it cannot accept anything.

Negative tau: psi(conj z) = conj psi(z) (psi is real on the real axis), so
Re psi(alpha - i tau/2) = Re psi(alpha + i tau/2); tau^2 and log(|tau|/2) are even.
F is even. Correct.

Parities: alpha = 1/4 + kappa/2 gives 1/4 and 3/4 for kappa = 0, 1. Correct.

Tightness (not part of the claim): mpmath scan with step 0.001 on [1, 20] finds the
maximum at tau = 1 for both parities, F_0(1) = 0.0298048072018719, and F'(1+) < 0
(-0.0265 for kappa 0, -0.0222 for kappa 1), so the supremum appears to be the endpoint
value; the certificate rightly does not claim this.

## 5. C2, tail tau >= 20 (re-derived)

Formula. DLMF 5.9.13: for Re z > 0, psi(z) = log z - 1/(2z) - int_0^inf phi(t) e^{-zt} dt
with phi(t) = 1/(e^t - 1) - 1/t + 1/2, which is what the code states. Verified
numerically with mpmath (phi evaluated by its Bernoulli series near 0): residual 1e-41
at z = 2, 3/4 + i/2, 1/4 + i/2 (1e-10 at z = 1/4 + 10i, oscillatory quadrature). The
series phi(t) = sum_{k>=1} B_{2k} t^{2k-1}/(2k)! (radius 2 pi) gives phi(0) = 0,
phi'(0) = 1/12, phi''(0) = 0, phi'''(0) = -1/120; confirmed numerically.

Integration by parts (three times). Boundary terms at infinity vanish because
e^{-zt} decays (Re z = alpha > 0) and phi, phi', phi'' are bounded; at 0 they are
phi(0) = 0, phi'(0) = 1/12, phi''(0) = 0. Hence
int phi e^{-zt} = 1/(12 z^2) + z^{-3} int phi''' e^{-zt}, and
|int phi''' e^{-zt}| <= int |phi'''| e^{-alpha t} <= M3. Correct. (The README's phrase
"phi and its derivatives tend to 0 at infinity" is false for phi itself, which tends
to 1/2; harmless, since the boundary term is phi e^{-zt} -> 0.)

Algebra. With z = alpha + i tau/2, |z|^2 = (tau^2/4)(1 + x), x = 4 alpha^2 s^2, s = 1/tau:
Re log z - log(tau/2) = log(1+x)/2; Re 1/(2z) = alpha/(2|z|^2) = 2 alpha/(tau^2 (1+x));
Re 1/(12 z^2) = (alpha^2 - tau^2/4)/(12 |z|^4) = (x - 1)/(3 tau^2 (1+x)^2). Multiplying
by tau^2 gives exactly the code's Q(s). Limit Q(0) = 2 alpha^2 - 2 alpha + 1/3 = -1/24
for both alpha = 1/4 and 3/4, consistent with the known asymptotics. Remainder:
|R| = tau^2 |z^{-3} int ...| <= tau^2 M3/|z|^3 <= tau^2 M3/(tau/2)^3 = 8 M3 s since
|z| >= tau/2. Correct. F = |Q + R|/(2 pi) <= (|Q| + 8 M3 s)/(2 pi).

Interval evaluation. The log term is replaced by the interval [2 alpha^2 - 4 alpha^4 s^2,
2 alpha^2], from x - x^2/2 <= log(1+x) <= x (x >= 0): (x - x^2/2)/(2 s^2) = 2 alpha^2 -
4 alpha^4 s^2. This removes the division by s, so s = 0 (tau = infinity) is included
harmlessly and no piece of [0, 1/20] can fail. 400 pieces; the ball evaluation of
Q(S) on each piece S (a ball covering the subinterval) is rigorous regardless of the
dependency problem. Result <= 0.01189, far below 0.02981; mpmath at tau = 20 gives
F = 0.006634 and the bound formula 0.011884; at tau = 1000, F = 0.006631 and
|D - Q| = 1.3e-7 <= 8 M3 s = 6.5e-4 (both parities).

M3. The script bounds M3 = int_0^inf |phi'''| by sum over cells of (cell length) times
the upper end of |phi'''| evaluated on the whole cell as a ball. This is a valid bound
of the integral without any monotonicity assumption (sup bound times length). Inputs:
(i) on [0, 1], the Bernoulli series truncated at k = 40 with the truncation bound
|B_{2k}|(2k)^3/(2k)! <= 4 (2k)^3/(2 pi)^{2k} (from |B_{2k}|/(2k)! = 2 zeta(2k)/(2 pi)^{2k}
<= 2.2/(2 pi)^{2k}), summed for k = 41..99 and doubled (the geometric ratio beyond is
about 0.03, so doubling covers the rest; the whole tail is ~1e-59); (ii) on [1, 40],
the closed form phi''' = -q(q^2 + 4q + 1)/(q - 1)^4 + 6/t^4, q = e^t, which I
re-derived (phi'' = q(q+1)/(q-1)^3 - 2/t^3, phi''' as stated) and which agrees with the
series at t = 1 (log line); (iii) beyond 40, int |phi'''| <= 2/T^3 + 2 e^{-T}, from
|6/t^4| and |(1/(e^t-1))'''| = sum k^3 e^{-kt} <= 2 e^{-t} for t >= 40. The [1, 40]
loop runs exactly 7800 cells; the final x ball contains 40 exactly (checked), so the
cells cover [1, 40] with no gap. M3 <= 0.0816356 is therefore a rigorous upper bound.

It is, however, loose by a factor 3: phi''' has a single sign change at t* = 2.7508
(scanned on (0, 80]), so M3 = -2 phi''(t*) = 0.02649090894198; direct mpmath quadrature
of |phi'''| gives the same 20 digits. The inflation comes from the dependency problem in
the closed form on cells of width 1/200 near t = 1 (the two terms -6.5 and +6 are each
enclosed with radius ~0.06, giving a cell bound ~0.12 instead of ~0.0065): the [1, 40]
part sums to 0.0739 in ball-on-cell form versus 0.0188 in truth. Harmless for the
certificate (an upper bound is all that is used, and the tail margin is large).

Overlap: compact covers [1, 20] inclusive; the tail covers s in [0, 1/20], i.e.
tau in [20, infinity]. No gap.

## 6. C3

Reduction, re-derived. a(L,1) = int_{-1/2}^{1/2} cos(sqrt2 s) rho(L(1/2 - |s|))^2 ds =
2 int_0^{1/2} by symmetry. For 0 <= s <= 1/2 - 1/L (non-empty when L >= 2),
L(1/2 - s) >= 1 so rho = 1: core = 2 sin(sqrt2 (1/2 - 1/L))/sqrt2 =
sqrt2 sin(sqrt2 (1/2 - 1/L)). On [1/2 - 1/L, 1/2] substitute t = L(1/2 - s),
ds = -dt/L, t from 1 to 0: 2 int_0^1 cos(sqrt2 (1/2 - t/L)) rho(t)^2 dt / L. This is
the code's formula with c(t) = cos(sqrt2 (1/2 - t/L)); c' = (sqrt2/L) sin(...),
c'' = -(2/L^2) c, matching `cp`, `cpp`. Both L = 6 and L = 2.3745 exceed 2. mpmath from
the original definition and from the reduced formula agree to 16 digits (0.7636274505119826,
0.5000049032570421).

Pieces of J = int_0^1 c rho^2.
- [0, d]: |c| <= 1, rho increasing, rho(d) = G(d)/I_b <= tail/I_b; the ball
  [0 +/- d (tail/Ib)^2] (radius taken as the upper end of a ball) is correct.
- [1-d, 1]: rho^2 in [(1 - e_d)^2, 1] subset [1 - 2 e_d, 1] with e_d = tail/I_b
  (int_{1-d}^1 g <= tail). c > 0 there: the argument sqrt2 (1/2 - t/L) lies in
  sqrt2 [1/6, 0.187] for L = 6 and sqrt2 [0.0789, 0.0873] for L = 2.3745, inside
  (-pi/2, pi/2). (The code asserts this only in a comment; I verified it by hand.)
  With c >= 0 the mean value theorem gives int c rho^2 = f int c for some f in
  [1 - 2 e_d, 1], so the product of the closed-form ball `intc` (antiderivative
  -(L/sqrt2) sin(sqrt2 (1/2 - t/L)), checked) with the union ball is a correct enclosure.
- [d, 1-d]: N = 4000 cells. Midpoint rule int_a^b F = h F(m) + E, |E| <= h^3/24
  sup_[a,b] |F''| (standard; F = c rho^2 is C^infinity on (0,1)). F'' = c'' rho^2 +
  4 c' rho rho' + 2 c (rho'^2 + rho rho''), rho' = g/I_b, rho'' = g'/I_b, g' =
  g (1/t^2 - 1/(1-t)^2): all re-derived, correct. rho at the midpoint: G(m) = Gleft +
  (int_d^a g + int_a^m g), each a rigorous `acb.integral` ball, Gleft the [0, tail]
  ball for int_0^d g, divided by the Ib ball from C1; rho(m)^2 is then a ball containing
  the exact value. rho on the whole cell: G is increasing (g >= 0), so G([a, b]) subset
  [G(a), G(b)], enclosed by union(Gleft + G_pts[k], Gleft + G_pts[k+1]); dividing by the
  Ib ball encloses rho on the cell; g, g', c, c', c'' are evaluated on the cell ball
  T = union(a, b). F2 is therefore a ball enclosing F'' on the cell, and
  h^3/24 |F2|.upper() bounds |E|. The ball endpoints d and d + h k are inexact in
  binary, but the exact values lie in the balls and every intermediate is inclusion
  monotone (including `acb.integral` with ball endpoints, section 1), so the final
  ball contains the exact a(L,1). The telescoping consistency check
  `acc.overlaps(mid)` passed.
- Remainder sums: 1.35e-8 (L = 6), 1.53e-8 (L = 2.3745), added as [0 +/- errsum].

Final comparisons: `a6.lower() >= 0.7636`, `a6.upper() < 0.76363`,
`(1/a6).upper() <= 1.31`, `aL.lower() >= 1/2`, all conservative. Margins: a(6,1)
enclosure width 1e-8 against claim windows of 2.5e-5 and 2.6e-6; 1/a(6,1) = 1.3095391
against 1.31; a(2.3745,1) lower end 0.50000489 against 0.5 (margin 4.9e-6, remainder
1.5e-8).

## 7. Non-blocking remarks

1. M3 <= 0.0817 is valid but three times the true value 0.026491 (section 5). If the
   tail bound ever needs to be sharper, evaluate the closed form with a derivative bound
   per cell or use M3 = -2 phi''(t*) with a certified root; not needed now.
2. README: "phi and its derivatives tend to 0 at infinity" should read "phi' and phi''
   tend to 0 and phi is bounded"; the proof is unaffected.
3. cert_c1_c3.py relies on c > 0 on [1-d, 1] without checking it in code (true for
   both L; would fail for L close to 2 with a large d, not the case here).
4. The README's "attained near tau = 1" is not certified, as the README itself says;
   numerically the sup is the endpoint value F_0(1) = 0.0298048072, 5.2e-6 below 0.02981.
5. The `analytic` flag of `acb.integral` is ignored in `g_fun`; correct here only
   because the singularities of the integrand are poles of 1/x, 1/(1-x) that make the
   ball evaluation non-finite. The pattern should not be copied to integrands with
   branch cuts (sqrt, log), where ignoring the flag would be unsound.

## Not checked

- The Arb library internals themselves (acb_calc_integrate's Petras bound,
  acb_digamma's Stirling error bound) are taken as correct; only their observable
  semantics (ball inclusion, nan on singular input, widening with ball endpoints) were
  tested.
- DLMF 5.9.13 was not downloaded; the formula was verified numerically to 1e-41
  instead (section 5), which is the stronger check for this purpose.
- That the FLINT 3.6.0 fft_small bug is exactly as described in the TwinPrime diary
  (fix 7ad753d) was not re-verified against FLINT's repository; the argument in
  section 2 (no operand anywhere near FFT size) does not depend on the bug's details.
- float_check.py (scipy) is a sanity check only and was not reviewed for rigour; it is
  not part of any certificate.
- The scripts were not run with other N (C3) or other TAU0 / ns (C2) to probe
  sensitivity; the claims do not depend on these parameters beyond termination.
