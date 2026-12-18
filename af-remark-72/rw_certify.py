#!/usr/bin/env python3
"""Rigorous evaluation of the Farey constant R_w of N. Johns (Lemma 6.5,
eq. (6.1)-(6.2) of doi:10.5281/zenodo.23070759) for the Alpoge-Furman weight
w(u) = (1-u)^2, and of the Gauss-route constant C_G * R_w.

Definitions (Johns, lemma-A.tex lines 36-53):
    I_w = int_0^1 u w(u) du,  c_w = (6/pi^2) I_w,
    P_w(t) = (t^2/c_w) sum_{k>=1} phi(k) w(k t),   R_w = ess sup_{t>0} P_w(t),
    C_G = 6/(pi^2 E),  E = prod_p (1 - p^-2 - p^-3),  C_w = C_G R_w.

For w0(u) = (1-u)^2 on (0,1]:  I_w0 = 1/12, c_w0 = 1/(2 pi^2),
    P_w0(t) = 2 pi^2 g(t),   g(t) := t^2 sum_{k < 1/t} phi(k) (1 - k t)^2.

CLAIM A.  sup_{t>0} g(t) = 8/125, attained only at t = 2/5.
          Hence R_w0 = 16 pi^2/125 = 1.26330...
Proof by this script:
  (1) t in [1/(n+1), 1/n], n = 1..N0: g(t) = t^2 (A - 2 B t + C t^2) with
      A = sum_{k<=n} phi(k), B = sum k phi(k), C = sum k^2 phi(k).  Its maximum
      on the interval is at an end point or at a root of 2C t^2 - 3B t + A,
      where g = t^2 (A - B t)/2.  All of this is done in exact rational
      arithmetic; square roots are enclosed between rationals (exactly when
      the discriminant is a perfect square, which is the case n = 2).
  (2) t <= 1/X0: with x = 1/t,
          |P_w0(t) - 1| <= 4/x^3 + (2 pi^2/3) (13/8 + (1/2) log x) / x,
      which is decreasing for x >= e.  Derivation: Abel summation,
      sum_{k<=x} phi(k)(1-k/x)^2 = (2/x) int_0^x Phi(y)(1-y/x) dy, and
      Phi(y) = sum_{k<=y} phi(k) = 3y^2/pi^2 + r(y) with
      |r(y)| <= y (13/8 + (1/2) log y) for y >= 1, |r(y)| <= 3y^2/pi^2 for y < 1
      (from Phi(y) = sum_{d<=y} mu(d) T(floor(y/d)), T(m) = m(m+1)/2,
       |T(floor z) - z^2/2| <= z/2 + 1/8 for z >= 1, sum_{d>y} d^-2 <= 2/y).
      The bound on r is also checked numerically below (sanity only).

CLAIM B.  For w_eta = (1-u)^2 1_[eta,1], 0 < eta <= 2/5:
          R_{w_eta} = (16 pi^2/125) / (1 - 12 J(eta)),
          J(eta) = int_0^eta u(1-u)^2 du = eta^2/2 - 2 eta^3/3 + eta^4/4.
  (P_{w_eta} <= (c_w0/c_{w_eta}) P_w0 termwise; equality at t = 2/5, where
   only k = 1, 2 contribute and k t >= eta; P_{w_eta} is continuous there.)

E is enclosed by a product over primes p <= PMAX with directed rounding and
the tail bound prod_{p>P}(1 - p^-2 - p^-3) >= 1 - 1/P - 1/(2 P^2).

Usage: /usr/bin/python3 rw_certify.py [N0=2000] [PMAX=100000000]
"""
import sys
from fractions import Fraction as Fr
from math import isqrt

import numpy as np
from mpmath import iv, mpf

iv.dps = 40


def phi_table(n):
    phi = np.arange(n + 1, dtype=np.int64)
    for p in range(2, n + 1):
        if phi[p] == p:
            phi[p::p] -= phi[p::p] // p
    return phi


def sqrt_enclosure(D, scale=10 ** 30):
    """rationals lo <= sqrt(D) <= hi for a nonnegative Fraction D; exact if possible."""
    num, den = D.numerator, D.denominator
    rn, rd = isqrt(num), isqrt(den)
    if rn * rn == num and rd * rd == den:
        s = Fr(rn, rd)
        return s, s, True
    m = isqrt(num * den * scale * scale)  # floor(sqrt(num*den)*scale)
    return Fr(m, den * scale), Fr(m + 1, den * scale), False


def claim_A_exact(N0):
    phi = phi_table(N0 + 1)
    target = Fr(8, 125)
    A = B = C = 0
    worst_other = Fr(0)
    worst_n = None
    equal_at = []
    for n in range(1, N0 + 1):
        ph = int(phi[n])
        A += ph
        B += n * ph
        C += n * n * ph
        a, b = Fr(1, n + 1), Fr(1, n)

        def g(t):
            return t * t * (A - 2 * B * t + C * t * t)

        cands = [(g(a), a, True), (g(b), b, True)]
        D = Fr(9 * B * B - 8 * A * C)
        if D >= 0:
            lo, hi, exact = sqrt_enclosure(D)
            for sgn in (-1, 1):
                if sgn < 0:
                    tlo, thi = (3 * B - hi) / (4 * C), (3 * B - lo) / (4 * C)
                else:
                    tlo, thi = (3 * B + lo) / (4 * C), (3 * B + hi) / (4 * C)
                if thi < a or tlo > b:
                    continue  # root certainly outside the interval
                if exact:
                    cands.append((g(tlo), tlo, True))
                else:
                    # g(t*) = t*^2 (A - B t*)/2 <= thi^2 (A - B tlo)/2
                    ub = thi * thi * (A - B * tlo) / 2
                    cands.append((ub, tlo, False))
        m = max(c[0] for c in cands)
        if m > target:
            raise SystemExit(f"CLAIM A FAILS at n = {n}: bound {float(m)}")
        if m == target:
            pts = [c[1] for c in cands if c[0] == target]
            equal_at.append((n, pts))
        elif m > worst_other:
            worst_other, worst_n = m, n
    return equal_at, worst_other, worst_n


def tail_bound(X0):
    x = iv.mpf(X0)
    return 4 / x ** 3 + (2 * iv.pi ** 2 / 3) * (iv.mpf(13) / 8 + iv.log(x) / 2) / x


def sanity_r(Y):
    phi = phi_table(Y)
    Phi = np.cumsum(phi[1:].astype(np.float64))
    y = np.arange(1, Y + 1, dtype=np.float64)
    # sup over [n, n+1) of |Phi(n) - 3y^2/pi^2| is at an end point
    r1 = np.abs(Phi - 3 * y ** 2 / np.pi ** 2)
    r2 = np.abs(Phi - 3 * (y + 1) ** 2 / np.pi ** 2)
    bound = y * (13 / 8 + 0.5 * np.log(y))
    return float(np.max(np.maximum(r1, r2) / bound))


def euler_E(PMAX):
    """directed-rounding enclosure of prod_{p<=PMAX} (1 - p^-2 - p^-3), then the tail."""
    sieve = np.ones(PMAX + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, isqrt(PMAX) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    primes = np.nonzero(sieve)[0]
    S = 10 ** 45
    lo = hi = S
    for p in primes.tolist():
        p3 = p * p * p
        num = p3 - p - 1
        lo = (lo * num) // p3
        hi = -((-hi * num) // p3)
    # tail: prod_{p>P}(1 - p^-2 - p^-3) in [1 - 1/P - 1/(2P^2), 1]
    P = PMAX
    lo_tail = Fr(lo, S) * (1 - Fr(1, P) - Fr(1, 2 * P * P))
    return lo_tail, Fr(hi, S), len(primes)


def dec(fr, digits=12, up=False):
    """decimal string of a Fraction (or an exact binary mpf) rounded down (or up)."""
    if not isinstance(fr, Fr):
        sign, man, exp, _ = mpf(fr)._mpf_  # exact binary value
        fr = Fr(int(man)) * Fr(2) ** int(exp) * (-1 if sign else 1)
    s = 10 ** digits
    v = fr * s
    n = -((-v.numerator) // v.denominator) if up else v.numerator // v.denominator
    return f"{n / s:.{digits}f}"


def main():
    N0 = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    PMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 8
    X0 = 200

    print("== CLAIM A: sup_t t^2 sum_k phi(k)(1-kt)^2 = 8/125, only at t = 2/5 ==")
    equal_at, worst_other, worst_n = claim_A_exact(N0)
    print(f"exact rational check on t in [1/{N0 + 1}, 1]: maximum 8/125 attained at {equal_at}")
    print(f"  largest bound on the other intervals: n = {worst_n}, <= {dec(worst_other, 12, up=True)}"
          f"  (8/125 = 0.064)")
    assert equal_at == [(2, [Fr(2, 5)])]
    tb = tail_bound(X0)
    R = 16 * iv.pi ** 2 / 125
    print(f"tail t <= 1/{X0}: |P_w0 - 1| <= {dec(tb.b, 8, up=True)}  <  R_w0 - 1 = {dec(R.a - 1, 8)}")
    assert tb.b < R.a - 1 and X0 <= N0
    print(f"sanity (float) max |r(y)|/(y(13/8 + log(y)/2)) for y <= 2e5: {sanity_r(200000):.4f} (must be <= 1)")
    print(f"R_w0 = 16 pi^2/125 in [{dec(R.a, 15)}, {dec(R.b, 15, up=True)}]")

    print("\n== E and C_G ==")
    Elo, Ehi, npr = euler_E(PMAX)
    print(f"primes up to {PMAX}: {npr}")
    print(f"E in [{dec(Elo, 12)}, {dec(Ehi, 12, up=True)}]")
    pi = iv.pi
    Elo_iv = iv.mpf(Elo.numerator) / iv.mpf(Elo.denominator)
    CG_hi = (6 / (pi ** 2 * Elo_iv)).b
    print(f"C_G = 6/(pi^2 E) <= {dec(CG_hi, 12, up=True)}")
    # C_G * R_w0 = 96/(125 E): rational in E
    C0_hi = Fr(96, 125) / Elo
    C0_lo = Fr(96, 125) / Ehi
    print(f"C_0 := C_G R_w0 = 96/(125 E) in [{dec(C0_lo, 10)}, {dec(C0_hi, 10, up=True)}]")

    print("\n== CLAIM B: truncated weights w_eta = (1-u)^2 1_[eta,1] ==")
    for eta in (Fr(1, 100), Fr(1, 250), Fr(1, 500), Fr(1, 1000), Fr(1, 10000)):
        J = eta ** 2 / 2 - 2 * eta ** 3 / 3 + eta ** 4 / 4
        Ceta = C0_hi / (1 - 12 * J)
        Reta_hi = (R / (1 - 12 * iv.mpf(J.numerator) / iv.mpf(J.denominator))).b
        print(f"eta = {str(eta):8s} R_w <= {dec(Reta_hi, 10, up=True)}   C_G R_w <= {dec(Ceta, 10, up=True)}"
              f"   <= 1.6029: {Ceta <= Fr(16029, 10000)}   <= 1.603: {Ceta <= Fr(1603, 1000)}")
    assert C0_hi < Fr(160286, 100000)

    print("\n== other constants (for the comparison rows) ==")
    print(f"(pi^2/6) R_w0 = 16 pi^4/750     <= {dec((16 * pi ** 4 / 750).b, 10, up=True)}   [weights without q/phi(q); Gauss transfer]")
    print(f"pi^4/48                         <= {dec((pi ** 4 / 48).b, 10, up=True)}   [same, sharp local density; NOT proved]")
    print(f"3/(4E)                          <= {dec(Fr(3, 4) / Elo, 10, up=True)}   [signed Toeplitz constant C_T; lower bound for C_T^+]")
    print("ALL ASSERTIONS PASSED")


if __name__ == "__main__":
    main()
