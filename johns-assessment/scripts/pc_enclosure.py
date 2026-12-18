#!/usr/bin/env python3
"""Two-sided rigorous enclosures of the extremal constants p(beta; F_1) of
N. Johns (doi:10.5281/zenodo.23070759), for the majorant with C = 1.

    p(beta; F_1) = 2 - inf { Q(f) : f >= 0, supp f in an interval of length beta,
                             int f = 1 },
    Q(f) = int f^2 + iint f(x) f(y) F_1(|x - y|) dx dy,   F_1(a) = min(a, 1),

for 1 <= beta <= 2 (beta = 2 is his Theorem 1.1; the other values are the
kappa-column of his Theorem 1.4, beta = (2 + kappa)/(1 + kappa)).  The paper
proves lower bounds for p from explicit step functions (Proposition 7.3) and
reports the optimum numerically ("only the lower bound is used", Remark 7.4).
This script proves a lower AND an upper bound.

The argument.  Put the support at [0, beta].  For real h in L^2[0, beta],
since F_1(|u|) = 1 - Lambda(u) for all real u, with Lambda = (1 - |u|)_+,

    Q(h) = int h^2 - <h, Lambda * h> + (int h)^2 >= 0,                    (*)

because convolution with Lambda has Fourier multiplier (sin(xi/2)/(xi/2))^2
<= 1 (this is the computation of his Remark 7.4, without the restriction
int h = 0).  Write A h := h + int h - Lambda * h, so Q(h) = <h, A h>.

Let phi be any real function in L^2[0, beta] and m := ess inf_[0,beta] A phi.
  * If phi >= 0 then f = phi / int phi is admissible:  inf Q <= Q(phi)/(int phi)^2.
  * For admissible g and c >= 0, (*) applied to g - c phi gives
        Q(g) >= 2c <g, A phi> - c^2 Q(phi) >= 2c m - c^2 Q(phi),
    and c = m / Q(phi) gives  inf Q >= m^2 / Q(phi)   (m > 0).
Hence   2 - Q(phi)/(int phi)^2  <=  p  <=  2 - m^2/Q(phi).

Here phi is continuous and piecewise linear on a grid of N cells per unit
length, with integer node values.  Then, with Phi2 the second antiderivative
of phi (phi extended by 0), Lambda * phi (x) = Phi2(x+1) - 2 Phi2(x) + Phi2(x-1),
and on each cell A phi is a cubic and phi * A phi a quartic polynomial:
  * Q(phi) = int phi * A phi is computed EXACTLY by Boole's rule per cell;
  * (A phi)'' = 2 phi(x) - phi(x+1) - phi(x-1) is linear on each cell, so
    |(A phi)''| <= B_k (its values at the two ends), and on the cell
    A phi >= min(end values) - B_k delta^2 / 8,  which bounds m from below.
Everything after the floating-point solve (which only proposes phi) is exact
rational arithmetic.  Written without the paper's certificate scripts.

Usage: /usr/bin/python3 pc_enclosure.py [cells per unit length, default 400]
"""
import math
import sys
from fractions import Fraction as Fr

import numpy as np


def propose(n, N):
    """Floating point: node values v with (A phi)(x_k) = 1 at all nodes."""
    d = 1.0 / N
    E = np.eye(n + 1)
    # P1[k] = int_0^{x_k} phi,  P2[k] = int_0^{x_k} P1, as linear maps of v
    P1 = np.zeros((n + 1, n + 1))
    P2 = np.zeros((n + 1, n + 1))
    for k in range(n):
        P1[k + 1] = P1[k] + d * (E[k] + E[k + 1]) / 2
        P2[k + 1] = P2[k] + d * P1[k] + d * d * (E[k] / 3 + E[k + 1] / 6)
    I0 = P1[n]

    def P2ext(k):
        if k <= 0:
            return np.zeros(n + 1)
        if k >= n:
            return P2[n] + I0 * ((k - n) * d)
        return P2[k]

    A = np.zeros((n + 1, n + 1))
    for k in range(n + 1):
        A[k] = E[k] + I0 - (P2ext(k + N) - 2 * P2[k] + P2ext(k - N))
    return np.linalg.solve(A, np.ones(n + 1))


def enclosure(beta, N):
    n = beta * N
    if n.denominator != 1:
        raise SystemExit("beta * N must be an integer")
    n = int(n)
    vf = propose(n, N)
    vf = 0.5 * (vf + vf[::-1])
    if vf.min() <= 0:
        raise SystemExit("proposed profile is not positive")
    v = [int(round(x)) for x in vf / vf.max() * 10 ** 13]
    d = Fr(1, N)

    P1 = [Fr(0)] * (n + 1)
    P2 = [Fr(0)] * (n + 1)
    for k in range(n):
        P1[k + 1] = P1[k] + d * Fr(v[k] + v[k + 1], 2)
        P2[k + 1] = P2[k] + d * P1[k] + d * d * (Fr(v[k], 3) + Fr(v[k + 1], 6))
    I0 = P1[n]

    def phi(k, t):
        """phi at x = (k + t)/N, one-sided inside cell k; 0 outside the support."""
        if k < 0 or k >= n:
            return Fr(0)
        return v[k] + (v[k + 1] - v[k]) * t

    def Phi2(k, t):
        if k < 0:
            return Fr(0)
        if k >= n:
            return P2[n] + I0 * (k - n + t) * d
        dk = v[k + 1] - v[k]
        return P2[k] + d * P1[k] * t + d * d * (v[k] * t * t / 2 + dk * t ** 3 / 6)

    def Aphi(k, t):
        return phi(k, t) + I0 - (Phi2(k + N, t) - 2 * Phi2(k, t) + Phi2(k - N, t))

    def A2(k, t):
        return 2 * phi(k, t) - phi(k + N, t) - phi(k - N, t)

    boole = [(Fr(0), 7), (Fr(1, 4), 32), (Fr(1, 2), 12), (Fr(3, 4), 32), (Fr(1), 7)]
    Q = Fr(0)
    m = None
    for k in range(n):
        vals = {}
        for t, w in boole:
            a = Aphi(k, t)
            vals[t] = a
            Q += w * phi(k, t) * a
        B = max(abs(A2(k, Fr(0))), abs(A2(k, Fr(1))))
        low = min(vals[Fr(0)], vals[Fr(1)]) - B * d * d / 8
        m = low if m is None or low < m else m
    Q = Q * d / 90
    if m <= 0:
        raise SystemExit("m <= 0: no upper bound from this profile")
    lower_p = 2 - Q / (I0 * I0)
    upper_p = 2 - m * m / Q
    return n, lower_p, upper_p


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    rows = [("Thm 1.1      kappa = 0    beta = 2    ", Fr(2), 1),
            ("Thm 1.4      kappa = 1/4  beta = 9/5  ", Fr(9, 5), 5),
            ("             kappa = 1/2  beta = 5/3  ", Fr(5, 3), 3),
            ("             kappa = 1    beta = 3/2  ", Fr(3, 2), 2),
            ("             kappa = 2    beta = 4/3  ", Fr(4, 3), 3),
            ("             kappa = 3    beta = 5/4  ", Fr(5, 4), 4),
            ("             kappa = 5    beta = 7/6  ", Fr(7, 6), 6),
            ("             kappa = 10   beta = 12/11", Fr(12, 11), 11),
            ("Montgomery-Taylor         beta = 1    ", Fr(1), 1)]
    print(f"about {N} cells per unit length; exact rational bounds, C = 1")
    for name, beta, mult in rows:
        Nb = N + (-N) % mult
        n, lo, up = enclosure(beta, Nb)
        # decimals rounded OUTWARD with integer arithmetic, so each printed
        # endpoint is itself a proved bound
        s = 10 ** 10
        lo_d = (lo.numerator * s) // lo.denominator            # floor
        up_d = -((-up.numerator * s) // up.denominator)        # ceiling
        print(f"{name} cells {n:5d}   0.{lo_d:010d} <= p <= 0.{up_d:010d}"
              f"   width {float(up - lo):.1e}", flush=True)
    mt = 1.5 - 1 / (math.sqrt(2) * math.tan(1 / math.sqrt(2)))
    print(f"anchor (closed form, not used): Montgomery-Taylor constant = {mt:.10f}")


if __name__ == "__main__":
    main()
