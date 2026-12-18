#!/usr/bin/env python3
"""Independent check of the extremal constants of N. Johns, "Simple zeros on
the critical line for a weighted family of Dirichlet L-functions, from
polylogarithmic to polynomial height" (doi:10.5281/zenodo.23070759).

The paper's constant is

    p(beta; F_C) = 2 - inf { int f^2 + iint f(x) f(y) F_C(|x-y|) dx dy :
                             f >= 0 even, supp f in [-beta/2, beta/2], int f = 1 },

with F_C(a) = a for a <= 1 and F_C(a) = C for a > 1.  Any admissible f gives a
rigorous LOWER bound for p.  This script (written without reading the paper's
certificate scripts) finds a step function in floating point and then evaluates
the quadratic form EXACTLY in rational arithmetic, so each printed "exact"
value is a proved lower bound for p(beta; F_C).

Sanity anchors that do not depend on the paper:
  * the flat profile at beta gives 2 - 1/beta - beta/3 for beta <= 1 (this
    project's H(lambda)) and 1 - 1/(3 beta^2)-type values beyond; at beta = 2,
    C = 1 it gives 11/12 (Chandee-Lee-Liu-Radziwill);
  * p(1; F_1) is the Montgomery-Taylor constant 3/2 - cot(1/sqrt2)/sqrt2.

Usage: /usr/bin/python3 pc_check.py [cells]      (default 400)
"""
import math
import sys
from fractions import Fraction as Fr

import numpy as np


def phi2(t, C):
    """Even second antiderivative of F_C(|t|) with phi2(0) = phi2'(0) = 0."""
    t = abs(t)
    if t <= 1:
        return t * t * t / 6
    u = t - 1
    return Fr(1, 6) + u / 2 + C * u * u / 2 if isinstance(t, Fr) else 1 / 6 + u / 2 + C * u * u / 2


def gram(n, beta, C, exact):
    """A[i][j] = delta_ij / h + (1/h^2) iint_{cell_i x cell_j} F_C(|x-y|),
    for the masses c_i = int_{cell_i} f of a step function with n cells."""
    h = (Fr(beta) / n) if exact else beta / n
    one = Fr(1) if exact else 1.0
    # the double integral depends only on d = i - j
    row = []
    for d in range(n):
        v = phi2((d + 1) * h, C) - 2 * phi2(d * h, C) + phi2((d - 1) * h, C)
        row.append(v / (h * h))
    return h, row, one


def optimise(n, beta, C):
    h, row, _ = gram(n, float(beta), float(C), exact=False)
    A = np.empty((n, n))
    for i in range(n):
        for j in range(n):
            A[i, j] = row[abs(i - j)]
    A += np.eye(n) / h
    # Active-set method for min c^T A c, sum c = 1, c >= 0 (A positive definite).
    # KKT: (A c)_i = mu on the support, (A c)_i >= mu off it.  Any feasible
    # point gives a valid bound, so convergence only affects sharpness.
    active = np.ones(n, dtype=bool)
    full = np.full(n, 1.0 / n)
    for _ in range(20 * n):
        idx = np.where(active)[0]
        x = np.linalg.solve(A[np.ix_(idx, idx)], np.ones(len(idx)))
        c = x / x.sum()
        if (c < -1e-15).any():
            active[idx[np.argmin(c)]] = False  # drop the most negative mass
            continue
        full = np.zeros(n)
        full[idx] = np.clip(c, 0, None)
        with np.errstate(all="ignore"):  # spurious Accelerate warnings
            g = A @ full
        mu = g[idx].mean()
        off = np.where(~active)[0]
        if len(off) == 0 or (g[off] >= mu - 1e-13).all():
            break
        active[off[np.argmin(g[off])]] = True  # re-admit the most violating cell
    full = (full + full[::-1]) / 2  # symmetrise: f even
    full /= full.sum()
    # For large C the problem is not convex on the simplex (the kernel F_C has a
    # jump at 1), so KKT points need not be global.  Polish several symmetric
    # starts by projected gradient and keep the best; every candidate is valid.
    xs = (np.arange(n) + 0.5) / n * float(beta) - float(beta) / 2
    starts = [full, np.ones(n) / n, (np.abs(xs) <= 0.5) / max(1, (np.abs(xs) <= 0.5).sum())]
    for width in (0.6, 0.7, 0.8, 0.9):
        m = (np.abs(xs) <= width / 2 * float(beta)).astype(float)
        starts.append(m / m.sum())
    step = 1.0 / np.linalg.eigvalsh(A)[-1]
    best, best_val = None, np.inf
    with np.errstate(all="ignore"):  # numpy/Accelerate emits spurious matmul warnings
        for c in starts:
            c = np.array(c, dtype=float)
            for _ in range(4000):
                c = simplex_projection(c - step * (A @ c))
                c = (c + c[::-1]) / 2
            val = float(c @ A @ c)
            if val < best_val:
                best, best_val = c, val
    return best


def simplex_projection(v):
    """Euclidean projection onto {c >= 0, sum c = 1}."""
    u = np.sort(v)[::-1]
    css = np.cumsum(u) - 1
    k = np.nonzero(u - css / (np.arange(len(v)) + 1) > 0)[0][-1]
    return np.clip(v - css[k] / (k + 1), 0, None)


def exact_value(c_float, n, beta, C):
    """Exact rational value of 2 - Q(f) at the rounded step function."""
    den = 10 ** 12
    ints = [int(round(x * den)) for x in c_float]
    ints = [(a + b) for a, b in zip(ints, ints[::-1])]  # exactly even
    s = sum(ints)
    assert s > 0 and min(ints) >= 0
    h, row, _ = gram(n, Fr(beta), Fr(C), exact=True)
    q = Fr(0)
    # sum over d = |i-j| of row[d] * autocorrelation(d)
    for d in range(n):
        ac = sum(ints[i] * ints[i + d] for i in range(n - d))
        q += row[d] * ac * (1 if d == 0 else 2)
    q += sum(a * a for a in ints) / h
    q /= Fr(s) ** 2
    return 2 - q


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    mt = 1.5 - (1 / math.sqrt(2)) / math.tan(1 / math.sqrt(2))
    print(f"cells = {n}")
    print(f"anchor: Montgomery-Taylor constant = {mt:.10f}")
    flat = exact_value([1.0] * n, n, Fr(2), Fr(1))
    print(f"anchor: flat profile, beta = 2, C = 1: {flat} (expect 11/12)")
    assert flat == Fr(11, 12)
    cases = [
        ("Thm 1.1          p(2; F_1)", Fr(2), Fr(1), "0.932282"),
        ("Thm 1.2          p(2; F_1.2688)", Fr(2), Fr(12688, 10000), "0.885912"),
        ("(c), 1_[eta,1]   p(2; F_4.175)", Fr(2), Fr(4175, 1000), "0.738253"),
        ("Cor 1.5, dyadic  p(2; F_5.5657)", Fr(2), Fr(55657, 10000), "0.722418"),
        ("kappa = 1/4      p(9/5; F_1)", Fr(9, 5), Fr(1), "0.912574"),
        ("kappa = 1/2      p(5/3; F_1)", Fr(5, 3), Fr(1), "0.894985"),
        ("kappa = 1        p(3/2; F_1)", Fr(3, 2), Fr(1), "0.865673"),
        ("kappa = 2        p(4/3; F_1)", Fr(4, 3), Fr(1), "0.824355"),
        ("kappa = 3        p(5/4; F_1)", Fr(5, 4), Fr(1), "0.797213"),
        ("kappa = 5        p(7/6; F_1)", Fr(7, 6), Fr(1), "0.764149"),
        ("kappa = 10       p(12/11; F_1)", Fr(12, 11), Fr(1), "0.727484"),
        ("Montgomery-Taylor p(1; F_1)", Fr(1), Fr(1), f"{mt:.6f}"),
    ]
    ok = True
    for name, beta, C, claimed in cases:
        c = optimise(n, beta, C)
        v = exact_value(c, n, beta, C)
        vf = float(v)
        line = f"{name:36s} exact lower bound {vf:.8f}   paper: {claimed}"
        try:
            target = float(claimed.split()[0])
            good = vf >= target - 2e-5
            line += "   " + ("OK" if vf >= target else ("OK (within 2e-5)" if good else "BELOW"))
            ok = ok and good
        except ValueError:
            pass
        print(line)
    print("ALL REPRODUCED" if ok else "SOME VALUES NOT REPRODUCED")


if __name__ == "__main__":
    main()
