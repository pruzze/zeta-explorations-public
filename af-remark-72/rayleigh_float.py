#!/usr/bin/env python3
"""FLOATING POINT experiment (no proof, finite Q): a lower bound for the
multiplicative large-sieve constant of the family of primitive characters
of conductor q <= Q with weights (1 - q/Q)^2 * A(q), normalised by the
weighted number of characters H = sum_q w(q/Q) A(q) phi*(q).

For a vector x supported on [1, K] the Rayleigh quotient

    RQ(x) = sum_q w(q/Q) A(q) sum*_{chi mod q} |sum_n x_n chi(n)|^2 / (H ||x||^2)

is a lower bound for Lambda_mult(K)/H (Johns, section 2.5, Hypothesis 5.15).
It is computed exactly (up to rounding) from the orthogonality relation
    sum*_{chi mod q} chi(n) conj(chi(m)) = 1[(nm,q)=1] sum_{d | (q, n-m)} phi(d) mu(q/d).

Test vectors: x_n = sin^2(pi n/K) e(n theta), theta = 1/v + 1/(v t Q),
i.e. at "Farey distance" t from the rational 1/v, v a primorial.
Heuristic prediction for t in [1/2, 1) and K >> vQ (only the fraction with
denominator q = tQ, q = v' mod v, is within 1/K of theta for each such q):
    A = q/phi(q):  12 t^2 (1-t)^2 / prod_{p | v} (1 - p^-2 - p^-3)
    A = 1:         12 t^2 (1-t)^2 / prod_{p | v} (1 - p^-2)^2
(suprema over v, at t = 1/2:  3/(4E) = 1.5653  and  pi^4/48 = 2.0294).
The additive form sum_q (1-q/Q)^2 sum*_b |S_x(b/q)|^2 / (W ||x||^2), W = sum_q
(1-q/Q)^2 phi(q), is printed too; its predicted value is P_w(t), independent of v.
Question: does RQ exceed 1.2633 = 16 pi^2/125 ?

Usage: /usr/bin/python3 rayleigh_float.py Q v c [t=0.5]     (K = c*v*Q)
       /usr/bin/python3 rayleigh_float.py selftest
       (selftest compares the orthogonality formula with explicit characters)
"""
import math
import sys

import numpy as np


def form_q(q, ps, x, n, factor):
    """(sum over primitive chi mod q of |sum_n x_n chi(n)|^2, phi*(q)); ps = primes dividing q."""
    xm = x.copy()
    for p in ps:
        xm[p - 1::p] = 0  # n = p, 2p, ... (index n-1)
    # divisors d of q with q/d squarefree: q/d = product of a subset of the primes of q
    form = 0.0
    add = 0.0  # additive: sum over reduced b mod q of |S_x(b/q)|^2 = sum_{d|q} mu(q/d) d sum_c |X_c|^2
    phistar = 0
    for mask in range(1 << len(ps)):
        e = 1
        for i, p in enumerate(ps):
            if mask >> i & 1:
                e *= p
        d = q // e
        mu = -1 if bin(mask).count("1") % 2 else 1
        fd = factor(d)
        phid = d
        for p in fd:
            phid = phid // p * (p - 1)
        phistar += mu * phid
        if d == 1:
            val = abs(xm.sum()) ** 2
            vala = abs(x.sum()) ** 2
        else:
            r = n % d
            re = np.bincount(r, weights=xm.real, minlength=d)
            im = np.bincount(r, weights=xm.imag, minlength=d)
            val = float(np.sum(re * re + im * im))
            re = np.bincount(r, weights=x.real, minlength=d)
            im = np.bincount(r, weights=x.imag, minlength=d)
            vala = float(np.sum(re * re + im * im))
        form += mu * phid * val
        add += mu * d * vala
    return form, phistar, add


def simple_factor(m):
    fs = {}
    p = 2
    while m > 1:
        while m % p == 0:
            fs[p] = fs.get(p, 0) + 1
            m //= p
        p += 1
    return fs


def run(Q, v, c, t):
    K = int(c * v * Q)
    n = np.arange(1, K + 1)
    theta = 1.0 / v + 1.0 / (v * t * Q)
    win = np.sin(np.pi * n / K) ** 2
    x = win * np.exp(2j * np.pi * ((n * theta) % 1.0))
    norm2 = float(np.sum(win ** 2))

    # arithmetic tables up to Q
    spf = np.zeros(Q + 1, dtype=np.int64)
    for p in range(2, Q + 1):
        if spf[p] == 0:
            spf[p::p][spf[p::p] == 0] = p

    def factor(m):
        fs = {}
        while m > 1:
            p = int(spf[m])
            fs[p] = fs.get(p, 0) + 1
            m //= p
        return fs

    tot = {"phi": 0.0, "one": 0.0}
    H = {"phi": 0.0, "one": 0.0}
    tot_add = 0.0
    W = 0.0
    for q in range(1, Q):
        w = (1 - q / Q) ** 2
        fs = factor(q)
        ps = list(fs)
        phiq = q
        for p in ps:
            phiq = phiq // p * (p - 1)
        form, phistar, add = form_q(q, ps, x, n, factor)
        tot_add += w * add
        W += w * phiq
        for mode, A in (("phi", q / phiq), ("one", 1.0)):
            tot[mode] += w * A * form
            H[mode] += w * A * phistar
    out = {m: tot[m] / (H[m] * norm2) for m in tot}
    out["add"] = tot_add / (W * norm2)
    pr_phi = 12 * t * t * (1 - t) ** 2
    pr_one = pr_phi
    m_ = v
    for p in (2, 3, 5, 7, 11, 13):
        if m_ % p == 0:
            pr_phi /= (1 - p ** -2 - p ** -3)
            pr_one /= (1 - p ** -2) ** 2
    return K, out, pr_phi, pr_one, H


def primitive_form_explicit(q, x):
    """sum over primitive chi mod q of |sum_n x_n chi(n)|^2 from explicit characters,
    for q = p, p^2 (p odd prime) or q = p1*p2 (distinct odd primes).  x_n is indexed by n = 1..len(x)."""
    def prim_root(m, phim):
        fac = [r for r in range(2, phim + 1) if phim % r == 0 and all(r % s for s in range(2, r))]
        for g in range(2, m):
            if math.gcd(g, m) == 1 and all(pow(g, phim // r, m) != 1 for r in fac):
                return g
        raise ValueError

    def cyclic_chars(m, phim, cond):
        """characters mod m (cyclic unit group) as arrays over residues; keep index j if cond(j)."""
        g = prim_root(m, phim)
        log = {}
        y = 1
        for k in range(phim):
            log[y] = k
            y = y * g % m
        out = []
        for j in range(phim):
            if cond(j):
                tab = np.zeros(m, dtype=complex)
                for a, k in log.items():
                    tab[a] = np.exp(2j * np.pi * j * k / phim)
                out.append(tab)
        return out

    n = np.arange(1, len(x) + 1)
    ps = [p for p in range(3, q + 1) if q % p == 0 and all(p % s for s in range(2, p))]
    if len(ps) == 1 and q == ps[0]:
        chars = [c[n % q] for c in cyclic_chars(q, q - 1, lambda j: j != 0)]
    elif len(ps) == 1 and q == ps[0] ** 2:
        p = ps[0]
        chars = [c[n % q] for c in cyclic_chars(q, p * (p - 1), lambda j: j % p != 0)]
    elif len(ps) == 2 and q == ps[0] * ps[1]:
        c1 = cyclic_chars(ps[0], ps[0] - 1, lambda j: j != 0)
        c2 = cyclic_chars(ps[1], ps[1] - 1, lambda j: j != 0)
        chars = [a[n % ps[0]] * b[n % ps[1]] for a in c1 for b in c2]
    else:
        raise ValueError(q)
    return sum(abs(np.sum(x * ch)) ** 2 for ch in chars), len(chars)


def primitive_form_formula(q, x):
    n = np.arange(1, len(x) + 1)
    xm = x.copy()
    xm[np.gcd(n, q) > 1] = 0
    tot, cnt = 0.0, 0
    for d in range(1, q + 1):
        if q % d:
            continue
        e = q // d
        mu, m_ = 1, e
        for p in range(2, e + 1):
            if m_ % p == 0:
                m_ //= p
                mu = -mu
                if m_ % p == 0:
                    mu = 0
                    break
        if mu == 0:
            continue
        phid = sum(1 for a in range(1, d + 1) if math.gcd(a, d) == 1)
        r = n % d
        re = np.bincount(r, weights=xm.real, minlength=d)
        im = np.bincount(r, weights=xm.imag, minlength=d)
        tot += mu * phid * float(np.sum(re * re + im * im))
        cnt += mu * phid
    return tot, cnt


def selftest():
    rng = np.random.default_rng(1)
    x = rng.normal(size=500) + 1j * rng.normal(size=500)
    worst = 0.0
    for q in (3, 5, 7, 9, 15, 21, 25, 35, 49, 55, 121):
        a, na = primitive_form_explicit(q, x)
        b, nb = primitive_form_formula(q, x)
        c_, nc, _ = form_q(q, list(simple_factor(q)), x, np.arange(1, len(x) + 1), simple_factor)
        assert na == nb == nc, (q, na, nb, nc)
        worst = max(worst, abs(a - b) / abs(a), abs(a - c_) / abs(a))
    print(f"selftest: explicit primitive characters vs orthogonality formula (both implementations), max relative difference {worst:.2e}")
    assert worst < 1e-10


if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        selftest()
        sys.exit(0)
    Q = int(sys.argv[1])
    v = int(sys.argv[2])
    c = float(sys.argv[3])
    t = float(sys.argv[4]) if len(sys.argv) > 4 else 0.5
    K, out, pr_phi, pr_one, H = run(Q, v, c, t)
    E = 0.4791453444
    print(f"Q = {Q}, v = {v}, t = {t}, K = {K} = Q^{math.log(K) / math.log(Q):.3f}  (FLOATING POINT)")
    print(f"  H/(Q^2/12): A=q/phi(q): {H['phi'] * 12 / Q ** 2:.5f} (E = {E:.5f});  A=1: {H['one'] * 12 / Q ** 2:.5f} (36/pi^4 = {36 / math.pi ** 4:.5f})")
    h_phi = f"{pr_phi:.4f}" if t >= 0.5 else "n/a for t < 1/2"
    h_one = f"{pr_one:.4f}" if t >= 0.5 else "n/a for t < 1/2"
    print(f"  A = q/phi(q): RQ = {out['phi']:.4f}   (heuristic at exact t: {h_phi})   vs 1.2633")
    print(f"  A = 1       : RQ = {out['one']:.4f}   (heuristic at exact t: {h_one})   vs 1.2633")
    P = 2 * math.pi ** 2 * t * t * sum((1 - k * t) ** 2 * sum(1 for a in range(1, k + 1) if math.gcd(a, k) == 1)
                                       for k in range(1, int(1 / t) + 1))
    print(f"  additive (Farey points, weights (1-q/Q)^2, normalised by W): RQ = {out['add']:.4f}   (P_w(t) = {P:.4f}; R_w = 1.2633)")
