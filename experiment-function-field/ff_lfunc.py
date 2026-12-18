"""
ff_lfunc.py -- Exact Dirichlet L-functions over F_q[t] and Weil verification.

Part of experiment-function-field (FF-WALL.md).  24 Aug 2026.

Setting.  q an odd or even prime, P(t) a monic irreducible modulus of degree d.
The unit group (F_q[t]/P)^* is cyclic of order M = q^d - 1; Dirichlet
characters mod P are chi_a(g^k) = exp(2*pi*i*a*k/M) for a fixed generator g.
Since P is irreducible, every nontrivial chi is primitive.  The L-function

    L(u, chi) = sum_{f monic} chi(f) u^{deg f}
              = prod_{pi monic irreducible} (1 - chi(pi) u^{deg pi})^{-1}

is a POLYNOMIAL of degree d-1 in u (the coefficient A_n = sum over monic f of
degree n of chi(f) vanishes for n >= d: complete character sums).  Writing
L(u, chi) = prod_{j=1}^{d-1} (1 - alpha_j u), Weil's theorem (RH for F_q[t])
states |alpha_j| = sqrt(q) for all j -- except that if chi is EVEN (trivial on
the constants F_q^*), one inverse root is the trivial alpha = 1 and the other
d-2 have modulus sqrt(q).

Explicit formula (exact, finite):  with c_n(chi) = sum_{deg f = n} Lambda(f) chi(f)
(Lambda the polynomial von Mangoldt function),

    c_n(chi) = - sum_j alpha_j^n           for every n >= 1.

This script:
  1. builds the characters and L-polynomials by exact enumeration,
  2. verifies Weil's theorem numerically (root moduli),
  3. verifies the explicit formula against direct prime-power enumeration,
  4. dumps a JSON summary (results_lfunc.json) and a log.

Everything downstream (ff_tail.py) imports the library functions from here.
"""

import numpy as np
import math, random, json, sys, time
from itertools import product as iproduct

# ---------------------------------------------------------------------------
# F_q[t] arithmetic.  Polynomials are little-endian coefficient tuples over
# Z/q; the zero polynomial is the empty tuple ().
# ---------------------------------------------------------------------------

def trim(lst):
    while lst and lst[-1] == 0:
        lst.pop()
    return lst

def pdeg(p):
    return len(p) - 1        # deg(0) = -1

def pmul(a, b, q):
    if not a or not b:
        return ()
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    r[i + j] = (r[i + j] + ai * bj) % q
    return tuple(trim(r))

def pmod(a, m, q):
    """a mod m, m monic."""
    a = list(a)
    dm = len(m) - 1
    for i in range(len(a) - 1, dm - 1, -1):
        c = a[i]
        if c:
            off = i - dm
            for j in range(dm + 1):
                a[off + j] = (a[off + j] - c * m[j]) % q
    del a[dm:]
    return tuple(trim(a))

def pdivmod(a, b, q):
    """divide a by monic b; return (quotient, remainder)."""
    a = list(a)
    db = len(b) - 1
    if len(a) - 1 < db:
        return (), tuple(trim(a))
    qout = [0] * (len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        c = a[i]
        if c:
            qout[i - db] = c
            for j in range(db + 1):
                a[i - db + j] = (a[i - db + j] - c * b[j]) % q
    return tuple(trim(qout)), tuple(trim(a[:db]))

def monicize(p, q):
    inv = pow(p[-1], -1, q)
    return tuple((c * inv) % q for c in p)

def pgcd(a, b, q):
    while b:
        bm = monicize(b, q)
        a, b = b, pmod(a, bm, q)
    return monicize(a, q) if a else ()

def pmodexp(base, e, m, q):
    r = (1,)
    b = pmod(base, m, q)
    while e:
        if e & 1:
            r = pmod(pmul(r, b, q), m, q)
        b = pmod(pmul(b, b, q), m, q)
        e >>= 1
    return r

def poly_key(p, q):
    k = 0
    for c in reversed(p):
        k = k * q + c
    return k

# ---------------------------------------------------------------------------
# Irreducibility, modulus, generator
# ---------------------------------------------------------------------------

def prime_factors(n):
    fs = set()
    m = n
    p = 2
    while p * p <= m:
        while m % p == 0:
            fs.add(p)
            m //= p
        p += 1
    if m > 1:
        fs.add(m)
    return sorted(fs)

def is_irreducible(P, q):
    """Rabin test for monic P of degree d >= 1."""
    d = pdeg(P)
    t = (0, 1)
    # t^{q^d} == t mod P
    if pmodexp(t, q ** d, P, q) != pmod(t, P, q):
        return False
    for p in prime_factors(d):
        e = q ** (d // p)
        s = pmodexp(t, e, P, q)
        # gcd(t^{q^{d/p}} - t, P) must be 1
        diff = list(s)
        while len(diff) < 2:
            diff.append(0)
        diff[1] = (diff[1] - 1) % q
        g = pgcd(tuple(trim(diff)), P, q)
        if pdeg(g) != 0:
            return False
    return True

def find_irreducible(q, d, seed=1):
    rng = random.Random(seed)
    while True:
        coeffs = [rng.randrange(q) for _ in range(d)] + [1]
        P = tuple(coeffs)
        if P[0] != 0 and is_irreducible(P, q):
            return P

def find_generator(q, P, seed=2):
    d = pdeg(P)
    M = q ** d - 1
    fs = prime_factors(M)
    rng = random.Random(seed)
    while True:
        g = tuple(trim([rng.randrange(q) for _ in range(d)]))
        if not g:
            continue
        if all(pmodexp(g, M // p, P, q) != (1,) for p in fs):
            return g

def dlog_table(g, P, q):
    """dict poly_key -> discrete log; enumerates all M powers of g."""
    d = pdeg(P)
    M = q ** d - 1
    tbl = {}
    cur = (1,)
    for k in range(M):
        tbl[poly_key(cur, q)] = k
        cur = pmod(pmul(cur, g, q), P, q)
    assert cur == (1,), "generator order mismatch"
    assert len(tbl) == M, "powers not distinct"
    return tbl

# ---------------------------------------------------------------------------
# Monic enumeration and L-polynomials
# ---------------------------------------------------------------------------

def monics(q, n):
    """All monic polynomials of degree n (coefficient tuples)."""
    if n == 0:
        yield (1,)
        return
    for cs in iproduct(range(q), repeat=n):
        yield tuple(trim(list(cs) + [1]))  # leading 1 never trimmed

def dlogs_by_degree(q, P, tbl, nmax):
    """For n = 0..nmax, numpy array of dlogs of all monic f of degree n
    (reduced mod P first; f = 0 mod P impossible for f != P, P irreducible)."""
    d = pdeg(P)
    out = []
    for n in range(nmax + 1):
        ks = []
        for f in monics(q, n):
            fr = pmod(f, P, q) if n >= d else f
            if not fr:
                continue          # f == P itself: chi(f) = 0
            ks.append(tbl[poly_key(fr, q)])
        out.append(np.array(ks, dtype=np.int64))
    return out

def lpoly(a, M, dlogs, d):
    """Coefficients A_0..A_{d-1} of L(u, chi_a)."""
    A = np.empty(d, dtype=complex)
    for n in range(d):
        A[n] = np.exp(2j * np.pi * ((a * dlogs[n]) % M) / M).sum()
    return A

def inverse_roots(A):
    """alpha_j from L(u) = prod (1 - alpha_j u):  roots of
    R(v) = v^{d-1} L(1/v) = A_0 v^{d-1} + A_1 v^{d-2} + ... + A_{d-1}."""
    return np.roots(A)

def newton_prime_sums(A, nmax):
    """p_n = sum_j alpha_j^n for n = 1..nmax via Newton's identities:
    p_n = -n A_n - sum_{k=1}^{n-1} p_k A_{n-k}  (A_n = 0 for n >= len(A)).
    The explicit formula is then c_n(chi) = -p_n."""
    A = list(A) + [0] * max(0, nmax + 1 - len(A))
    p = [0j] * (nmax + 1)
    for n in range(1, nmax + 1):
        s = -n * A[n]
        for k in range(1, n):
            s -= p[k] * A[n - k]
        p[n] = s
    return p[1:]

# ---------------------------------------------------------------------------
# Irreducible sieve and direct prime-power sums
# ---------------------------------------------------------------------------

def irreducibles_up_to(q, nmax):
    """List of monic irreducibles of degree <= nmax, by trial division."""
    irr = []
    for m in range(1, nmax + 1):
        small = [g for g in irr if pdeg(g) <= m // 2]
        for f in monics(q, m):
            ok = True
            for g in small:
                _, r = pdivmod(f, g, q)
                if not r:
                    ok = False
                    break
            if ok:
                irr.append(f)
        # sanity: sum_{e | m} e * N_e = q^m
        tot = sum(pdeg(g) for g in irr if m % pdeg(g) == 0
                  for _ in [0])
        tot = sum(pdeg(g) * 1 for g in irr if m % pdeg(g) == 0)
        assert tot == q ** m, f"prime count check failed at degree {m}"
    return irr

def cn_direct(a, M, q, P, tbl, irr, n):
    """c_n(chi_a) = sum_{deg f = n} Lambda(f) chi_a(f) by direct enumeration
    of prime powers pi^k with k*deg(pi) = n."""
    s = 0j
    for pi in irr:
        m = pdeg(pi)
        if m > n or n % m != 0:
            continue
        k = n // m
        pr = pmod(pi, P, q)
        if not pr:
            continue          # pi == P: Lambda-term excluded (chi = 0)
        kk = tbl[poly_key(pr, q)]
        s += m * np.exp(2j * np.pi * ((a * kk * k) % M) / M)
    return s

# ---------------------------------------------------------------------------
# Verification suite
# ---------------------------------------------------------------------------

def run_case(q, d, nchars, n_ef, seed=11, log=print, exhaustive=False):
    t0 = time.time()
    P = find_irreducible(q, d, seed=seed)
    M = q ** d - 1
    g = find_generator(q, P, seed=seed + 1)
    tbl = dlog_table(g, P, q)
    dlogs = dlogs_by_degree(q, P, tbl, d - 1)
    n_monic = int(sum(len(x) for x in dlogs))
    assert n_monic == (q ** d - 1) // (q - 1), "monic count mismatch"

    if exhaustive:
        alist = list(range(1, M))
    else:
        rng = random.Random(seed + 2)
        alist = sorted(rng.sample(range(1, M), nchars - 2))
        alist = sorted(set([1, q - 1] + alist))
    # make sure at least one even character (a divisible by q-1) is present
    if q > 2 and not any(a % (q - 1) == 0 for a in alist):
        alist.append(q - 1)

    irr = irreducibles_up_to(q, n_ef)

    worst_weil = 0.0
    worst_triv = 0.0
    worst_ef = 0.0
    n_even = n_odd = 0
    for a in alist:
        even = (q > 2 and a % (q - 1) == 0) or (q == 2)
        # NB: for q = 2 the constant group F_2^* is trivial, so EVERY
        # character is even and every L-polynomial carries the trivial
        # zero alpha = 1.
        A = lpoly(a, M, dlogs, d)
        al = inverse_roots(A)
        mods = np.sort(np.abs(al))
        sq = math.sqrt(q)
        if even:
            n_even += 1
            # exactly one trivial inverse root alpha = 1 expected
            i_triv = int(np.argmin(np.abs(al - 1.0)))
            worst_triv = max(worst_triv, abs(al[i_triv] - 1.0))
            rest = np.delete(al, i_triv)
            dev = np.max(np.abs(np.abs(rest) - sq)) if len(rest) else 0.0
        else:
            n_odd += 1
            dev = np.max(np.abs(np.abs(al) - sq))
        worst_weil = max(worst_weil, dev)

        # explicit formula: c_n = -sum alpha^n  vs direct prime enumeration
        pn = newton_prime_sums(A, n_ef)
        for n in range(1, n_ef + 1):
            cd = cn_direct(a, M, q, P, tbl, irr, n)
            ca = -sum(z ** n for z in al)
            cN = -pn[n - 1]
            scale = max(1.0, q ** (n / 2) * (d - 1))
            worst_ef = max(worst_ef,
                           abs(cd - ca) / scale, abs(cd - cN) / scale)

    res = dict(q=q, d=d, P=list(P), M=M, n_chars=len(alist),
               n_even=n_even, n_odd=n_odd,
               worst_weil_dev=worst_weil, worst_trivial_root_dev=worst_triv,
               worst_explicit_formula_reldev=worst_ef,
               n_ef=n_ef, seconds=round(time.time() - t0, 1))
    log(f"q={q} d={d} M={M} chars={len(alist)} (even {n_even}/odd {n_odd})  "
        f"Weil dev {worst_weil:.2e}  trivial-root dev {worst_triv:.2e}  "
        f"explicit-formula rel dev {worst_ef:.2e}   [{res['seconds']}s]")
    return res

def main():
    out = []
    logf = open(sys.path[0] + "/ff_lfunc.log", "w")
    def log(s):
        print(s)
        logf.write(s + "\n")
        logf.flush()
    log("ff_lfunc verification suite -- exact L-polynomials over F_q[t]")
    log("case list: (q,d,#chars,explicit-formula degree)")
    cases = [
        (2, 8, None, 8, True),    # exhaustive: all 254 nontrivial characters
        (2, 12, 40, 10, False),
        (3, 8, 40, 7, False),
        (3, 10, 30, 7, False),
        (5, 6, 30, 5, False),
    ]
    for (q, d, nc, nef, ex) in cases:
        out.append(run_case(q, d, nc or 0, nef, exhaustive=ex, log=log))
    with open(sys.path[0] + "/results_lfunc.json", "w") as f:
        json.dump(out, f, indent=1)
    log("PASS" if all(r["worst_weil_dev"] < 1e-7 and
                      r["worst_explicit_formula_reldev"] < 1e-9
                      for r in out) else "CHECK FAILURES PRESENT")

if __name__ == "__main__":
    main()
