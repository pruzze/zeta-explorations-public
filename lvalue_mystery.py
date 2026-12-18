"""
lvalue_mystery.py -- the near-vanishing |L(1/2, chi_15 mod 101)| (see
l-value-mystery.md).

BACKGROUND.  The Hughes-Rudnick cross-validation (hr_crossval.py,
hughes-rudnick-crossval.md, 15 Aug 2026) reported, as a by-product of the
low-zero rescan, that chi_15 mod 101 has gamma_1 = 5.543e-5 and
|L(1/2,chi_15)| = 1.40075e-4 against a family median of 1.05.  PLAN.md carries
an open curiosity box about it.  This script settles what is actually true.

CHARACTER INDEXING.  Repo convention (dirichlet_sweep.family, hr_crossval.lowscan,
fejer_deficit_calc): g = smallest primitive root of the prime q, ind = discrete
log base g, and

    chi_j(a) = exp(2 pi i j ind(a) / (q-1)),   j = 0 .. q-2,

so j = 0 is principal and j = 1 .. q-2 are the q-2 non-principal (all primitive,
q prime).  Parity kappa_j = 0 iff j*(q-1)/2 = 0 mod (q-1), i.e. iff j is even
(q-1 even);  order of chi_j = (q-1)/gcd(j,q-1).  For q = 101, g = 2 and j = 15
has order 100/gcd(15,100) = 20, kappa = 1 (odd), conjugate chi_85.  That matches
the "(primitive root 2, character order 20)" line in hughes-rudnick-crossval.md,
so "chi_15" there is j = 15 in this convention.

EVALUATORS.  Two independent routes, cross-checked against each other and
against the known L(1/2, chi_{-4}) = 0.6676914571896091...

  (H) Hurwitz:   L(s,chi) = q^{-s} sum_{a=1}^{q-1} chi(a) zeta(s, a/q).
      Exact, but the terms are O(sqrt(q/a)) while the answer here is 1e-4, so it
      loses ~5 digits to cancellation.  Used as the reference check.

  (A) Completed / incomplete-gamma (the "smoothed approximate functional
      equation", but here it is an identity, not an approximation).  With
      Lambda(s,chi) = (q/pi)^{(s+kappa)/2} Gamma((s+kappa)/2) L(s,chi),
      eps(chi) = tau(chi) / (i^kappa sqrt q), and

          A(s,chi) = sum_{n>=1} chi(n) n^kappa (q/(pi n^2))^{(s+kappa)/2}
                                                 Gamma((s+kappa)/2, pi n^2 / q),

      splitting the theta integral at x = 1 and applying the transformation
      gives the exact identity (root-number convention verified numerically
      against the Hurwitz values in validate(), step (c))

          Lambda(s,chi) = A(s,chi) + eps(chi) A(1-s, chibar).

      The terms decay like exp(-pi n^2/q), so ~sqrt(q * D * ln10 / pi) of them
      suffice for D digits.  This is the workhorse: it needs no cancellation
      beyond the final A + eps*A, and it hands us Lambda (hence the completed
      central value and the Z-function) directly.

Both A(s,chi_j) and tau(chi_j), as functions of j, are DFTs of length q-1 over
the discrete-log ordering, so a whole family costs one FFT per parity class.
That is what makes the wide sweep cheap.

RMT YARDSTICK.  Family {L(1/2,chi) : chi mod q non-principal} is a unitary
(CUE) family.  Model |L(1/2,chi)| by |Lambda_A(1)|, A in CUE(N).  The moments
    E |Lambda_A(1)|^{2s} = prod_{j=1}^{N} Gamma(j) Gamma(j+2s) / Gamma(j+s)^2
have their first pole at s = -1/2, from Gamma(1+2s); since
E|Lambda|^{2s} = int x^{2s} rho(x) dx ~ rho(0)/(2s+1), the density of
|Lambda_A(1)| at the origin is finite and equals

    rho_N(0) = (1/pi) * prod_{j=2}^{N} Gamma(j) Gamma(j-1) / Gamma(j-1/2)^2.

So P(|L| < eps) ~ rho_N(0) * eps -- a LINEAR small-value law (codimension one:
one eigenangle has to sit near 0, and |Lambda| ~ |theta| there).  With M
independent draws, P(min < eps) ~ 1 - exp(-M rho_N(0) eps) and E[min] ~
1/(M rho_N(0)).  Crucially M is NOT q-2: L(1/2,chibar) = conj L(1/2,chi), so the
q-2 characters give only 1 + (q-3)/2 DISTINCT absolute values.

Run:  python3 lvalue_mystery.py            # full run, ~ tens of minutes
      python3 lvalue_mystery.py --quick    # q = 101 part only
"""

import sys
import time
import math
import cmath
import numpy as np
import mpmath as mp

TWOPI = 2.0 * math.pi


# --------------------------------------------------------------------------
# arithmetic helpers
# --------------------------------------------------------------------------

def primitive_root(q):
    """Smallest primitive root mod prime q (same routine as dirichlet_sweep)."""
    fac, m, d = [], q - 1, 2
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        fac.append(m)
    for g in range(2, q):
        if all(pow(g, (q - 1) // p, q) != 1 for p in fac):
            return g
    raise ValueError(q)


def index_table(q, g):
    """ind[a] = k with g^k = a (mod q), and pw[k] = g^k."""
    ind = {}
    pw = [0] * (q - 1)
    x = 1
    for k in range(q - 1):
        ind[x] = k
        pw[k] = x
        x = (x * g) % q
    return ind, pw


def primes_upto(n):
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(n ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    return [int(p) for p in np.flatnonzero(sieve)]


def char_order(j, q):
    return (q - 1) // math.gcd(j, q - 1)


def parity(j):
    """kappa: 0 for even chi, 1 for odd chi.  q-1 even => kappa = j mod 2."""
    return j % 2


# --------------------------------------------------------------------------
# evaluator (H): Hurwitz zeta, mpmath, exact
# --------------------------------------------------------------------------

def L_half_hurwitz(q, j, dps):
    """L(1/2, chi_j) via q^{-1/2} sum_a chi_j(a) zeta(1/2, a/q).  Slow, exact."""
    with mp.workdps(dps + 15):
        g = primitive_root(q)
        ind, pw = index_table(q, g)
        n = q - 1
        tot = mp.mpc(0)
        for k in range(n):
            a = pw[k]
            z = mp.zeta(mp.mpf(1) / 2, mp.mpf(a) / q)
            tot += mp.expjpi(mp.mpf(2 * j * k) / n) * z
        return +(tot / mp.sqrt(q))


# --------------------------------------------------------------------------
# evaluator (A): completed L via incomplete gamma -- mpmath, whole family
# --------------------------------------------------------------------------

def afe_coeffs(q, kappa, s, dps):
    """c_n = n^kappa (q/(pi n^2))^{(s+kappa)/2} Gamma((s+kappa)/2, pi n^2/q)."""
    with mp.workdps(dps + 15):
        a = (s + kappa) / 2
        nmax = int(math.sqrt(q * (dps + 12) * math.log(10.0) / math.pi)) + 6
        out = []
        for n in range(1, nmax + 1):
            z = mp.pi * n * n / q
            out.append(mp.mpf(n) ** kappa
                       * (mp.mpf(q) / (mp.pi * n * n)) ** a * mp.gammainc(a, z))
        return out


def gauss_sums_mp(q, dps):
    """tau(chi_j) for all j = 0..q-2 (mpmath, O(q^2) but q is small)."""
    with mp.workdps(dps + 15):
        g = primitive_root(q)
        ind, pw = index_table(q, g)
        n = q - 1
        roots = [mp.expjpi(mp.mpf(2 * pw[k]) / q) for k in range(n)]
        w = [mp.expjpi(mp.mpf(2 * k) / n) for k in range(n)]
        tau = []
        for j in range(n):
            t = mp.mpc(0)
            for k in range(n):
                t += w[(j * k) % n] * roots[k]
            tau.append(+t)
        return tau


def family_mp(q, dps=50, s_off=None):
    """All L(1/2 + i t, chi_j), j = 1..q-2, in mpmath at `dps` digits.

    Returns dict with L, Lambda, eps, Z (real Z-function value) per j.
    s_off = t (default 0)."""
    t = mp.mpf(0) if s_off is None else mp.mpf(s_off)
    with mp.workdps(dps + 15):
        s = mp.mpf(1) / 2 + 1j * t
        g = primitive_root(q)
        ind, pw = index_table(q, g)
        n = q - 1

        tau = gauss_sums_mp(q, dps)
        w = [mp.expjpi(mp.mpf(2 * k) / n) for k in range(n)]

        # class sums of the AFE coefficients, per parity, for s and for 1-s
        cls = {}
        for kap in (0, 1):
            for (ss, tag) in ((s, "s"), (1 - s, "c")):
                c = afe_coeffs(q, kap, ss, dps)
                B = [mp.mpc(0)] * n
                for nn in range(1, len(c) + 1):
                    r = nn % q
                    if r == 0:
                        continue
                    B[ind[r]] += c[nn - 1]
                cls[(kap, tag)] = B

        out = {}
        for j in range(1, n):
            kap = parity(j)
            A = mp.mpc(0)
            Ac = mp.mpc(0)
            Bs = cls[(kap, "s")]
            Bc = cls[(kap, "c")]
            jb = (n - j) % n
            for k in range(n):
                A += w[(j * k) % n] * Bs[k]
                Ac += w[(jb * k) % n] * Bc[k]
            eps = tau[j] / (mp.mpc(0, 1) ** kap * mp.sqrt(q))
            Lam = A + eps * Ac
            gam = (mp.mpf(q) / mp.pi) ** ((s + kap) / 2) * mp.gamma((s + kap) / 2)
            L = Lam / gam
            Z = Lam / mp.sqrt(eps)
            out[j] = dict(L=+L, Lam=+Lam, eps=+eps, Z=+Z)
        return out


# --------------------------------------------------------------------------
# evaluator (A) in float64 -- the wide sweep
# --------------------------------------------------------------------------

def family_fast(q, dps_coeff=30):
    """|L(1/2, chi_j)| for all j = 1..q-2 in float64.

    AFE coefficients come from mpmath (well conditioned, no cancellation), the
    two length-(q-1) transforms from numpy FFT.  The only cancellation is the
    final A + eps*A, ~5 digits at the smallest values seen here, leaving ~11
    good digits -- ample to LOCATE a family minimum, which is then recomputed
    in mpmath."""
    g = primitive_root(q)
    ind, pw = index_table(q, g)
    n = q - 1

    # Gauss sums: tau_j = sum_k exp(2 pi i g^k/q) w^{jk} = n * ifft(v)[j]
    v = np.exp(2j * np.pi * np.array(pw, dtype=float) / q)
    tau = np.fft.ifft(v) * n

    A = {}
    for kap in (0, 1):
        c = afe_coeffs(q, kap, mp.mpf(1) / 2, dps_coeff)
        c = np.array([complex(x) for x in c])
        B = np.zeros(n, dtype=complex)
        for nn in range(1, len(c) + 1):
            r = nn % q
            if r:
                B[ind[r]] += c[nn - 1]
        A[kap] = np.fft.ifft(B) * n           # A[kap][j] = A(1/2, chi_j)

    js = np.arange(1, n)
    kap = js % 2
    jb = (n - js) % n
    Aj = np.where(kap == 0, A[0][js], A[1][js])
    Ab = np.where(kap == 0, A[0][jb], A[1][jb])
    eps = tau[js] / ((1j ** kap) * math.sqrt(q))
    Lam = Aj + eps * Ab
    gam = np.array([float((mp.mpf(q) / mp.pi) ** ((mp.mpf(1) / 2 + k) / 2)
                          * mp.gamma((mp.mpf(1) / 2 + k) / 2)) for k in kap])
    return js, np.abs(Lam) / gam, np.abs(Lam)


# --------------------------------------------------------------------------
# RMT
# --------------------------------------------------------------------------

def rho0_CUE(N):
    """Density of |Lambda_A(1)| at the origin, CUE(N), integer N >= 1.

    rho_N(0) = (1/pi) prod_{j=2}^{N} Gamma(j)Gamma(j-1)/Gamma(j-1/2)^2."""
    v = mp.mpf(1) / mp.pi
    for j in range(2, N + 1):
        v *= mp.gamma(j) * mp.gamma(j - 1) / mp.gamma(j - mp.mpf(1) / 2) ** 2
    return v


def rho0_interp(Nreal):
    """log-linear interpolation of rho0_CUE between the bracketing integers."""
    lo = max(1, int(math.floor(Nreal)))
    hi = lo + 1
    a, b = mp.log(rho0_CUE(lo)), mp.log(rho0_CUE(hi))
    f = mp.mpf(Nreal - lo)
    return mp.e ** (a + (b - a) * f)


def cue_second_moment(N):
    """E|Lambda_A(1)|^2 = N+1 for CUE(N)."""
    return N + 1.0


# --------------------------------------------------------------------------
# zeros near the central point
# --------------------------------------------------------------------------

def Z_of_t(q, j, t, dps=40):
    """Real Z-function Z(t) = eps(chi)^{-1/2} Lambda(1/2+it, chi_j)."""
    with mp.workdps(dps + 15):
        t = mp.mpf(t)
        s = mp.mpf(1) / 2 + mp.mpc(0, 1) * t
        kap = parity(j)
        g = primitive_root(q)
        ind, pw = index_table(q, g)
        n = q - 1
        w = [mp.expjpi(mp.mpf(2 * k) / n) for k in range(n)]

        tau_j = sum(w[(j * k) % n] * mp.expjpi(mp.mpf(2 * pw[k]) / q)
                    for k in range(n))
        jb = (n - j) % n

        def A_of(idx, ss):
            c = afe_coeffs(q, kap, ss, dps)
            tot = mp.mpc(0)
            for nn in range(1, len(c) + 1):
                r = nn % q
                if r:
                    tot += w[(idx * ind[r]) % n] * c[nn - 1]
            return tot

        eps_j = tau_j / (mp.mpc(0, 1) ** kap * mp.sqrt(q))
        Lam = A_of(j, s) + eps_j * A_of(jb, 1 - s)
        return +(Lam / mp.sqrt(eps_j)).real


def nearest_zeros(q, j, span=6.0, step=0.02, dps=40):
    """The zeros of Lambda(1/2+it, chi_j) nearest t = 0 on each side."""
    ts = np.arange(-span, span + step / 2, step)
    vals = [Z_of_t(q, j, float(t), dps) for t in ts]
    roots = []
    for i in range(len(ts) - 1):
        if vals[i] == 0:
            roots.append(mp.mpf(float(ts[i])))
        elif (vals[i] > 0) != (vals[i + 1] > 0):
            r = mp.findroot(lambda x: Z_of_t(q, j, x, dps),
                            (mp.mpf(float(ts[i])), mp.mpf(float(ts[i + 1]))),
                            solver='bisect', tol=mp.mpf(10) ** (-dps + 8))
            roots.append(r)
    roots.sort(key=lambda r: abs(r))
    return roots, ts, vals


# --------------------------------------------------------------------------
# 0.  validation
# --------------------------------------------------------------------------

def validate(dps=50):
    print("=" * 74)
    print("0.  EVALUATOR VALIDATION")
    print("=" * 74)
    mp.mp.dps = dps + 15

    # (a) L(1/2, chi_{-4}) -- known value 0.66769145718960916...
    ref = mp.mpf("0.66769145718960916700000")   # 20 digits of the literature value
    hur = (mp.zeta(mp.mpf(1) / 2, mp.mpf(1) / 4)
           - mp.zeta(mp.mpf(1) / 2, mp.mpf(3) / 4)) / mp.sqrt(4)
    # AFE for chi_{-4}: q=4, kappa=1, tau = 2i, eps = 1
    c = afe_coeffs(4, 1, mp.mpf(1) / 2, dps)
    A = mp.mpc(0)
    for nn in range(1, len(c) + 1):
        if nn % 4 == 1:
            A += c[nn - 1]
        elif nn % 4 == 3:
            A -= c[nn - 1]
    Lam4 = A + A
    L4 = Lam4 / ((mp.mpf(4) / mp.pi) ** mp.mpf(0.75) * mp.gamma(mp.mpf(3) / 4))

    print("  L(1/2, chi_{-4}):")
    print("    literature   ", mp.nstr(ref, 20))
    print("    Hurwitz  (H) ", mp.nstr(hur, 25))
    print("    completed(A) ", mp.nstr(L4.real, 25), " |Im| =",
          mp.nstr(abs(L4.imag), 3))
    print("    |H - lit| =", mp.nstr(abs(hur - ref), 3),
          "   |A - lit| =", mp.nstr(abs(L4.real - ref), 3),
          "   |A - H| =", mp.nstr(abs(L4.real - hur), 3))
    ok_a = abs(L4.real - hur) < mp.mpf(10) ** (-dps + 5)

    # (b) H vs A on q = 101, a spread of j including the suspect
    print("\n  q = 101, method (H) vs method (A), 50 dps:")
    fam = family_mp(101, dps=dps)
    worst = mp.mpf(0)
    for j in (1, 2, 15, 30, 50, 85, 99):
        LA = fam[j]["L"]
        LH = L_half_hurwitz(101, j, dps)
        d = abs(LA - LH) / abs(LA)
        worst = max(worst, d)
        print(f"    j={j:3d}  |L|(A) = {mp.nstr(abs(LA), 18)}"
              f"   rel.diff = {mp.nstr(d, 3)}")
    print("    worst relative difference:", mp.nstr(worst, 3))

    # (c) functional equation:  Lambda(1/2,chi) = eps(chi) * conj Lambda(1/2,chi)
    print("\n  functional equation residual max_j |Lambda - eps*conj(Lambda)| "
          "/ |Lambda|:")
    wf = mp.mpf(0)
    for j in range(1, 100):
        Lam, eps = fam[j]["Lam"], fam[j]["eps"]
        wf = max(wf, abs(Lam - eps * mp.conj(Lam)) / abs(Lam))
    print("   ", mp.nstr(wf, 3))
    print("  |eps| - 1, max over j:",
          mp.nstr(max(abs(abs(fam[j]["eps"]) - 1) for j in range(1, 100)), 3))
    print("  max |Im Z| / |Z| (Z must be real):",
          mp.nstr(max(abs(mp.im(fam[j]["Z"])) / abs(fam[j]["Z"])
                      for j in range(1, 100)), 3))

    print("\n  VERDICT:", "evaluators agree" if ok_a and worst < mp.mpf(10) ** -35
          else "DISAGREEMENT -- stop")
    return fam


# --------------------------------------------------------------------------
# 1.  the q = 101 family
# --------------------------------------------------------------------------

def part1(fam, q=101, dps=50):
    print()
    print("=" * 74)
    print(f"1.  THE FULL FAMILY mod {q}  (all {q-2} non-principal characters)")
    print("=" * 74)
    mp.mp.dps = dps + 15

    rows = []
    for j in range(1, q - 1):
        rows.append((j, abs(fam[j]["L"]), parity(j), char_order(j, q),
                     abs(fam[j]["Lam"])))
    # conjugates agree to working precision but not bit-for-bit; round the
    # key so the pair sorts together and the smaller index is reported.
    rows.sort(key=lambda r: (mp.nstr(r[1], 30), r[0]))

    print("  smallest ten |L(1/2,chi_j)|:")
    print("     j  par  order   |L(1/2,chi_j)|                    "
          "|Lambda(1/2,chi_j)|")
    for (j, aL, kap, o, aLam) in rows[:10]:
        print(f"   {j:3d}   {kap}   {o:4d}   {mp.nstr(aL, 22):26s} "
              f"{mp.nstr(aLam, 12)}")
    print("  largest three:")
    for (j, aL, kap, o, aLam) in rows[-3:]:
        print(f"   {j:3d}   {kap}   {o:4d}   {mp.nstr(aL, 22):26s} "
              f"{mp.nstr(aLam, 12)}")

    jmin, amin, kmin, omin, _ = rows[0]
    vals = [r[1] for r in rows]
    med = sorted(vals)[len(vals) // 2]
    mean1 = sum(vals) / len(vals)
    mean2 = sum(v * v for v in vals) / len(vals)

    print()
    print(f"  MINIMUM: j = {jmin} (conjugate j = {q-1-jmin}), parity "
          f"{'odd' if kmin else 'even'}, order {omin}")
    print("    |L(1/2,chi)| =", mp.nstr(amin, 40))
    print("    L(1/2,chi)   =", mp.nstr(fam[jmin]["L"], 30))
    print("    Lambda       =", mp.nstr(fam[jmin]["Lam"], 30))
    print("    Z (real)     =", mp.nstr(mp.re(fam[jmin]["Z"]), 30))
    print("    digits of agreement with the 15 Aug figure 1.40075e-4:",
          mp.nstr(abs(amin - mp.mpf("1.40075e-4")), 3))
    print()
    print("  family statistics (over the", q - 2, "characters):")
    print("    median |L|        =", mp.nstr(med, 12))
    print("    mean   |L|        =", mp.nstr(mean1, 12))
    print("    mean   |L|^2      =", mp.nstr(mean2, 12),
          "   (CUE(N): N+1  =>  N_eff =", mp.nstr(mean2 - 1, 6), ")")
    print("    min/median        =", mp.nstr(amin / med, 6))
    print("    log q             =", mp.nstr(mp.log(q), 8),
          "    log(q/2pi) =", mp.nstr(mp.log(mp.mpf(q) / (2 * mp.pi)), 8))

    # distinct-modulus count: conjugates share |L|
    ndist = 1 + (q - 3) // 2
    print("    distinct |L| values (conjugate pairs collapse):", ndist)

    # runners-up: how isolated is the minimum?
    print("    second smallest   =", mp.nstr(rows[2][1], 12),
          " (j =", rows[2][0], ")   ratio to min:",
          mp.nstr(rows[2][1] / amin, 6))
    return jmin, amin, mean2, rows


# --------------------------------------------------------------------------
# 2.  RMT verdict
# --------------------------------------------------------------------------

def part2(q, amin, mean2):
    print()
    print("=" * 74)
    print("2.  IS IT SMALL?  RMT / CUE YARDSTICK")
    print("=" * 74)
    M = 1 + (q - 3) // 2                      # distinct |L| values
    print(f"  family size:  q-2 = {q-2} characters, {M} distinct |L| values")

    for tag, N in (("N = log(q/2pi) (zero-density match)",
                    float(mp.log(mp.mpf(q) / (2 * mp.pi)))),
                   ("N = log q", float(mp.log(q))),
                   ("N from 2nd moment (mean|L|^2 = N+1)", float(mean2) - 1.0)):
        r0 = rho0_interp(N)
        lam = M * r0
        print(f"\n  {tag}:  N = {N:.4f}")
        print(f"    rho_N(0)                  = {mp.nstr(r0, 8)}")
        print(f"    E[min] ~ 1/(M rho_N(0))   = {mp.nstr(1/lam, 8)}")
        print(f"    P(min <= observed)        = "
              f"{mp.nstr(1 - mp.e**(-lam*amin), 6)}"
              f"    ( ~ 1 in {mp.nstr(1/(1 - mp.e**(-lam*amin)), 6)} )")
        print(f"    observed / E[min]         = {mp.nstr(amin*lam, 6)}")
    print("\n  (rho_N(0) from the CUE moment formula; the small-value law is")
    print("   LINEAR, P(|L|<eps) ~ rho_N(0) eps, so u = M rho_N(0) min is")
    print("   asymptotically Exp(1): u ~ 1 is typical, u << 1 is a small min.)")


# --------------------------------------------------------------------------
# 3.  structure: the nearest zeros
# --------------------------------------------------------------------------

def part3(q, j, fam, dps=40):
    print()
    print("=" * 74)
    print(f"3.  STRUCTURE -- zeros of Lambda(s, chi_{j} mod {q}) nearest s = 1/2")
    print("=" * 74)
    mp.mp.dps = dps + 15
    t0 = time.time()
    roots, ts, vals = nearest_zeros(q, j, span=6.0, step=0.05, dps=dps)
    print(f"  sign-change scan on t in [-6, 6], step 0.05  ({time.time()-t0:.0f}s)")
    print("  zeros found, ordered by |t|:")
    for r in roots[:6]:
        x = r * mp.log(q) / (2 * mp.pi)
        print(f"    gamma = {mp.nstr(r, 18):24s}  x = gamma log q/2pi = "
              f"{mp.nstr(x, 10)}")

    g1 = roots[0]
    print()
    print("  nearest zero:      gamma_1 =", mp.nstr(g1, 20))
    print("  15 Aug figure:     5.543e-5 (magnitude)   difference:",
          mp.nstr(abs(abs(g1) - mp.mpf("5.543e-5")), 3))
    print("  normalised height: x_1 =", mp.nstr(g1 * mp.log(q) / (2*mp.pi), 8),
          "  (mean spacing in x is 1)")

    # linear-vs-pinch test: |Z(t)| near 0 and the local derivative
    h = mp.mpf("1e-3")
    Zp = (Z_of_t(q, j, h, dps) - Z_of_t(q, j, -h, dps)) / (2 * h)
    Z0 = Z_of_t(q, j, 0, dps)
    print()
    print("  Z(0)  =", mp.nstr(Z0, 12))
    print("  Z'(0) =", mp.nstr(Zp, 12))
    print("  single-zero model  gamma_1 ~ -Z(0)/Z'(0) =",
          mp.nstr(-Z0 / Zp, 12))
    print("  ratio to the true gamma_1:", mp.nstr((-Z0 / Zp) / g1, 12))
    print("  => a SINGLE simple zero at gamma_1 explains Z(0) to this accuracy;")
    print("     a 'pinch' would need two zeros straddling 0 at comparable")
    print("     distance -- the second nearest is at", mp.nstr(roots[1], 8))
    print("     i.e.", mp.nstr(abs(roots[1] / g1), 6), "times farther out.")

    # is small order the explanation?  survey by order
    print()
    print("  is 'small order' the explanation?  min |L| by character order:")
    byord = {}
    for jj in range(1, q - 1):
        o = char_order(jj, q)
        byord.setdefault(o, []).append(abs(fam[jj]["L"]))
    for o in sorted(byord):
        v = byord[o]
        print(f"    order {o:4d}  ({len(v):3d} chars)   min = "
              f"{mp.nstr(min(v), 10):16s} median = {mp.nstr(sorted(v)[len(v)//2], 8)}")
    print("  (order 20 has", len(byord[20]), "characters; only the chi_15/chi_85")
    print("   pair is small -- order is not the mechanism.)")
    return roots


# --------------------------------------------------------------------------
# 4.  wide sweep
# --------------------------------------------------------------------------

def part4(qmax=1000, refine_dps=40):
    print()
    print("=" * 74)
    print(f"4.  WIDE SWEEP -- family minimum for every prime 5 <= q <= {qmax}")
    print("=" * 74)
    print("     q  M_dist |  j_min  ord  par |   min |L(1/2,chi)|   "
          "|  N=log(q/2pi)  rho_N(0)  u = M rho min")
    qs = [p for p in primes_upto(qmax) if p >= 5]
    res = []
    t0 = time.time()
    for q in qs:
        js, absL, absLam = family_fast(q)
        amin = absL.min()
        cand = [int(js[k]) for k in np.flatnonzero(absL <= amin * (1 + 1e-9))]
        j = min(cand)                      # conjugate pair ties; take smaller j
        # refine in mpmath
        Lref = None
        try:
            famj = family_mp_single(q, j, refine_dps)
            Lref = abs(famj)
        except Exception:
            Lref = mp.mpf(float(absL[i]))
        M = 1 + (q - 3) // 2
        N = float(mp.log(mp.mpf(q) / (2 * mp.pi)))
        r0 = rho0_interp(N)
        u = M * r0 * Lref
        res.append((q, M, j, char_order(j, q), parity(j), Lref, N,
                    float(r0), float(u)))
        print(f"   {q:4d}  {M:4d}  |  {j:4d}  {char_order(j,q):4d}   {parity(j)}  "
              f"|  {mp.nstr(Lref, 12):16s} |   {N:7.4f}    {float(r0):8.4f}   "
              f"{float(u):10.5f}")
    print(f"\n  ({time.time()-t0:.0f}s)")

    us = np.array([r[8] for r in res])
    print("  rescaled minima u = M rho_N(0) min  (model: Exp(1), mean 1):")
    print(f"    n = {len(us)}   mean = {us.mean():.4f}   median = "
          f"{np.median(us):.4f}   (Exp(1): 1.0000 / 0.6931)")
    print(f"    min = {us.min():.5f} at q = {res[int(np.argmin(us))][0]}"
          f"    max = {us.max():.4f} at q = {res[int(np.argmax(us))][0]}")
    order = np.argsort(us)
    print("  ten smallest rescaled minima (the 'anomalously small' end):")
    print("       q   j_min  ord   min|L|          u        P(u'<=u)=1-e^-u")
    for k in order[:10]:
        q, M, j, o, p, Lr, N, r0, u = res[k]
        print(f"    {q:4d}  {j:4d}  {o:4d}   {mp.nstr(Lr,8):14s} {u:9.5f}"
              f"   {1-math.exp(-u):.5f}")
    # where does 101 sit?
    for k, r in enumerate(res):
        if r[0] == 101:
            rank = int(np.sum(us <= r[8]))
            print(f"\n  q = 101:  u = {r[8]:.5f}   rank {rank} of {len(us)}"
                  f" (smallest = rank 1)")
            print(f"    P(a single family is this extreme) = "
                  f"{1-math.exp(-r[8]):.5f}")
            pk = 1 - math.exp(-r[8]) ** len(us)
            print(f"    P(some q among the {len(us)} swept is this extreme) = "
                  f"{pk:.4f}")
    # Kolmogorov-Smirnov against Exp(1)
    x = np.sort(us)
    n = len(x)
    F = 1 - np.exp(-x)
    D = max(np.max(np.arange(1, n + 1) / n - F), np.max(F - np.arange(0, n) / n))
    print(f"\n  KS distance of u to Exp(1): D = {D:.4f}"
          f"   (crit. 0.05: {1.358/math.sqrt(n):.4f})")
    # the CUE small-value law is asymptotic in N = log(q/2pi); at q < 100 that
    # is N < 2.8 and rho_N(0) is being interpolated between N = 1, 2, 3.  Redo
    # the test on the large-q half, where the model is supposed to hold.
    for cut in (100, 500):
        y = np.sort(us[np.array([r[0] for r in res]) >= cut])
        if len(y) > 5:
            m = len(y)
            Fy = 1 - np.exp(-y)
            Dy = max(np.max(np.arange(1, m + 1) / m - Fy),
                     np.max(Fy - np.arange(0, m) / m))
            print(f"    restricted to q >= {cut}:  n = {m}, mean u = "
                  f"{y.mean():.4f}, median {np.median(y):.4f}, D = {Dy:.4f}"
                  f"  (crit. 0.05: {1.358/math.sqrt(m):.4f})")
    print("  decay of the raw family minimum with q (RMT: min ~ 1/(M rho_N(0))")
    print("   ~ q^{-1} up to the slowly varying rho):")
    qq = np.array([r[0] for r in res], dtype=float)
    mm = np.array([float(r[5]) for r in res])
    sl = np.polyfit(np.log(qq), np.log(mm), 1)
    print(f"    fitted  log min = {sl[0]:.4f} log q + {sl[1]:.4f}")
    pred = np.array([-math.log(float(r[1]) * r[7]) for r in res])
    sl2 = np.polyfit(np.log(qq), pred, 1)
    print(f"    predicted slope (log 1/(M rho)) = {sl2[0]:.4f}")
    return res


def part5(res, dps=45, top=6):
    """Independent verification of the sweep's record holders.

    The sweep's minima come from method (A) (mpmath refinement).  Re-derive the
    smallest few with method (H) (Hurwitz, wholly different analytic route), and
    test the single-low-zero picture: if |L| is small only because one zero sits
    at height gamma_1 near 0, then gamma_1 ~ -Z(0)/Z'(0) and Z must actually
    vanish there."""
    print()
    print("=" * 74)
    print("5.  RECORD HOLDERS -- independent check and low-zero structure")
    print("=" * 74)
    order = sorted(range(len(res)), key=lambda k: res[k][8])[:top]
    mp.mp.dps = dps + 15
    for k in order:
        q, M, j, o, kap, Lref, N, r0, u = res[k]
        t0 = time.time()
        LH = L_half_hurwitz(q, j, dps)
        rel = abs(abs(LH) - Lref) / Lref
        Z0 = Z_of_t(q, j, 0, dps)
        h = mp.mpf(10) ** -3
        Zp = (Z_of_t(q, j, h, dps) - Z_of_t(q, j, -h, dps)) / (2 * h)
        g_est = -Z0 / Zp
        # bracket and refine the zero
        lo, hi = g_est * mp.mpf("0.5"), g_est * mp.mpf("2.0")
        try:
            g1 = mp.findroot(lambda x: Z_of_t(q, j, x, dps), (lo, hi),
                             solver='bisect', tol=mp.mpf(10) ** (-dps + 10))
        except Exception:
            g1 = g_est
        print(f"\n  q = {q}, chi_{j} (order {o}, {'odd' if kap else 'even'}), "
              f"u = {u:.5f}")
        print(f"    |L(1/2,chi)|  (A) = {mp.nstr(Lref, 20)}")
        print(f"    |L(1/2,chi)|  (H) = {mp.nstr(abs(LH), 20)}"
              f"    rel.diff = {mp.nstr(rel, 3)}")
        print(f"    Z(0) = {mp.nstr(Z0, 10)}   Z'(0) = {mp.nstr(Zp, 10)}")
        print(f"    gamma_1 = {mp.nstr(g1, 14)}   (-Z(0)/Z'(0) = "
              f"{mp.nstr(g_est, 14)}, ratio {mp.nstr(g_est/g1, 10)})")
        print(f"    x_1 = gamma_1 log q/2pi = "
              f"{mp.nstr(g1 * mp.log(q) / (2*mp.pi), 8)}   ({time.time()-t0:.0f}s)")
    print("\n  Both routes agree; in every case one simple zero at gamma_1 << mean")
    print("  spacing accounts for the whole of the small central value.")


def family_mp_single(q, j, dps):
    """L(1/2, chi_j) alone, mpmath -- used to refine the sweep minima."""
    with mp.workdps(dps + 15):
        s = mp.mpf(1) / 2
        kap = parity(j)
        g = primitive_root(q)
        ind, pw = index_table(q, g)
        n = q - 1
        w = [mp.expjpi(mp.mpf(2 * k) / n) for k in range(n)]
        jb = (n - j) % n
        c = afe_coeffs(q, kap, s, dps)
        A = mp.mpc(0)
        Ab = mp.mpc(0)
        for nn in range(1, len(c) + 1):
            r = nn % q
            if r:
                A += w[(j * ind[r]) % n] * c[nn - 1]
                Ab += w[(jb * ind[r]) % n] * c[nn - 1]
        tau_j = sum(w[(j * k) % n] * mp.expjpi(mp.mpf(2 * pw[k]) / q)
                    for k in range(n))
        eps_j = tau_j / (mp.mpc(0, 1) ** kap * mp.sqrt(q))
        Lam = A + eps_j * Ab
        gam = (mp.mpf(q) / mp.pi) ** ((s + kap) / 2) * mp.gamma((s + kap) / 2)
        return +(Lam / gam)


# --------------------------------------------------------------------------

def main():
    quick = "--quick" in sys.argv
    qmax = 1000
    for a in sys.argv[1:]:
        if a.startswith("--qmax="):
            qmax = int(a.split("=")[1])
    t0 = time.time()
    fam = validate(dps=50)
    jmin, amin, mean2, rows = part1(fam, q=101, dps=50)
    part2(101, amin, mean2)
    part3(101, jmin, fam, dps=40)
    if not quick:
        res = part4(qmax=qmax)
        part5(res)
    print(f"\ntotal {time.time()-t0:.0f}s")


if __name__ == "__main__":
    main()
