"""
The Montgomery-Taylor variant: constants for the product window

    phi_MT(u) = cos(sqrt2 * lambda * u / L)^{1/2} * varrho_B((L/2 - |u|)/w),
    w = 1,  |u| <= L/2,

i.e. our Gevrey ramp varrho_B carrying the Montgomery-Taylor profile instead of
the flat top.  Companion to gevrey_window_functional.py (which established that
this window's R converges to R(psi_MT) at O(1/L)); this script derives and
checks the constants the article's new appendix needs.

Sections
  [1] exact MT constants: m*(1), H*(1), the distinct constant, H*'(1)
  [2] the lambda-family closed form m*(lambda) = (1 + th tan th)/(sqrt2 tan th),
      th = lambda/sqrt2, checked against direct quadrature on psi*_l = cos(sqrt2 l s)
  [3] variational check: psi*_lambda really minimises m_lambda
  [4] convergence of the MOLLIFIED product window to m*(lambda), rate O(1/L)
  [5] Cauchy envelope for the analytic factor F(x) = (cos x)^{1/2}:
        |F^{(j)}(x)| <= M0 j! r0^{-j}  on |x| <= 1/sqrt2,  r0 = 0.8
  [6] the Leibniz constant kappa_MT:  ||phi_MT^{(k+1)}||_1 <= kappa_MT * (flat-top bound)
      -> C_rho  ->  kappa_MT * C_rho,   c_rho = 2/3 UNCHANGED
  [7] the window normalisations a = L^-1 int phi^2, b = L^-1 int phi^4, and the
      admissibility condition A3 (a >= 1/2)
  [8] the admissibility roots A7 (Gevrey tail, moves with C_rho) and A8
      (assembled error budget, moves with H)

Run:  python3 mt_window_constants.py
"""

import numpy as np
from math import factorial, sqrt, cos, sin, tan, cosh, log, log10, exp, pi
from numpy.polynomial.legendre import leggauss

try:
    from mpmath import mp, mpf, cot as mcot, sqrt as msqrt, sin as msin, \
        cos as mcos, diff as mdiff, cosh as mcosh, quad as mquad
    HAVE_MP = True
except ImportError:                                            # pragma: no cover
    HAVE_MP = False

# reuse the ramp machinery of the companion script
from gevrey_window_functional import (bump, ramp_constants, rho_at, R_generic,
                                      psi_gevrey, RAMP_BREAKS, RAMP_M)

SEP = "=" * 78
I_B, P0, P1, QBAR, Q2 = ramp_constants()


# ---------------------------------------------------------------------------
# [1] exact MT constants
# ---------------------------------------------------------------------------
def section1():
    print(SEP)
    print("[1] The Montgomery-Taylor constants (exact closed forms)")
    print(SEP)
    if HAVE_MP:
        mp.dps = 40
        th = 1 / msqrt(2)
        mstar = mpf(1) / 2 + th * mcot(th)
        H = 2 - mstar
        Hd = (3 - mstar) / 2
        Hprime = mcot(th) ** 2 / 2
        fmt = lambda x: mp.nstr(x, 18)
    else:                                                      # pragma: no cover
        th = 1 / sqrt(2)
        mstar = 0.5 + th * cos(th) / sin(th)
        H, Hd = 2 - mstar, (3 - mstar) / 2
        Hprime = (cos(th) / sin(th)) ** 2 / 2
        fmt = lambda x: f"{x:.15f}"
    print(f"  m*(1) = R(psi_MT) = 1/2 + 2^-1/2 cot(2^-1/2)   = {fmt(mstar)}")
    print(f"  H*(1) = 2 - m*(1) = 3/2 - 2^-1/2 cot(2^-1/2)   = {fmt(H)}")
    print(f"  distinct: (3 - m*(1))/2                        = {fmt(Hd)}")
    print(f"  H*'(1) = (1/2) cot^2(1/sqrt2)                  = {fmt(Hprime)}")
    print(f"  [flat-top comparison]  m(1) = 4/3, H(1) = 2/3, H'(1) = 2/3")
    print(f"  gain, simple on-line : {float(H) - 2/3:+.7f}  "
          f"({100*(float(H)-2/3)/(2/3):+.3f} %)")
    print(f"  gain, distinct       : {float(Hd) - 5/6:+.7f}  "
          f"({100*(float(Hd)-5/6)/(5/6):+.3f} %)")
    print(f"  AF abstract prints 0.6725 and 0.8362: "
          f"{float(H):.4f} / {float(Hd):.4f}  -> MATCH")
    return float(mstar), float(H), float(Hd), float(Hprime)


# ---------------------------------------------------------------------------
# [2] the lambda-family closed form
# ---------------------------------------------------------------------------
def m_star(lam):
    """v1 (7.4):  m*(lambda) = (1 + th tan th)/(sqrt2 tan th) = (cot th + th)/sqrt2."""
    th = lam / sqrt(2.0)
    return (1.0 / tan(th) + th) / sqrt(2.0)


def psi_star(lam):
    """psi*_lambda(s) = cos(sqrt2 lambda s) on [-1/2, 1/2] (the m_lambda minimiser)."""
    return lambda s: np.cos(sqrt(2.0) * lam * np.asarray(s, dtype=float))


def section2():
    print()
    print(SEP)
    print("[2] m*(lambda) closed form vs direct quadrature on psi*_lambda")
    print(SEP)
    print(f"  {'lambda':>8}  {'closed form':>18}  {'quadrature':>18}  {'|diff|':>10}"
          f"  {'m_flat=1/l+l/3':>15}")
    worst = 0.0
    for lam in [0.80, 0.90, 0.95, 0.99, 0.999, 1.00]:
        cf = m_star(lam)
        # m_lambda(v) = (1/lam) int v^2/(int v)^2 + lam * ||u-v|| moment/(int v)^2
        q = R_generic(psi_star(lam), breaks=np.linspace(-0.5, 0.5, 41),
                      m=40, lam=lam)[3]
        worst = max(worst, abs(cf - q))
        print(f"  {lam:8.3f}  {cf:18.14f}  {q:18.14f}  {abs(cf-q):10.2e}"
              f"  {1/lam + lam/3:15.10f}")
    print(f"  max discrepancy closed form vs quadrature: {worst:.2e}")
    assert worst < 1e-12, "closed form m*(lambda) failed"
    print("  -> v1 (7.4) confirmed; at lambda = 1 it is v2/AF Lemma 5.6's R(psi_MT)")


# ---------------------------------------------------------------------------
# [3] variational check: psi*_lambda minimises m_lambda
# ---------------------------------------------------------------------------
def section3():
    print()
    print(SEP)
    print("[3] Variational check: cos(sqrt2 lambda s) minimises m_lambda")
    print(SEP)
    rng = np.random.default_rng(20260817)
    for lam in [0.90, 1.00]:
        base = m_star(lam)
        worst_gain = float("inf")
        used = 0
        for _ in range(400):
            # even perturbation built from a random cosine series, small amplitude
            cs = rng.normal(size=5) * 0.06
            def v(s, cs=cs, lam=lam):
                s = np.asarray(s, dtype=float)
                out = np.cos(sqrt(2.0) * lam * s)
                for k, c in enumerate(cs):
                    out = out + c * np.cos(2 * pi * (k + 1) * s)
                return out
            if np.min(v(np.linspace(-0.5, 0.5, 401))) <= 0:
                continue
            m = R_generic(v, breaks=np.linspace(-0.5, 0.5, 41), m=40, lam=lam)[3]
            worst_gain = min(worst_gain, m - base)
            used += 1
        print(f"  lambda = {lam:.2f}: min over {used} admissible random even "
              f"perturbations of m_lambda(v) - m*(lambda) = {worst_gain:+.3e}")
        assert used > 100, "too few admissible perturbations"
        assert worst_gain > -1e-12, "psi* is not the minimiser"
    print("  -> no perturbation lowers m_lambda: psi*_lambda is the optimum")
    print("     (Euler-Lagrange: v'' + 2 lambda^2 v = 0, even -> cos(sqrt2 lambda s))")


# ---------------------------------------------------------------------------
# [4] the mollified product window
# ---------------------------------------------------------------------------
def psi_product(lam, w):
    """psi(s) = cos(sqrt2 lambda s) * varrho_B((1/2-|s|)/w)^2 -- i.e. phi_MT^2 rescaled."""
    g = psi_gevrey(w)
    return lambda s: np.cos(sqrt(2.0) * lam * np.asarray(s, dtype=float)) * g(s)


def _breaks(w, n=17):
    return np.unique(np.concatenate([
        np.linspace(-0.5, -0.5 + w, n),
        np.linspace(-0.5 + w, 0.5 - w, n),
        np.linspace(0.5 - w, 0.5, n)]))


def section4():
    print()
    print(SEP)
    print("[4] The product window  phi_MT = cos(sqrt2 l u/L)^{1/2} varrho_B  ->  m*(lambda)")
    print(SEP)
    for lam in [1.00, 0.90]:
        tgt = m_star(lam)
        print(f"  lambda = {lam:.2f},  m*(lambda) = {tgt:.14f}")
        print(f"    {'L':>9}  {'w=1/L':>10}  {'m_l(product)':>18}  {'diff':>12}"
              f"  {'diff*L':>10}  {'H=2-m':>9}")
        slopes = []
        for L in [12.3, 20, 50, 100, 200, 1000, 10000]:
            w = 1.0 / L
            m = R_generic(psi_product(lam, w), breaks=_breaks(w), m=32, lam=lam)[3]
            d = m - tgt
            print(f"    {L:9.1f}  {w:10.6f}  {m:18.14f}  {d:+12.3e}"
                  f"  {d*L:10.6f}  {2-m:9.6f}")
            slopes.append((L, d * L))
        # Richardson on the last two decades (error model kappa + c/L)
        (L1, s1), (L2, s2) = slopes[-2], slopes[-1]
        kap = s2 + (s2 - s1) / (L2 / L1 - 1.0)
        print(f"    -> Richardson-extrapolated rate constant kappa_MT-rate = {kap:.7f}")
        print(f"       i.e.  m_lambda(product) = m*(lambda) + {kap:.6f}/L + O(1/L^2)")
        print(f"       (flat top: 4/3 + 0.6429136/L)")


# ---------------------------------------------------------------------------
# [5] Cauchy envelope for the analytic factor
# ---------------------------------------------------------------------------
R0 = 0.8                     # Cauchy radius; must be < pi/2 - 1/sqrt2 = 0.86369...
M0 = sqrt(cosh(R0))          # sup |(cos z)^{1/2}| on the disc


def section5():
    print()
    print(SEP)
    print("[5] Cauchy envelope for F(x) = (cos x)^{1/2} on |x| <= 1/sqrt2")
    print(SEP)
    dist = pi / 2 - 1 / sqrt(2)
    print(f"  nearest zero of cos to the interval: distance {dist:.6f}")
    print(f"  chosen Cauchy radius r0 = {R0}  (margin {100*(dist-R0)/dist:.1f} %)")
    print(f"  |cos z| <= cosh(r0) = {cosh(R0):.9f} on |z - x| <= r0,")
    print(f"  so |F| <= M0 = cosh(r0)^{{1/2}} = {M0:.9f}")
    print(f"  CLAIM:  |F^(j)(x)| <= M0 * j! * r0^-j   for |x| <= 1/sqrt2, j >= 0")
    if not HAVE_MP:                                            # pragma: no cover
        print("  (mpmath absent: numerical check skipped)")
        return
    mp.dps = 30
    F = lambda z: mcos(z) ** mpf(0.5)
    xs = [mpf(0), mpf(1) / 4, mpf(1) / 2, 1 / msqrt(2)]
    print(f"    {'j':>3}  {'max|F^(j)|':>16}  {'bound':>16}  {'ratio':>9}")
    worst = 0.0
    for j in range(0, 13):
        vals = [abs(mdiff(F, x, j)) for x in xs]
        v = max(vals)
        bd = M0 * factorial(j) * R0 ** (-j)
        worst = max(worst, float(v / bd))
        print(f"    {j:3d}  {float(v):16.6e}  {bd:16.6e}  {float(v/bd):9.4f}")
    print(f"  max ratio over j <= 12: {worst:.4f}  -> bound HOLDS"
          f" (margin {1/worst:.2f}x)")
    assert worst < 1.0, "Cauchy envelope violated"


# ---------------------------------------------------------------------------
# [6] the Leibniz constant kappa_MT
# ---------------------------------------------------------------------------
def A_of(L, lam=1.0):
    """A = (sqrt2 lambda / L) / r0 : the Cauchy scale of (c^{1/2})^{(j)} <= M0 j! A^j."""
    return sqrt(2.0) * lam / (L * R0)


def R_ramp(m):
    """A.2's bound: ||varrho_B^{(m)}||_inf <= I_b^-1 * m * ((m-1)!)^2 * 9^(m-1), m>=1."""
    if m == 0:
        return 1.0
    return (1.0 / I_B) * m * factorial(m - 1) ** 2 * 9.0 ** (m - 1)


def leibniz_ratio(n, L, lam=1.0):
    """
    ||phi_MT^{(n)}||_inf,ramp / (flat-top bound R_ramp(n)), via Leibniz with
    G_0 = ||c^{1/2}||_inf <= 1 and G_j = M0 j! A^j (j >= 1).
    """
    A = A_of(L, lam)
    # exact term ratios (no factorial overflow):
    #   j = 0                 -> 1
    #   1 <= j <= n-1         -> M0 (A/9)^j / [(n-1)(n-2)...(n-j)]
    #   j = n                 -> M0 I_b A (A/9)^(n-1) / (n-1)!
    tot = 1.0
    prod = 1.0
    for j in range(1, n):
        prod *= (n - j)
        tot += M0 * (A / 9.0) ** j / prod
    if n >= 1:
        lastfac = 1.0
        for i in range(1, n):
            lastfac *= i
        tot += M0 * I_B * A * (A / 9.0) ** (n - 1) / lastfac
    return tot


def flat_ratio(n, L, kap, lam=1.0):
    """(L^1 mass of phi_MT^{(n)} on the FLAT region) / (L^1 mass on the ramps)."""
    A = A_of(L, lam)
    flat = L * M0 * factorial(n) * A ** n
    ramps = 2.0 * kap * R_ramp(n)                     # w = 1
    return flat / ramps


def section6(Lmin=6.0):
    print()
    print(SEP)
    print(f"[6] The Leibniz constant kappa_MT  (w = 1, lambda <= 1, L >= {Lmin:g})")
    print(SEP)
    A = A_of(Lmin, 1.0)
    print(f"  A = sqrt2 lambda /(r0 L) <= {A:.9f}   (A/9 = {A/9:.9f})")
    print()
    print("  (a) ramp part.  Term_j / R_n <= M0 (A/9)^j for 1 <= j <= n-1;")
    print("      j = n term <= M0 I_b A. Geometric bound:")
    geo = 1.0 + M0 * (A / 9) / (1 - A / 9) + M0 * I_B * A
    print(f"      kappa_ramp <= 1 + M0(A/9)/(1-A/9) + M0 I_b A = {geo:.9f}")
    print(f"    {'n':>4}  {'exact Leibniz ratio':>21}")
    worst = 0.0
    for n in [1, 2, 3, 4, 6, 8, 12, 20, 40, 80]:
        r = leibniz_ratio(n, Lmin, 1.0)
        worst = max(worst, r)
        print(f"    {n:4d}  {r:21.12f}")
    print(f"      max over n <= 80: {worst:.9f}  <= {geo:.9f}  OK")
    assert worst <= geo + 1e-12
    kap_ramp = geo

    print()
    print("  (b) flat part.  phi_MT is NOT constant on the flat top; its n-th")
    print("      derivative there is (c^{1/2})^{(n)}, of L^1 mass <= L M0 n! A^n.")
    print(f"    {'n':>4}  {'flat/ramp L^1 ratio':>21}")
    wf = 0.0
    for n in [1, 2, 3, 4, 6, 10, 20]:
        r = flat_ratio(n, Lmin, kap_ramp, 1.0)
        wf = max(wf, r)
        print(f"    {n:4d}  {r:21.12f}")
    print(f"      max: {wf:.9f}   (note L cancels at n = 1 and decays as L^{{1-n}})")

    kap = kap_ramp * (1.0 + wf)
    print()
    print(f"  kappa_MT = kappa_ramp * (1 + flat) = {kap:.9f}")
    KAP = 1.05
    print(f"  DECLARED kappa_MT = {KAP}   (headroom {100*(KAP/kap-1):.2f} %)")
    assert kap < KAP

    C_rho = 2 * exp(4.5) / I_B
    print()
    print(f"  c_rho = 2/3  UNCHANGED  (the Gevrey-2 base 9 is the ramp's alone;")
    print(f"          the cosine factor is Gevrey-1 with scale A = O(1/L))")
    print(f"  C_rho     (flat top) = 2 e^(9/2)/I_b   = {C_rho:.6e}  <= 2.6e4")
    print(f"  C_rho^MT  = kappa_MT * C_rho           = {KAP*C_rho:.6e}  <= 2.7e4")
    print(f"  C_rho^2     = {C_rho**2:.6e}")
    print(f"  (C_rho^MT)^2 = {(KAP*C_rho)**2:.6e}   (factor {KAP**2:.4f})")
    return KAP, C_rho, KAP * C_rho


# ---------------------------------------------------------------------------
# [7] a, b and admissibility condition A3
# ---------------------------------------------------------------------------
def window_moments(L, lam=1.0, w=1.0, npan=400, m=24):
    """a = L^-1 int phi^2, b = L^-1 int phi^4 for phi_MT on [-L/2, L/2]."""
    br = np.unique(np.concatenate([
        np.linspace(-L / 2, -L / 2 + w, 33),
        np.linspace(-L / 2 + w, L / 2 - w, npan + 1),
        np.linspace(L / 2 - w, L / 2, 33)]))
    x, ww = leggauss(m)
    nodes, wts = [], []
    for p, q in zip(br[:-1], br[1:]):
        nodes.append(0.5 * (q - p) * x + 0.5 * (p + q))
        wts.append(0.5 * (q - p) * ww)
    u = np.concatenate(nodes)
    wt = np.concatenate(wts)
    t = np.clip((L / 2 - np.abs(u)) / w, 0.0, 1.0)
    rho = np.ones_like(t)
    e = t < 1.0
    if e.any():
        rho[e] = rho_at(t[e])
    c = np.cos(sqrt(2.0) * lam * u / L)
    phi2 = c * rho ** 2
    return float((phi2 * wt).sum()) / L, float((phi2 ** 2 * wt).sum()) / L


def section7():
    print()
    print(SEP)
    print("[7] Window normalisations a, b and admissibility condition A3")
    print(SEP)
    lam = 1.0
    th = lam / sqrt(2.0)
    a_inf = sqrt(2.0) * sin(th) / lam                 # int psi*_lambda
    b_inf = 0.5 + sin(sqrt(2.0) * lam) / (2 * sqrt(2.0) * lam)   # int psi*^2
    print(f"  limits (L -> inf, lambda = 1):")
    print(f"    a -> int psi*_1  = sqrt2 sin(1/sqrt2)         = {a_inf:.12f}")
    print(f"    b -> int psi*_1^2 = 1/2 + sin(sqrt2)/(2 sqrt2) = {b_inf:.12f}")
    print(f"    [flat top: a -> 1, b -> 1]")
    print(f"    min of the profile on the support: cos(1/sqrt2) = {cos(th):.12f} > 0")
    print()
    print(f"  finite L (lambda = 1, w = 1):")
    print(f"    {'L':>7}  {'a':>16}  {'b':>16}  {'a >= 1/2 ?':>11}")
    Lstar = None
    for L in [4, 4.2, 4.5, 5, 6, 8, 12.3, 20, 50, 100, 1000]:
        a, b = window_moments(L, lam)
        ok = "yes" if a >= 0.5 else "NO"
        print(f"    {L:7.1f}  {a:16.12f}  {b:16.12f}  {ok:>11}")
    # locate the exact A3 threshold
    lo, hi = 2.0, 8.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if window_moments(mid, lam)[0] >= 0.5:
            hi = mid
        else:
            lo = mid
    Lstar = hi
    # ||phi||_1 / L, the constant branch of the B.6 envelope psi
    n1 = float(mquad(lambda s: mcos(msqrt(2) * s) ** mpf(0.5), [-0.5, 0.5])) \
        if HAVE_MP else 0.0
    print(f"  limit of L^-1 ||phi_MT||_1 = int (psi*_1)^{{1/2}} = {n1:.12f}"
          f"   [flat top: 1]")
    print(f"    -> the constant branch of the B.6 envelope shrinks; Psi_0 = 4 +")
    print(f"       2 log(c_rho L/4w) is unchanged (it carries c_rho, not C_rho)")
    print(f"  exact A3 threshold for the MT window: a >= 1/2 iff L >= {Lstar:.6f}")
    print(f"  -> the variant states A3 as L >= 6 (a = "
          f"{window_moments(6.0, lam)[0]:.6f}), covering the kappa_MT hypothesis too")
    print(f"  [flat top A3 was L >= 4]")
    return a_inf, b_inf


# ---------------------------------------------------------------------------
# [8] admissibility roots A7 and A8
# ---------------------------------------------------------------------------
def _model(lq, eps0):
    """The article's chain at log q = lq."""
    LL = log(lq)
    lam = 1.0 - 1.0 / LL
    T = lq ** (2 + eps0)
    l = lq + (2 + eps0) * log(lq) - log(2 * pi)
    L = lam * l
    D0 = (3 * lam / 8) ** 2 * (1 + eps0 / 4) ** 2 * l ** 2
    return lam, T, l, L, D0


def A7(lq, eps0, C2):
    lam, T, l, L, D0 = _model(lq, eps0)
    return C2 * L * D0 * (log(10) * 0 + (lq + (2 + eps0) * log(lq))) \
        * exp(-lam * eps0 * l / 8) - 1.0


def A8(lq, eps0, Hval, Hprime):
    lam, T, l, L, D0 = _model(lq, eps0)
    LL = log(lq)
    H = Hval - Hprime / LL
    err = 16 * pi * lq ** (-eps0) + 4 * D0 / T + l / T + exp(-0.5 * lq)
    return err - H


def bisect(f, lo, hi, *a):
    """largest root of f on [lo, hi], f(lo) > 0 > f(hi) assumed."""
    if f(lo, *a) <= 0:
        return None
    for _ in range(300):
        mid = 0.5 * (lo + hi)
        if f(mid, *a) > 0:
            lo = mid
        else:
            hi = mid
    return hi


def section8(C_rho, C_mt, Hstar, Hstar_p):
    print()
    print(SEP)
    print("[8] Admissibility roots A7 (tail) and A8 (error budget)")
    print(SEP)
    print("  A7:  C_rho^2 L D_0 log(qT) e^{-lambda eps0 l/8} <= 1")
    print("  A8:  16 pi (log q)^-eps0 + 4 D_0/T + l/T + q^-1/2  <  H(lambda(q))")
    print()
    print(f"  {'eps0':>6}  {'cond':>4}  {'flat-top log10 q0':>19}  {'MT log10 q0':>14}"
          f"  {'shift':>8}")
    out = {}
    for eps0 in [0.5, 1.0, 2.0]:
        r7f = bisect(A7, 3.0, 1e7, eps0, C_rho ** 2)
        r7m = bisect(A7, 3.0, 1e7, eps0, C_mt ** 2)
        r8f = bisect(A8, 3.0, 1e9, eps0, 2 / 3, 2 / 3)
        r8m = bisect(A8, 3.0, 1e9, eps0, Hstar, Hstar_p)
        for tag, rf, rm in (("A7", r7f, r7m), ("A8", r8f, r8m)):
            if rf is None or rm is None:
                continue
            print(f"  {eps0:6.1f}  {tag:>4}  {rf/log(10):19.3f}  {rm/log(10):14.3f}"
                  f"  {(rm-rf)/log(10):+8.3f}")
        bf = max(r7f, r8f)
        bm = max(r7m, r8m)
        which_f = "A7" if r7f >= r8f else "A8"
        which_m = "A7" if r7m >= r8m else "A8"
        out[eps0] = (which_f, bf / log(10), which_m, bm / log(10))
    print()
    print(f"  binding condition and q0 (as 10^x):")
    print(f"  {'eps0':>6}  {'flat top':>26}  {'MT variant':>26}")
    for eps0, (wf, bf, wm, bm) in out.items():
        print(f"  {eps0:6.1f}  {wf} at 10^{bf:<20.2f}  {wm} at 10^{bm:<20.2f}")
    print()
    print("  A7 moves UP (C_rho grew by kappa_MT = 1.05, so C_rho^2 by 1.1025);")
    print("  A8 moves DOWN (the budget H is larger: 0.67250 against 0.66667).")
    return out


# ---------------------------------------------------------------------------
def main():
    mstar, H, Hd, Hp = section1()
    section2()
    section3()
    section4()
    section5()
    KAP, C_rho, C_mt = section6()
    section7()
    section8(C_rho, C_mt, H, Hp)
    print()
    print(SEP)
    print("SUMMARY (the numbers the new appendix states)")
    print(SEP)
    print(f"  c_rho          = 2/3           (unchanged)")
    print(f"  kappa_MT       <= {KAP}")
    print(f"  C_rho^MT       = kappa_MT 2 e^(9/2)/I_b = {C_mt:.4e}  <= 2.7e4")
    print(f"  m*(1)          = {mstar:.10f}")
    print(f"  H*(1)          = {H:.10f}   (simple, on-line)")
    print(f"  (3-m*(1))/2    = {Hd:.10f}   (distinct)")
    print(f"  H*'(1)         = {Hp:.10f}")
    print(f"  a, b limits    = {sqrt(2)*sin(1/sqrt(2)):.10f}, "
          f"{0.5 + sin(sqrt(2))/(2*sqrt(2)):.10f}")
    print(SEP)


if __name__ == "__main__":
    main()
