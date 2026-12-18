#!/usr/bin/python3 -I
"""Independent recomputation of the two certified constants of O. D'Souza's family paper
(github.com/Oliverds321/simple-zeros, tag v1.0, commit c8fee8e), written for the zeta-explorations
project without using any script or Lean code of that repository.

Inputs (typed in from the paper's section 6 and from the Lean constants quoted in its Appendix A and in
ZetaShell/LemmaK/LK_KCq.lean, ZetaQ/DesignProfile.lean; all rational):
  killed kernel : lambda* = 2501464303/2000000000, C+ = 541161617/10^8,
                  p_d(t) = 1 - 81257/125000 t^2 + 3458583/10^6 t^4 - 3669851/200000 t^6
  Shell kernel  : lambda = 191/100, alpha' = 2497/1500, C+ as above, profile S53-L75 (degree 12 in t)
                  (and D53-L75 at lambda = 93/50, C+ = 721548823/10^8, which the paper does not claim)

Functional (paper (2), (8) and section 6): for a probability density v on [-lam/2, lam/2] and an even kernel k,
    B_k(v) = int v^2 + iint v(x) v(y) k(x - y) dx dy,
and the certified proportion is 2 - B_k(v_p), v_p = p^2 / int p^2.

Everything in part A is exact rational arithmetic (fractions.Fraction, own polynomial code).
Part B evaluates the closed form p(beta) of extremal-note/extremal-note.tex (mpmath, 30 digits).
Part C is a floating-point search for the optimum of the same functionals over step functions (numpy);
it is numerical evidence only.

Usage: /usr/bin/python3 -I dsouza_constants.py
The script reads no file. With -I the per-user site-packages directory is not on sys.path; parts B and C need
mpmath and numpy from there, so that one directory is appended explicitly below (the script directory and the
current directory stay off the path).
"""
from fractions import Fraction as Fr
import sys, site
_us = site.getusersitepackages()
if _us not in sys.path: sys.path.append(_us)

# ---------- exact polynomial arithmetic (coefficient lists, lowest degree first) ----------
def padd(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def pscal(c, p): return [c * a for a in p]
def pmul(p, q):
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0: continue
        for j, b in enumerate(q): r[i + j] += a * b
    return r
def peval(p, x):
    acc = Fr(0)
    for a in reversed(p): acc = a + x * acc
    return acc
def pint(p): return [Fr(0)] + [a / (i + 1) for i, a in enumerate(p)]
def pdefint(p, lo, hi):
    P = pint(p); return peval(P, hi) - peval(P, lo)
def binom(n, k):
    r = 1
    for i in range(k): r = r * (n - i) // (i + 1)
    return r

def autocorr(P, b):
    """psi~(alpha) = int_{-b}^{b-alpha} P(x) P(x+alpha) dx for 0 <= alpha <= 2b, as a polynomial in alpha.
    P(x+alpha) = sum_j alpha^j * D_j(x), D_j(x) = sum_m P_m C(m,j) x^(m-j).
    int_{-b}^{b-alpha} P(x) D_j(x) dx = F_j(b - alpha) - F_j(-b), F_j an antiderivative; expand F_j(b - alpha)."""
    deg = len(P) - 1
    res = [Fr(0)]
    for j in range(deg + 1):
        Dj = [P[m] * binom(m, m - (m - j)) if m >= j else Fr(0) for m in range(deg + 1)]
        Dj = [P[m] * binom(m, j) for m in range(j, deg + 1)]          # coefficient of x^(m-j)
        Fj = pint(pmul(P, Dj))
        # F_j(b - alpha) as polynomial in alpha
        comp = [Fr(0)]; pw = [Fr(1)]                                   # pw = (b - alpha)^i
        for i, c in enumerate(Fj):
            comp = padd(comp, pscal(c, pw)); pw = pmul(pw, [b, Fr(-1)])
        comp[0] -= peval(Fj, -b)
        res = padd(res, [Fr(0)] * j + comp)
    return res

def functional(pcoef_t, lam, pieces):
    """pcoef_t: coefficients of p in t (lowest first). pieces: list of (lo, hi, kind, level) covering [0, lam],
    kind 'lin' for kernel = alpha, 'const' for kernel = level. Returns (B, intP, psi~ poly)."""
    b = lam / 2
    P = pmul(pcoef_t, pcoef_t)
    Z = pdefint(P, -b, b)
    ps = autocorr(P, b)
    total = peval(ps, Fr(0))
    for lo, hi, kind, level in pieces:
        if kind == 'lin': total += 2 * pdefint(pmul([Fr(0), Fr(1)], ps), lo, hi)
        else: total += 2 * level * pdefint(ps, lo, hi)
    return total / (Z * Z), Z, ps

def dec(x, n=16):
    """truncated decimal string of a nonnegative Fraction"""
    s = x.numerator * 10 ** n // x.denominator
    s = str(s).rjust(n + 1, '0'); return s[:-n] + '.' + s[-n:]

def sturm_count(p, lo, hi):
    """number of distinct real roots of p in (lo, hi], by a Sturm chain in exact arithmetic"""
    def prem(a, b):
        a = a[:]
        while len(a) >= len(b) and any(a):
            c = a[-1] / b[-1]; s = len(a) - len(b)
            for i, bb in enumerate(b): a[i + s] -= c * bb
            a.pop()
        while a and a[-1] == 0: a.pop()
        return a
    def strip(a):
        a = a[:]
        while a and a[-1] == 0: a.pop()
        return a
    p0 = strip(p); p1 = strip([i * c for i, c in enumerate(p0)][1:])
    chain = [p0, p1]
    while True:
        r = prem(chain[-2], chain[-1])
        if not r: break
        chain.append([-c for c in r])
    def var(x):
        vals = [peval(q, x) for q in chain]; vals = [v for v in vals if v != 0]
        return sum(1 for i in range(len(vals) - 1) if (vals[i] > 0) != (vals[i + 1] > 0))
    return var(lo) - var(hi)

print("=== Part A: exact rational recomputation ===")
Cq = Fr(541161617, 10 ** 8)
Cd = Fr(721548823, 10 ** 8)

# --- killed kernel (Theorem 1.1) ---
lamS = Fr(2501464303, 2000000000)
pd = [Fr(1), Fr(0), Fr(-81257, 125000), Fr(0), Fr(3458583, 10 ** 6), Fr(0), Fr(-3669851, 200000)]
BK, Z, _ = functional(pd, lamS, [(Fr(0), Fr(1), 'lin', None), (Fr(1), lamS, 'const', Cq)])
print("killed kernel, design profile, lambda* =", float(lamS))
print("  2 - B^K_{C+}(v_d)            =", dec(2 - BK), "  (paper: 0.7235110849...)")
print("  claimed 0.7235 holds         :", 2 - BK >= Fr(7235, 10000), "  slack", float(2 - BK - Fr(7235, 10000)))
print("  Lean bound 0.7235+1.1e-5     :", BK <= 2 - Fr(7235, 10000) - Fr(11, 10 ** 6), "; 0.7235+1.2e-5 fails:", not (BK <= 2 - Fr(7235, 10000) - Fr(12, 10 ** 6)))
B0, _, _ = functional(pd, lamS, [(Fr(0), Fr(1), 'lin', None), (Fr(1), lamS, 'lin', None)])
# kernel of the predecessor: |alpha| on [0,1], C|alpha| beyond
Bold = B0 + (Cq - 1) * 2 * pdefint(pmul([Fr(0), Fr(1)], functional(pd, lamS, [])[2]), Fr(1), lamS) / (Z * Z)
print("  predecessor kernel C|alpha|   =", dec(2 - Bold), "  (paper table: 0.7212536292)")
a = Z / lamS; b4 = pdefint(pmul(pmul(pd, pd), pmul(pd, pd)), -lamS / 2, lamS / 2) / lamS
print("  a = <p^2> =", dec(a, 10), " b = <p^4> =", dec(b4, 10), " p(lam/2) =", dec(peval(pd, lamS / 2), 10))
# same profile, kernel min(|alpha|,1) (C = 1): what the profile would give with a lossless out-zone
Bmin, _, _ = functional(pd, lamS, [(Fr(0), Fr(1), 'lin', None), (Fr(1), lamS, 'const', Fr(1))])
print("  same profile, kernel min(|a|,1):", dec(2 - Bmin, 10))

# --- Shell kernel (Theorem 1.2) ---
def shell(name, lam, alphaP, C, d, claim):
    bb = lam / 2
    pt = []
    for i, di in enumerate(d):
        pt += [di / bb ** (2 * i), Fr(0)]
    pt = pt[:-1]
    B, Z, ps = functional(pt, lam, [(Fr(0), Fr(1), 'lin', None), (Fr(1), alphaP, 'const', Fr(1)), (alphaP, lam, 'const', C)])
    print(name, ": lambda =", lam, " alpha' =", alphaP, " C+ =", float(C))
    print("  2 - B_{alpha'}(v_p)          =", dec(2 - B, 16))
    print("  claimed", claim, "holds:", 2 - B >= claim, "  slack %.3e" % float(2 - B - claim), "; next digit fails:", not (2 - B >= claim + Fr(1, 10 ** 10)))
    a = Z / lam; P2 = pmul(pt, pt); b4 = pdefint(pmul(P2, P2), -bb, bb) / lam
    print("  a =", dec(a, 12), " b =", dec(b4, 8), " p(lam/2) =", dec(peval(pt, bb), 10), " a - 3/4 = %.3e" % float(a - Fr(3, 4)))
    # side conditions: p' has no zero in (0, lam/2], p(lam/2) > 0  => p decreasing from p(0)=1, 0 < p <= 1
    dp = [i * c for i, c in enumerate(pt)][1:]
    dp_over_t = dp[1:]            # p'(t)/t, polynomial in t (p is even)
    nroots = sturm_count(dp_over_t, Fr(0), bb)
    print("  zeros of p'(t)/t in (0, lam/2]:", nroots, "; p'(lam/2) < 0:", peval(dp, bb) < 0, "; p''(0) < 0:", pt[2] < 0)
    # psi(1) (zone slope datum quoted in the paper's section 5 (viii))
    print("  psi_vp(1) =", dec(peval(ps, Fr(1)) / (Z * Z), 10), " distinct-zero value (3 - B)/2 =", dec((3 - B) / 2, 10))
    Bm, _, _ = functional(pt, lam, [(Fr(0), Fr(1), 'lin', None), (Fr(1), lam, 'const', Fr(1))])
    print("  same profile, kernel min(|a|,1) on all of [0, lam]:", dec(2 - Bm, 10))
    return pt

dS = [Fr(1), Fr(-109245641, 315967035), Fr(-484609675, 903872491), Fr(1126440115, 499347366),
      Fr(-1244916364, 475100341), Fr(381673291, 981251350), Fr(37853428, 698475165)]
dD = [Fr(1), Fr(-390353034, 798066593), Fr(1309177511, 918253499), Fr(-6068806879, 896328244),
      Fr(13364613432, 870778397), Fr(-12836034741, 854019032), Fr(4242100897, 905838731)]
alphaP = Fr(2497, 1500)
shell("S53-L75", Fr(191, 100), alphaP, Cq, dS, Fr(9059137927, 10 ** 10))
shell("D53-L75 (not claimed by the paper)", Fr(93, 50), alphaP, Cd, dD, Fr(9031776196, 10 ** 10))

# exponents quoted in the paper
c0 = Fr(2); cc = c0 * (2 - 2 / alphaP)
print("exponents: c = 4 - 4/alpha' =", cc, " theta = (2-c)/c =", (2 - cc) / cc, " bulk margin 2 - (5/2)(2 - 2/alpha') =", 2 - Fr(5, 2) * (2 - 2 / alphaP),
      " saving at sigma=4/5:", Fr(1, 5) * (2 - Fr(5, 2) * (2 - 2 / alphaP)))

try:
    import mpmath as mp
except Exception as e:
    print("mpmath not available:", e); sys.exit(0)
mp.mp.dps = 30
print()
print("C+ - pi^4/18 =", mp.nstr(mp.mpf(Cq.numerator) / Cq.denominator - mp.pi ** 4 / 18, 5), " (must be >= 0)")
print("C+dy - 2pi^4/27 =", mp.nstr(mp.mpf(Cd.numerator) / Cd.denominator - 2 * mp.pi ** 4 / 27, 5))

print()
print("=== Part B: closed form p(beta) for the kernel min(|alpha|,1) (extremal-note.tex, Theorem 1) ===")
def p_closed(beta):
    beta = mp.mpf(beta)
    al = (beta - 1) / 2; ga = mp.sqrt(3) * (beta - 1) / 2; mu = (2 - beta) / mp.sqrt(2)
    den = mp.sqrt(3) * mp.cos(al) * mp.cos(ga) + mp.sin(al) * mp.sin(ga)
    a = (mp.sqrt(3) * mp.cos(mu) * mp.cos(ga) - mp.sqrt(2) * mp.sin(mu) * mp.sin(ga)) / den
    return (10 - beta) / 6 - (4 * a * mp.cos(al) - mp.cos(mu)) / (3 * (4 * a * mp.sin(al) + mp.sqrt(2) * mp.sin(mu)))
for name, be in [("1", 1), ("12/11", mp.mpf(12) / 11), ("lambda* = 1.2507321515", mp.mpf(lamS.numerator) / lamS.denominator),
                 ("3/2", mp.mpf(3) / 2), ("alpha' = 2497/1500", mp.mpf(2497) / 1500), ("5/3", mp.mpf(5) / 3),
                 ("191/100", mp.mpf(191) / 100), ("2", 2)]:
    print("  p(%s) = %s   flat profile H2 = 1 - 1/(3 beta^2) = %s" % (name, mp.nstr(p_closed(be), 12), mp.nstr(1 - 1 / (3 * mp.mpf(be) ** 2), 10)))

print()
print("=== Part C: numerical optimum of the same functionals over step functions (float; evidence only) ===")
try:
    import numpy as np
except Exception as e:
    print("numpy not available:", e); sys.exit(0)

def Gfun(u, level, alphaP, C):
    u = abs(u)
    if u <= 1: return u ** 3 / 6
    if u <= alphaP: return 1 / 6 + (u - 1) / 2 + level * (u - 1) ** 2 / 2
    Ga = 1 / 6 + (alphaP - 1) / 2 + level * (alphaP - 1) ** 2 / 2
    K1a = 0.5 + level * (alphaP - 1)
    return Ga + K1a * (u - alphaP) + C * (u - alphaP) ** 2 / 2

def best_step(lam, level, alphaP, C, n):
    """minimise B over even step functions with n cells on [-lam/2, lam/2] (active-set KKT iteration)."""
    h = lam / n
    g = np.array([Gfun(d * h, level, alphaP, C) for d in range(-1, n + 1)])
    K2 = g[2:] - 2 * g[1:-1] + g[:-2]                 # K2[d] = iint over two cells at distance d
    idx = np.abs(np.subtract.outer(np.arange(n), np.arange(n)))
    A = K2[idx] + h * np.eye(n)                       # B(v) = v^T A v for cell values v, mass = h * sum v
    free = np.ones(n, bool); best = None
    for it in range(4 * n):
        F = np.where(free)[0]
        x = np.linalg.solve(A[np.ix_(F, F)], np.ones(len(F)))
        v = np.zeros(n); v[F] = x; v /= (h * v.sum())
        if (v[F] < -1e-13).any():
            free[F[np.argmin(v[F])]] = False; free[n - 1 - F[np.argmin(v[F])]] = False; continue
        # the BLAS behind numpy on this machine raises spurious floating-point flags in matmul on finite data;
        # the result is anchored below against the closed form at lam = 2
        with np.errstate(all='ignore'):
            val = v @ A @ v
            grad = 2 * A @ v
        assert np.isfinite(val) and np.isfinite(grad).all()
        mu = grad[F].mean()
        viol = np.where(~free & (grad < mu - 1e-10))[0]
        best = (val, v)
        if len(viol) == 0: break
        j = viol[np.argmin(grad[viol])]; free[j] = True; free[n - 1 - j] = True
    return best

C_num = float(mp.pi ** 4 / 18)
aP = float(alphaP)
v0, _ = best_step(2.0, 1.0, 2.0, 1.0, 800)
print("  check, kernel min(|a|,1), lam = 2:        2 - B = %.7f   (closed form 0.9322826)" % (2 - v0))
v1, _ = best_step(float(lamS), 0.0, 1.0, C_num, 800)
print("  killed kernel at lambda*, C = pi^4/18:    2 - B = %.7f   (certified profile: 0.7235111; paper: deg-10 profile 0.7237503)" % (2 - v1))
bestK = max(((2 - best_step(l, 0.0, 1.0, C_num, 600)[0]), l) for l in [1.22, 1.24, 1.26, 1.27, 1.2768, 1.28, 1.29, 1.30, 1.32, 1.40, 1.60, 2.0])
print("  killed kernel, best lambda on a grid:     2 - B = %.7f at lambda = %.4f   (paper: 0.723795 at 1.2768)" % bestK)
for lam in (1.91, 1.99):
    v2, _ = best_step(lam, 1.0, aP, C_num, 955 if lam == 1.91 else 995)
    print("  Shell kernel, alpha' = 2497/1500, lam = %.2f: 2 - B = %.7f   (paper: optimum 0.9059227 at lam <= 1.99; certified 0.9059138)" % (lam, 2 - v2))
# the killed kernel is the majorant F_C of N. Johns (alpha on [0,1], C on (1,2]); his published values as anchors
for Cj, pj in ((5.5657, 0.722418), (4.175, 0.738253)):
    bj = max(((2 - best_step(l, 0.0, 1.0, Cj, 600)[0]), l) for l in [1.2, 1.25, 1.3, 1.35, 1.4, 1.5, 1.6, 1.8, 2.0])
    print("  kernel F_C, C = %.4f, best lambda on a grid: 2 - B = %.6f at lambda = %.2f   (Johns: p(2; F_C) >= %.6f)" % (Cj, bj[0], bj[1], pj))
v3, _ = best_step(1.99, 1.0, 5 / 3, C_num, 995)
print("  Shell kernel, alpha' = 5/3, lam = 1.99:   2 - B = %.7f   (paper: limit 0.9061786)" % (2 - v3))
