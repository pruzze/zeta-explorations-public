"""
The v2 window functional R(psi) evaluated on our Gevrey flat-top taper.

Source-paper v2, Lemma 5.6 ("Window constant"): for even psi in C([-1/2,1/2]),
psi > 0,

    R(psi) = [ int psi^2  +  int int |u-v| psi(u) psi(v) du dv ] / (int psi)^2 ,

with R(psi_0) = 4/3 for the indicator psi_0 = 1 and R(psi_MT) = 1/2 +
2^{-1/2} cot(2^{-1/2}) for the Montgomery-Taylor window psi_MT(u) = cos(sqrt2 u),
which is the MINIMISER (v1 (7.3)/(7.4), [CCLM17, Cor. 14]).  Theorem 5.7 says
||Ghat||_HS^2 = (R(psi) + O(1/L)) N, and the certificates read 2 - R(psi)
(simple on-line) and (3 - R(psi))/2 (distinct).

IMPORTANT: psi is the SQUARE of the window, rescaled to unit support --
v2's Theorem 5.7 rescales phi^2(u) = psi(u/L).  So for our Gevrey flat-top
phi (support [-L/2, L/2], ramp width w_abs = 1) the relevant psi is

    psi(u) = varrho_B( (1/2 - |u|)/w )^2 ,   w = w_abs / L ,

flat (= 1) on |u| <= 1/2 - w.  The article's actual choice is w_abs = 1 with
L -> infinity, i.e. w = 1/L -> 0.

v1's lambda-parametrised form (7.3) is the same functional with a bandwidth
weight,

    m_lambda(psi) = 1/c_lambda(psi)
                  = (1/lambda) * int psi^2 / (int psi)^2
                    + lambda * int int |u-v| psi psi / (int psi)^2 ,

so that m_lambda(psi_0) = 1/lambda + lambda/3 -- EXACTLY the moment functional
of our draft's Lemma "diagonal" (latex/family-theorem.tex, lem:diag) feeding
H(lambda) = 2 - 1/lambda - lambda/3.  R(psi) = m_1(psi).

KEY IDENTITY used throughout (turns the double integral into one 1-D integral):
with Psi(u) := int_{-1/2}^{u} psi,

    int int |u-v| psi(u)psi(v) du dv = (int psi)^2 - 2 int_{-1/2}^{1/2} Psi^2 .

(Proof: split on v<u, integrate by parts twice, use that psi is even so
int u psi(u) du = 0.  Check on psi = 1: 1 - 2*(1/3) = 1/3.)

Run:  python3 gevrey_window_functional.py
"""

import numpy as np
from numpy.polynomial.legendre import leggauss

try:
    from mpmath import mp, mpf, quad, exp as mexp, cos as mcos, sin as msin, cot as mcot, sqrt as msqrt
    HAVE_MP = True
except ImportError:                                            # pragma: no cover
    HAVE_MP = False

np.set_printoptions(precision=12, suppress=False)


# ---------------------------------------------------------------------------
# 0.  composite Gauss-Legendre machinery
# ---------------------------------------------------------------------------
def gl_panels(breaks, m):
    """Composite m-point Gauss-Legendre nodes/weights over the given breakpoints."""
    x, w = leggauss(m)
    nodes, wts = [], []
    for a, b in zip(breaks[:-1], breaks[1:]):
        nodes.append(0.5 * (b - a) * x + 0.5 * (a + b))
        wts.append(0.5 * (b - a) * w)
    return np.concatenate(nodes), np.concatenate(wts)


def cumulative(f, breaks, m):
    """
    Composite GL nodes on `breaks`, plus F(u) = int_{breaks[0]}^{u} f at every node.

    Each node gets an exact-to-GL partial-panel rule, so F is as accurate as the
    panel rule itself (no cumulative-sum drift beyond one panel).
    """
    x, w = leggauss(m)
    nodes, wts, F = [], [], []
    running = 0.0
    for a, b in zip(breaks[:-1], breaks[1:]):
        u = 0.5 * (b - a) * x + 0.5 * (a + b)
        ww = 0.5 * (b - a) * w
        # partial integrals a -> u_j, one m-point rule each (vectorised)
        s = 0.5 * (u - a)[:, None] * x[None, :] + 0.5 * (u + a)[:, None]
        sw = 0.5 * (u - a)[:, None] * w[None, :]
        part = (f(s) * sw).sum(axis=1)
        nodes.append(u)
        wts.append(ww)
        F.append(running + part)
        running = running + (f(u) * ww).sum()
    return np.concatenate(nodes), np.concatenate(wts), np.concatenate(F), running


# ---------------------------------------------------------------------------
# 1.  the ramp varrho_B and its universal constants
# ---------------------------------------------------------------------------
def bump(t):
    """b(t) = h(t)h(1-t) = exp(-1/t - 1/(1-t)) on (0,1), 0 outside."""
    t = np.asarray(t, dtype=float)
    out = np.zeros_like(t)
    ok = (t > 1e-12) & (t < 1 - 1e-12)
    tt = t[ok]
    out[ok] = np.exp(-1.0 / tt - 1.0 / (1.0 - tt))
    return out


# panel layout on [0,1]: b vanishes to infinite order at both ends, so a
# uniform composite rule with a moderate panel count is already spectral.
RAMP_BREAKS = np.linspace(0.0, 1.0, 33)
RAMP_M = 24


def ramp_constants(breaks=RAMP_BREAKS, m=RAMP_M):
    """
    Returns (I_b, P0, P1, Qbar, Q2) where, with rho := varrho_B on [0,1]:
        I_b  = int_0^1 b
        P0   = int_0^1 rho^2          ( = int of psi over one ramp, /w )
        P1   = int_0^1 rho^4          ( = int of psi^2 over one ramp, /w )
        Qbar = int_0^1 Q,   Q(t) := int_0^t rho^2
        Q2   = int_0^1 Q^2
    """
    # rho at nodes, via a cumulative composite rule for int_0^t b
    t, wt, B_cum, I_b = cumulative(bump, breaks, m)
    rho = B_cum / I_b

    P0 = float((rho ** 2 * wt).sum())
    P1 = float((rho ** 4 * wt).sum())

    # Q(t) = int_0^t rho^2 at the SAME nodes.  rho is needed at partial-panel
    # sub-nodes, so build it there the same way (one more nesting level).
    x, w = leggauss(m)
    Q = np.empty_like(t)
    running = 0.0
    idx = 0
    for a, b in zip(breaks[:-1], breaks[1:]):
        u = 0.5 * (b - a) * x + 0.5 * (a + b)
        ww = 0.5 * (b - a) * w
        s = 0.5 * (u - a)[:, None] * x[None, :] + 0.5 * (u + a)[:, None]
        sw = 0.5 * (u - a)[:, None] * w[None, :]
        rho_s = rho_at(s.ravel(), breaks, m, I_b).reshape(s.shape)
        Q[idx:idx + m] = running + (rho_s ** 2 * sw).sum(axis=1)
        running = running + (rho[idx:idx + m] ** 2 * ww).sum()
        idx += m

    Qbar = float((Q * wt).sum())
    Q2 = float((Q ** 2 * wt).sum())
    return float(I_b), P0, P1, Qbar, Q2


def rho_at(t, breaks=RAMP_BREAKS, m=RAMP_M, I_b=None):
    """varrho_B(t) for an arbitrary array t in [0,1] (composite rule on [0,t])."""
    t = np.asarray(t, dtype=float)
    if I_b is None:
        I_b = _IB
    x, w = leggauss(m)
    # panel-complete contributions
    edges = np.asarray(breaks)
    pw = np.empty(len(edges) - 1)
    for k, (a, b) in enumerate(zip(edges[:-1], edges[1:])):
        u = 0.5 * (b - a) * x + 0.5 * (a + b)
        pw[k] = (bump(u) * (0.5 * (b - a) * w)).sum()
    cum = np.concatenate([[0.0], np.cumsum(pw)])
    k = np.clip(np.searchsorted(edges, t, side="right") - 1, 0, len(edges) - 2)
    a = edges[k]
    s = 0.5 * (t - a)[:, None] * x[None, :] + 0.5 * (t + a)[:, None]
    sw = 0.5 * (t - a)[:, None] * w[None, :]
    part = (bump(s) * sw).sum(axis=1)
    return (cum[k] + part) / I_b


_IB, _P0, _P1, _QBAR, _Q2 = ramp_constants()


# ---------------------------------------------------------------------------
# 2.  generic R(psi) for an arbitrary even psi on [-1/2, 1/2]
# ---------------------------------------------------------------------------
def R_generic(psi, breaks=None, m=40, lam=1.0):
    """
    (R, I2, Imom) with I2 = int psi^2 / (int psi)^2,
    Imom = int int |u-v| psi psi / (int psi)^2, R = I2 + Imom,
    and m_lambda = I2/lam + lam*Imom returned as the 4th entry.
    """
    if breaks is None:
        breaks = np.linspace(-0.5, 0.5, 41)
    u, wu, Psi, A = cumulative(psi, np.asarray(breaks, dtype=float), m)
    pv = psi(u)
    B = float((pv ** 2 * wu).sum())
    int_Psi2 = float((Psi ** 2 * wu).sum())
    C = A ** 2 - 2.0 * int_Psi2                       # the |u-v| double moment
    I2, Imom = B / A ** 2, C / A ** 2
    return I2 + Imom, I2, Imom, I2 / lam + lam * Imom


# ---------------------------------------------------------------------------
# 3.  the Gevrey flat-top family, closed-form reduction in w
# ---------------------------------------------------------------------------
def psi_gevrey(w):
    """psi_w(u) = varrho_B((1/2-|u|)/w)^2, flat 1 on |u| <= 1/2-w."""
    def f(u):
        a = np.abs(np.asarray(u, dtype=float))
        t = np.clip((0.5 - a) / w, 0.0, 1.0)
        out = np.ones_like(a)
        edge = t < 1.0
        if edge.any():
            out[edge] = rho_at(t[edge]) ** 2
        out[a > 0.5] = 0.0
        return out
    return f


def R_gevrey(w, P0=_P0, P1=_P1, Qbar=_QBAR, Q2=_Q2, lam=1.0):
    """
    Exact reduction of R for psi_w, using only the four universal ramp
    constants.  r := 1 - 2w is the flat fraction (w in (0, 1/2]).
    """
    r = 1.0 - 2.0 * w
    A = r + 2.0 * w * P0                                   # int psi
    B = r + 2.0 * w * P1                                   # int psi^2
    # int Psi^2 over the three pieces
    left = w ** 3 * Q2
    flat = ((w * P0 + r) ** 3 - (w * P0) ** 3) / 3.0
    right = w * (A ** 2 - 2.0 * A * w * Qbar + w ** 2 * Q2)
    int_Psi2 = left + flat + right
    C = A ** 2 - 2.0 * int_Psi2
    I2, Imom = B / A ** 2, C / A ** 2
    return I2 + Imom, I2, Imom, I2 / lam + lam * Imom


# ---------------------------------------------------------------------------
# 4.  reference values
# ---------------------------------------------------------------------------
def mt_constant():
    """R(psi_MT) = 1/2 + 2^{-1/2} cot(2^{-1/2}) at 30 digits (and its 1/c form)."""
    if not HAVE_MP:
        x = 1.0 / np.sqrt(2.0)
        return 0.5 + x * np.cos(x) / np.sin(x)
    mp.dps = 40
    x = 1 / msqrt(2)
    return mpf(0.5) + x * mcot(x)


def m_star(lam):
    """v1 (7.4): the lambda-generalised optimum 1/c*_lambda, theta = lam/sqrt2."""
    th = lam / np.sqrt(2.0)
    return (1.0 + th * np.tan(th)) / (np.sqrt(2.0) * np.tan(th))


# ---------------------------------------------------------------------------
# 5.  report
# ---------------------------------------------------------------------------
def main():
    print("=" * 78)
    print("v2 Lemma 5.6 window functional R(psi) on the Gevrey flat-top taper")
    print("=" * 78)

    # -- 5.0 ramp constants + convergence ----------------------------------
    print("\n[1] the ramp varrho_B: universal constants")
    print(f"    I_b   = {_IB:.12e}      (draft quotes 7.0299e-3)")
    print(f"    P0 = int_0^1 rho^2 = {_P0:.12f}")
    print(f"    P1 = int_0^1 rho^4 = {_P1:.12f}")
    print(f"    Qbar = int_0^1 Q   = {_QBAR:.12f}   (Q(t)=int_0^t rho^2)")
    print(f"    Q2   = int_0^1 Q^2 = {_Q2:.12f}")
    print("    identity check int_0^1 rho = 1/2 (rho(t)+rho(1-t)=1): ", end="")
    tt, wtt = gl_panels(RAMP_BREAKS, RAMP_M)
    print(f"{float((rho_at(tt)*wtt).sum()):.15f}")

    print("\n    convergence under panel/degree refinement:")
    for nb, mm in [(17, 16), (33, 24), (65, 32), (97, 40)]:
        c = ramp_constants(np.linspace(0, 1, nb), mm)
        print(f"      panels={nb-1:3d} m={mm:3d}  I_b={c[0]:.15e}  P0={c[1]:.15f}"
              f"  Q2={c[4]:.15f}")

    if HAVE_MP:
        mp.dps = 30
        ib = quad(lambda t: mexp(-1 / t - 1 / (1 - t)), [0, mpf(1) / 2, 1])
        print(f"    mpmath (30 dps) I_b = {mp.nstr(ib, 18)}")
        rho_mp = lambda t: quad(lambda s: mexp(-1 / s - 1 / (1 - s)), [0, t]) / ib
        p0 = quad(lambda t: rho_mp(t) ** 2, [0, mpf(1) / 2, 1])
        print(f"    mpmath (30 dps) P0  = {mp.nstr(p0, 18)}   "
              f"(numpy delta {abs(float(p0)-_P0):.2e})")

    # -- 5.1 self-tests ----------------------------------------------------
    print("\n[2] SELF-TESTS of the R machinery")
    flat = lambda u: np.ones_like(np.asarray(u, dtype=float))
    Rf, I2f, Imf, _ = R_generic(flat)
    print(f"    psi_0 = 1        R = {Rf:.15f}   target 4/3 = {4/3:.15f}"
          f"   err {abs(Rf-4/3):.2e}")
    print(f"                     int psi^2/(int psi)^2 = {I2f:.15f} (=1),"
          f"  |u-v| moment = {Imf:.15f} (=1/3)")

    mt = lambda u: np.cos(np.sqrt(2.0) * np.asarray(u, dtype=float))
    Rm, I2m, Imm, _ = R_generic(mt)
    tgt = float(mt_constant())
    print(f"    psi_MT = cos(√2 u)  R = {Rm:.15f}   target 1/2+2^-1/2 cot(2^-1/2)"
          f" = {tgt:.15f}   err {abs(Rm-tgt):.2e}")
    print(f"    -> optimal certificates: simple 2-R = {2-tgt:.7f},"
          f"  distinct (3-R)/2 = {(3-tgt)/2:.7f}")
    print(f"    (v1 (7.4) prints 1/c*_1 = 1.3274992..., 0.67250...;"
          f" exact value is {tgt:.7f} -> {2-tgt:.7f})")
    print(f"    v1 (7.4) closed form 1/c*_lambda at lambda=1: {m_star(1.0):.15f}")

    # -- 5.2 Gevrey family: closed form vs generic quadrature ---------------
    print("\n[3] CROSS-VALIDATION: closed-form R_gevrey(w) vs generic quadrature")
    print(f"    {'w':>8}  {'R (closed form)':>20}  {'R (generic quad)':>20}  {'diff':>10}")
    for w in [0.5, 0.3, 0.2, 0.1, 0.05, 0.02]:
        Rc = R_gevrey(w)[0]
        br = np.unique(np.concatenate([
            np.linspace(-0.5, -0.5 + w, 9), np.linspace(-0.5 + w, 0.5 - w, 9),
            np.linspace(0.5 - w, 0.5, 9)]))
        Rq = R_generic(psi_gevrey(w), breaks=br, m=32)[0]
        print(f"    {w:8.3f}  {Rc:20.14f}  {Rq:20.14f}  {abs(Rc-Rq):10.2e}")

    # -- 5.3 the sweep -----------------------------------------------------
    print("\n[4] SWEEP over the rescaled ramp width w in (0, 1/2]")
    print(f"    {'w':>10}  {'R(psi_w)':>18}  {'R - 4/3':>13}  "
          f"{'int psi^2/(int psi)^2':>21}  {'|u-v| moment':>14}")
    ws = [1e-4, 1e-3, 5e-3, 0.01, 0.02, 0.03, 0.05, 0.0625, 0.08, 0.1,
          0.125, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.45, 0.5]
    for w in ws:
        R, I2, Im, _ = R_gevrey(w)
        print(f"    {w:10.5f}  {R:18.14f}  {R-4/3:+13.4e}  {I2:21.14f}  {Im:14.10f}")

    # optimum over w
    grid = np.linspace(1e-6, 0.5, 20001)
    vals = np.array([R_gevrey(w)[0] for w in grid])
    i = int(np.argmin(vals))
    print(f"\n    minimum over the grid: w* = {grid[i]:.6f}, R = {vals[i]:.14f}")
    print(f"    monotone increasing in w? "
          f"{bool(np.all(np.diff(vals) > 0))}   R(0+) = {R_gevrey(1e-9)[0]:.14f}")
    # small-w slope, numerical vs the analytic first-order expansion
    #   int psi^2/(int psi)^2 = 1   + [4(1-P0) - 2(1-P1)] w + O(w^2)
    #   |u-v| moment/(int psi)^2 = 1/3 - (2/3)(1-P0) w      + O(w^2)
    #   R(psi_w) = 4/3 + kappa w + O(w^2),
    #        kappa = (10/3)(1-P0) - 2(1-P1)
    k_I2 = 4 * (1 - _P0) - 2 * (1 - _P1)
    k_Im = -(2.0 / 3.0) * (1 - _P0)
    kappa = (10.0 / 3.0) * (1 - _P0) - 2 * (1 - _P1)
    for h in [1e-3, 1e-4, 1e-5, 1e-6]:
        print(f"      slope dR/dw at 0 (h={h:.0e}): "
              f"{(R_gevrey(h)[0] - 4/3)/h:.10f}")
    print(f"    analytic first order:  kappa = (10/3)(1-P0) - 2(1-P1) = {kappa:.10f}")
    print(f"      d/dw [int psi^2/(int psi)^2] = {k_I2:.10f},"
          f"   d/dw [|u-v| moment] = {k_Im:.10f}")
    print(f"      1-P0 = {1-_P0:.12f}   1-P1 = {1-_P1:.12f}")

    # -- 5.4 the article's actual window -----------------------------------
    print("\n[5] OUR ARTICLE'S ACTUAL WINDOW: absolute ramp width w_abs = 1,")
    print("    support length L, so the rescaled width is w = 1/L.")
    print(f"    {'L':>8}  {'w = 1/L':>10}  {'R':>18}  {'R - 4/3':>12}  "
          f"{'2 - R':>10}  {'(3-R)/2':>10}")
    for L in [8, 10, 12.3, 16, 20, 30, 50, 100, 1000, 1e4, 1e6]:
        w = 1.0 / L
        R = R_gevrey(w)[0]
        print(f"    {L:8.1f}  {w:10.6f}  {R:18.14f}  {R-4/3:+12.3e}  "
              f"{2-R:10.6f}  {(3-R)/2:10.6f}")
    print("    (L = 12.3 is the illustrative endgame point q=1e6, eps0=1:")
    print("     l=log(qT/2pi)~19.9, lambda=1-1/loglog q~0.619, L=lambda*l.)")

    # -- 5.5 the lambda-parametrised reading -------------------------------
    print("\n[6] lambda-PARAMETRISED FORM (v1 (7.3)) -- what lem:diag actually uses")
    print("    m_lambda(psi) = (1/lambda) int psi^2/(int psi)^2 "
          "+ lambda * |u-v| moment/(int psi)^2")
    print("    flat window: m_lambda(psi_0) = 1/lambda + lambda/3  <-- the draft's value")
    print(f"    {'lambda':>8}  {'1/l + l/3':>14}  {'m_l(our psi, w=1/L, L=12.3)':>28}"
          f"  {'m_l(MT opt)':>13}  {'H=2-m':>9}  {'H*=2-m*':>9}")
    for lam in [0.6, 0.7, 0.8, 0.9, 0.95, 0.99, 1.0]:
        flatm = 1.0 / lam + lam / 3.0
        ourm = R_gevrey(1.0 / 12.3, lam=lam)[3]
        opt = m_star(lam)
        print(f"    {lam:8.2f}  {flatm:14.10f}  {ourm:28.10f}  {opt:13.10f}"
              f"  {2-flatm:9.6f}  {2-opt:9.6f}")

    # -- 5.6 the MT profile carried by our Gevrey ramp ----------------------
    print("\n[7] SHARPENING PROBE: MT profile mollified by our Gevrey ramp")
    print("    psi(u) = cos(√2 u) * varrho_B((1/2-|u|)/w)^2  (v1 Thm D's window)")
    print(f"    {'w = 1/L':>10}  {'R':>18}  {'R - R(psi_MT)':>16}  {'2 - R':>10}")
    for L in [12.3, 20, 50, 100, 1000]:
        w = 1.0 / L
        g = psi_gevrey(w)
        f = lambda u: np.cos(np.sqrt(2.0) * np.asarray(u, dtype=float)) * g(u)
        br = np.unique(np.concatenate([
            np.linspace(-0.5, -0.5 + w, 13), np.linspace(-0.5 + w, 0.5 - w, 13),
            np.linspace(0.5 - w, 0.5, 13)]))
        R = R_generic(f, breaks=br, m=32)[0]
        print(f"    {w:10.6f}  {R:18.14f}  {R-tgt:+16.3e}  {2-R:10.6f}")

    print("\n" + "=" * 78)
    print("VERDICT: see gevrey-window-functional.md")
    print("=" * 78)


if __name__ == "__main__":
    main()
