"""Shared definitions for the v2.4.3 constants audit (independent recomputation).

Everything is written from the tex's own definitions (Section 1, Appendices A
and D).  High-precision closed forms use mpmath; the quadrature layer is numpy
(composite Gauss-Legendre) so that the finite-L window functionals are cheap.
"""
import numpy as np
from mpmath import mp, mpf, exp, log, sqrt, quad, pi, cos, sin, cot, cosh

mp.dps = 40

# ---------------------------------------------------------------- constants

# I_b = int_0^1 h(t) h(1-t) dt with h(t) = e^{-1/t}
I_B_MP = quad(lambda t: exp(-1 / t) * exp(-1 / (1 - t)), [0, mpf(1) / 2, 1])
I_B = float(I_B_MP)
C_RHO_MP = 2 * exp(mpf(9) / 2) / I_B_MP
C_RHO = float(C_RHO_MP)
M0_MP = sqrt(cosh(mpf(4) / 5))
M0 = float(M0_MP)

# --------------------------------------------------------- Gauss-Legendre

_GL = {}
def gl(n):
    if n not in _GL:
        _GL[n] = np.polynomial.legendre.leggauss(n)
    return _GL[n]

def panels(edges, npanel, nnode):
    """Composite Gauss-Legendre nodes/weights over the union of [edges[i],edges[i+1]],
    each split into npanel sub-panels carrying nnode-point GL."""
    x, w = gl(nnode)
    xs, ws = [], []
    for a, b in zip(edges[:-1], edges[1:]):
        cuts = np.linspace(a, b, npanel + 1)
        for lo, hi in zip(cuts[:-1], cuts[1:]):
            mid, half = 0.5 * (lo + hi), 0.5 * (hi - lo)
            xs.append(mid + half * x)
            ws.append(half * w)
    return np.concatenate(xs), np.concatenate(ws)

# ------------------------------------------------------------------- ramp

_RB_X, _RB_W = gl(120)

def rho_B(x):
    """rho_B(x) = I_b^{-1} int_0^x h(t)h(1-t)dt, clipped to [0,1].  Vectorised."""
    x = np.asarray(x, dtype=float)
    scalar = (x.ndim == 0)
    x = np.atleast_1d(x).astype(float)
    out = np.empty_like(x)
    out[x <= 0] = 0.0
    out[x >= 1] = 1.0
    mid = (x > 0) & (x < 1)
    if mid.any():
        xm = x[mid][:, None]
        t = 0.5 * xm * (_RB_X[None, :] + 1.0)
        with np.errstate(divide='ignore', over='ignore'):
            f = np.exp(-1.0 / t - 1.0 / (1.0 - t))
        f = np.where(np.isfinite(f), f, 0.0)
        out[mid] = (0.5 * xm[:, 0]) * (f * _RB_W[None, :]).sum(axis=1) / I_B
    return float(out[0]) if scalar else out

# ------------------------------------------------- Section 1 parameters

def ell(logq, eps0):
    """l = log(qT/2pi), T = (log q)^{2+eps0}."""
    return logq + (2.0 + eps0) * np.log(logq) - np.log(2 * np.pi)

def lam(logq):
    """lambda(q) = 1 - 1/log log q."""
    return 1.0 - 1.0 / np.log(logq)

def T_of(logq, eps0):
    return logq ** (2.0 + eps0)

def D0(logq, eps0):
    la, l = lam(logq), ell(logq, eps0)
    return (3 * la / 8) ** 2 * (1 + eps0 / 4) ** 2 * l ** 2

def H(la):
    return 2.0 - 1.0 / la - la / 3.0

def m_flat(la):
    return 1.0 / la + la / 3.0

# ------------------------------------------------------- conditions A7/A8

def A7_log(logq, eps0, Csq=None):
    """log LHS of A7: C_rho^2 L D_0 log(qT) e^{-lambda eps0 l/8} <= 1."""
    if Csq is None:
        Csq = C_RHO ** 2
    la, l = lam(logq), ell(logq, eps0)
    L = la * l
    logqT = logq + (2.0 + eps0) * np.log(logq)
    return (np.log(Csq) + np.log(L) + np.log(D0(logq, eps0)) + np.log(logqT)
            - la * eps0 * l / 8.0)

def A8_gap(logq, eps0):
    """LHS - RHS of A8; the condition is < 0."""
    la, l, T = lam(logq), ell(logq, eps0), T_of(logq, eps0)
    lhs = (16 * np.pi * logq ** (-eps0) + 4 * D0(logq, eps0) / T + 4 * l / T
           + 4 * np.exp(-logq / 2))
    return lhs - H(la)

def roots_in(f, lo, hi, n=200000, tol=1e-13):
    """All sign-change roots of f on [lo,hi] (float), by scan + bisection."""
    xs = np.linspace(lo, hi, n + 1)
    vs = np.array([f(x) for x in xs]) if not _vectorisable(f, xs) else f(xs)
    out = []
    sgn = np.sign(vs)
    idx = np.where(sgn[:-1] * sgn[1:] < 0)[0]
    for i in idx:
        a, b = xs[i], xs[i + 1]
        fa = f(a)
        for _ in range(200):
            m = 0.5 * (a + b)
            fm = f(m)
            if fa * fm <= 0:
                b = m
            else:
                a, fa = m, fm
            if b - a < tol * max(1.0, abs(b)):
                break
        out.append(0.5 * (a + b))
    return out

def _vectorisable(f, xs):
    try:
        v = f(xs[:3])
        return hasattr(v, "__len__") and len(v) == 3
    except Exception:
        return False

def largest_root(f, lo, hi, n=200000):
    r = roots_in(f, lo, hi, n)
    return r[-1] if r else None

# ------------------------------------------- the profile moment functional

def m_lambda(vfun, la, edges=None, npanel=60, nnode=16):
    """m_lambda(v) = [int v^2 + la^2 iint |s-s'| v v'] / [la (int v)^2] on [-1/2,1/2].

    Uses F(s) = int |s-s'| v(s') ds' = 2 s V0(s) - 2 V1(s) + V1(1/2) - s V0(1/2),
    with V0, V1 the cumulative integrals of v and s v.  F is C^2, so the outer
    composite Gauss-Legendre is spectrally accurate.
    """
    if edges is None:
        edges = [-0.5, 0.0, 0.5]
    xg, wg = gl(nnode)
    cuts = []
    for a, b in zip(edges[:-1], edges[1:]):
        cuts.append(np.linspace(a, b, npanel + 1)[:-1])
    cuts = np.concatenate(cuts + [np.array([edges[-1]])])
    lo, hi = cuts[:-1], cuts[1:]
    mid, half = 0.5 * (lo + hi), 0.5 * (hi - lo)
    S = mid[:, None] + half[:, None] * xg[None, :]        # (P, n) nodes
    W = half[:, None] * wg[None, :]                       # (P, n) weights
    V = vfun(S.ravel()).reshape(S.shape)

    panel_V0 = (V * W).sum(axis=1)
    panel_V1 = (S * V * W).sum(axis=1)
    cumV0 = np.concatenate([[0.0], np.cumsum(panel_V0)])   # at panel edges
    cumV1 = np.concatenate([[0.0], np.cumsum(panel_V1)])

    # partial cumulatives inside each panel, up to each node
    sub_x, sub_w = gl(nnode)
    P, n = S.shape
    V0 = np.empty_like(S); V1 = np.empty_like(S)
    for j in range(n):
        a = lo[:, None]                                   # (P,1)
        b = S[:, j][:, None]
        m2, h2 = 0.5 * (a + b), 0.5 * (b - a)
        t = m2 + h2 * sub_x[None, :]
        vt = vfun(t.ravel()).reshape(t.shape)
        V0[:, j] = cumV0[:-1] + (h2 * (vt * sub_w[None, :])).sum(axis=1)
        V1[:, j] = cumV1[:-1] + (h2 * (t * vt * sub_w[None, :])).sum(axis=1)

    tot0, tot1 = cumV0[-1], cumV1[-1]
    F = 2 * S * V0 - 2 * V1 + tot1 - S * tot0
    I1 = tot0
    I2 = (V ** 2 * W).sum()
    I3 = (V * F * W).sum()
    return (I2 + la ** 2 * I3) / (la * I1 ** 2)

def m_star(la):
    """m*(lambda) = (cot theta + theta)/sqrt2, theta = lambda/sqrt2 (mpmath)."""
    th = mpf(la) / sqrt(2)
    return (cot(th) + th) / sqrt(2)
