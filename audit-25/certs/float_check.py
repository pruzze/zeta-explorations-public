"""Floating-point cross-check of C3 from the ORIGINAL definition
a(L, lam) = int_{-1/2}^{1/2} cos(sqrt2 lam s) rho(L(1/2 - |s|))^2 ds  (not rigorous; independent of the reduction)."""
import numpy as np
from scipy import integrate
g = lambda t: np.exp(-1/t - 1/(1-t)) if 0 < t < 1 else 0.0
Ib = integrate.quad(g, 0, 1, epsabs=0, epsrel=1e-13, limit=200)[0]
def rho(x):
    if x <= 0: return 0.0
    if x >= 1: return 1.0
    return integrate.quad(g, 0, x, epsabs=0, epsrel=1e-13, limit=200)[0] / Ib
def a(L, lam=1.0):
    f = lambda s: np.cos(np.sqrt(2)*lam*s) * rho(L*(0.5-abs(s)))**2
    pts = [-0.5+1/L, 0.5-1/L] if L > 2 else None
    return integrate.quad(f, -0.5, 0.5, points=pts, epsabs=0, epsrel=1e-12, limit=400)[0]
print("I_b", repr(Ib)); print("a(6,1)", repr(a(6))); print("a(2.3745,1)", repr(a(2.3745)))
