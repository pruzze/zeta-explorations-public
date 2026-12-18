#!/usr/bin/env python3
"""A.3 measured decay, recomputed independently on the ARTICLE's ramp rho_B.

J(beta) = int_0^1 rho_B'(y) e^{-i beta y} dy = I_b^{-1} int_0^1 h(y)h(1-y)e^{-i beta y} dy.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from common import I_B, gl

# high-order composite Gauss-Legendre on [0,1]
xg, wg = gl(40)
NP = 4000
cuts = np.linspace(0.0, 1.0, NP + 1)
lo, hi = cuts[:-1], cuts[1:]
mid, half = 0.5*(lo+hi), 0.5*(hi-lo)
S = (mid[:, None] + half[:, None]*xg[None, :]).ravel()
W = (half[:, None]*wg[None, :]).ravel()
with np.errstate(divide='ignore', over='ignore'):
    G = np.exp(-1.0/S - 1.0/(1.0 - S))
G = np.where(np.isfinite(G), G, 0.0) / I_B
print(f"  check int rho_B' = {(G*W).sum():.12f}   (should be 1)")

def J(beta):
    beta = np.atleast_1d(np.asarray(beta, dtype=float))
    ph = np.exp(-1j*beta[:, None]*S[None, :])
    return np.abs((G*W)[None, :] @ ph.T).ravel() if False else np.abs((ph*(G*W)[None, :]).sum(axis=1))

betas = np.arange(5.0, 400.01, 0.5)
vals = J(betas)
loc = [i for i in range(1, len(betas)-1) if vals[i] >= vals[i-1] and vals[i] >= vals[i+1]]
er, ev = betas[loc], vals[loc]
print(f"  {len(er)} local maxima of |J| on beta in [5,400]")
for blo, bhi in ((20, 400), (20, 200), (50, 400), (100, 400)):
    s = (er >= blo) & (er <= bhi) & (ev > 1e-300)
    A = np.vstack([np.ones(s.sum()), np.sqrt(er[s])]).T
    c, *_ = np.linalg.lstsq(A, np.log(ev[s]), rcond=None)
    pred = A @ c
    y = np.log(ev[s])
    r2 = 1 - ((y-pred)**2).sum()/((y-y.mean())**2).sum()
    print(f"    fit on beta in [{blo},{bhi}] (n={s.sum():3d}): "
          f"log|J| = {c[0]:.4f} - {-c[1]:.4f} sqrt(beta)   R^2 = {r2:.5f}")
# all points (not only maxima), as the repo script does
s = betas >= 20
A = np.vstack([np.ones(s.sum()), np.sqrt(betas[s])]).T
c, *_ = np.linalg.lstsq(A, np.log(np.maximum(vals[s], 1e-300)), rcond=None)
print(f"    fit on ALL sampled beta >= 20:  log|J| = {c[0]:.4f} - {-c[1]:.4f} sqrt(beta)")
print(f"  printed: e^(2.85 - 1.444 sqrt(beta)), R^2 = 0.995;  1.444/(2/3) = {1.444/(2/3):.4f}")
