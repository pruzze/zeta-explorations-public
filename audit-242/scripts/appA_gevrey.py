#!/usr/bin/env python3
"""Appendix A: the Cauchy envelope chain, the exact P_k recursion margin,
and (optionally) the measured transform decay of the Gevrey flat top."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from common import *
from mpmath import mp, mpf, exp, log, sqrt, factorial, findroot
import sympy as sp

mp.dps = 60

print("=" * 96)
print("A.1 — the Cauchy chain")
print("=" * 96)
print("  claim: k!(9k)^k e^{-k} <= (k!)^2 9^k  via  k^k <= e^k k!")
bad = [k for k in range(1, 60)
       if not (factorial(k)*(9*k)**k*exp(-mpf(k)) <= (factorial(k))**2*mpf(9)**k)]
print(f"    k^k <= e^k k! for k=1..200 : {'OK' if all(mpf(k)**k <= exp(mpf(k))*factorial(k) for k in range(1,201)) else 'FAILS'}")
print(f"    chain holds for k=1..59 : {'OK (no failures)' if not bad else bad}")
print("  disc bound: max of |h| on |z-t|=t/2 is e^{-2/(3t)} (at z=3t/2); the crude")
print("    Re(1/z) >= (t/2)/(3t/2)^2 = 2/(9t) gives e^{-2/(9t)}.  Check Re(1/z) minimum")
print("    on the circle z = t + (t/2)e^{i a}:  min Re(1/z) = ?")
import mpmath
mn = min(float(mpmath.re(1/(mpf(1) + mpf('0.5')*mpmath.expjpi(2*mpf(i)/2000)))) for i in range(2000))
print(f"    numerically at t=1: min Re(1/z) = {mn:.8f} ; 2/9 = {2/9:.8f}  "
      f"({'crude bound valid' if mn >= 2/9 - 1e-12 else 'CRUDE BOUND FAILS'})")
print(f"    true max |h| on the circle at t=1: e^(-2/3) = {float(exp(-mpf(2)/3)):.8f}")
print(f"    maximiser of t -> (2/t)^k e^{{-2/(9t)}} is t = 2/(9k); value k!(9k)^k e^{{-k}}: exact")

print()
print("=" * 96)
print("A.1 margin: the exact P_k recursion for h^{(k)}, h(t)=e^{-1/t}")
print("=" * 96)
u = sp.symbols('u', positive=True)
P = sp.Integer(1)
print(f"  {'k':>3s} {'||h^(k)||_inf on (0,1)':>24s} {'(k!)^2 9^k':>26s} {'margin':>12s}")
rows = []
for k in range(1, 21):
    P = sp.expand(u**2*(P - sp.diff(P, u)))
    f = sp.lambdify(u, P, 'mpmath')
    # sup over u > 1 of |P_k(u)| e^{-u}   (t in (0,1) <=> u = 1/t in (1,oo))
    g = lambda x: abs(f(x))*float(np.exp(-x)) if x > 0 else 0.0
    xs = np.linspace(1.0, 40.0 + 3.0*k, 400000)
    vals = np.array([abs(complex(f(float(x))).real)*np.exp(-x) for x in xs])
    sup = vals.max(); at = xs[vals.argmax()]
    bound = float(sp.factorial(k)**2 * 9**k)
    rows.append((k, sup, bound, bound/sup, at))
    print(f"  {k:3d} {sup:24.10g} {bound:26.10g} {bound/sup:12.4f}   (sup at u={at:.3f})")
print(f"\n  printed: 'the final bound holds with margin >= 16x for k <= 16'")
m16 = min(r[3] for r in rows[:16])
print(f"  min margin over k=1..16 : {m16:.4f}   (over k=1..20: {min(r[3] for r in rows):.4f})")

print()
print("=" * 96)
print("A.3 — measured transform decay of the Gevrey flat top (L=40, w=1)")
print("=" * 96)
L, w = 40.0, 1.0
# phi(u) = 1 on |u| <= L/2 - w, rho_B((L/2-|u|)/w) on the ramp, 0 beyond.
def phi(u):
    a = np.abs(np.asarray(u, dtype=float))
    out = np.zeros_like(a)
    out[a <= L/2 - w] = 1.0
    rmp = (a > L/2 - w) & (a < L/2)
    out[rmp] = rho_B((L/2 - a[rmp])/w)
    return out
# phihat(r) = 2 int_0^{L/2} phi(u) cos(r u) du.  Flat part is exact; ramp by GL.
xg, wg = gl(60)
NP = 400
cuts = np.linspace(L/2 - w, L/2, NP + 1)
lo, hi = cuts[:-1], cuts[1:]
mid, half = 0.5*(lo+hi), 0.5*(hi-lo)
S = mid[:, None] + half[:, None]*xg[None, :]
W = half[:, None]*wg[None, :]
PH = phi(S.ravel()).reshape(S.shape)
def phihat(r):
    r = np.atleast_1d(np.asarray(r, dtype=float))
    flat = np.where(r == 0, 2*(L/2 - w), 2*np.sin(r*(L/2 - w))/np.where(r == 0, 1, r))
    ramp = 2*np.einsum('pn,pn,rpn->r', PH, W, np.cos(r[:, None, None]*S[None]))
    return flat + ramp
rs = np.arange(1.0, 400.01, 0.25)
vals = np.abs(phihat(rs))
# envelope: local maxima of |phihat|
loc = [i for i in range(1, len(rs)-1) if vals[i] >= vals[i-1] and vals[i] >= vals[i+1]]
env_r = rs[loc]; env_v = vals[loc]
sel = (env_r >= 20) & (env_v > 0)
A = np.vstack([np.ones(sel.sum()), np.sqrt(env_r[sel])]).T
coef, res, *_ = np.linalg.lstsq(A, np.log(env_v[sel]), rcond=None)
pred = A @ coef
ss_res = ((np.log(env_v[sel]) - pred)**2).sum()
ss_tot = ((np.log(env_v[sel]) - np.log(env_v[sel]).mean())**2).sum()
print(f"  envelope fit log|phihat(r)| = a - b sqrt(r) over local maxima, 20 <= r <= 400:")
print(f"    a = {coef[0]:.4f}   b = {coef[1]:.4f}   R^2 = {1 - ss_res/ss_tot:.5f}   "
      f"(n = {sel.sum()} maxima)")
for rlo in (50, 100, 200):
    s2 = (env_r >= rlo) & (env_v > 0)
    A2 = np.vstack([np.ones(s2.sum()), np.sqrt(env_r[s2])]).T
    c2, *_ = np.linalg.lstsq(A2, np.log(env_v[s2]), rcond=None)
    print(f"    restricted to r >= {rlo:3d}:  a = {c2[0]:.4f}  b = {c2[1]:.4f}")
print(f"  printed measured fit: e^(2.85 - 1.444 sqrt(beta)), R^2 = 0.995")
print(f"  ratio b / (2/3) = {coef[1]/(2/3):.4f}   printed 'conservative by a factor ~2.2'")
print(f"  1.444/(2/3) = {1.444/(2/3):.4f}")
