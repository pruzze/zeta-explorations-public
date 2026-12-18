#!/usr/bin/env python3
"""Sections 3 and 4: tail-lemma constants, Corollary 3.5 bookkeeping,
the Lemma 4.3 identity, and the (G3)(b) digamma constants."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from common import *
from mpmath import mp, mpf, mpc, exp, log, sqrt, pi, digamma, euler, findroot, log10, re as mre

mp.dps = 40

print("=" * 96)
print("SECTION 3 — Lemma 'tail' Step 3 and Corollary 'tail'")
print("=" * 96)
print(f"  4 e^(2/3)  = {float(4*exp(mpf(2)/3)):.8f}    printed '<= 4e^(2/3)', then used as <= 8")
print(f"  (1+1/D)^2 e^(c_rho sqrt w) at D=1,w=1,c_rho=2/3 = {float(4*exp(mpf(2)/3)):.8f}  (<= 8 ? "
      f"{'YES' if float(4*exp(mpf(2)/3)) <= 8 else 'NO'})")
print()
print("  exponent bookkeeping of Corollary 3.5 (cor:tail):")
print("    2 c_rho sqrt(D_0) with D_0=(3L/8)^2(1+e0/4)^2 l^2, c_rho=2/3:")
print("      (4/3)*(3 lam/8)*(1+e0/4)*l = (lam/2)(1+e0/4) l   -> combined with X^{1/2}=e^{lam l/2}")
print("      gives exp(lam l/2 - (lam l/2)(1+e0/4)) = e^{-lam e0 l/8}   [symbolic identity: EXACT]")
print(f"    lambda >= 8/9  <=>  loglog q >= 9  <=>  q >= e^(e^9);  log10 = "
      f"{float(exp(mpf(9))/log(10)):.4f}    printed ~10^3519")
print(f"    lambda >= 1/2  <=>  q >= e^(e^2) = {float(exp(exp(mpf(2)))):.4f}    printed > 1617")
print(f"    lambda/8 >= 1/9 needs lambda >= 8/9 ; lambda/8 >= 1/16 needs lambda >= 1/2  [exact]")
print(f"    crude Gevrey exponent 2/sqrt(18) = {float(2/sqrt(mpf(18))):.10f}    printed 0.4714")

print()
print("=" * 96)
print("SECTION 4 — Lemma 'diag': the m(lambda_1) - m(lambda) identity")
print("=" * 96)
print("  identity  m(l1) - m(l) = ((2log2-1)/L)(1 - lam*l1/3),  l1 = L/ell_1, ell_1 = l + 2log2 - 1")
print("  symbolic check at assorted (lam, l):")
c = 2*log(mpf(2)) - 1
for la_, l_ in [(mpf('0.9'), mpf(50)), (mpf('0.78'), mpf(112)), (mpf('0.5'), mpf(20))]:
    L_ = la_*l_; e1 = l_ + c; l1 = L_/e1
    lhs = (1/l1 + l1/3) - (1/la_ + la_/3)
    rhs = (c/L_)*(1 - la_*l1/3)
    print(f"    lam={float(la_):.3f} l={float(l_):6.1f} :  lhs-rhs = {float(lhs-rhs):.3e}")
print()
print("  value at log q = 100, for each eps0 (l = log q + (2+e0)loglog q - log 2pi):")
lq = mpf(100)
LL = log(lq)
la = 1 - 1/LL
for e0 in ['0', '0.5', '1', '2']:
    l_ = lq + (2+mpf(e0))*LL - log(2*pi)
    L_ = la*l_; e1 = l_ + c; l1 = L_/e1
    d = (c/L_)*(1 - la*l1/3)
    print(f"    eps0={e0:<4}  l={float(l_):9.4f}  L={float(L_):9.4f}  lam1={float(l1):.6f}  "
          f"m(l1)-m(l) = {float(d):.5e}   ratio (1/loglog q)/d = {float((1/LL)/d):.1f}")
print(f"    printed: 3.7e-3, against 1/loglog q = {float(1/LL):.5f} (printed 0.217), factor ~60")
print(f"    [variant: with L = lambda * log q (l replaced by log q): "
      f"{float((c/(la*lq))*(1-la*(la*lq/(lq+c))/3)):.5e}]")

print()
print("=" * 96)
print("SECTION 4 / (G3)(b) — the digamma constant")
print("=" * 96)
def dev(tau, kappa):
    """(1/2pi) [ Re psi(1/4 + kappa/2 + i tau/2) - log(|tau|/2) ]."""
    tau = mpf(tau)
    z = mpf(1)/4 + mpf(kappa)/2 + mpc(0, 1)*tau/2
    return (mre(digamma(z)) - log(abs(tau)/2))/(2*pi)
for kappa in (0, 1):
    # sup over |tau| >= 1 of tau^2 * |dev|
    best, bt = None, None
    for i in range(0, 4001):
        t = 1 + mpf(i)*mpf(50)/4000
        v = abs(dev(t, kappa))*t**2
        if best is None or v > best:
            best, bt = v, t
    print(f"  kappa={kappa}:  sup_{{|tau|>=1}} tau^2 |dev| = {float(best):.8f}  at tau = {float(bt):.4f}")
    print(f"           value at tau = 1: {float(abs(dev(1,kappa))):.8f}"
          f"   (signed: {float(dev(1,kappa)):.8f})")
print(f"  printed bound: 0.02980 tau^{{-2}} for |tau|>=1, sup at tau=1, kappa=0")
print(f"  asymptote: -1/(48 pi) = {float(-1/(48*pi)):.10f}")
for kappa in (0, 1):
    for t in (100, 1000, 10000):
        print(f"    kappa={kappa} tau={t:6d}:  tau^2 * dev = {float(dev(t,kappa)*mpf(t)**2):.10f}")
print(f"  psi(1/4) = -gamma - 3log2 - pi/2 = {float(-euler - 3*log(2) - pi/2):.8f}   "
      f"printed > -4.23 ;  mpmath digamma(1/4) = {float(digamma(mpf(1)/4)):.8f}")
print(f"  explicit form '<= tau^{{-2}}' used in B.3 Step 6: 0.02980 <= 1 ? YES")
