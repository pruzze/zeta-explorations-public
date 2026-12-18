#!/usr/bin/env python3
"""High-precision checks on the borderline constants."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from common import *
from mpmath import mp, mpf, mpc, digamma, log, pi, exp, findroot, re as mre, sqrt
mp.dps = 50

print("=" * 96)
print("(G3)(b) — the digamma constant to 20 digits")
print("=" * 96)
def dev(tau, kappa):
    tau = mpf(tau)
    z = mpf(1)/4 + mpf(kappa)/2 + mpc(0, 1)*tau/2
    return (mre(digamma(z)) - log(abs(tau)/2))/(2*pi)
for kappa in (0, 1):
    v = dev(1, kappa)
    print(f"  kappa={kappa}, tau=1:  value = {mp.nstr(v, 20)}   |value| = {mp.nstr(abs(v), 20)}")
v0 = abs(dev(1, 0))
print(f"  printed bound 0.02980 ;  exact sup = {mp.nstr(v0, 12)}")
print(f"  is 0.02980 an upper bound?  {'YES' if v0 <= mpf('0.02980') else 'NO -- exceeded by ' + mp.nstr(v0 - mpf('0.02980'), 6)}")
print(f"  smallest 5-dp constant that IS an upper bound: 0.0{int(mp.ceil(v0*10**5))}e-5 = "
      f"{float(mp.ceil(v0*10**5)/10**5):.5f}")
# monotonicity of tau^2|dev| on [1, inf)
prev = None; mono = True
for i in range(0, 601):
    t = 1 + mpf(i)/4
    val = abs(dev(t, 0))*t**2
    if prev is not None and val > prev + mpf('1e-30'): mono = False
    prev = val
print(f"  tau^2|dev| (kappa=0) decreasing on [1,151]: {mono};  limit -1/(48 pi) = "
      f"{mp.nstr(-1/(48*pi), 12)}")

print()
print("=" * 96)
print("H(lambda(q)) = 0.6044 threshold to more digits")
print("=" * 96)
LL = findroot(lambda x: 2 - 1/(1 - 1/x) - (1 - 1/x)/3 - mpf('0.6044'), mpf('12.1'))
print(f"  loglog q = {mp.nstr(LL, 15)}   log10 q = {mp.nstr(exp(LL)/log(10), 15)}"
      f"    printed 12.15 / 81904.13")
LL2 = findroot(lambda x: 2 - 1/(1 - 1/x) - (1 - 1/x)/3 - (mpf(2)/3 - mpf('0.01')), mpf('68.1'))
print(f"  loglog q = {mp.nstr(LL2, 15)}   log10 q = {mp.nstr(exp(LL2)/log(10), 12)}"
      f"    printed 68.16 / 1.7276e29")
LL3 = findroot(lambda x: 2 - 1/(1 - 1/x) - (1 - 1/x)/3 - mpf('0.5'), mpf('5.37'))
print(f"  loglog q = {mp.nstr(LL3, 12)}   log10 q = {mp.nstr(exp(LL3)/log(10), 12)}"
      f"    printed 5.37 / 93.5   <-- 10^93.5 is a round-DOWN (10^93.53 needed)")

print()
print("=" * 96)
print("Part II certificate closed form")
print("=" * 96)
import sympy as sp
lam_s, b = sp.symbols('lam beta', positive=True)
integ = sp.integrate((lam_s-b)*b, (b, 0, 1)) + sp.integrate((lam_s-b)*1, (b, 1, lam_s))
mF = sp.simplify(1/lam_s + 2/lam_s**2*integ)
H2 = sp.simplify(2 - mF)
print(f"  m_F(lambda) = {sp.simplify(mF)}      H_2 = 2 - m_F = {H2}")
print(f"  H_2(1) = {H2.subs(lam_s,1)} ,  H_2(2) = {H2.subs(lam_s,2)}    printed 2/3 and 11/12")

print()
print("=" * 96)
print("16 pi off-diagonal rate — symbolic")
print("=" * 96)
print("  (log qX)^3 -> (2 log q)^3 = 8 (log q)^3 ; avgN ~ Tl/2pi ;")
print("  rate = 2pi * 8 (log q)^3 / (T l) with T = (log q)^{2+e0}, l ~ log q")
print("       = 16 pi (log q)^{-e0}     [exact]")
