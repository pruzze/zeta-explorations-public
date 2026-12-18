#!/usr/bin/env python3
"""Appendix C: the hybrid large sieve constants."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from mpmath import mp, mpf, pi, sin, exp, log, euler, findroot, sqrt
mp.dps = 30

def f1(u):   # coefficient of K^2 T_0
    u = mpf(u); return pi*u/sin(u)**2
def f2(u):   # coefficient of X, dyadic support (X,2X]
    u = mpf(u); return 2*pi*u*(exp(2*u)-1)/sin(u)**2
def f2N(u):  # coefficient of N, support [1,N]
    u = mpf(u); return pi*u*(exp(2*u)-1)/sin(u)**2

print("=" * 96)
print("Appendix C — Theorem HLS constants")
print("=" * 96)
u0 = mpf(1)/5
print(f"  h = 1/(5T_0), i.e. hT_0 = 1/5:")
print(f"    K^2 T_0 coefficient  pi*(1/5)/sin^2(1/5) = {float(f1(u0)):.6f}    printed 15.9191")
print(f"    X coefficient  2pi(1/5)(e^{{2/5}}-1)/sin^2(1/5) = {float(f2(u0)):.6f}   printed 15.6589")
print(f"    both < 16 ? {'YES' if max(float(f1(u0)), float(f2(u0))) < 16 else 'NO'}")
print(f"    monotonicity input: T_0(e^{{2/(5T_0)}}-1) <= e^{{2/5}}-1 for T_0>=1 : "
      f"{'OK' if all(float(t*(exp(mpf(2)/(5*t))-1)) <= float(exp(mpf(2)/5)-1)+1e-15 for t in [1,1.5,2,5,10,100]) else 'FAILS'}")
print()
# the optimum: minimise max(f1, f2); they cross when 1 = 2(e^{2u}-1), i.e. e^{2u}=3/2
ux = log(mpf(3)/2)/2
print(f"  optimum of the method: f1 = f2  <=>  e^{{2u}} = 3/2  <=>  u = log(3/2)/2 = "
      f"{float(ux):.7f}    printed hT_0 ~ 0.202733")
print(f"    common value = {float(f1(ux)):.6f} (f1), {float(f2(ux)):.6f} (f2)    printed 15.7103")
# confirm it really is the min of the max
grid = [mpf(i)/2000 for i in range(1, 1400)]
vals = [(max(float(f1(u)), float(f2(u))), float(u)) for u in grid]
best = min(vals)
print(f"    numerical min of max(f1,f2) over u in (0,0.7]: {best[0]:.6f} at u = {best[1]:.6f}")
print()
print(f"  remark (ii), support [1,N]:  N coefficient at u=1/5 = {float(f2N(u0)):.6f}"
      f"   printed 7.829 (< 8, so 16*(N/2) suffices)")
print()
print("  remark (iv): with N + delta^{-1} in place of N - 1 + delta^{-1}")
print("    the extra +1 is charged to the K^2 term, so the requirement is")
print("    f1(1/5) * (1 + 1/K^2) <= 16 :")
c = f1(u0)
Kmin = float((c/(16-c))**mpf('0.5'))
print(f"      K^2 >= f1/(16-f1) = {float(c/(16-c)):.4f}  ->  K >= {Kmin:.4f}")
for K in (12, 13, 14, 15, 16):
    v = float(c*(1+1/mpf(K)**2))
    print(f"      K = {K:2d}: {v:.6f}  {'<= 16 OK' if v <= 16 else '> 16 FAILS'}")
print("    printed: 'with the weaker N + delta^{-1} the bound fails for K <= 14'")
print()
print(f"  C_0 = e^gamma = {float(exp(euler)):.8f}   printed '<= 2'")
print()
print("  instantiation: K_1 = 2 kappa, T_0 = 2T -> K_1^2 T_0 = 8 kappa^2 T ;")
print("    16*(8 kappa^2 T + X) = 128 kappa^2 T + 16 X   [symbolic: exact]")
print("    weighted block: (C_0 loglog4kappa/kappa)(128 kappa^2 T + 16X) = "
      "C_0 loglog4kappa (128 kappa T + 16X/kappa)   [exact]")
print("    dyadic sum of 128 kappa T over kappa = kappa_+,2kappa_+,...,K is < 256 K T ; "
      "sum of 16X/kappa is < 32X/kappa_+   [geometric, exact]")
