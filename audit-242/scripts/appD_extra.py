#!/usr/bin/env python3
"""Appendix D addenda: Richardson extrapolation of the O(1/L) rate constants,
the A7 threshold shift under the variant, and the ceiling gaps."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from common import *
from mpmath import mp, mpf, sqrt, cot, log

L10 = np.log(10.0)
print("=" * 96)
print("Richardson extrapolation of (m(L) - limit)*L")
print("=" * 96)
def v_MT(lamv, L):
    def v(s):
        s = np.abs(np.asarray(s, dtype=float)); out = np.zeros_like(s)
        inr = s < 0.5; out[inr] = np.cos(np.sqrt(2)*lamv*s[inr])
        rho = np.ones_like(s); r = (s > 0.5-1.0/L) & (s < 0.5)
        rho[r] = rho_B((0.5-s[r])*L); rho[s >= 0.5] = 0.0
        return out*rho**2
    return v
def v_flat(lamv, L):
    def v(s):
        s = np.abs(np.asarray(s, dtype=float)); out = np.zeros_like(s)
        out[s <= 0.5-1.0/L] = 1.0
        r = (s > 0.5-1.0/L) & (s < 0.5); out[r] = rho_B((0.5-s[r])*L)**2
        return out
    return v
for label, mk, lamv, lim, printed in (
        ("MT   lambda=1  ", v_MT, 1.0, float(m_star(1)), "0.704570"),
        ("MT   lambda=0.9", v_MT, 0.9, float(m_star(mpf('0.9'))), "0.847935"),
        ("flat lambda=1  ", v_flat, 1.0, 4/3, "0.6429136")):
    cs = []
    for L in (800.0, 1600.0, 3200.0, 6400.0):
        v = mk(lamv, L); e = [-0.5, -0.5+1.0/L, 0.5-1.0/L, 0.5]
        cs.append((m_lambda(v, lamv, edges=e, npanel=100, nnode=20) - lim)*L)
    r1 = [2*cs[i+1]-cs[i] for i in range(len(cs)-1)]
    r2 = [(4*r1[i+1]-r1[i])/3 for i in range(len(r1)-1)]
    print(f"  {label}  raw {['%.6f'%c for c in cs]}")
    print(f"                  Richardson-1 {['%.7f'%c for c in r1]}   Richardson-2 "
          f"{['%.7f'%c for c in r2]}   printed {printed}")

print()
print("=" * 96)
print("A7 threshold shift under the Montgomery-Taylor variant")
print("=" * 96)
kMT = 1.0487213024
for label, Csq in (("C_rho^2 (flat)", C_RHO**2),
                   ("printed 7.24e8", 7.24e8),
                   ("exact kMT^2 C_rho^2", kMT**2*C_RHO**2)):
    line = f"  {label:22s}"
    for e0 in (1.0, 2.0):
        r = largest_root(lambda x: A7_log(x*L10, e0, Csq), 0.8, 4000.0, 600000)
        line += f"   eps0={e0}: 10^{r:.5f}"
    print(line)
print("  printed: 10^169.45 -> 10^169.88 (eps0=1) ;  10^77.14 -> 10^77.35 (eps0=2)")
print(f"  printed shift formula: Delta l = 16 log kappa_MT/(lambda eps0), "
      f"Delta log10 q ~ 0.43/eps0")
for e0 in (1.0, 2.0):
    r0 = largest_root(lambda x: A7_log(x*L10, e0), 0.8, 4000.0, 600000)
    la = lam(r0*L10)
    print(f"    eps0={e0}: at the flat root lambda = {la:.5f}, "
          f"16 log(kMT)/(lambda eps0 ln10) = {16*np.log(kMT)/(la*e0*L10):.4f}")

print()
print("=" * 96)
print("Ceiling gaps (Remark, D.5)")
print("=" * 96)
ceil = 0.6819
ms1 = float(m_star(1))
print(f"  ceiling - 2/3          = {ceil - 2/3:.7f}    printed 0.0152")
print(f"  ceiling - H*(1)        = {ceil - (2-ms1):.7f}    printed 0.0094")
print(f"  H*(1) - 2/3            = {(2-ms1) - 2/3:.7f}    printed 0.0058")
print(f"  0.0152 - 0.0058        = {0.0152-0.0058:.4f}")
