#!/usr/bin/env python3
"""Appendix D: the Montgomery-Taylor variant constants."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from common import *
from mpmath import (mp, mpf, exp, log, sqrt, pi, cos, sin, cot, cosh, sinh,
                    findroot, log10)
mp.dps = 40

L10 = float(log(10))
print("=" * 96)
print("D.1 / D.2 — the profile and its Cauchy envelope")
print("=" * 96)
print(f"  1/sqrt2 = {float(1/sqrt(2)):.8f}                     printed 0.70710")
print(f"  cos(1/sqrt2) = {float(cos(1/sqrt(2))):.9f}            printed 0.760244")
print(f"  pi/2 - 1/sqrt2 = {float(pi/2 - 1/sqrt(2)):.9f}        printed 0.863690 (> 4/5)")
print(f"  M_0 = cosh(4/5)^(1/2) = {float(M0_MP):.10f}           printed 1.1564752")
print(f"  |cos z|^2 <= 1 + sinh^2(4/5) = cosh^2(4/5) : symbolic identity, exact")
A_over_L = 5*sqrt(2)/4
print(f"  A = 5 sqrt2 lambda/(4L) <= {float(A_over_L):.7f}/L    printed 1.767767/L")
print(f"  A/9 at L=6, lambda=1: {float(A_over_L/(9*6)):.8f}     printed 0.0327364 (and 0.0328)")

print()
print("=" * 96)
print("D.3 — kappa_ramp, Xi_1, kappa_MT")
print("=" * 96)
Lmin = mpf(6); lam1 = mpf(1)
A = 5*sqrt(2)*lam1/(4*Lmin)
A9 = A/9
kramp = 1 + M0_MP*A9/(1-A9) + M0_MP*I_B_MP*A
print(f"  A = {float(A):.10f} , A/9 = {float(A9):.10f}")
print(f"  kappa_ramp = 1 + M0(A/9)/(1-A/9) + M0 I_b A = {float(kramp):.10f}   printed 1.041536")
Xi1 = M0_MP*I_B_MP*(5*sqrt(2)*lam1/4)/(2*kramp)
print(f"  Xi_1 = M0 I_b (5 sqrt2 lambda/4)/(2 kappa_ramp) = {float(Xi1):.10g}   printed 6.90e-3")
kMT = kramp*(1+Xi1)
print(f"  kappa_MT = kappa_ramp (1 + Xi_1) = {float(kMT):.10f}              printed 1.048722 (< 1.05)")
print(f"  Xi_{{n+1}}/Xi_n = A/(9n) <= A/9 = {float(A9):.6f}                   printed <= 0.033")

print()
print("=" * 96)
print("D.4 — C_rho^MT")
print("=" * 96)
CMT = kMT*C_RHO_MP
print(f"  C_rho          = {float(C_RHO_MP):.6f}      printed <= 2.6e4")
print(f"  C_rho^2        = {float(C_RHO_MP**2):.6f}   printed 6.56e8")
print(f"  C_rho^MT       = kappa_MT C_rho = {float(CMT):.6f}   printed <= 2.7e4")
print(f"  (C_rho^MT)^2   = {float(CMT**2):.6f} = {float(CMT**2):.4g}   printed 7.24e8")
print(f"    kappa_MT^2 = {float(kMT**2):.7f} ; with the ROUNDED kappa_MT <= 1.05: 1.05^2 = 1.1025")
print(f"    1.1025 * 6.56e8 = {1.1025*6.56e8:.4g}   -> 7.24e8 is the round-UP of THAT")
print(f"    exact kappa_MT^2 * C_rho^2 = {float(kMT**2*C_RHO_MP**2):.4g}")
print(f"  'moves by 5%': kappa_MT - 1 = {float(kMT-1)*100:.2f}%")

print()
print("=" * 96)
print("D.1(v) — the L^1 norms 2.6054 / 10.43 / 31.3 / 13.1 / 32.6")
print("=" * 96)
rbmax = exp(-mpf(4))/I_B_MP
print(f"  ||rho_B'||_inf = e^{{-4}}/I_b = {float(rbmax):.7f}            printed 2.6054")
print(f"  int|rho''| = 4||rho_B'||_inf = {float(4*rbmax):.6f}            printed <= 10.43 [round-UP]")
v = 2*rbmax*2 + 2*(4*rbmax)
print(f"  int|(rho^2)''| <= 2||rho'||_inf int|rho'| + 2 int|rho''| = {float(v):.6f}   printed <= 31.3")
# Leibniz assembly, flat region of measure L-2w, ramps of measure 2w
def phi2_norm(L):
    L = mpf(L); Aa = 5*sqrt(2)/(4*L)
    ramp_rho2 = 2*rbmax*2 + 2*(4*rbmax)          # int|(rho^2)''| over the ramps
    cross = 2*(sqrt(2)/L)*2                      # 2 int |c'| |(rho^2)'| , ||c'||<= sqrt2/L
    cflat = (L-2)*(2/L**2) + 2*(2/L**2)          # int |c''| over flat + ramps = 2/L exactly
    return ramp_rho2 + cross + cflat, float(cross+cflat)*float(L)
def phi_norm(L):
    L = mpf(L); Aa = 5*sqrt(2)/(4*L)
    ramp = 4*rbmax                               # int|rho''| over the ramps
    cross = 2*(M0_MP*Aa)*2                       # 2 int |(c^{1/2})'| |rho'|
    cc = (L-2)*(2*M0_MP*Aa**2) + 2*(2*M0_MP*Aa**2)   # int |(c^{1/2})''| over the whole support
    return ramp + cross + cc, float(cross+cc)*float(L)
for L in (6, 10, 40):
    a, coef = phi_norm(L)
    b, coefb = phi2_norm(L)
    print(f"  L={L:3d}:  ||phi_MT''||_1 <= {float(a):.5f}  (= 10.4216 + {coef:.4f}/L)   printed 10.43 + 15.5/L <= 13.1")
    print(f"          ||(phi_MT^2)''||_1 <= {float(b):.5f}  (= 31.2648 + {coefb:.4f}/L)  printed 31.3 + 7.7/L <= 32.6")
print(f"  printed arithmetic: 10.43 + 15.5/6 = {10.43+15.5/6:.4f} <= 13.1 ; "
      f"31.3 + 7.7/6 = {31.3+7.7/6:.4f} <= 32.6")
print(f"  c_rho (the B.6 envelope symbol) = ||(phi^2)''||_1 <= 31.3 ; 'moves by 4%': "
      f"{(float(phi2_norm(6)[0])/float(v)-1)*100:.2f}%")

print()
print("=" * 96)
print("D.5 — the moment functional")
print("=" * 96)
ms1 = m_star(1)
print(f"  m*(1) = 1/2 + (1/sqrt2)cot(1/sqrt2) = {mp.nstr(ms1, 14)}   printed 1.3274992963")
print(f"  H*(1) = 2 - m*(1)                    = {mp.nstr(2-ms1, 14)}   printed 0.6725007037")
print(f"  (3 - m*(1))/2                        = {mp.nstr((3-ms1)/2, 14)}   printed 0.8362503518")
Hp = cot(1/sqrt(2))**2/2
print(f"  (H*)'(1) = (1/2)cot^2(1/sqrt2)       = {mp.nstr(Hp, 14)}   printed 0.6847550854")
print(f"  m(1) - m*(1) = 4/3 - m*(1)           = {mp.nstr(mpf(4)/3 - ms1, 12)}   printed 0.0058341")
print(f"  H*(1) - 2/3                          = {mp.nstr(2-ms1-mpf(2)/3, 12)}")
print(f"  (H*)'(1) - 2/3                       = {mp.nstr(Hp-mpf(2)/3, 12)}   printed 0.0180884")
print(f"  ratio                                = {mp.nstr((Hp-mpf(2)/3)/(mpf(4)/3-ms1), 10)}   printed 3.1006")
print(f"    -> loglog q > that  <=>  log10 q > {float(exp((Hp-mpf(2)/3)/(mpf(4)/3-ms1))/log(10)):.5f}"
      f"    printed 10^9.65")
print(f"  a -> sqrt2 sin(1/sqrt2) = {mp.nstr(sqrt(2)*sin(1/sqrt(2)), 10)}   printed 0.9187253")
bb = mpf(1)/2 + sin(sqrt(2))/(2*sqrt(2))
print(f"  b -> 1/2 + sin(sqrt2)/(2 sqrt2) = {mp.nstr(bb, 10)}   printed 0.8492280 (and 0.84923)")

print()
print("  finite-L window normalisations (numerical):")
def a_of_L(L, lamv=1.0):
    L = float(L)
    def f(u):
        u = np.abs(np.asarray(u, dtype=float))
        out = np.zeros_like(u)
        inr = u < L/2
        out[inr] = np.cos(np.sqrt(2)*lamv*u[inr]/L)
        r = (u > L/2 - 1) & (u < L/2)
        rho = np.ones_like(u); rho[r] = rho_B(L/2 - u[r]); rho[u >= L/2] = 0.0
        return out*rho**2                       # phi_MT^2 = c * rho^2
    xg, wg = gl(24); NP = 400
    cuts = np.linspace(-L/2, L/2, NP+1)
    lo, hi = cuts[:-1], cuts[1:]
    mid, half = 0.5*(lo+hi), 0.5*(hi-lo)
    S = (mid[:, None] + half[:, None]*xg[None, :]).ravel()
    W = (half[:, None]*wg[None, :]).ravel()
    return (f(S)*W).sum()/L
for L in (2.3745, 2.4, 6, 10, 40, 400):
    print(f"    L = {L:8.4f}:  a = L^{{-1}} int phi_MT^2 = {a_of_L(L):.6f}")
r = None
lo, hi = 1.5, 6.0
for _ in range(120):
    m = 0.5*(lo+hi)
    if a_of_L(m) < 0.5: lo = m
    else: hi = m
print(f"    a = 1/2 at L = {0.5*(lo+hi):.5f}      printed 'a >= 1/2 for every L >= 2.3745'")
print(f"    printed: a = 0.7636 at L = 6 ;  a -> 0.9187253 ;  1/a <= 1.31 at L >= 6 -> "
      f"1/a(6) = {1/a_of_L(6):.4f}")

print()
print("  the O(1/L) rate constants of m_lambda:")
def v_MT(lamv, L):
    def v(s):
        s = np.abs(np.asarray(s, dtype=float))
        out = np.zeros_like(s)
        inr = s < 0.5
        out[inr] = np.cos(np.sqrt(2)*lamv*s[inr])
        rho = np.ones_like(s)
        r = (s > 0.5 - 1.0/L) & (s < 0.5)
        rho[r] = rho_B((0.5 - s[r])*L)
        rho[s >= 0.5] = 0.0
        return out*rho**2
    return v
def v_flat(L):
    def v(s):
        s = np.abs(np.asarray(s, dtype=float))
        out = np.zeros_like(s)
        out[s <= 0.5 - 1.0/L] = 1.0
        r = (s > 0.5 - 1.0/L) & (s < 0.5)
        out[r] = rho_B((0.5 - s[r])*L)**2
        return out
    return v
for label, mk, lamv, lim, printed in (
        ("MT lambda=1  ", v_MT, 1.0, float(m_star(1)), "0.704570"),
        ("MT lambda=0.9", v_MT, 0.9, float(m_star(mpf('0.9'))), "0.847935"),
        ("flat lambda=1", lambda L: v_flat(L), 1.0, 4/3, "0.6429136")):
    print(f"    {label}  limit = {lim:.10f}   printed rate {printed}/L")
    for L in (100.0, 200.0, 400.0, 800.0, 1600.0):
        v = mk(lamv, L) if mk is v_MT else mk(L)
        e = [-0.5, -0.5+1.0/L, 0.5-1.0/L, 0.5]
        val = m_lambda(v, lamv, edges=e, npanel=80, nnode=20)
        print(f"      L={L:7.1f}:  m = {val:.10f}   (m - limit)*L = {(val-lim)*L:.6f}")
