#!/usr/bin/env python3
"""Section 1 (setup and admissibility): recomputation of every printed constant."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from common import *
from mpmath import mp, mpf, sqrt as msqrt

L10 = np.log(10.0)

print("=" * 96)
print("SECTION 1 — window / Gevrey constants")
print("=" * 96)
print(f"  I_b   = {I_B:.12g}            printed 7.0299e-3")
print(f"  C_rho = 2e^(9/2)/I_b = {C_RHO:.10g}   printed <= 2.6e4")
print(f"  C_rho^2 = {C_RHO**2:.10g}     printed 6.56e8")

print()
print("=" * 96)
print("Ramp convention (Appendix D.5 functional with the proportional taper)")
print("=" * 96)
print(f"  m(0.9) = 1/0.9 + 0.9/3 = {m_flat(0.9):.10f}      printed 1.4111")
eta = 0.2
def v_prop(s):
    s = np.abs(np.asarray(s, dtype=float))
    out = np.zeros_like(s)
    flat = s <= 0.5 - eta / 2
    out[flat] = 1.0
    ramp = (s > 0.5 - eta / 2) & (s < 0.5)
    out[ramp] = rho_B((0.5 - s[ramp]) / (eta / 2)) ** 2
    return out
e = [-0.5, -0.5 + eta / 2, 0.5 - eta / 2, 0.5]
for la in (0.9, 1.0):
    val = m_lambda(v_prop, la, edges=e, npanel=60, nnode=16)
    print(f"  m_lambda(proportional taper eta=0.2) at lambda={la}: {val:.8f}"
          + ("      printed 1.5038" if la == 0.9 else ""))

print()
print("=" * 96)
print("A5")
print("=" * 96)
# NB: lambda(q) is defined only for log q > e (log log q > 1, condition A2);
# every scan below therefore starts at log q = e.
E = np.e
print("  X >= 2  <=>  lambda(q)*l >= log 2 :")
for e0 in (0.0, 0.1, 0.5, 1.0, 2.0):
    r = largest_root(lambda x: lam(x) * ell(x, e0) - np.log(2), E + 1e-9, 60.0, 400000)
    print(f"    eps0={e0:<4}  largest root in log q = {r:.6f}")
print("    printed: 'its X >= 2 half from log q > 3.34 on for every eps0 <= 2'")
print()
print("  sharp criterion X < q/2  <=>  lambda*l < log q - log 2 :")
for e0 in (0.1, 1.0, 2.0):
    rs = roots_in(lambda x: lam(x) * ell(x, e0) - (x - np.log(2)), E + 1e-9, 2000.0, 800000)
    inside = [f"{r:.4f}" for r in rs]
    print(f"    eps0={e0:<4}  sign changes in log q: {inside if inside else 'none (holds throughout)'}")
print("    printed: holds for all log q >= 3 at eps0 in {0.1, 1.0}; fails on [7.06, 32.18] at eps0=2")

def worst_margin(e0):
    xs = np.linspace(3.0, 5000.0, 500000)
    return np.min((xs - np.log(2)) - lam(xs) * ell(xs, e0))
rr = roots_in(worst_margin, 1.0, 2.0, 4000)
es = rr[-1] if rr else None
print(f"\n  eps0* : sharp criterion holds for every log q >= 3 iff eps0 < {es:.7f}"
      f"     printed 1.509810")

print()
print("=" * 96)
print("A6 / the eps0 = 0 limit")
print("=" * 96)
print(f"  (3/8)^2 = 9/64 = {9/64:.10f}        printed 0.1407  [round-UP of 0.140625]")
print(f"  4 * 9/64 = 9/16 = {9/16:.10f}")
print(f"  2 - 9/16 - 4/3 = {2 - 9/16 - 4/3:.10f}     printed 0.104")
print(f"  vacuity check 2 - 4*(1/6) - 4/3 = {2 - 4/6 - 4/3:.3e}   (printed: vacuous once D0/T >= 1/6)")
print(f"  Part-II coefficient 4 x 0.140625 = {4*9/64:.6f}          printed 0.57  [round-UP of 0.5625]")

print()
print("=" * 96)
print("Table 2 — largest roots of A7 and A8 in log10 q")
print("=" * 96)
roots = {}
for e0, hi in ((0.5, 30000.0), (1.0, 4000.0), (2.0, 2000.0)):
    f7 = lambda x: A7_log(x * L10, e0)
    f8 = lambda x: A8_gap(x * L10, e0)
    r7 = largest_root(f7, 0.8, hi, 600000)
    r8 = largest_root(f8, 0.8, hi, 600000)
    roots[e0] = (r7, r8)
    b = "A7" if r7 >= r8 else "A8"
    q0 = max(r7, r8)
    print(f"  eps0={e0:<4}  A7 root = {r7:12.5f}   A8 root = {r8:12.5f}   binding = {b}"
          f"   q0 = 10^{q0:.5f}   q0^2 = 10^{2*q0:.5f}")
print()
print("  printed thresholds : 10^3356.95 (eps0=0.5, A8), 10^169.45 (1, A7), 10^77.14 (2, A7)")
print("  printed A8 roots   : 10^47.42 (eps0=1), 10^6.77 (eps0=2)")
print("  printed squares    : 10^6713.91, 10^338.89, 10^154.27")
print("  printed superseded : eps0=0.5 with the old 8pi off-diagonal constant -> 10^914")
r8_8pi = largest_root(lambda x: (8*np.pi*(x*L10)**(-0.5) + 4*D0(x*L10,0.5)/T_of(x*L10,0.5)
                                 + 4*ell(x*L10,0.5)/T_of(x*L10,0.5) + 4*np.exp(-x*L10/2)
                                 - H(lam(x*L10))), 0.8, 30000.0, 600000)
print(f"  recomputed A8 root with 8pi in place of 16pi (eps0=0.5): 10^{r8_8pi:.4f}   printed 10^914")

print()
print("=" * 96)
print("Crossover  16 pi (log q)^{-eps0} = (2/3)/log log q")
print("=" * 96)
for e0, hi in ((2.0, 500.0), (1.0, 5000.0), (0.5, 3e6)):
    f = lambda x: 16*np.pi*(x*L10)**(-e0) - (2/3)/np.log(x*L10)
    r = largest_root(f, 0.7, hi, 1200000)
    print(f"  eps0={e0:<4}  root log10 q = {r:.6f}")
print("  printed: 10^6.137 (eps0=2), 10^200.961 (eps0=1), 10^477768.96 (eps0=0.5)")
print(f"  16 pi = {16*np.pi:.7f} ;  24 pi = {24*np.pi:.7f}  (= 16pi * 3/2)")

print()
print("=" * 96)
print("H(lambda(q)) thresholds")
print("=" * 96)
for target, pLL, plog in ((0.5, "5.37", "10^93.5"),
                          (0.6044, "12.15", "10^81905, exact 81904.13"),
                          (2/3 - 0.01, "68.16", "10^{10^29.24}, exact 1.7276e29")):
    LL = largest_root(lambda x: H(1 - 1/x) - target, 1.5, 300.0, 400000)
    logq = np.exp(LL)
    l10 = logq / L10
    print(f"  H >= {target:.6f}: loglog q >= {LL:.5f} (printed {pLL});  "
          f"log10 q >= {l10:.6g}"
          + (f"  = 10^{np.log10(l10):.4f}" if l10 > 1e6 else "")
          + f"   (printed {plog})")

print()
print("=" * 96)
print("5/6 variant vacuity and the rate constants")
print("=" * 96)
lv = (9 - np.sqrt(69)) / 2
print(f"  (9 - sqrt69)/2 = {lv:.8f}      printed 0.3467")
print(f"  (3 - m(lambda))/2 at that lambda = {(3 - m_flat(lv))/2:.2e}  (should be 0)")
print(f"  H'(1) = 1 - 1/3 = {2/3:.10f} ;  d/deps[5/6 - H_dist] = 1/3 = {1/3:.10f}")
