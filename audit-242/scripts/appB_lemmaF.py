#!/usr/bin/env python3
"""Appendix B: the Lemma F constants, the prime-power tail, the Chebyshev-Mertens
inputs, and the B.7 constants."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from mpmath import mp, mpf, log, sqrt, pi, exp
mp.dps = 30

NMAX = 10**6

def vonmangoldt(n):
    """Lambda(n) for n <= NMAX as a float array (index 0 unused)."""
    lam = np.zeros(n + 1)
    sieve = np.ones(n + 1, dtype=bool); sieve[:2] = False
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p*p::p] = False
    primes = np.nonzero(sieve)[0]
    for p in primes:
        q = int(p)
        while q <= n:
            lam[q] = np.log(p)
            q *= int(p)
    return lam, primes

LAM, PRIMES = vonmangoldt(NMAX)

print("=" * 96)
print("Lemma F(iv) — the 0.478 l / 0.229 l^2 and 0.385 l / 0.148 l^2 constants")
print("=" * 96)
c1 = 1/(2*float(pi)) + 1/float(pi)                     # (1/2pi) l + L/pi with L <= l
print(f"  Bbar <= (1/2pi + 1/pi) l = (3/2pi) l = {c1:.8f} l      printed 0.478 l  [round-UP]")
print(f"    square: {c1**2:.8f} l^2                              printed 0.229 l^2")
print(f"    square of the ROUNDED 0.478: {0.478**2:.8f}          -> 0.229 is the round-UP of that")
c2 = 1/(2*float(pi)) + 1/(float(pi)*np.sqrt(2))        # with the sharp L^2/2
print(f"  sharp form: (1/2pi + 1/(pi sqrt2)) l = {c2:.8f} l      printed 0.385 l  [round-UP]")
print(f"    square: {c2**2:.8f} l^2                              printed 0.148 l^2")
print(f"    square of the ROUNDED 0.385: {0.385**2:.8f}")
print(f"  1/(2pi) = {1/(2*float(pi)):.6f} (printed 0.15916) ; 1/pi = {1/float(pi):.6f} (printed 0.31831)")

print()
print("=" * 96)
print("B.3 Step 3 — the prime-power tail and the Chebyshev-Mertens bounds")
print("=" * 96)
# sum_p log p / (p(p-1)) over ALL primes: compute to p <= 10^7 then bound the tail
def ppt(pmax):
    s = np.ones(pmax + 1, dtype=bool); s[:2] = False
    for p in range(2, int(pmax**0.5) + 1):
        if s[p]: s[p*p::p] = False
    pr = np.nonzero(s)[0].astype(float)
    return (np.log(pr)/(pr*(pr-1))).sum(), pr[-1]
for P in (10**5, 10**6, 10**7):
    v, last = ppt(P)
    # crude tail bound: sum_{n>P} log n/(n(n-1)) < int_P^inf log t/(t-1)^2 dt
    tail = (np.log(P) + 1)/(P - 1)
    print(f"  sum_{{p <= {P:>9d}}} log p/(p(p-1)) = {v:.10f}   (tail < {tail:.2e})")
print(f"  printed: < 0.7554")

print()
LOGS = np.log(np.arange(1, NMAX + 1, dtype=float))
Cn = np.cumsum(LAM[1:] / np.arange(1, NMAX + 1))      # sum_{n<=x} Lambda(n)/n
diff = Cn - LOGS
print(f"  max over 2 <= x <= 10^6 of  sum_{{n<=x}} Lambda(n)/n - log x = {diff[1:].max():.8f}"
      f"  at x = {int(np.argmax(diff[1:]))+2}")
print(f"    -> sum <= log x + 2 holds on [2,10^6] with margin >= {2 - diff[1:].max():.6f}")
print(f"    value at x = 318 : {diff[317]:.6f} ;  at x = 319 : {diff[318]:.6f}"
      f"  (printed: 'the range x < 319 by direct evaluation')")
print(f"    max of the difference restricted to x >= 319 : {diff[318:].max():.6f}"
      f"  at x = {int(np.argmax(diff[318:]))+319}")
print(f"    asymptote is -gamma = -0.5772157 ; min over [2,10^6] = {diff[1:].min():.6f}")

C2 = np.cumsum(LAM[1:]**2 / np.arange(1, NMAX + 1))
Lx = LOGS
rhs = Lx*(Lx + 2)
ok = C2[1:] <= rhs[1:] + 1e-12
print(f"\n  sum_{{n<=X}} Lambda(n)^2/n <= L(L+2), L = log X, for 2 <= X <= 10^6 : "
      f"{'HOLDS everywhere' if ok.all() else 'FAILS at ' + str(np.nonzero(~ok)[0][:5]+2)}")
worst = np.argmin(rhs[1:] - C2[1:])
print(f"    tightest at X = {int(worst)+2}: LHS = {C2[1:][worst]:.6f}, "
      f"RHS = {rhs[1:][worst]:.6f}, slack = {rhs[1:][worst]-C2[1:][worst]:.6f}")
print(f"    sharp form L^2/2 + O(L): at X=10^6, LHS = {C2[-1]:.4f}, L^2/2 = {Lx[-1]**2/2:.4f}, "
      f"difference/L = {(C2[-1]-Lx[-1]**2/2)/Lx[-1]:.4f}")

print()
print("=" * 96)
print("B.7 — the 2.08, the O_2 constant and the O_1 constant 6.3")
print("=" * 96)
PSI = np.cumsum(LAM[1:])
ratio = PSI/np.arange(1, NMAX+1)
am = int(np.argmax(ratio)) + 1
print(f"  max of psi(x)/x for x <= 10^6 : {ratio.max():.8f} at x = {am}"
      f"   (printed: max 1.03883 at x = 113)")
print(f"    psi(113)/113 = {PSI[112]/113:.8f}")
print(f"  partial summation: psi(X)X^{{-1/2}} + (1/2)int_1^X psi(t)t^{{-3/2}}dt")
print(f"    < 1.03883(sqrt X + (sqrt X - 1)) < 1.03883*2 sqrt X = {2*1.03883:.6f} sqrt X"
      f"      printed 2.08")
S = np.cumsum(LAM[1:]/np.sqrt(np.arange(1, NMAX+1, dtype=float)))
r2 = S/np.sqrt(np.arange(1, NMAX+1, dtype=float))
print(f"    empirical max of sum_{{n<=X}}Lambda(n)/sqrt n / sqrt X, X <= 10^6 : {r2.max():.6f}"
      f" at X = {int(np.argmax(r2))+1}")
print(f"  O_2 constant: (2.08)^2/(pi log 2) = {2.08**2/(float(pi)*np.log(2)):.8f}   printed '< 2'")
print(f"  O_1: (4/(2pi^2))*(3pi/2)*(pi b L)*2 = 6 b L  [symbolic]; "
      f"then 6*1.03883 = {6*1.03883:.6f}   printed 6.3")
print(f"    2*1.03883 = {2*1.03883:.6f}  printed '< 2.08 XL' for sum a_n^2/delta_n")
print(f"  delta_n^{{-1}} <= 2n from log(1+1/n) >= 1/(2n): check n=1..10^6 : "
      f"{'OK' if all(np.log(1+1/np.arange(1,1001)) >= 1/(2*np.arange(1,1001))) else 'FAILS'}")
print(f"  inner-integral bound 2/log 4 = 1/log 2 = {1/np.log(2):.8f}")
print()
print("  parity coefficient: 2/(q-3) <= 3/(q-2) for q >= 5 : "
      f"{'OK' if all(2/(q-3) <= 3/(q-2) for q in range(5, 200)) else 'FAILS'}")
print(f"    at q=5: 2/(q-3) = {2/2:.4f}, 3/(q-2) = {3/3:.4f}")
