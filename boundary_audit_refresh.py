#!/usr/bin/env python3
"""
boundary_audit_refresh.py -- recomputation behind the 18 Aug 2026 addendum of
boundary-conditions-audit.md.

The audit's original scripts (scratchpad bounds2/3/4.py, 16 Aug) are gone with
the scratchpad.  This file re-derives, from the article's own definitions, every
number of the audit that the two v19 corrections touch:

  (A) the off-diagonal constant 8pi -> 16pi (v19 M-2, 17 Aug); the article now
      DERIVES it: Lemma 4.4's display gives (log qX)^3 ~ 8(log q)^3, consumed
      against avg N ~ Tl/2pi, so 2pi * 8 = 16pi
      (latex/family-theorem.tex lines 438-443, 1746-1758).
  (B) condition A8 charges the trace terms four times, like the buffer
      (v19 m-5, 17 Aug):
          A8:  16pi (log q)^{-eps0} + 4 D0/T + 4 l/T + 4 q^{-1/2} < H(lambda)
      (latex/family-theorem.tex line 390).

Every root below is the LARGEST root of the stated condition, found by a log-scan
on log q in [3, 10^60] (4e5 points, as in the 16 Aug run) followed by bisection.

Run:  python3 boundary_audit_refresh.py  > boundary_audit_refresh.log
"""

import math

PI = math.pi

# ---------------------------------------------------------------- definitions
# ell = log q,  LL = log log q,  lam = 1 - 1/LL,  T = ell^{2+eps0},
# l = log(qT/2pi) = ell + log T - log 2pi,  L = lam*l,  X = e^L,
# D0 = (3 lam/8)^2 (1 + eps0/4)^2 l^2,  d = floor(L T / 2pi)

def state(ell, eps0):
    LL = math.log(ell)
    lam = 1.0 - 1.0 / LL
    T = ell ** (2.0 + eps0)
    l = ell + math.log(T) - math.log(2 * PI)
    L = lam * l
    D0 = (3 * lam / 8.0) ** 2 * (1 + eps0 / 4.0) ** 2 * l * l
    return LL, lam, T, l, L, D0

def H(lam):
    return 2.0 - 1.0 / lam - lam / 3.0

def m_lam(lam):
    return 1.0 / lam + lam / 3.0

def q_minus_half(ell):
    # q^{-1/2} = exp(-ell/2); underflows to 0.0 far above every root
    return math.exp(-ell / 2.0) if ell < 1400 else 0.0

# ------------------------------------------------------------------ conditions
def H_eff(ell, eps0, offdiag=16 * PI, trace_factor=4.0):
    """Certificate budget minus the errors condition A8 enumerates."""
    LL, lam, T, l, L, D0 = state(ell, eps0)
    return (H(lam)
            - offdiag * ell ** (-eps0)
            - 4.0 * D0 / T
            - trace_factor * l / T
            - trace_factor * q_minus_half(ell))

def A7(ell, eps0):
    """C_rho^2 L D0 log(qT) e^{-lam eps0 l/8} <= 1, C_rho = 2e^{9/2}/I_b."""
    C_rho2 = 6.559e8
    LL, lam, T, l, L, D0 = state(ell, eps0)
    logval = (math.log(C_rho2) + math.log(L) + math.log(D0)
              + math.log(ell + math.log(T)) - lam * eps0 * l / 8.0)
    return -logval                      # > 0 iff A7 holds

def H_dist_published(ell, eps0):
    """5/6-variant AS THE 16 AUG AUDIT COMPUTED IT (sec.6.1): buffer and
    off-diagonal only -- the trace terms l/T + q^{-1/2} were not carried.
    Reproduces the published 282.7 / 19.97 / 6.27 exactly."""
    LL, lam, T, l, L, D0 = state(ell, eps0)
    return (4.0 - (1.0 + 2.0 * D0 / T) - m_lam(lam)
            - 8 * PI * ell ** (-eps0)) / 2.0

def H_dist_eff(ell, eps0, offdiag=16 * PI, trace_factor=4.0):
    """5/6-variant with the A8 error list of the current article:
    (4 tr A - N(I') - ||A||_F^2)/2, so the buffer enters once (2 D0/T) and the
    trace terms four times, all inside the numerator that is halved."""
    LL, lam, T, l, L, D0 = state(ell, eps0)
    return (4.0 - (1.0 + 2.0 * D0 / T) - m_lam(lam)
            - offdiag * ell ** (-eps0)
            - trace_factor * l / T
            - trace_factor * q_minus_half(ell)) / 2.0

def H_dist_target(ell, eps0, target=0.80, **kw):
    return H_dist_eff(ell, eps0, **kw) - target

def H_dist_target_pub(ell, eps0, target=0.80):
    return H_dist_published(ell, eps0) - target

def crossover(ell, eps0, const, rhs_num):
    """const * ell^{-eps0} < rhs_num / loglog q ."""
    return rhs_num / math.log(ell) - const * ell ** (-eps0)

def Xq2_sharp(ell, eps0):
    """X < q/2  <=>  lam*l < ell - log 2.  Overflow-free: T enters only as log T.
    Equivalent closed form: ell > (2+eps0)LL^2 - (3.1447+eps0)LL + 1.8379."""
    LL = math.log(ell)
    lam = 1.0 - 1.0 / LL
    l = ell + (2.0 + eps0) * LL - math.log(2 * PI)
    return (ell - math.log(2.0)) - lam * l

# ------------------------------------------------------------------- root find
LO, HI, N = 3.0, 60 * math.log(10) * 1e0, 400000    # log q in [3, ~138]
def largest_root(f, eps0, lo=3.0, hi=1e60, n=400000, **kw):
    """Largest sign change of f(., eps0) on a log-grid of log q, then bisection."""
    xs = [math.exp(math.log(lo) + (math.log(hi) - math.log(lo)) * i / n)
          for i in range(n + 1)]
    last = None
    prev_x, prev_v = xs[0], f(xs[0], eps0, **kw)
    for x in xs[1:]:
        v = f(x, eps0, **kw)
        if (prev_v < 0) != (v < 0):
            last = (prev_x, x)
        prev_x, prev_v = x, v
    if last is None:
        return None
    a, b = last
    for _ in range(300):
        mid = math.sqrt(a * b)
        if (f(a, eps0, **kw) < 0) != (f(mid, eps0, **kw) < 0):
            b = mid
        else:
            a = mid
    return math.sqrt(a * b)

def l10(ell):
    return None if ell is None else ell / math.log(10)

def show(label, ell):
    if ell is None:
        print(f"  {label:<46s} no root (holds throughout)")
    else:
        print(f"  {label:<46s} log q > {ell:.6g}   ->  q > 10^{l10(ell):.6g}")

EPS = [0.5, 1.0, 2.0, 0.1]

print(__doc__)
print("=" * 78)
print("1.  REPRODUCTION of the 16 Aug audit (8pi, trace charged once) -- control")
print("=" * 78)
for e in EPS:
    r = largest_root(H_eff, e, hi=1e60, offdiag=8 * PI, trace_factor=1.0)
    show(f"H_eff>0  eps0={e}  [audit published]", r)
print("  expected (audit sec.1.5): 2103.730 / 60.685 / 13.017 / 9.62984e15")

print()
print("=" * 78)
print("2.  A8 as the article now states it: 16pi + 4D0/T + 4l/T + 4q^{-1/2}")
print("=" * 78)
for e in EPS:
    r = largest_root(H_eff, e, hi=1e60)
    show(f"A8  eps0={e}", r)
print("  tex Table 2 / line 443: 10^3356.95 / 10^47.42 / 10^6.77 at 0.5/1/2")
print()
print("  intermediate (16pi, trace charged once -- pre-m-5, PLAN line 1699):")
for e in [0.5, 1.0, 2.0]:
    r = largest_root(H_eff, e, hi=1e60, trace_factor=1.0)
    show(f"A8' eps0={e}", r)

print()
print("=" * 78)
print("3.  A7 (Gevrey tail, C_rho^2 = 6.559e8 restored) -- untouched by both fixes")
print("=" * 78)
for e in EPS:
    r = largest_root(A7, e, hi=1e60)
    show(f"A7  eps0={e}", r)
print("  audit sec.1.2 row C9: 832.0 / 390.2 / 177.6 / 4687")

print()
print("=" * 78)
print("4.  q0 = max(A7, A8), and the bridge's q0^2")
print("=" * 78)
for e in EPS:
    a7 = largest_root(A7, e, hi=1e60)
    a8 = largest_root(H_eff, e, hi=1e60)
    q0 = max(a7, a8)
    binding = "A7" if a7 >= a8 else "A8"
    print(f"  eps0={e:<4}: A7 10^{l10(a7):.6g}   A8 10^{l10(a8):.6g}"
          f"   -> q0 = 10^{l10(q0):.6g}  (binding {binding})"
          f"   q0^2 = 10^{2*l10(q0):.6g}")
print("  tex Table 2: 10^3357 (10^3356.95) / 10^170 (10^169.45) / 10^78 (10^77.14)")
print("  tex bridge:  10^6714 (10^6713.91) / 10^339 (10^338.89) / 10^155 (10^154.27)")

print()
print("=" * 78)
print("5.  Crossover: off-diagonal term vs the endgame term")
print("=" * 78)
print("  old audit sec.2.2 form:  8pi*ell^{-eps0} < 1/loglog q   (factor 2/3 dropped)")
for e in [2.0, 1.0, 0.5, 0.1]:
    r = largest_root(crossover, e, hi=1e60, const=8 * PI, rhs_num=1.0)
    show(f"eps0={e}", r)
print("  article's form: 16pi*ell^{-eps0} < (2/3)/loglog q, criterion 24pi*LL")
for e in [2.0, 1.0, 0.5, 0.1]:
    r = largest_root(crossover, e, hi=1e300, const=16 * PI, rhs_num=2.0 / 3.0)
    show(f"eps0={e}", r)
print("  tex line 503-508: 10^6.137 / 10^200.961 / 10^477768.96 at eps0 = 2/1/0.5")

print()
print("=" * 78)
print("6.  C10 alone: off-diagonal rate < 1")
print("=" * 78)
for e in EPS:
    print(f"  eps0={e:<4}: 8pi  -> log q > {(8*PI)**(1/e):.6g}"
          f" = 10^{l10((8*PI)**(1/e)):.6g}"
          f"   |  16pi -> log q > {(16*PI)**(1/e):.6g}"
          f" = 10^{l10((16*PI)**(1/e)):.6g}")

print()
print("=" * 78)
print("7.  Sample trajectory at eps0 = 1 (audit sec.1.3)")
print("=" * 78)
print(f"  {'log q':>8s} {'lambda':>9s} {'H(lam)':>9s} {'H_eff 8pi/x1':>13s}"
      f" {'H_eff 16pi/x4':>14s}")
for ell in [100.0, 1e3, 1e6, 1e12]:
    LL, lam, T, l, L, D0 = state(ell, 1.0)
    print(f"  {ell:>8.6g} {lam:>9.4f} {H(lam):>+9.4f}"
          f" {H_eff(ell,1.0,offdiag=8*PI,trace_factor=1.0):>+13.4f}"
          f" {H_eff(ell,1.0):>+14.4f}")
print("  audit sec.1.5 (corrected 16/8) read +0.2035 / +0.5199 / +0.6127 / +0.6412")

print()
print("=" * 78)
print("8.  The 5/6 distinct-zero variant (audit sec.6.1)")
print("=" * 78)
print("  lambda-side vacuity: m(lam) = 3  ->  lam = (9-sqrt(69))/2 = "
      f"{(9-math.sqrt(69))/2:.6g}")
print("  full thresholds (all errors in):")
for e in [0.5, 1.0, 2.0]:
    pub = largest_root(H_dist_published, e, hi=1e60)
    new = largest_root(H_dist_eff, e, hi=1e60)
    print(f"  eps0={e:<4}: H_dist>0   as published (8pi, no trace terms)"
          f" log q > {pub:.6g}   |  refreshed (16pi, 4x trace) log q > {new:.6g}")
print("  audit sec.6.1 published: 282.7 / 19.97 / 6.27  <- reproduced exactly")
print("  H_dist >= 0.80:")
for e in [0.5, 1.0, 2.0]:
    pub = largest_root(H_dist_target_pub, e, hi=1e60)
    new = largest_root(H_dist_target, e, hi=1e60)
    print(f"  eps0={e:<4}: as published log q > {pub:.6g}"
          f"   |  refreshed log q > {new:.6g}")
print("  audit sec.6.1 published: 2.42e6 / 9.65e4 / 9.27e4")
print("  H_dist(eps0=0, q->inf) = (3 - 2*9/64 - 4/3)/2 = "
      f"{(3 - 2*9/64 - 4/3)/2:.6g}   (vacuity at D0/T >= 5/6)")

print()
print("=" * 78)
print("9.  UNCHANGED blocks -- verified, not assumed")
print("=" * 78)
print("  9a. H(lambda)-only table (audit sec.1.3): no error term enters")
for target, name in [(0.0, "H = 0"), (0.5, "H >= 0.50"), (0.6044, "H >= 0.6044"),
                     (0.60, "H >= 0.60"), (0.65, "H >= 0.65"), (0.66, "H >= 0.66"),
                     (2 / 3 - 0.01, "H >= 2/3 - 0.01")]:
    lo, hi = 0.3, 1.0 - 1e-15
    for _ in range(300):
        mid = (lo + hi) / 2
        if H(mid) < target:
            lo = mid
        else:
            hi = mid
    lam = hi
    LL = 1.0 / (1.0 - lam)
    log10q = math.exp(LL) / math.log(10)        # log10 q = e^{LL}/ln 10
    if log10q < 1e6:
        qstr = f"q >= 10^{log10q:.4g}"
    else:
        qstr = f"q >= 10^(10^{math.log10(log10q):.4g})"
    print(f"    {name:<16s} lam >= {lam:.5f}  loglog q >= {LL:.4f}   {qstr}")

print()
print("  9b. D0/T table (audit sec.5.1 / 2.1): no error constant enters")
for e in [0.0, 0.1, 0.5, 1.0, 2.0]:
    row = []
    for ell in [10.0, 100.0, 1e3, 1e6, 1e12]:
        LL, lam, T, l, L, D0 = state(ell, e)
        row.append(f"{D0/T:.3g}")
    print(f"    eps0={e:<4}: " + ", ".join(row))
print(f"    eps0=0 limit (3/8)^2 = {9/64:.6f}   vacuity at 1/6 = {1/6:.6f}")
print("    eps0=0 certificate: 2 - 9/16 - 4/3 = "
      f"{2 - 9/16 - 4/3:.6g}")
lo, hi = 1e3, 1e300
for _ in range(400):
    mid = math.sqrt(lo * hi)
    LL, lam, T, l, L, D0 = state(mid, 0.0)
    if D0 / T < 0.14:
        lo = mid
    else:
        hi = mid
print(f"    eps0=0: D0/T first exceeds 0.14 at log q = {lo:.4g}"
      f" (q = 10^(10^{math.log10(lo/math.log(10)):.4g})) -- so \"D0/T < 0.14 always\"")
print("      is true throughout every reachable range but false in the limit,")
print("      the limit being 9/64 = 0.140625 (article finding m-4, 17 Aug)")

print()
print("  9c. X < q/2 (condition A5 / audit sec.2.3): no error constant enters")
# eps0* : largest eps0 for which the sharp criterion holds for every q >= e^3
GRID = [math.exp(math.log(3.0) + (math.log(1e60) - math.log(3.0)) * i / 400000)
        for i in range(400001)]
lo, hi = 1.0, 3.0
for _ in range(60):
    mid = (lo + hi) / 2
    if all(Xq2_sharp(x, mid) > 0 for x in GRID):
        lo = mid
    else:
        hi = mid
print(f"    eps0* = {lo:.6g}   (audit: 1.50981)")
for e in [1.75, 2.0, 3.0, 5.0]:
    bad = [x for x in GRID if Xq2_sharp(x, e) <= 0]
    if bad:
        print(f"    eps0={e:<5}: X >= q/2 band  log q in "
              f"[{min(bad):.5g}, {max(bad):.5g}]"
              f"   (upper end = 10^{max(bad)/math.log(10):.4g})")
    else:
        print(f"    eps0={e:<5}: no band")
print("    audit sec.2.3 bands: [8.382,24.72] / [7.056,32.179] / [5.101,61.170]"
      " / [4.001,126.33]")

print()
print("  9e. C_rho and the two hidden constants (audit sec.1.4) -- unchanged")
print(f"    C_rho^2 = 6.559e8, C_rho = {math.sqrt(6.559e8):.5g}")
print("    lam >= 8/9  <=>  loglog q >= 9  <=>  log q >= "
      f"{math.exp(9.0):.6g} = 10^{math.exp(9.0)/math.log(10):.5g}")
print("    weaker theta_0 << sqrt(Tl) reading (audit sec.1.4 parenthesis):")
def A7_weak(ell, eps0):
    LL, lam, T, l, L, D0 = state(ell, eps0)
    logval = (math.log(6.559e8) + math.log(L) + math.log(D0)
              + math.log(ell + math.log(T)) - lam * eps0 * l / 8.0)
    return 0.5 * (math.log(T) + math.log(l)) - logval * 0 - logval - 0  # theta0 <= sqrt(Tl)
for e in [0.5, 1.0, 2.0]:
    r = largest_root(A7_weak, e, hi=1e60)
    show(f"A7-weak eps0={e}", r)
print("    audit sec.1.4: 603 / 273 / 115  (q > 10^262 / 10^119 / 10^50)")
