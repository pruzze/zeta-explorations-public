#!/usr/bin/env python3
"""Mandate 7 (and E1/I3 side numbers), independent recomputation. mpmath only."""
from mpmath import mp, mpf, log, exp, pi, findroot, sqrt
mp.dps = 30
LN10 = log(10)
def params(x, eps, C=None, c=1):
    """x = log q (natural)."""
    if C is None: C = 2 + eps
    LL = log(x)
    T = x**(2+eps) * c
    l = x + log(T/(2*pi))
    lam = 1 - C*LL/x
    L = lam*l
    return dict(x=x, LL=LL, T=T, l=l, lam=lam, L=L, C=C)
def largest_root(f, lo=1.2, hi=3000.0, n=200000):
    """largest sign change of f(log10 q) on a grid, refined by bisection; f>0 means condition holds."""
    import math
    prev_t = hi; prev = f(mpf(hi))
    step = (hi-lo)/n
    t = hi
    while t > lo:
        t2 = t - step
        v = f(mpf(t2))
        if (v > 0) != (prev > 0):
            a, b = mpf(t2), mpf(t)
            for _ in range(80):
                m = (a+b)/2
                if (f(m) > 0) == (f(a) > 0): a = m
                else: b = m
            return (a+b)/2
        t = t2; prev = v
    return None
print("== l >= 63 roots (exponent of 10) ==")
for eps in (mpf('0.5'), mpf(1), mpf(2)):
    r = largest_root(lambda t: params(t*LN10, eps)['l'] - 63, lo=1.2, hi=400, n=40000)
    print(" eps0 =", eps, " l=63 at q = 10^%s" % mp.nstr(r, 8))
print("== A3-type roots: L >= 4, 6, 8 (exponent of 10) ==")
for Lmin in (4, 6, 8):
    out = []
    for eps in (mpf('0.5'), mpf(1), mpf(2)):
        r = largest_root(lambda t: params(t*LN10, eps)['L'] - Lmin, lo=0.3, hi=400, n=80000)
        out.append(mp.nstr(r, 6))
    print(" L >=", Lmin, out)
print("== E3 ==")
print(" (3/4)^2 =", mpf(9)/16, " (3/8)^2 =", mpf(9)/64)
for eps in (mpf('0.5'), mpf(1), mpf(2)):
    print("  eps0", eps, " (1+eps/4)^2*(9/64) =", mp.nstr((1+eps/4)**2*9/64, 6), " (1+eps/4)^2*(9/16) =", mp.nstr((1+eps/4)**2*9/16, 6))
print("== E1: display vs direct, and failure points at C = 2+eps0 ==")
def margin_direct(x, eps, C, c):
    p = params(x, eps, C, c)      # T replaced by cT, lambda unchanged
    return x - log(2) - p['L']    # log(q/(2 X_c))
def margin_display(x, eps, C, c):
    p = params(x, eps, C, 1)
    return (C-2-eps)*p['LL'] + log(pi) + (C*p['LL']/x)*log(p['T']/(2*pi)) - p['lam']*log(c)
mx = 0
for eps in (mpf('0.5'), mpf(1), mpf(2)):
    for dC in (0, mpf('0.25'), 1):
        for c in (mpf('0.1'), 1, 3, pi, mpf('3.2'), 10, 100):
            for e10 in (2, 5, 10, 50, 100, 300, 1000):
                x = e10*LN10
                d = abs(margin_direct(x, eps, 2+eps+dC, c) - margin_display(x, eps, 2+eps+dC, c))
                mx = max(mx, d)
print(" max |direct - display| =", mp.nstr(mx, 3))
for eps in (mpf('0.5'), mpf(1), mpf(2)):
    for c in (3, pi, mpf('3.2'), 4, 10, 100):
        C = 2+eps
        # first q (exponent) from which margin <= 0, scanning upward; and check no return
        t = mpf('1.5'); first = None; ret = False
        while t <= 3000:
            m = margin_direct(t*LN10, eps, C, c)
            if m <= 0 and first is None: first = t
            if m > 0 and first is not None: ret = True
            t += mpf('0.5') if t > 700 else mpf('0.01')
        print("  eps0=%s c=%s: A5 fails from 10^%s (no return up to 10^3000: %s)" % (eps, mp.nstr(mpf(c),4), first if first is None else mp.nstr(first,6), not ret))
print("== E1: C > 2+eps0, large c: sign of the margin at 10^3000 and the largest sign change below it ==")
for eps in (mpf('0.5'), mpf(1)):
    for dC in (mpf('0.1'), mpf('0.5')):
        for c in (10, 1000):
            C = 2+eps+dC
            f = lambda t: margin_direct(t*LN10, eps, C, c)
            r = largest_root(f, lo=1.2, hi=3000, n=30000)
            state = "holds" if f(mpf(3000)) > 0 else "FAILS"
            print("  eps0=%s C=%s c=%s: A5 %s at 10^3000; largest sign change at 10^%s (asymptotically it holds: (C-2-eps0) loglog q -> infinity)"
                  % (eps, C, c, state, None if r is None else mp.nstr(r,6)))
print("== M3: under A5 (L < log q - log 2), loglog q - log L > 0 ==")
mn = None
for eps in (mpf('0.5'), mpf(1), mpf(2)):
    for dC in (0, 1, 4):
        for e10 in [mpf(k)/2 for k in range(3, 6001)]:
            p = params(e10*LN10, eps, 2+eps+dC)
            if p['L'] > 1 and p['L'] < p['x'] - log(2):
                d = p['LL'] - log(p['L'])
                mn = d if mn is None else min(mn, d)
print("  min of loglog q - log L on the grid where A5 holds:", mp.nstr(mn, 4))
print("== M6: (1+1/(q-2)) L(L+2) <= (L+1)^2 for L <= log(q/2), q >= 5 ==")
worst = None
q = mpf(5)
while q < mpf(10)**8:
    u = log(q/2)
    g = (q-2) - u*(u+2)
    worst = g if worst is None else min(worst, g)
    q *= mpf('1.01')
print("  min of (q-2) - log(q/2)(log(q/2)+2) on 5 <= q < 1e8:", mp.nstr(worst, 6), "(at q = 5: %s)" % mp.nstr(3 - log(mpf(5)/2)*(log(mpf(5)/2)+2), 6))
print("  constants: 1/(2pi)+1/pi =", mp.nstr(1/(2*pi)+1/pi, 8), " (log 4 + 5)/(2pi) + 1/pi =", mp.nstr((log(4)+5)/(2*pi)+1/pi, 8), " 1.41/0.0225 =", mp.nstr(mpf('1.41')/mpf('0.0225'), 6))
