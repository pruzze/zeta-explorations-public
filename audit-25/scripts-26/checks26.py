# Batch 2.6: numerical checks behind the verdicts E1, E3, I9, M3, M6, G3.
# x = log10 q.  mpmath, 30 digits.  Reads no third-party file.
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mpmath import mp, mpf, log, exp, pi, sqrt
from thresholds26 import par, LN10, largest_root, A5q
mp.dps = 30

print('== E1: condition A5 (X < q/2) with T replaced by cT, T = (log q)^(2+eps0)')
def rhs_minus_lhs(x, e0, C, c):
    # (C-2-eps0) LL + log pi + (C LL/log q) log(T/2pi) - lam log c, with T the unscaled height
    p = par(x, e0, C, 1)
    return (C-2-e0)*p['LL'] + log(pi) + C*p['LL']/p['lq']*log(p['T']/(2*pi)) - p['lam']*log(c)
# identity: log(q/2X) at height cT equals the display
mx = mpf(0)
for e0 in (mpf('0.5'), 1, 2):
    for C in (2+e0, 2+e0+mpf('0.3'), 5+e0):
        for c in (mpf('0.2'), 1, 3, pi, 10, 100):
            for x in (2, 5, 20, 100, 400):
                d = abs(A5q(mpf(x), mpf(e0), C, c) - rhs_minus_lhs(mpf(x), mpf(e0), C, c))
                mx = max(mx, d)
print('   max |log(q/2X) - display| over the grid:', mp.nstr(mx, 3))
def first_fail(e0, C, c, lo=mpf('1.2'), hi=mpf(600), step=mpf('0.05')):
    """smallest x in [lo,hi] on the grid with X >= q/2, and whether it then fails up to hi."""
    x = lo; first = None; later_ok = False
    while x <= hi:
        ok = A5q(x, e0, C, c) > 0
        if not ok and first is None: first = x
        if ok and first is not None: later_ok = True
        x += step
    return first, later_ok
for e0 in (mpf('0.5'), mpf(1), mpf(2)):
    C = 2 + e0
    for c in (mpf(1), mpf(3), pi, mpf('3.2'), mpf(10), mpf(100)):
        f, later = first_fail(e0, C, c)
        if f is None:
            print('   eps0=%s C=2+eps0 c=%s: X < q/2 on the whole grid 10^1.2..10^600' % (e0, mp.nstr(c, 5)))
        else:
            print('   eps0=%s C=2+eps0 c=%s: X >= q/2 first at 10^%s; holds again later: %s' % (e0, mp.nstr(c, 5), mp.nstr(f, 5), later))
    # C > 2 + eps0: holds for all large q at c = 100 (geometric scan in x = log10 q up to 10^40,
    # with the display, which avoids the cancellation in log q - log 2 - L)
    for dC in (mpf('0.1'), mpf('0.5')):
        x = mpf(10)**40; last_fail = None
        assert rhs_minus_lhs(x, e0, C + dC, mpf(100)) > 0
        while x > mpf('1.2'):
            if rhs_minus_lhs(x, e0, C + dC, mpf(100)) <= 0:
                last_fail = x; break
            x /= mpf('1.02')
        print('   eps0=%s C=2+eps0+%s c=100: X < q/2 for every q above 10^(%s) on the scan to 10^(10^40)' % (e0, dC, mp.nstr(last_fail, 4) if last_fail else '1.2'))
# limit of log(q/2X) at C = 2+eps0: log(pi/c)
p = rhs_minus_lhs(mpf(10)**6, mpf(1), 3, mpf(10))
print('   log(q/2X) at q = 10^(10^6), eps0 = 1, C = 3, c = 10:', mp.nstr(p, 8), ' log(pi/10) =', mp.nstr(log(pi/10), 8))
# smallest q with T > 2 pi
for e0 in (mpf('0.01'), mpf('0.5'), 1, 2):
    print('   T > 2pi iff log q > %s  (eps0 = %s)' % (mp.nstr((2*pi)**(1/(2+mpf(e0))), 6), e0))

print('== E3: coefficient of l^2 in D0 = (3 lam/8)^2 (1+eps0/4)^2 l^2')
print('   (3/8)^2 =', mpf(9)/64, '  (3/4)^2 =', mpf(9)/16)
for e0 in (mpf('0.5'), mpf(1), mpf(2)):
    s = (1+e0/4)**2
    print('   eps0=%s: (1+eps0/4)^2 = %s; Part I coefficient at lam=1: %s; Part II at lam=2: %s' %
          (e0, mp.nstr(s, 6), mp.nstr(mpf(9)/64*s, 6), mp.nstr(mpf(9)/16*s, 6)))
print('   (3 lam/8)^2 <= 0.14 iff lam <=', mp.nstr(sqrt(mpf('0.14'))*8/3, 8), '; eps0 with 0.5625 (1+eps0/4)^2 = 0.57:', mp.nstr(4*(sqrt(mpf('0.57')/mpf('0.5625'))-1), 5))

print('== I9: H(lam) > 0 iff lam > 3 - sqrt 6 =', mp.nstr(3 - sqrt(6), 8))

print('== M3: log L < loglog q wherever X < q/2 (L < log q - log 2)')
worst = None
for e0 in (mpf('0.5'), mpf(1), mpf(2)):
    for C in (2+e0, 3+e0, 6+e0):
        x = mpf('1.5')
        while x < 3000:
            p = par(x, e0, C)
            if p['lam'] > 0 and p['L'] > 0:
                g = p['LL'] - log(p['L'])
                if worst is None or g < worst[0]: worst = (g, x, e0, C)
            x *= mpf('1.07')
print('   min over the scan of loglog q - log L = %s at x = %s (eps0 = %s, C = %s)' % (mp.nstr(worst[0], 6), mp.nstr(worst[1], 6), worst[2], worst[3]))

print('== M6: Lemma F(iv), bar B <= 0.4775 l + 1.34 on |tau| <= 2T, with the factor (1+1/(q-2))^(1/2)')
def gap(x, e0, useL):
    # returns None outside the hypotheses of Lemma F (lam > 0, X >= 2) or where T < 1
    p = par(x, e0); q = exp(p['lq']); l = p['l']
    if p['lam'] <= 0 or p['L'] < log(2) or p['T'] < 1: return None, l
    L = p['L'] if useL else l
    Mb = (l + log(2 + 2/p['T']) + 5)/(2*pi)
    full = Mb + sqrt((1 + 1/(q-2))*L*(L+2))/pi
    return (mpf('0.4775')*l + mpf('1.34')) - full, l
for e0 in (mpf('0.5'), mpf(1), mpf(2)):
    for useL in (True, False):
        x = log(mpf(5))/LN10; bad = []; first_ok = None; mn = None
        while x < 60:
            g, l = gap(x, e0, useL)
            if g is not None:
                if first_ok is None: first_ok = x
                if mn is None or g < mn[0]: mn = (g, x)
                if g < 0: bad.append(x)
            x += mpf('0.01')
        tag = 'L = lam l' if useL else 'L replaced by l'
        if bad: print('   eps0=%s (%s): printed bound fails for 10^%s <= q <= 10^%s' % (e0, tag, mp.nstr(bad[0], 4), mp.nstr(bad[-1], 4)))
        else:   print('   eps0=%s (%s): printed bound holds on 10^%s <= q <= 10^60 (hypotheses of Lemma F from there); least slack %s at 10^%s' % (e0, tag, mp.nstr(first_ok, 4), mp.nstr(mn[0], 4), mp.nstr(mn[1], 4)))
    g, l = gap(mpf(24), e0, False)
    print('      at q = 10^24 (l = %s): slack %s' % (mp.nstr(l, 5), mp.nstr(g, 4)))
# OUTSIDE the hypotheses of Lemma F: L = l with l > log(q/2), i.e. X >= q/2.  Shown only to locate
# where the hypothesis X < q/2 is needed (see the closed form at the end).
for q in (5, 7, 11, 13, 17, 23, 29, 37, 53, 101):
    for l in (mpf(1), mpf(2), mpf(4), mpf(8), mpf(16), mpf(60)):
        full = (l + log(4) + 5)/(2*pi) + sqrt((1 + mpf(1)/(q-2))*l*(l+2))/pi
        g = mpf('0.4775')*l + mpf('1.34') - full
        if g < 0: print('      outside the hypotheses (X >= q/2): q = %d, l = %s, L = l, T = 1: printed bound short by %s' % (q, l, mp.nstr(-g, 3)))
print('   0.4775 l + 1.41 <= l/2 iff l >=', mp.nstr(mpf('1.41')/mpf('0.0225'), 6))

print('== G3/M4: (2 log q)^A <= (log q)^(A+1) iff log q >= 2^A')

print('== E1 (refined): smallest q with X >= q/2 at C = 2 + eps0, by bisection on the first sign change')
for e0 in (mpf('0.5'), mpf(1), mpf(2)):
    for c in (mpf(10), mpf(100)):
        f, _ = first_fail(e0, 2 + e0, c)
        a, b = f - mpf('0.05'), f
        for _ in range(60):
            m = (a + b)/2
            if A5q(m, e0, 2 + e0, c) > 0: a = m
            else: b = m
        print('   eps0 = %s, c = %s: X >= q/2 from q = 10^%s on' % (e0, c, mp.nstr(b, 6)))

print('== M6 (closed form): L(L+2) <= q - 2 whenever L <= log(q/2), q >= 5, so that')
print('   (1 + 1/(q-2)) L(L+2) <= (L+1)^2 and the factor is absorbed in sqrt(L(L+2)) <= L + 1')
mn = None
q = mpf(5)
while q < mpf(10)**8:
    Lm = log(q/2)
    g = (q - 2) - Lm*(Lm + 2)
    if mn is None or g < mn[0]: mn = (g, q)
    q *= mpf('1.01')
print('   min over 5 <= q <= 1e8 of (q-2) - log(q/2)(log(q/2)+2) = %s at q = %s' % (mp.nstr(mn[0], 6), mp.nstr(mn[1], 6)))
print('   derivative at q = 5: 1 - (2 log(q/2) + 2)/q =', mp.nstr(1 - (2*log(mpf(5)/2) + 2)/5, 5))
print('   constants: (log 4 + 5)/(2 pi) + 1/pi =', mp.nstr((log(4) + 5)/(2*pi) + 1/pi, 8), ' <= 1.34 ;  1/(2 pi) + 1/pi =', mp.nstr(1/(2*pi) + 1/pi, 8), '<= 0.4775')
