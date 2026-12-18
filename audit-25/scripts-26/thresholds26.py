# Recomputation for batch 2.6: admissibility roots at C = 2 + eps0.
# x = log10 q throughout.  mpmath, 30 digits.
from mpmath import mp, mpf, log, exp, pi, floor, sqrt, findroot, e
mp.dps = 30
LN10 = log(10)
Ib = mpf('7.02985840661e-3')
Crho2 = (2*exp(mpf(9)/2)/Ib)**2

def par(x, eps0, C=None, c=1):
    if C is None: C = 2 + eps0
    lq = x*LN10
    LL = log(lq)
    T = c*lq**(2+eps0)
    l = lq + log(T) - log(2*pi)
    lam = 1 - C*LL/lq
    L = lam*l
    D0 = (3*lam/8)**2*(1+eps0/4)**2*l**2
    return dict(lq=lq, LL=LL, T=T, l=l, lam=lam, L=L, D0=D0, C=C)

def largest_root(f, lo, hi, step=mpf('0.01')):
    """largest x in [lo,hi] at which f changes sign (f>0 means condition holds above)."""
    x = mpf(hi)
    assert f(x) > 0, "condition fails at upper end"
    while x > lo:
        if f(x-step) <= 0:
            a, b = x-step, x
            for _ in range(80):
                m = (a+b)/2
                if f(m) > 0: b = m
                else: a = m
            return b
        x -= step
    return None  # holds on the whole scanned range

def A2(x, e0): p = par(x, e0); return p['lq'] - p['C']*p['LL']
def A3_4(x, e0): return par(x, e0)['L'] - 4
def A3_8(x, e0): return par(x, e0)['L'] - 8
def A4(x, e0): p = par(x, e0); return p['L']*p['T']/(2*pi) - 1
def A5x(x, e0): return par(x, e0)['L'] - log(2)
def A5q(x, e0, C=None, c=1):
    p = par(x, e0, C, c); return p['lq'] - log(2) - p['L']     # log(q/2X)
def A6(x, e0): p = par(x, e0); return p['T']/4 - p['D0']
def A7(x, e0):
    p = par(x, e0)
    return -(log(Crho2) + log(p['L']) + log(p['D0']) + log(p['l'] + log(2*pi)) - p['lam']*e0*p['l']/8)
def H(lam): return 2 - 1/lam - lam/3
def A8(x, e0):
    p = par(x, e0); a = 1 - 2/p['L']
    lhs = 8*pi**2*(p['lam']*p['l']+2)/(a**2*p['lam']*p['l']**2*p['T']) + 6*p['D0']/p['T'] + 4*p['l']/p['T'] + 4*exp(-p['lq']/2)
    return H(p['lam']) - lhs
def l63(x, e0): return par(x, e0)['l'] - 63

if __name__ == '__main__':
    lo = mpf('0.7')   # q >= 5
    for e0 in (mpf('0.5'), mpf(1), mpf(2)):
        print('eps0 =', e0)
        for name, f, hi in (('A2 lam>0', A2, 50), ('A3 L>=4', A3_4, 50), ('A3 L>=8', A3_8, 50),
                            ('A4 d>=1 (LT/2pi>=1)', A4, 50), ('A5 X>=2', A5x, 50),
                            ('A5 X<q/2', A5q, 50), ('A6 D0<=T/4', A6, 50),
                            ('l>=63', l63, 100), ('A7', A7, 2000), ('A8', A8, 200)):
            r = largest_root(lambda x: f(x, e0), lo, hi, mpf('0.01') if hi <= 200 else mpf('0.25'))
            if r is None:
                print('   %-22s holds on [10^%.1f, 10^%d]' % (name, lo, hi))
            else:
                print('   %-22s largest root x = %s   (log q = %s)' % (name, mp.nstr(r, 8), mp.nstr(r*LN10, 6)))
        # values at q = 10^5.5 and at the proposed common point
        for x in (mpf('5.5'), mpf('7.1')):
            p = par(x, e0)
            print('   at 10^%s: L = %s, lam = %s, d = %s, D0/T = %s' % (x, mp.nstr(p['L'],6), mp.nstr(p['lam'],6),
                  mp.nstr(floor(p['L']*p['T']/(2*pi)),8), mp.nstr(p['D0']/p['T'],5)))
