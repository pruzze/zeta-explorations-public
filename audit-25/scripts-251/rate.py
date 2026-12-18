# Direct finite-L evaluation of m_lambda(c*rho^2) (no first-order expansion), to test
# m = m* + 0.704570/L (lam=1), 0.847935/L (lam=0.9), flat 4/3 + 0.6429136/L.
from mpmath import mp, mpf, exp, quad, cos, sin, sqrt, cot
import functools
mp.dps = 30
h = lambda t: exp(-1/t) if t > 0 else mpf(0)
Ib = quad(lambda t: h(t)*h(1-t), [0, 0.5, 1])
@functools.lru_cache(maxsize=None)
def rhoB(x):
    if x <= 0: return mpf(0)
    if x >= 1: return mpf(1)
    return quad(lambda t: h(t)*h(1-t), [0, x])/Ib
pts = [0, mpf(1)/4, mpf(1)/2, mpf(3)/4, 1]
def m_finite(L, lam, flat=False):
    L = mpf(L); k = sqrt(2)*lam
    v = (lambda s: mpf(1)) if flat else (lambda s: cos(k*s))
    s_of = lambda t: mpf(1)/2 - t/L
    d = lambda t: v(s_of(t))*(1-rhoB(t)**2)         # delta in ramp coordinate
    # plateau quantities, closed form
    if flat:
        Iv, Iv2 = mpf(1), mpf(1)
        Kv = lambda s: s*s + mpf(1)/4                # int |s-s'| ds'
        vKv = mpf(1)/3
    else:
        th = lam/sqrt(2)
        Iv = sqrt(2)*sin(th)/lam; Iv2 = (1 + sin(k)/k)/2
        G0 = cos(th) + th*sin(th)
        Kv = lambda s: (G0 - cos(k*s))/lam**2
        vKv = (G0*Iv - Iv2)/lam**2
    m0 = quad(d, pts)/L                              # int over one ramp of delta
    m1 = quad(lambda t: s_of(t)*d(t), pts)/L
    dKv = 2*quad(lambda t: d(t)*Kv(s_of(t)), pts)/L  # <delta, K v>, both ramps
    same = 2*quad(lambda t: d(t)*quad(lambda u: (u-t)/L*d(u), [t,1]), pts)/L**2   # one ramp: iint |s-s'| dd = 2 iint_{u>t}
    dKd = 2*same + 4*m0*m1
    Iw = Iv - 2*m0
    Iw2 = Iv2 - 2*quad(lambda t: v(s_of(t))**2*(1-rhoB(t)**4), pts)/L
    wKw = vKv - 2*dKv + dKd
    return (Iw2 + lam**2*wKw)/(lam*Iw**2)
for lam, label in ((mpf(1), "MT lam=1"), (mpf('0.9'), "MT lam=0.9")):
    th = lam/sqrt(2); ms = (cot(th)+th)/sqrt(2)
    for L in (50, 400, 3200):
        mf = m_finite(L, lam)
        print(label, "L=%d  L*(m-m*) = %s" % (L, mp.nstr(L*(mf-ms), 10)))
for L in (50, 400, 3200):
    mf = m_finite(L, mpf(1), flat=True)
    print("flat lam=1 L=%d  L*(m-4/3) = %s" % (L, mp.nstr(L*(mf-mpf(4)/3), 10)))
k2 = quad(lambda t: (1-rhoB(t)**2)**2, pts)
print("int (1-rho^2)^2 =", mp.nstr(k2, 12), " cot^2(1/sqrt2)*that =", mp.nstr(cot(1/sqrt(2))**2*k2, 12))
