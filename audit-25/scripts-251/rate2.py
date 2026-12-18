# Direct finite-L evaluation of m_lambda(v*rho^2) in float64 (no first-order expansion).
import numpy as np
from mpmath import mp, mpf, exp, quad
mp.dps = 25
h = lambda t: exp(-1/t) if t > 0 else mpf(0)
Ib = quad(lambda t: h(t)*h(1-t), [0, 0.5, 1])
xg, wg = np.polynomial.legendre.leggauss(120)
t = 0.5*(xg+1); w = 0.5*wg
rho = np.array([float(quad(lambda u: h(u)*h(1-u), [0, mpf(float(x))])/Ib) for x in t])
def m_finite(L, lam, flat=False):
    k = np.sqrt(2)*lam; s = 0.5 - t/L
    v = np.ones_like(s) if flat else np.cos(k*s)
    d = v*(1-rho**2)
    if flat:
        Iv, Iv2, vKv = 1.0, 1.0, 1/3; Kv = s*s + 0.25
    else:
        th = lam/np.sqrt(2)
        Iv = np.sqrt(2)*np.sin(th)/lam; Iv2 = (1+np.sin(k)/k)/2
        G0 = np.cos(th)+th*np.sin(th); Kv = (G0-np.cos(k*s))/lam**2; vKv = (G0*Iv-Iv2)/lam**2
    m0 = np.sum(w*d)/L; m1 = np.sum(w*s*d)/L
    dKv = 2*np.sum(w*d*Kv)/L
    same = np.sum((w*d)[:,None]*(w*d)[None,:]*np.abs(t[:,None]-t[None,:]))/L**3
    dKd = 2*same + 4*m0*m1
    Iw = Iv-2*m0; Iw2 = Iv2 - 2*np.sum(w*v**2*(1-rho**4))/L
    return (Iw2 + lam**2*(vKv-2*dKv+dKd))/(lam*Iw**2)
for lam in (1.0, 0.9):
    th = lam/np.sqrt(2); ms = (1/np.tan(th)+th)/np.sqrt(2)
    print("MT lam=%.1f:" % lam, ["L=%d: %.7f" % (L, L*(m_finite(L, lam)-ms)) for L in (50, 400, 3200, 25600)])
print("flat lam=1:", ["L=%d: %.7f" % (L, L*(m_finite(L, 1.0, True)-4/3)) for L in (50, 400, 3200, 25600)])
print("int_0^1 (1-rho^2)^2 =", np.sum(w*(1-rho**2)**2))
