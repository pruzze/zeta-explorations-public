import sys, numpy as np
sys.path.insert(0, '/Users/pruzze/Dev/zeta-explorations/audit-242/scripts')
from common import *
c0 = 2*np.log(2) - 1
print("c0 = 2log2-1 =", c0, " c0*2/3 =", c0*2/3)

print("\n== Reconciliation m(lambda1)-m(lambda) at log q = 100 ==")
for eps0 in [0, 0.5, 1, 2]:
    logq = 100.0
    l = ell(logq, eps0); la = lam(logq); L = la*l
    l1 = l + c0; la1 = L/l1
    ident = (c0/L)*(1 - la*la1/3)
    direct = m_flat(la1) - m_flat(la)
    print(f"eps0={eps0}: l={l:.3f} lambda={la:.5f} L={L:.3f} lambda1={la1:.5f}  identity={ident:.6f}  direct={direct:.6f}  c0/L={c0/L:.6f}  1/LL={1/np.log(logq):.4f} (2/3)/LL={2/3/np.log(logq):.4f}  ratio (1/LL)/diff={1/np.log(logq)/ident:.1f}  ratio ((2/3)/LL)/diff={2/3/np.log(logq)/ident:.1f}")

print("\n== Taper factors of the flat-top with the rho_B ramp, w = 1 ==")
def v_of(L):
    return lambda s: rho_B(L*(0.5 - np.abs(s)))**2
for L in [20, 50, 86, 100, 200, 400, 1000, 4000]:
    v = v_of(L)
    # a = int v, b = int v^2, J = iint |s-s'| v v'
    xs, ws = panels([-0.5, -0.5+1.0/L, 0.5-1.0/L, 0.5], 40, 16)
    V = v(xs)
    a = float((V*ws).sum()); b = float((V**2*ws).sum())
    for la in [0.78, 1.0]:
        mT = m_lambda(v, la, edges=[-0.5, -0.5+1.0/L, 0.5-1.0/L, 0.5], npanel=40, nnode=16)
        J = (mT*la*a*a - b)/la**2
        print(f"L={L:5d} lambda={la}: a={a:.6f} (1-a)L={(1-a)*L:.4f}  b={b:.6f} (1-b)L={(1-b)*L:.4f}  J={J:.6f} (1/3-J)L={(1/3-J)*L:.4f}  m_T={mT:.6f} m={m_flat(la):.6f}  (m_T-m)*L={(mT-m_flat(la))*L:.4f}")

print("\n== Off-diagonal term: manuscript's scale vs the (a^2 L^2)-corrected scale, log q = 100 ==")
for eps0 in [0.5, 1, 2]:
    logq = 100.0
    l = ell(logq, eps0); la = lam(logq); L = la*l; T = T_of(logq, eps0)
    man = 8*np.pi**2*la*(la*l+2)/T
    # corrected: 4 pi b L (L+2) / (a^2 L^2 avgN), avgN = T/(2pi) * (l + c0); use b<=1, a>=1-2/L
    a_lo = 1 - 2/L
    avgN = T/(2*np.pi)*(l + c0)
    corr = 4*np.pi*L*(L+2)/(a_lo**2*L**2*avgN)
    # with the true per-pair constant bL/pi instead of 2 pi b L (factor 2 pi^2 smaller)
    corr_true = corr/(2*np.pi**2)
    print(f"eps0={eps0}: T={T:.3e} l={l:.2f} L={L:.2f}  manuscript={man:.4e}  corrected(2pi bL weight)={corr:.4e}  ratio={man/corr:.1f} (~a^2 L^2={a_lo**2*L**2:.1f})  corrected(bL/pi weight)={corr_true:.4e}  buffer 6D0/T={6*D0(logq,eps0)/T:.4e}  (2/3)/LL={2/3/np.log(logq):.4e}")

print("\n== Crossovers as printed (manuscript's formula) ==")
def offdiag(logq, eps0):
    l = ell(logq, eps0); la = lam(logq); L = la*l; T = T_of(logq, eps0)
    return 8*np.pi**2*la*(la*l+2)/T
for eps0 in [0.5, 1, 2]:
    f1 = lambda x: offdiag(x*np.log(10), eps0) - 2/3/np.log(x*np.log(10))
    f2 = lambda x: offdiag(x*np.log(10), eps0) - 6*D0(x*np.log(10), eps0)/T_of(x*np.log(10), eps0)
    r1 = roots_in(lambda x: np.array([f1(t) for t in np.atleast_1d(x)]) if hasattr(x,'__len__') else f1(x), 4, 60, 20000)
    r2 = roots_in(lambda x: np.array([f2(t) for t in np.atleast_1d(x)]) if hasattr(x,'__len__') else f2(x), 4, 60, 20000)
    print(f"eps0={eps0}: off-diag > (2/3)/LL until log10 q = {r1}   off-diag > buffer until log10 q = {r2}")

print("\n== Corrected off-diagonal vs (2/3)/LL and buffer over log10 q in [4, 400] ==")
def offdiag_corr(logq, eps0):
    l = ell(logq, eps0); la = lam(logq); L = la*l; T = T_of(logq, eps0)
    a_lo = 1 - 2/L
    avgN = T/(2*np.pi)*(l + c0)
    return 4*np.pi*L*(L+2)/(a_lo**2*L**2*avgN)
for eps0 in [0.5, 1, 2]:
    xs = np.linspace(4, 400, 4000)
    lq = xs*np.log(10)
    oc = np.array([offdiag_corr(t, eps0) for t in lq])
    r_ll = oc / (2/3/np.log(lq))
    r_buf = oc / np.array([6*D0(t,eps0)/T_of(t,eps0) for t in lq])
    print(f"eps0={eps0}: max over log10 q in [4,400] of corrected/((2/3)/LL) = {r_ll.max():.3e} at log10 q={xs[r_ll.argmax()]:.1f};  max corrected/buffer = {r_buf.max():.3e}")

print("\n== A8 roots with the manuscript's terms (largest root) ==")
def A8_new(logq, eps0):
    la, l, T = lam(logq), ell(logq, eps0), T_of(logq, eps0)
    lhs = offdiag(logq, eps0) + 6*D0(logq, eps0)/T + 4*l/T + 4*np.exp(-logq/2)
    return lhs - H(la)
def A8_corr(logq, eps0):
    la, l, T = lam(logq), ell(logq, eps0), T_of(logq, eps0)
    lhs = offdiag_corr(logq, eps0) + 6*D0(logq, eps0)/T + 4*l/T + 4*np.exp(-logq/2)
    return lhs - H(la)
for eps0 in [0.5, 1, 2]:
    g = lambda x: A8_new(x*np.log(10), eps0)
    gc = lambda x: A8_corr(x*np.log(10), eps0)
    r = roots_in(lambda x: np.array([g(t) for t in np.atleast_1d(x)]) if hasattr(x,'__len__') else g(x), 1.5, 40, 40000)
    rc = roots_in(lambda x: np.array([gc(t) for t in np.atleast_1d(x)]) if hasattr(x,'__len__') else gc(x), 1.5, 40, 40000)
    print(f"eps0={eps0}: A8 roots (manuscript terms) log10 q = {[round(t,2) for t in r]};  with corrected off-diagonal: {[round(t,2) for t in rc]}")

print("\n== Buffer term closed form check ==")
for eps0 in [0.5,1,2]:
    logq = 1000.0
    print(f"eps0={eps0}, log q=1000: 6D0/T={6*D0(logq,eps0)/T_of(logq,eps0):.5e}  (27/32)(1+eps0/4)^2 (log q)^-eps0 = {27/32*(1+eps0/4)**2*logq**(-eps0):.5e}  lambda^2 (l/log q)^2 = {lam(logq)**2*(ell(logq,eps0)/logq)**2:.5f}")

print("\n== (R2) relative error with C_rho^2-sized constant at log q = 100 (order of magnitude only) ==")
for eps0 in [0.5,1,2]:
    logq=100.0; T=T_of(logq,eps0); L=lam(logq)*ell(logq,eps0)
    print(f"eps0={eps0}: (2+eps0)(LL)^2/T = {(2+eps0)*np.log(logq)**2/T:.3e};  times C_rho^2 = {(2+eps0)*np.log(logq)**2/T*C_RHO**2:.3e};  1/L = {1/L:.3e}")

print("\n== Trace error: O(l)/avgN vs l/T ==")
for eps0 in [0.5,1,2]:
    logq=100.0; T=T_of(logq,eps0); l=ell(logq,eps0); avgN=T/(2*np.pi)*(l+c0)
    print(f"eps0={eps0}: l/avgN = {l/avgN:.3e}   l/T = {l/T:.3e}   ratio = {(l/T)/(l/avgN):.1f}")
