# Model test (nu == 1): true size of E1, E2 of B.6 versus the upper bound L^3*Psi0.
import numpy as np, sys
from mpmath import mp, mpf, exp, quad
mp.dps = 25
h = lambda t: exp(-1/t) if t > 0 else mpf(0)
Ib = quad(lambda t: h(t)*h(1-t), [0, 0.5, 1])
xg, wg = np.polynomial.legendre.leggauss(96)
tn = 0.5*(xg+1); wn = 0.5*wg
rho = np.array([float(quad(lambda t: h(t)*h(1-t), [0, mpf(float(x))])/Ib) for x in tn])
def ramp_tr(r, p):   # int_0^1 rho^p(t) e^{-i t r} dt
    r = np.asarray(r, dtype=float)
    out = np.empty(r.shape, dtype=complex)
    flat = r.ravel(); res = np.empty(flat.shape, dtype=complex)
    wr = wn*rho**p
    for i in range(0, flat.size, 200000):
        seg = flat[i:i+200000]
        res[i:i+200000] = np.exp(-1j*np.outer(seg, tn)) @ wr
    return res.reshape(r.shape)
def FT(r, L, p):  # p=1: phihat ; p=2: Phi
    r = np.asarray(r, dtype=float)
    rs = np.where(np.abs(r) < 1e-12, 1e-12, r)
    flat = 2*np.sin(rs*(L/2-1))/rs
    return flat + 2*np.real(np.exp(1j*L*r/2)*ramp_tr(r, p))
def run(L, T):
    hh = 2*np.pi/L; d = int(np.floor(L*T/(2*np.pi)))
    tk = T + hh*np.arange(d)
    # GL panels on I
    pw = min(0.05, 1.5/L); npan = int(np.ceil(T/pw)); pw = T/npan
    x8, w8 = np.polynomial.legendre.leggauss(8)
    nodes = (T + pw*(np.arange(npan)[:,None] + 0.5*(x8[None,:]+1))).ravel()
    wts = np.tile(0.5*pw*w8, npan)
    A = FT(nodes[:,None]-tk[None,:], L, 1)
    GI = (A*wts[:,None]).T @ A
    S_II = np.sum(GI**2)                       # iint_{IxI} K_d^2
    # iint_{R^2} K_d^2 = sum (2 pi Phi(tau_k - tau_l))^2
    PhiL = FT(hh*np.arange(-(d-1), d), L, 2)
    cnt = d - np.abs(np.arange(-(d-1), d))
    S_RR = (2*np.pi)**2*np.sum(cnt*PhiL**2)
    # L^2 iint_{IxI} Phi^2 = L^2 * 2 int_0^T (T-x) Phi(x)^2 dx
    nodes2 = (pw*(np.arange(npan)[:,None] + 0.5*(x8[None,:]+1))).ravel()
    Ph = FT(nodes2, L, 2)
    S_inf = L**2*2*np.sum(wts*(T-nodes2)*Ph**2)
    a = (L-2+2*np.sum(wn*rho**2))/L; b = (L-2+2*np.sum(wn*rho**4))/L
    C2 = 31.2649; Psi0 = 4+2*np.log(C2*L/4)
    E1 = S_II - S_inf; E2 = S_RR - S_II
    print(f"L={L:4d} T={T} d={d}  main=L^2*iintPhi^2={S_inf:.6e} (2pi b L^3 T={2*np.pi*b*L**3*T:.6e})")
    print(f"     E1={E1:.5e}  E2={E2:.5e}  E1+E2={E1+E2:.5e}")
    print(f"     E1/(L^2 log L)={E1/(L**2*np.log(L)):.4f}  E2/(L^2 log L)={E2/(L**2*np.log(L)):.4f}  |E1|/(L^3 Psi0)={abs(E1)/(L**3*Psi0):.5f}  E2/(L^3 Psi0 log T)={E2/(L**3*Psi0*np.log(T)):.5f}")
for L in (16, 32, 64, 128):
    run(L, 30.0)
run(64, 60.0)
