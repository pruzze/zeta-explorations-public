import sys, numpy as np
sys.path.insert(0, '/Users/pruzze/Dev/zeta-explorations/audit-242/scripts')
from common import *
from mpmath import mp, mpf, psi, log as mlog, pi as mpi, quad as mquad, exp as mexp, sqrt as msqrt, inf
mp.dps = 30
print("C_rho =", C_RHO, " I_b =", I_B)
# Envelope of B.6: psi(r) = min(||phi||_1, C_rho (1+r)/r exp(-(2/3) sqrt r)), w=1, ||phi||_1 = a L ~ L-1.158
def gev(r): return C_RHO_MP*(1+r)/r*mexp(-mpf(2)/3*msqrt(r))
for L in [86, 400, 4000, 1e5, 1e6]:
    phi1 = mpf(L) - mpf('1.1581')  # ||phi||_1 = L - 2 w (1 - int rho_B) = L - 1 (int rho_B = 1/2)... use L-1
    phi1 = mpf(L) - 1
    # crossover r0: gev(r0) = phi1
    from mpmath import findroot
    r0 = findroot(lambda r: gev(r) - phi1, (mpf(C_RHO)/phi1, ) if C_RHO/phi1 < 1 else (50,))
    Psi0 = phi1*r0 + mquad(gev, [r0, 4*r0, 100*r0, inf])
    # tail constant sup_Delta Delta * int_Delta^inf psi
    best = 0; bestD = None
    for D in [0.5,1,2,5,10,20,30,50,80,120,200,400,800]:
        if D <= r0:
            tail = phi1*(r0 - D) + mquad(gev, [r0, 4*r0, 100*r0, inf])
        else:
            tail = mquad(gev, [D, 4*D, 100*D, inf])
        val = D*tail
        if val > best: best, bestD = val, D
    print(f"L={L:>8}: r0={float(r0):.3f}  Psi0={float(Psi0):.4e}  Psi0/log L={float(Psi0)/np.log(L):.4e}  tail const C2 := sup Delta*int_Delta psi ~ {float(best):.4e} at Delta={bestD}")

print("\n== Prop 7.3(b): sup over |tau|>=1 of |mu_chi - (1/2pi) log(q|tau|/2pi)| tau^2 ==")
def rem(tau, kappa):
    return (psi(0, mpf(1)/4 + mpf(kappa)/2 + 1j*mpf(tau)/2).real - mlog(mpf(tau)/2))/(2*mpi)
for kappa in [0,1]:
    vals = [(t, float(abs(rem(t,kappa))*t**2)) for t in [1,1.5,2,3,5,10,100]]
    print(f"kappa={kappa}: |rem|*tau^2 at tau=1,1.5,2,3,5,10,100:", [round(v,5) for _,v in vals], " 1/(48 pi)=", float(1/(48*mpi)))

print("\n== Lemma F(iv) constant: 1/(2pi)+1/pi =", 1/(2*np.pi)+1/np.pi, "; l with 0.4775 l + 1.34 <= l/2:", 1.34/(0.5-0.4775))
print("== Source c_rho for rho_B: ||rho'||_inf, ||rho''||_1 ==")
hb = np.exp(-4.0)/I_B
print("max rho_B' = h(1/2)^2/I_b =", hb, "; ||rho''||_1 = 2 max rho' =", 2*hb, "; c_rho = 4||rho'||_inf+4||rho''||_1 =", 4*hb + 8*hb)
print("== ||phi''||_1 = 2||rho''||_1 =", 4*hb)
