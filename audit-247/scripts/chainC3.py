from mpmath import mp, mpf, psi, log as mlog, pi as mpi, findroot
mp.dps = 30
def rem(tau, kappa):
    return (psi(0, mpf(1)/4 + mpf(kappa)/2 + 1j*mpf(tau)/2).real - mlog(mpf(tau)/2))/(2*mpi)
for kappa in [0,1]:
    vals = [(t, float(abs(rem(t,kappa))*t**2)) for t in [1,1.2,1.5,2,3,5,10,100,1000]]
    print(f"kappa={kappa}: |rem|*tau^2 at tau=1,1.2,1.5,2,3,5,10,100,1000:", [round(v,5) for _,v in vals])
print("1/(48 pi) =", float(1/(48*mpi)))
import numpy as np
I_B = 0.0070298584066096565
hb = np.exp(-4.0)/I_B
print("max rho_B' =", hb, " ||rho_B''||_1 =", 2*hb, " source c_rho = 4||rho'||_inf + 4||rho''||_1 =", 12*hb, " ||phi''||_1 = 2||rho''||_1 =", 4*hb)
print("source Psi0 = 4 + 2 log(c_rho L/4) at L=86,400,4000:", [round(4+2*np.log(12*hb*L/4),2) for L in [86,400,4000]])
