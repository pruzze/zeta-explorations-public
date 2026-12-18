# Verification of every number introduced by batch 2.5.1 (mpmath, 30 digits).
from mpmath import mp, mpf, mpc, exp, quad, log, pi, cos, sqrt, digamma, inf, re
mp.dps = 30
h = lambda t: exp(-1/t) if t > 0 else mpf(0)
Ib = quad(lambda t: h(t)*h(1-t), [0, mpf(1)/2, 1])
print("I_b                      =", mp.nstr(Ib, 22))
C2 = (2*exp(mpf(9)/2)/Ib)**2
print("C_rho^2                  =", mp.nstr(C2, 12), "<= 6.56e8:", C2 <= mpf('6.56e8'))
print("1.05^2 C_rho^2           =", mp.nstr(mpf('1.05')**2*C2, 12), "<= 7.24e8:", mpf('1.05')**2*C2 <= mpf('7.24e8'))
print("1.048722^2               =", mp.nstr(mpf('1.048722')**2, 8), "<= 1.1025")
d = log(mpf(3)/2)/(2*pi)
print("log(3/2)/(2 pi)          =", mp.nstr(d, 10), " 1.34 + it =", mp.nstr(mpf('1.34')+d, 10), "<= 1.41")
print("1.41/(1/2-0.4775)        =", mp.nstr(mpf('1.41')/(mpf(1)/2-mpf('0.4775')), 8), " -> l >= 63;  0.4775*63+1.41 =", mp.nstr(mpf('0.4775')*63+mpf('1.41'),8), "<= 31.5")
print("(2/3) cos(1/sqrt2)       =", mp.nstr(mpf(2)/3*cos(1/sqrt(2)), 12), ">= 0.5068")
print("2 log(32.6/31.3)         =", mp.nstr(2*log(mpf('32.6')/mpf('31.3')), 10), "< 0.09")
print("1/0.7636^2               =", mp.nstr(1/mpf('0.7636')**2, 10), "<= 1.72")
# Binet second formula check at a sample point, and the crude bound on a grid
def binet(z):
    return log(z) - 1/(2*z) - 2*quad(lambda u: u/((u*u+z*z)*(exp(2*pi*u)-1)), [0, 1, 5, inf])
z = mpc(mpf(1)/4, mpf(1)/2)
print("Binet vs digamma at 1/4+i/2:", mp.nstr(abs(binet(z)-digamma(z)), 5))
print("int_0^inf u/(e^{2 pi u}-1) du =", mp.nstr(quad(lambda u: u/(exp(2*pi*u)-1), [0,1,5,inf]), 15), " 1/24 =", mp.nstr(mpf(1)/24, 15))
worst = 0
for a in (mpf(1)/4, mpf(3)/4):
    tau = mpf(1)
    while tau < 2000:
        lhs = abs(re(digamma(mpc(a, tau/2))) - log(tau/2))
        rhs = 2*a*a/tau**2 + 1/tau + 1/(12*a*tau)
        worst = max(worst, lhs/rhs)
        tau *= mpf('1.01')
    print("a =", a, " bound at tau=1:", mp.nstr(2*a*a + 1 + 1/(12*a), 8), " /(2 pi) =", mp.nstr((2*a*a + 1 + 1/(12*a))/(2*pi), 8))
print("sup |Re psi - log(tau/2)| / bound on [1,2000]:", mp.nstr(worst, 6), "(must be <= 1)")
print("5/(2 pi) =", mp.nstr(5/(2*pi), 8), " psi(1/4) =", mp.nstr(digamma(mpf(1)/4), 10))
# asymptote -1/(48 pi)
for tau in (mpf(50), mpf(400), mpf(4000)):
    for kap in (0, 1):
        f = (re(digamma(mpc(mpf(1)/4+mpf(kap)/2, tau/2))) - log(tau/2))/(2*pi)
        print("tau", tau, "kappa", kap, " tau^2 f * 48 pi =", mp.nstr(tau**2*f*48*pi, 12))
