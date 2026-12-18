from mpmath import mp, mpf, exp, quad, digamma, log, pi, cos, sin, tan, cot, sqrt, linspace, findroot, cosh, e
mp.dps = 40
h = lambda t: exp(-1/t) if t > 0 else mpf(0)
Ib = quad(lambda t: h(t)*h(1-t), [0, mpf(1)/2, 1])
print("I_b =", mp.nstr(Ib, 20))
print("1/I_b =", mp.nstr(1/Ib, 15))
Crho = 2*exp(mpf(9)/2)/Ib
print("C_rho =", mp.nstr(Crho, 15), " C_rho^2 =", mp.nstr(Crho**2, 15))
print("with printed I_b=7.0299e-3: C_rho =", mp.nstr(2*exp(mpf(9)/2)/mpf('7.0299e-3'),12))
rp = exp(-4)/Ib
print("||rho_B'||_inf = e^-4/I_b =", mp.nstr(rp, 15))
print("4*rp (int|rho''| two ramps) =", mp.nstr(4*rp, 12), " C2 = 4rp+4*2rp =", mp.nstr(12*rp, 12))
# rho_B
def rhoB(x):
    if x <= 0: return mpf(0)
    if x >= 1: return mpf(1)
    return quad(lambda t: h(t)*h(1-t), [0, x])/Ib
k2 = quad(lambda t: 1-rhoB(t)**2, [0, 0.25, 0.5, 0.75, 1])
k4 = quad(lambda t: 1-rhoB(t)**4, [0, 0.25, 0.5, 0.75, 1])
print("kappa2 = int(1-rho^2) =", mp.nstr(k2, 15), " kappa4 =", mp.nstr(k4, 15))
th = 1/sqrt(2)
print("MT rate const lam=1: cot^2(th)(2k2-k4) =", mp.nstr(cot(th)**2*(2*k2-k4), 12))
lam = mpf('0.9'); th9 = lam/sqrt(2)
print("MT rate const lam=0.9:", mp.nstr(lam*cot(th9)**2*(2*k2-k4), 12))
print("flat rate const lam=1: (10/3)k2-2k4 =", mp.nstr(mpf(10)/3*k2-2*k4, 12))
print("m*(1) =", mp.nstr((cot(th)+th)/sqrt(2), 15), " H*(1) =", mp.nstr(2-(cot(th)+th)/sqrt(2), 15), " Hdist =", mp.nstr((3-(cot(th)+th)/sqrt(2))/2, 15))
print("(H*)'(1) =", mp.nstr(cot(th)**2/2, 15), " /2 =", mp.nstr(cot(th)**2/4, 12))
print("a_inf =", mp.nstr(sqrt(2)*sin(th), 12), " b_inf =", mp.nstr((1+sin(sqrt(2))/sqrt(2))/2, 12))
print("M0 =", mp.nstr(sqrt(cosh(mpf(4)/5)), 12), " pi/2-1/sqrt2 =", mp.nstr(pi/2-th, 10))
print("ratio (H*'-H')/(H*-H) =", mp.nstr((cot(th)**2/2-mpf(2)/3)/(2-(cot(th)+th)/sqrt(2)-mpf(2)/3), 10))
