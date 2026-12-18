from mpmath import mp, mpf, exp, log, pi, sqrt, cot, findroot, quad, cos
mp.dps = 30
Ib = mpf('0.0070298584066096562392')
Crho2 = (2*exp(mpf(9)/2)/Ib)**2
def params(lq, eps):
    LL = log(lq); lam = 1 - 1/LL
    T = lq**(2+eps); l = lq + log(T) - log(2*pi); L = lam*l
    D0 = (3*lam/8)**2*(1+eps/4)**2*l**2
    return lam, T, l, L, D0
def A7(lq, eps, C2=Crho2):
    lam, T, l, L, D0 = params(lq, eps)
    return log(C2) + log(L*D0*(lq+log(T))) - lam*eps*l/8   # <=0 required
def H(lam): return 2 - 1/lam - lam/3
def Hs(lam):
    th = lam/sqrt(2); return 2 - (cot(th)+th)/sqrt(2)
def A8(lq, eps, a=None, Hf=H):
    lam, T, l, L, D0 = params(lq, eps)
    aa = (1-2/L) if a is None else a
    lhs = 8*pi**2*(lam*l+2)/(aa**2*lam*l**2*T) + 6*D0/T + 4*l/T + 4*exp(-lq/2)
    return lhs - Hf(lam)   # <0 required
def largest_root(F, lo, hi, n=20000):
    # scan downward from hi for sign change
    xs = [lo + (hi-lo)*i/n for i in range(n+1)]
    prev = F(xs[-1])
    for i in range(n-1, -1, -1):
        cur = F(xs[i])
        if prev < 0 and cur >= 0:
            return findroot(F, (xs[i], xs[i+1]), solver='bisect', tol=1e-20, maxsteps=200)
        prev = cur
    return None
ln10 = log(10)
for eps in (mpf('0.5'), mpf(1), mpf(2)):
    r7 = largest_root(lambda x: A7(x, eps), mpf(10), mpf(2000))
    r7m = largest_root(lambda x: A7(x, eps, Crho2*mpf('1.1025')), mpf(10), mpf(2000))
    r7k = largest_root(lambda x: A7(x, eps, Crho2*mpf('1.048722')**2), mpf(10), mpf(2000))
    r8 = largest_root(lambda x: A8(x, eps), mpf(4), mpf(60), 5000)
    r8m = largest_root(lambda x: A8(x, eps, a=mpf('0.7636'), Hf=Hs), mpf(4), mpf(60), 5000)
    r8m2 = largest_root(lambda x: A8(x, eps, Hf=Hs), mpf(4), mpf(60), 5000)
    print("eps", eps, " A7 root log10 q:", mp.nstr(r7/ln10, 7), " MT(1.1025):", mp.nstr(r7m/ln10, 7), " MT(kappa^2 exact):", mp.nstr(r7k/ln10,7),
          " | A8 root:", mp.nstr(r8/ln10, 5), " A8 MT a=0.7636,H*:", mp.nstr(r8m/ln10, 5), " A8 a=1-2/L,H*:", mp.nstr(r8m2/ln10,5))
# lambda >= 8/9 threshold etc
print("e^{e^9} log10:", mp.nstr(exp(9)/ln10, 8))
# Psi0 numbers
for C2 in (mpf('31.3'), mpf('32.6'), mpf('31.2648781742')):
    print("C2", C2, " 4+2log(C2*86/4) =", mp.nstr(4+2*log(C2*86/4), 6))
