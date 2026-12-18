from mpmath import mp, mpf, digamma, log, pi, mpc, findroot, diff, factorial, exp, sqrt, floor
mp.dps = 30
def f(tau, kappa):
    return (digamma(mpc(mpf(1)/4 + mpf(kappa)/2, tau/2)).real - log(tau/2))/(2*pi)
for kappa in (0,1):
    print("kappa", kappa, "tau=1: f*tau^2 =", mp.nstr(f(mpf(1),kappa), 12))
# scan g(tau)=tau^2*f on [1, 200]
best = {}
for kappa in (0,1):
    mx = (mpf(0), None); 
    t = mpf(1)
    vals=[]
    while t <= 400:
        g = t*t*f(t,kappa)
        vals.append((t,g))
        if abs(g) > mx[0]: mx = (abs(g), t)
        t += mpf('0.005') if t < 20 else mpf('0.5')
    print("kappa", kappa, "max |tau^2 f| on [1,400] =", mp.nstr(mx[0], 10), "at tau =", mx[1])
    # sign changes
    sc = [mp.nstr(vals[i][0],6) for i in range(len(vals)-1) if vals[i][1]*vals[i+1][1] < 0]
    print("   sign changes near", sc, " value at 400:", mp.nstr(vals[-1][1],10), " -1/(48pi) =", mp.nstr(-1/(48*pi),10))
    # print some samples
    for tt in (1,1.2,1.5,2,3,5,10,50):
        print("    tau", tt, mp.nstr(mpf(tt)**2*f(mpf(tt),kappa), 10))
# derivative of g at 1 for kappa=0
g0 = lambda t: t*t*f(t,0)
print("g0'(1) =", mp.nstr(diff(g0, 1), 8))
g1 = lambda t: t*t*f(t,1)
print("g1'(1) =", mp.nstr(diff(g1, 1), 8))
# the unsquared sup of |f| itself for |tau|<1 irrelevant.
# A.3 inequality check: min_k (k+1)(k!)^2 (9/x)^k <= e^{9/2}(1+x) e^{-2/3 sqrt x}
worst = 0
x = mpf(1)
while x < 1e7:
    k = int(floor(sqrt(x)/3)) + 1
    lhs = (k+1)*factorial(k)**2*(9/x)**k
    rhs = exp(mpf(9)/2)*(1+x)*exp(-mpf(2)/3*sqrt(x))
    worst = max(worst, lhs/rhs)
    x *= mpf('1.003')
print("A.3: sup lhs/rhs over x in [1,1e7] ~", mp.nstr(worst, 8))
