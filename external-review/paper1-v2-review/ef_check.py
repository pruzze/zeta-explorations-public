import sys, site, math
sys.path.append(site.getusersitepackages())
import mpmath as mp
mp.mp.dps = 20
# 1. |e_kappa(t)| <= log(|t|+2) + 6, e_kappa(t) = Re psi(1/4+kappa/2+it/2) - log pi ; also |psi(1/4+iy)-psi(3/4+iy)| <= pi
worst = [0, 0]; worstdiff = 0
for i in range(0, 4001):
    t = i*0.01 if i <= 2000 else 20 + (i-2000)*0.5
    for kap in (0, 1):
        e = mp.re(mp.digamma(mp.mpf(1)/4 + mp.mpf(kap)/2 + 1j*t/2)) - mp.log(mp.pi)
        worst[kap] = max(worst[kap], abs(e)/(mp.log(t+2)+6))
    worstdiff = max(worstdiff, abs(mp.digamma(mp.mpf(1)/4+1j*t/2) - mp.digamma(mp.mpf(3)/4+1j*t/2)))
print("max |e_kappa(t)|/(log(|t|+2)+6):", worst, " max |psi(1/4+iy)-psi(3/4+iy)| =", worstdiff, "(pi =", mp.pi, ")")
# 2. Explicit formula for chi = Legendre symbol mod 5 (even, real), new weight k=2, T=10, sigma=1.
q = 5; chi = [0, 1, -1, -1, 1]; k = 2; T = mp.mpf(10); s = mp.mpf(1)
def L(z): return mp.dirichlet(z, chi)
def Xi(t):  # real for real t since epsilon(chi) = 1
    z = mp.mpf('0.5') + 1j*t
    v = (mp.mpf(q)/mp.pi)**(z/2) * mp.gamma(z/2) * L(z)
    return mp.re(v)
# zeros up to 19
zeros = []; prev_t = mp.mpf('0.0001'); prev = Xi(prev_t); t = prev_t
while t < 19:
    t += mp.mpf('0.02'); cur = Xi(t)
    if cur*prev < 0:
        zeros.append(mp.findroot(Xi, (t-mp.mpf('0.02'), t), solver='bisect', tol=1e-18))
    prev = cur
print("zeros of L(s,chi_5) with 0<gamma<19:", [mp.nstr(z, 12) for z in zeros], "count", len(zeros))
def G(u): return mp.exp(-u*u/(s*s))/(s*mp.sqrt(mp.pi))
def wfun(t):
    f = lambda u: G(t-u)*((mp.mpf(1)/4+t*t)/(mp.mpf(1)/4+u*u))**k
    return mp.quad(f, mp.linspace(-T, T, 21))
lhs = 2*sum(wfun(g) for g in zeros)   # zeros symmetric +-gamma
# archimedean term (1/2pi) int ell_0(1/2+it) w(t) dt, ell_0 = log(q/pi) + Re psi(1/4 + it/2)
ell = lambda t: mp.log(mp.mpf(q)/mp.pi) + mp.re(mp.digamma(mp.mpf(1)/4 + 1j*t/2))
arch = mp.quad(lambda t: ell(t)*wfun(t), mp.linspace(-T-8*s, T+8*s, 41))/(2*mp.pi)
# prime sum: 2 sum Lambda(n) chi(n) n^{-1/2} what(log n), what(u) = (1/2pi) int w(tau) cos(tau u) dtau
# tabulate w on Gauss-Legendre nodes on [-T-8s, T+8s] (w even: use [0, T+8s] and cos), then what(u) as a dot product
# composite Gauss-Legendre by hand (float precision suffices for the prime sum)
def gl_nodes(n):
    xs, ws = [], []
    for i in range(1, n+1):
        x = math.cos(math.pi*(i-0.25)/(n+0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for j in range(2, n+1):
                p0, p1 = p1, ((2*j-1)*x*p1-(j-1)*p0)/j
            dp = n*(x*p1-p0)/(x*x-1); dx = p1/dp; x -= dx
            if abs(dx) < 1e-15: break
        xs.append(x); ws.append(2/((1-x*x)*dp*dp))
    return xs, ws
X0, W0 = gl_nodes(60)
pieces = 60; a = 0.0; b = float(T+8*s); h = (b-a)/pieces
taus, wts, wv = [], [], []
for p in range(pieces):
    lo = a + p*h; mid = lo + h/2
    for xi, wi in zip(X0, W0):
        tau = mid + (h/2)*xi
        taus.append(tau); wts.append(wi*h/2); wv.append(float(wfun(mp.mpf(tau))))
def what(u):  # (1/2pi) int_R w(tau) cos(tau u) dtau = (1/pi) int_0^inf ...
    return sum(wt*wq*math.cos(tau*u) for tau, wt, wq in zip(taus, wts, wv))/math.pi
print("check what(0) = m(w):", what(0.0), " direct:", float(mp.quad(wfun, mp.linspace(-T-8*s, T+8*s, 41))/(2*mp.pi)))
# sieve Lambda(n) for n <= e^13
NMAX = int(math.exp(13.0)) + 1
spf = list(range(NMAX+1))
for i in range(2, int(NMAX**0.5)+1):
    if spf[i] == i:
        for j in range(i*i, NMAX+1, i):
            if spf[j] == j: spf[j] = i
prime_sum = 0.0
for n in range(2, NMAX+1):
    p = spf[n]; m = n
    while m % p == 0: m //= p
    if m == 1:  # n is a power of p
        c = chi[n % q]
        if c != 0:
            prime_sum += math.log(p) * c / math.sqrt(n) * what(math.log(n))
rhs = float(arch) - 2*prime_sum
print("LHS sum_rho w(gamma) =", float(lhs))
print("RHS arch - 2*prime   =", rhs, "  (arch =", float(arch), ", prime part =", 2*prime_sum, ")")
print("difference =", float(lhs) - rhs)
