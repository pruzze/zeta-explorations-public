from mpmath import mp, mpf, exp, quad, cos, sin, sqrt, findroot
mp.dps = 25
h = lambda t: exp(-1/t) if t > 0 else mpf(0)
Ib = quad(lambda t: h(t)*h(1-t), [0, 0.5, 1])
import functools
@functools.lru_cache(maxsize=None)
def rhoB(x):
    if x <= 0: return mpf(0)
    if x >= 1: return mpf(1)
    return quad(lambda t: h(t)*h(1-t), [0, x])/Ib
def a_mt(L, lam=mpf(1), p=2):
    L = mpf(L); k = sqrt(2)*lam/L
    if L <= 2:
        # ramps overlap; window = c^{1/2} rho with rho = rhoB(L/2-|u|) <1 everywhere
        f = lambda u: (cos(k*u)**(mpf(p)/2))*rhoB(L/2-u)**p
        return 2*quad(f, [0, L/2])/L
    flat = 2*quad(lambda u: cos(k*u)**(mpf(p)/2), [0, L/2-1])
    ramp = 2*quad(lambda t: cos(k*(L/2-t))**(mpf(p)/2)*rhoB(t)**p, [0, 0.25,0.5,0.75, 1])
    return (flat+ramp)/L
print("a_MT(L=6,lam=1) =", mp.nstr(a_mt(6), 8), " 1/a =", mp.nstr(1/a_mt(6), 6))
print("lower bound (1-2/L)cos(1/sqrt2) at L=6:", mp.nstr((1-mpf(2)/6)*cos(1/sqrt(2)), 6))
r = findroot(lambda L: a_mt(L)-mpf(1)/2, mpf('2.4'))
print("a_MT = 1/2 at L =", mp.nstr(r, 8))
for L in (6, 10, 20, 50, 86, 200, 1000):
    print(L, "a =", mp.nstr(a_mt(L), 8), " b =", mp.nstr(a_mt(L, p=4), 8), " flat a,b lower 1-2/L =", mp.nstr(1-mpf(2)/L, 6))
# flat-top exact a,b: a = 1 - 2*k2/L, b = 1 - 2*k4/L
k2 = quad(lambda t: 1-rhoB(t)**2, [0,0.25,0.5,0.75,1]); k4 = quad(lambda t: 1-rhoB(t)**4, [0,0.25,0.5,0.75,1])
print("flat: a = 1 - %s/L, b = 1 - %s/L" % (mp.nstr(2*k2, 10), mp.nstr(2*k4, 10)))
