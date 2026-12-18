"""In-repo verification of the [V2-pending] numerals (23 Aug).

(1) Honest Ingham slope: verify S(x) := sum_{k: a_k x >= e} log(a_k x)
    >= c_I * x/log^2(2+x) with c_I = 0.3897, margin printed, on a grid
    up to 10^8  (a_k = c0/(k log^2(k+2)), w = 1, c0 = 0.5297).
(2) A7-analogue roots with the v2.1 constants, like-for-like against the
    article's A7 (whose form is C^2 * L * D0 * log(qT) * e^{-lam*eps0*l/8} <= 1
    with C^2 = 6.56e8; ours drops D0 and replaces the constant):
      Ingham:  C = 4*(10 + sqrt(10)*327)         (C_dbl=4, C_col=10, C4+C5=327, C_E=1)
      K-box:   C = 3.1*(1 + sqrt(1)*(C4K+C5K))   (C4K+C5K = 4*sqrt(K)*(log(5K)-1), K=ceil(lam*l/4*(1+eps0/4)))
    Solve C * L * log(qT) * exp(-lam*eps0*l/8) <= 1 for log10(q0), with
    T = (log q)^(2+eps0), l = log(qT/2pi), lam = 1 - 1/loglog q, L = lam*l.
"""
import math

c0 = 0.5297
def S(x):
    s, k = 0.0, 1
    while True:
        ak = c0/(k*math.log(k+2)**2)
        v = ak*x
        if v < math.e:
            if k > 5: break
        else:
            s += math.log(v)
        k += 1
    return s

print("== (1) c_I margin check ==")
ok = True
for ex in (2,3,4,5,6,7,8):
    x = 10.0**ex
    lower = 0.3897*x/math.log(2+x)**2
    ratio = S(x)/lower
    ok = ok and ratio >= 1.0
    print(f"  x=1e{ex}: S={S(x):12.1f}  claim={lower:12.1f}  margin={ratio:.3f}")
print("  VERDICT:", "PASS (>=1 everywhere)" if ok else "FAIL")

print("== (2) A7-analogue roots ==")
def root(Cfun, eps0):
    lo, hi = 10.0, 5000.0   # log10 q
    for _ in range(200):
        mid = 0.5*(lo+hi)
        lq = mid*math.log(10)
        lam = 1 - 1/math.log(lq)
        T = lq**(2+eps0)
        l = math.log(math.exp(lq)*T/(2*math.pi)) if lq < 700 else lq + math.log(T) - math.log(2*math.pi)
        L = lam*l
        C = Cfun(lam, l, eps0)
        val = math.log(C) + math.log(L) + math.log(lq + math.log(T)) - lam*eps0*l/8
        if val > 0: lo = mid
        else: hi = mid
    return hi
C_ing = lambda lam, l, e0: 4*(10 + math.sqrt(10)*327)
def C_kbox(lam, l, e0):
    K = math.ceil(lam*l/4*(1+e0/4))
    return 3.1*(1 + 4*math.sqrt(K)*max(1.0, math.log(5*K)-1))
C_art = lambda lam, l, e0: 6.56e8 * ( (3*lam/8)**2*(1+e0/4)**2 * l**2 )  # article: C_rho^2 * D0
for eps0 in (1, 2):
    print(f"  eps0={eps0}: article-form(C_rho^2*D0) log10 q0 = {root(C_art, eps0):8.2f} | "
          f"Ingham = {root(C_ing, eps0):8.2f} | K-box = {root(C_kbox, eps0):8.2f}")
