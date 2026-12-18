#!/usr/bin/env python3
"""Chain D (thresholds) — independent recomputation from the manuscript's own
definitions (family-theorem.tex 2.4.7, Section 1 and Appendix E).  Written
without consulting audit-242/scripts; compared afterwards.

  T = (log q)^(2+e0),  l = log(qT/2pi),  lambda = 1 - 1/loglog q,  L = lambda l,
  X = e^L,  D0 = (3 lambda/8)^2 (1+e0/4)^2 l^2,  d = floor(LT/2pi),
  C_rho = 2 e^{9/2}/I_b,  I_b = int_0^1 h(t)h(1-t) dt, h = e^{-1/t},
  H(lambda) = 2 - 1/lambda - lambda/3,  H_dist = (3 - m)/2, m = 1/lambda + lambda/3.
"""
from mpmath import mp, mpf, log, exp, sqrt, pi, quad, floor, findroot, cot, tan, log10
mp.dps = 30

LN10 = log(10)

# ---------------- constants
I_b = quad(lambda t: exp(-1/t - 1/(1-t)), [0, mpf(1)/2, 1])
C_rho = 2*exp(mpf(9)/2)/I_b
print("I_b   =", I_b, "   printed 7.0299e-3")
print("C_rho =", C_rho, "  printed <= 2.6e4")
print("C_rho^2 =", C_rho**2, "  printed 6.56e8")
Csq = C_rho**2

# ---------------- parameters as functions of x = log q
def LL(x):   return log(x)
def lam(x):  return 1 - 1/log(x)
def T(x,e):  return x**(2+e)
def l(x,e):  return x + (2+e)*log(x) - log(2*pi)
def L(x,e):  return lam(x)*l(x,e)
def D0(x,e): return (3*lam(x)/8)**2*(1+e/4)**2*l(x,e)**2
def d(x,e):  return floor(L(x,e)*T(x,e)/(2*pi))
def H(la):   return 2 - 1/la - la/3
def m(la):   return 1/la + la/3
def Hdist(la): return (3 - m(la))/2

def A7_log(x,e,C2=Csq):
    # log of C^2 L D0 log(qT) e^{-lambda e0 l/8}; condition: <= 0
    return log(C2) + log(L(x,e)) + log(D0(x,e)) + log(x + (2+e)*log(x)) - lam(x)*e*l(x,e)/8

def offd(x,e): return 8*pi**2*lam(x)*(lam(x)*l(x,e)+2)/T(x,e)
def buf(x,e,k=6): return k*D0(x,e)/T(x,e)
def trace(x,e): return 4*l(x,e)/T(x,e) + 4*exp(-x/2)
def A8_gap(x,e,k=6,Hf=H):
    return offd(x,e) + buf(x,e,k) + trace(x,e) - Hf(lam(x))

def largest_root(f, lo, hi, n=20000):
    """scan in log10 q then refine (mpmath)."""
    import numpy as np
    xs = np.linspace(float(lo), float(hi), n+1)
    vals = [float(f(mpf(v)*LN10)) for v in xs]
    root = None
    for i in range(n):
        if vals[i]*vals[i+1] < 0:
            a, b = mpf(xs[i])*LN10, mpf(xs[i+1])*LN10
            r = findroot(f, (a, b), solver='bisect', tol=1e-25, maxsteps=200)
            root = r
    return root  # in log q

def all_roots(f, lo, hi, n=20000):
    import numpy as np
    xs = np.linspace(float(lo), float(hi), n+1)
    vals = [float(f(mpf(v))) for v in xs]
    out = []
    for i in range(n):
        if vals[i]*vals[i+1] < 0:
            out.append(findroot(f, (mpf(xs[i]), mpf(xs[i+1])), solver='bisect', tol=1e-25, maxsteps=200))
    return out

print()
print("=== A1-A4 at q >= 1e4 (x = log q = 9.2103), worst e0 -> 0 ===")
x4 = log(mpf(10)**4)
for e in (mpf('1e-9'), mpf('0.5'), 1, 2):
    print(f"  e0={float(e):<6} LL={float(LL(x4)):.4f} lambda={float(lam(x4)):.4f} l={float(l(x4,e)):.4f} L={float(L(x4,e)):.4f} d={int(d(x4,e))}")
# roots of A3 (L=4) and A4 (LT=2pi) in log q at e0 -> 0
r3 = all_roots(lambda x: L(x, mpf('1e-9')) - 4, 2.72, 20)
r4 = all_roots(lambda x: L(x, mpf('1e-9'))*T(x, mpf('1e-9')) - 2*pi, 2.72, 20)
print("  A3 L>=4 root (e0->0):  log q =", [float(r) for r in r3], " => q =", [float(exp(r)) for r in r3])
print("  A4 d>=1 root (e0->0):  log q =", [float(r) for r in r4], " => q =", [float(exp(r)) for r in r4])
print("  A2 LL>1: q > e^e =", float(exp(exp(1))))

print()
print("=== A5, X >= 2 half: lambda l >= log 2 ; worst case e0 -> 0 ===")
for e in (mpf('1e-9'), mpf('0.5'), 1, 2):
    rr = all_roots(lambda x: L(x,e) - log(2), 2.72, 20)
    print(f"  e0={float(e):<6} roots log q = {[float(r) for r in rr]}")
print("  printed: holds from log q > 3.37 on for every e0 <= 2")

print()
print("=== A5, size half: lambda l < log q - log 2  <=>  log T < l/LL + log pi ===")
# identity check
for x in (mpf(50), mpf(500)):
    for e in (mpf('0.5'), 2):
        lhs = lam(x)*l(x,e) - (x - log(2))
        rhs = (2+e)*log(x) - (l(x,e)/LL(x) + log(pi))
        print(f"  x={float(x)} e0={float(e)}: (lambda l - (log q - log2)) = {float(lhs):.6f} ; LL*(log T - l/LL - log pi) = {float(LL(x)*rhs):.6f}")
for e in (mpf('0.5'), 1, mpf('1.5'), 2):
    rr = all_roots(lambda x: lam(x)*l(x,e) - (x - log(2)), 2.72, 200, 40000)
    print(f"  e0={float(e):<5} sign changes of (lambda l - log q + log 2) in log q: {[round(float(r),4) for r in rr]}"
          + (f"   => holds from q > 10^{float(rr[-1]/LN10):.4f}" if rr else "  (holds throughout)"))
# eps0* such that it holds for every log q >= 3
def worst_margin(e):
    import numpy as np
    xs = [mpf(v) for v in np.linspace(3.0, 400.0, 20000)]
    return min((x - log(2)) - lam(x)*l(x,e) for x in xs)
es = findroot(worst_margin, (mpf('1.4'), mpf('1.6')), solver='bisect', tol=1e-12, maxsteps=100)
print(f"  eps0* (holds for every log q >= 3 iff e0 < eps0*) = {float(es):.7f}   printed 1.50981 (B.4: 1.509810)")
# sufficient condition log q > (2+e0) LL^2 : check implication numerically over a grid
import numpy as np
bad = []
for e in (mpf('0.5'), 1, 2, 3):
    for v in np.linspace(2.75, 400, 8000):
        x = mpf(v)
        if x > (2+e)*LL(x)**2 and not (lam(x)*l(x,e) < x - log(2)):
            bad.append((float(e), float(x)))
print("  sufficient condition log q > (2+e0)LL^2 fails to imply X<q/2 at:", bad[:5] if bad else "never (grid)")

print()
print("=== A6: D0/T ; max over q >= 1e4 ; e0=0 limit 9/64 ===")
for e in (mpf('0.5'), 1, 2):
    xs = [mpf(v) for v in np.linspace(9.2103, 3000, 60000)]
    vals = [(float(D0(x,e)/T(x,e)), float(x)) for x in xs]
    mx = max(vals)
    print(f"  e0={float(e):<4} max D0/T over q>=1e4 = {mx[0]:.5f} at log q = {mx[1]:.2f} ; at q=1e4: {float(D0(x4,e)/T(x4,e)):.5f}")
print("  printed: D0/T <= 0.035 for every q >= 1e4 at e0 in {0.5,1,2}")
print("  9/64 =", 9/64, "  printed 0.1407")
# D0 >= 1 root (Lemma tail lower hypothesis), e0 -> 0
r = all_roots(lambda x: D0(x, mpf('1e-9')) - 1, 2.72, 20)
print("  D0 >= 1 root (e0->0): log q =", [float(v) for v in r])

print()
print("=== Table 2: A7 largest roots (log10 q), and A8 roots ===")
A7r = {}
for e, hi in ((mpf('0.5'), 500), (mpf(1), 300), (mpf(2), 150)):
    r7 = largest_root(lambda x: A7_log(x,e), 1.5, hi, 40000)
    r8 = largest_root(lambda x: A8_gap(x,e), 1.5, hi, 40000)
    A7r[float(e)] = r7
    print(f"  e0={float(e):<4} A7 root log10 q = {float(r7/LN10):.5f}  (2x = {float(2*r7/LN10):.5f}) ;  A8 root log10 q = {float(r8/LN10):.5f}")
    # A8 term sizes at the A8 root
    x = r8
    print(f"           at A8 root: offd={float(offd(x,e)):.5f} buf6={float(buf(x,e)):.5f} 4l/T={float(4*l(x,e)/T(x,e)):.5f} 4q^-1/2={float(4*exp(-x/2)):.5f} H={float(H(lam(x))):.5f}")
    # what the trace lemma actually delivers for the prime part: 2 lambda (2 sqrt X/q + q^-1/2) times 4
    sqrtX_over_q = exp(L(x,e)/2 - x)
    print(f"           actual sqrtX/q = {float(sqrtX_over_q):.3e} vs bound q^-1/2 T^1/2 = {float(exp(-x/2)*sqrt(T(x,e))):.3e} ; 4*2lam*(2sqrtX/q+q^-1/2) = {float(8*lam(x)*(2*sqrtX_over_q+exp(-x/2))):.5f}")
    # A7 numbers at the A7 root
    x = r7
    print(f"           at A7 root: LL={float(LL(x)):.4f} lambda={float(lam(x)):.4f} l={float(l(x,e)):.3f} L={float(L(x,e)):.3f} T={float(T(x,e)):.3e} sqrt(Tl)={float(sqrt(T(x,e)*l(x,e))):.3e} L^2={float(L(x,e)**2):.3e}")
print("  printed A7: 361.32, 169.45, 77.14 ; squares 722.64, 338.89, 154.27 ; A8: 16.33, 7.65, 4.69")

print()
print("=== D.7 variant: A7 with C^2 * 1.1025 (kappa = 1.05) ; and with kappa = 1.048722 ===")
for e, hi in ((mpf('0.5'), 500), (mpf(1), 300), (mpf(2), 150)):
    r7m = largest_root(lambda x: A7_log(x,e,Csq*mpf('1.1025')), 1.5, hi, 40000)
    r7m2 = largest_root(lambda x: A7_log(x,e,Csq*mpf('1.048722')**2), 1.5, hi, 40000)
    print(f"  e0={float(e):<4} MT A7 root (1.1025) = 10^{float(r7m/LN10):.5f} ; delta = {float((r7m-A7r[float(e)])/LN10):.4f} ; 0.43/e0 = {0.43/float(e):.3f} ; 16 log(1.05)/(lam e0 ln10) = {float(16*log(mpf('1.05'))/(lam(r7m)*e*LN10)):.4f} ; (kappa=1.048722) 10^{float(r7m2/LN10):.5f}")
print("  printed: 362.17, 169.88, 77.35 ; Delta log10 q0 ~ 0.43/e0")
print("  (C_rho^MT)^2 = 1.1025 * C^2 =", float(Csq*mpf('1.1025')), " printed 7.24e8 ; 1.05*C_rho =", float(mpf('1.05')*C_rho), " printed <= 2.7e4")

print()
print("=== D.7 A8 under the MT budget: H* larger iff LL > ratio ===")
Hs1 = mpf(3)/2 - cot(1/sqrt(2))/sqrt(2)
Hs1p = cot(1/sqrt(2))**2/2
ratio = (Hs1p - mpf(2)/3)/(Hs1 - mpf(2)/3)
print(f"  H*(1) = {float(Hs1):.10f} ; (H*)'(1) = {float(Hs1p):.10f} ; ratio = {float(ratio):.5f} ; q > 10^{float(exp(ratio)/LN10):.4f}   printed 3.1005, 10^9.65")
print(f"  numerator {float(Hs1p - mpf(2)/3):.7f} (printed 0.0180884) denominator {float(Hs1 - mpf(2)/3):.7f} (printed 0.0058341)")

print()
print("=== H(lambda(q)) thresholds ===")
for target, ptxt in ((mpf('0.5'), "LL>=5.37, q>=10^93.53"), (mpf('0.6044'), "LL>=12.15, 10^81905, exact 81904.13"), (mpf(2)/3 - mpf('0.01'), "LL>=68.16, 10^{10^29.24}, 1.7276e29")):
    la = findroot(lambda la: H(la) - target, (mpf('0.5'), mpf('0.999')), solver='bisect', tol=1e-25)
    LLv = 1/(1-la)
    l10 = exp(LLv)/LN10
    print(f"  H>={float(target):.6f}: lambda={float(la):.6f} LL>={float(LLv):.4f} log10 q >= {float(l10):.6g} (=10^{float(log10(l10)):.4f})   printed {ptxt}")
# expansions
print("  H(1-d) = 2/3 - (2/3) d - d^2 - ... : check numerically at d=0.01:", float(H(mpf('0.99'))), " vs 2/3 - 2/3*0.01 - 0.0001 =", float(mpf(2)/3 - mpf(2)/3*mpf('0.01') - mpf('0.0001')))
print("  H_dist(1-d): 5/6 - (1/3)d + ... at d=0.01:", float(Hdist(mpf('0.99'))), " vs 5/6 - 1/300 =", float(mpf(5)/6 - mpf(1)/300))
lv = (9 - sqrt(69))/2
print("  5/6 variant vacuous at lambda <= (9-sqrt69)/2 =", float(lv), " H_dist there =", float(Hdist(lv)))

print()
print("=== Section 1 crossover moduli ===")
for e, hi in ((mpf('0.5'), 400), (mpf(1), 200), (mpf(2), 100)):
    r1 = largest_root(lambda x: offd(x,e) - (mpf(2)/3)/LL(x), 1.5, hi, 40000)
    r2 = largest_root(lambda x: offd(x,e) - buf(x,e), 1.5, hi, 40000)
    r3_ = largest_root(lambda x: buf(x,e) - (mpf(2)/3)/LL(x), 1.5, hi, 40000)
    f = lambda r: "none" if r is None else f"10^{float(r/LN10):.4f}"
    print(f"  e0={float(e):<4} offd=(2/3)/LL: {f(r1)} ; offd=buf: {f(r2)} ; buf=(2/3)/LL: {f(r3_)}")
print("  printed: offd>(2/3)/LL until 10^19.53, 10^6.18, nowhere ; offd>buf until 10^29.43, 10^22.76, 10^13.98 ; buffer below throughout")

print()
print("=== B.4 band at e0 = 2 ; and Cor tail's l >= 16/3, lambda >= 1/2 at q >= e^{e^2} ===")
print("  e^{e^2} =", float(exp(exp(2))), " (printed > 1617)")
print("  e^{e^9} = 10^", float(exp(9)/LN10), " (printed ~10^3519)")
print("  32.18/ln10 =", float(mpf('32.18')/LN10), " 7.06/ln10 =", float(mpf('7.06')/LN10))

print()
print("=== theta_0 consumers at the A7 root: relative costs ===")
for e in (mpf('0.5'), 1, 2):
    x = A7r[float(e)]
    avgN = T(x,e)*l(x,e)/(2*pi)
    print(f"  e0={float(e)}: avgN~Tl/2pi = {float(avgN):.3e} ; trace-side 4*theta0/avgN (theta0=1) = {float(4/avgN):.3e} ; Frob-side 2 theta0 sqrt(m avgN)/avgN = {float(2*sqrt(m(lam(x))*avgN)/avgN):.3e} ; theta0*sqrt(Tl) = {float(sqrt(T(x,e)*l(x,e))):.3e}")

print()
print("=== Lemma F(iv) l >= 60 : where does l reach 60 ===")
for e in (mpf('0.5'), 1, 2):
    r = all_roots(lambda x: l(x,e) - 60, 2.72, 100)
    print(f"  e0={float(e)}: l=60 at log q = {[float(v) for v in r]} => log10 q = {[float(v/LN10) for v in r]}")
