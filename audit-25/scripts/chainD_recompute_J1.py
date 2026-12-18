#!/usr/bin/env python3
"""Chain D (thresholds) for the J1 bandwidth choice.

Adapted from audit-247/scripts/chainD_recompute.py (19 November 2026).
The bandwidth is selected on the command line:

  --mode old   lambda(q) = 1 - 1/loglog q              (2.5.1-draft before J1)
  --mode new   lambda(q) = 1 - C loglog q / log q,  C = 2 + eps0 + dC

The old mode must reproduce the printed roots 10^361.32 / 169.45 / 77.14
(A7), 7.84 / 5.32 / 4.40 (A8) and 8.37 / 7.35 / 8.35 (A8, prime part of
Lemma 4.1 Step 3), which checks the adaptation before the new mode is read.

  T = (log q)^(2+e0),  l = log(qT/2pi),  L = lambda l,  X = e^L,
  D0 = (3 lambda/8)^2 (1+e0/4)^2 l^2,  d = floor(LT/2pi),
  C_rho = 2 e^{9/2}/I_b,  I_b = int_0^1 h(t)h(1-t) dt, h = e^{-1/t},
  H(lambda) = 2 - 1/lambda - lambda/3,  H_dist = (3 - m)/2, m = 1/lambda + lambda/3.
  A8: 8 pi^2 (L+2)/(a^2 L l T) + 6 D0/T + 4 l/T + 4 q^{-1/2} < H(lambda),
      a = 1 - 2/L (Table 1 of the article).
Run with /usr/bin/python3 (mpmath, numpy).
"""
import argparse
import numpy as np
from mpmath import mp, mpf, log, exp, sqrt, pi, quad, floor, findroot, cot, log10, isnan

mp.dps = 30
LN10 = log(10)

ap = argparse.ArgumentParser()
ap.add_argument("--mode", choices=["old", "new"], required=True)
ap.add_argument("--dC", type=float, default=0.0, help="C = 2 + eps0 + dC (new mode)")
args = ap.parse_args()
MODE, DC = args.mode, mpf(args.dC)
print(f"##### mode = {MODE}" + (f", C = 2 + eps0 + {float(DC)}" if MODE == "new" else ""))

# ---------------- constants
I_b = quad(lambda t: exp(-1/t - 1/(1-t)), [0, mpf(1)/2, 1])
C_rho = 2*exp(mpf(9)/2)/I_b
Csq = C_rho**2
print("I_b =", mp.nstr(I_b, 15), " C_rho^2 =", mp.nstr(Csq, 8))

NAN = mpf("nan")

# ---------------- parameters as functions of x = log q
def LL(x):      return log(x)
def Cc(e):      return 2 + e + DC
def lam(x, e):
    if MODE == "old":
        return 1 - 1/log(x)
    return 1 - Cc(e)*log(x)/x
def T(x, e):    return x**(2+e)
def l(x, e):    return x + (2+e)*log(x) - log(2*pi)
def L(x, e):    return lam(x, e)*l(x, e)
def D0(x, e):   return (3*lam(x, e)/8)**2*(1+e/4)**2*l(x, e)**2
def d(x, e):    return floor(L(x, e)*T(x, e)/(2*pi))
def H(la):      return 2 - 1/la - la/3
def m(la):      return 1/la + la/3
def Hdist(la):  return (3 - m(la))/2
def Hs(la):     return 2 - (cot(la/sqrt(2)) + la/sqrt(2))/sqrt(2)
def lead(x, e):  # the leading deficit coefficient times delta: (2/3)(1 - lambda)
    return (mpf(2)/3)*(1 - lam(x, e))

def A7_log(x, e, C2=Csq):
    la = lam(x, e)
    if la <= 0:
        return NAN
    return log(C2) + log(L(x, e)) + log(D0(x, e)) + log(x + (2+e)*log(x)) - la*e*l(x, e)/8

def offd(x, e):   # Table 1: 8 pi^2 (L+2)/(a^2 L l T), a = 1 - 2/L
    LLv = L(x, e)
    if LLv <= 2:
        return NAN
    a = 1 - 2/LLv
    return 8*pi**2*(LLv + 2)/(a**2*LLv*l(x, e)*T(x, e))
def buf(x, e, k=6): return k*D0(x, e)/T(x, e)
def trace(x, e):    return 4*l(x, e)/T(x, e) + 4*exp(-x/2)
def trace_pp(x, e):  # prime part as Lemma 4.1 Step 3 gives it: 8 lambda (2 T^{1/2} + 1) q^{-1/2}
    return 4*l(x, e)/T(x, e) + 8*lam(x, e)*(2*sqrt(T(x, e)) + 1)*exp(-x/2)
def A8_gap(x, e, Hf=H, tr=trace):
    la = lam(x, e)
    if la <= 0:
        return NAN
    o = offd(x, e)
    if isnan(o):
        return NAN
    return o + buf(x, e) + tr(x, e) - Hf(la)

def _scan(f, lo, hi, n):
    xs = np.linspace(float(lo), float(hi), n+1)
    vals = []
    for v in xs:
        try:
            fv = f(mpf(v))
            vals.append(float(fv))
        except (ValueError, ZeroDivisionError):
            vals.append(float("nan"))
    return xs, vals

def _bisect(f, a, b):
    """bisection on a bracketed sign change; returns None at a pole (|f| does not shrink)."""
    try:
        fa = f(a)
    except (ValueError, ZeroDivisionError):
        return None
    for _ in range(200):
        c = (a + b)/2
        try:
            fc = f(c)
        except (ValueError, ZeroDivisionError):
            return None
        if fa*fc <= 0:
            b = c
        else:
            a, fa = c, fc
    r = (a + b)/2
    try:
        fr = abs(f(r))
    except (ValueError, ZeroDivisionError):
        return None
    return r if fr < mpf('1e-8') else None

def roots10(f, lo, hi, n=20000):
    """all sign changes of f(x) for x = log q in [lo, hi] (given in log10 q); returns log q values."""
    xs, vals = _scan(lambda v: f(v*LN10), lo, hi, n)
    out = []
    for i in range(n):
        a, b = vals[i], vals[i+1]
        if np.isfinite(a) and np.isfinite(b) and a*b < 0:
            r = _bisect(f, mpf(xs[i])*LN10, mpf(xs[i+1])*LN10)
            if r is not None:
                out.append(r)
    return out

def rootsx(f, lo, hi, n=20000):
    """sign changes of f(x), x = log q in [lo, hi]."""
    xs, vals = _scan(f, lo, hi, n)
    out = []
    for i in range(n):
        a, b = vals[i], vals[i+1]
        if np.isfinite(a) and np.isfinite(b) and a*b < 0:
            r = _bisect(f, mpf(xs[i]), mpf(xs[i+1]))
            if r is not None:
                out.append(r)
    return out

def fmt10(rs):
    return [round(float(r/LN10), 4) for r in rs]

EPS = (mpf('0.5'), mpf(1), mpf(2))

print()
print("=== A2 (0 < lambda), A3 (L >= 4), MT's A3 (L >= 6), A4 (d >= 1): all sign changes, log q in [1.05, 400] ===")
for e in EPS:
    r2 = rootsx(lambda x: lam(x, e), 1.05, 400, 40000)
    r3 = rootsx(lambda x: L(x, e) - 4, 1.05, 400, 40000)
    r6 = rootsx(lambda x: L(x, e) - 6, 1.05, 400, 40000)
    r4 = rootsx(lambda x: L(x, e)*T(x, e) - 2*pi, 1.05, 400, 40000)
    print(f"  e0={float(e)}: lambda=0 at log q {[round(float(r),4) for r in r2]} (log10 {fmt10(r2)})")
    print(f"           L=4 at log q {[round(float(r),4) for r in r3]} (log10 {fmt10(r3)}) ; L=6 at log q {[round(float(r),4) for r in r6]} (log10 {fmt10(r6)})")
    print(f"           LT=2pi at log q {[round(float(r),4) for r in r4]} (log10 {fmt10(r4)})")
x4 = log(mpf(10)**4)
for e in EPS:
    print(f"  at q = 1e4, e0={float(e)}: lambda={float(lam(x4,e)):.4f} l={float(l(x4,e)):.4f} L={float(L(x4,e)):.4f} d={int(d(x4,e))}")

print()
print("=== A5: X >= 2 half (lambda l >= log 2), and size half margin log(q/(2X)) = log q - log 2 - lambda l ===")
for e in (mpf('0.5'), 1, mpf('1.5'), 2):
    rr = rootsx(lambda x: L(x, e) - log(2), 1.05, 400, 40000)
    rs = rootsx(lambda x: (x - log(2)) - L(x, e), 1.05, 400, 40000)
    xs = [mpf(v) for v in np.linspace(3.0, 400.0, 8000)]
    mn = min(((x - log(2)) - L(x, e), x) for x in xs)
    print(f"  e0={float(e)}: X=2 at log q {[round(float(r),4) for r in rr]} ; size-half sign changes {[round(float(r),4) for r in rs]} ;"
          f" min margin on log q in [3,400] = {float(mn[0]):.5f} at log q = {float(mn[1]):.3f} ; log pi = {float(log(pi)):.5f}")
if MODE == "new":
    for e in (mpf('0.5'),):
        print("  q/(2X) at log q = 3, 10, 100, 833, 1e6 (e0 = 0.5):",
              [round(float(exp(x - log(2) - L(x, e))), 4) for x in (mpf(3), mpf(10), mpf(100), mpf(833), mpf(10)**6)])
    # minimum of q/(2X) over q >= 20 for each e0
    for e in EPS:
        xs = [mpf(v) for v in np.linspace(float(log(20)), 2000.0, 40000)]
        mn = min(exp(x - log(2) - L(x, e)) for x in xs)
        print(f"  e0={float(e)}: min q/(2X) over 20 <= q <= e^2000 = {float(mn):.5f} (pi = {float(pi):.5f})")

print()
print("=== A6: D0/T over q >= 1e4 ===")
for e in EPS:
    xs = [mpf(v) for v in np.linspace(9.2103, 3000, 30000)]
    mx = max((D0(x, e)/T(x, e), x) for x in xs)
    print(f"  e0={float(e)}: max D0/T = {float(mx[0]):.5f} at log q = {float(mx[1]):.2f} (log10 {float(mx[1]/LN10):.2f})")
r = rootsx(lambda x: D0(x, mpf('1e-9')) - 1, 1.05, 30, 20000)
print("  D0 = 1 (e0 -> 0) at log q:", [round(float(v), 4) for v in r])

print()
print("=== Table 2: A7 largest roots; squares; A8 roots (Table 1 form; prime-part form; MT budget) ===")
A7r = {}
for e, hi in ((mpf('0.5'), 500), (mpf(1), 300), (mpf(2), 150)):
    r7 = roots10(lambda x: A7_log(x, e), 1.0, hi, 40000)[-1]
    A7r[float(e)] = r7
    r8 = roots10(lambda x: A8_gap(x, e), 1.0, 60, 30000)
    r8p = roots10(lambda x: A8_gap(x, e, tr=trace_pp), 1.0, 60, 30000)
    r8s = roots10(lambda x: A8_gap(x, e, Hf=Hs), 1.0, 60, 30000)
    print(f"  e0={float(e)}: A7 root log10 q = {float(r7/LN10):.5f} (square 10^{float(2*r7/LN10):.5f})")
    print(f"           A8 sign changes log10 q = {fmt10(r8)} ; prime-part form {fmt10(r8p)} ; MT budget {fmt10(r8s)}")
    x = r7
    print(f"           at A7 root: LL={float(LL(x)):.4f} lambda={float(lam(x,e)):.5f} l={float(l(x,e)):.3f} L={float(L(x,e)):.3f}"
          f" H={float(H(lam(x,e))):.5f} Hdist={float(Hdist(lam(x,e))):.5f} H*={float(Hs(lam(x,e))):.5f}"
          f" 6D0/T={float(buf(x,e)):.5f} 2/3-H={float(mpf(2)/3-H(lam(x,e))):.5f}")
    print(f"           A8 root to A7 root: {float((r7 - r8[-1])/LN10):.2f} orders")

print()
print("=== D.7: A7 with C_rho^2 * 1.1025 ===")
for e, hi in ((mpf('0.5'), 500), (mpf(1), 300), (mpf(2), 150)):
    r7m = roots10(lambda x: A7_log(x, e, Csq*mpf('1.1025')), 1.0, hi, 40000)[-1]
    print(f"  e0={float(e)}: 10^{float(A7r[float(e)]/LN10):.5f} -> 10^{float(r7m/LN10):.5f} ; delta log10 = {float((r7m - A7r[float(e)])/LN10):.4f} ; 0.43/e0 = {0.43/float(e):.3f}")

print()
print("=== D.7: first-order forms H(1) - H'(1)(1-lambda) and H*(1) - H*'(1)(1-lambda) cross ===")
Hs1 = mpf(3)/2 - cot(1/sqrt(2))/sqrt(2)
Hs1p = cot(1/sqrt(2))**2/2
dstar = (Hs1 - mpf(2)/3)/(Hs1p - mpf(2)/3)
print(f"  H*(1) = {mp.nstr(Hs1, 11)} ; (H*)'(1) = {mp.nstr(Hs1p, 11)} ; half = {mp.nstr(Hs1p/2, 8)} ; crossing at 1 - lambda = {mp.nstr(dstar, 8)} (1/that = {mp.nstr(1/dstar, 6)})")
for e in EPS:
    rr = rootsx(lambda x: (1 - lam(x, e)) - dstar, 1.05, 2000, 40000)
    print(f"  e0={float(e)}: 1 - lambda(q) = {mp.nstr(dstar,6)} at log q = {[round(float(r),3) for r in rr]} (log10 {fmt10(rr)})")

print()
print("=== The leading deficit 2/3 - H(lambda(q)) ; accessible q ===")
for e in EPS:
    for tgt, name in ((mpf('0.5'), "0.5"), (mpf('0.6044'), "0.6044 (Sono)"), (mpf(2)/3 - mpf('0.01'), "2/3-0.01")):
        rr = roots10(lambda x: H(lam(x, e)) - tgt if lam(x, e) > 0 else NAN, 0.5, 60000, 60000) if MODE == "new" else []
        if MODE == "old":
            la = findroot(lambda la: H(la) - tgt, (mpf('0.5'), mpf('0.999')), solver='bisect', tol=1e-25)
            print(f"  H >= {name}: LL >= {float(1/(1-la)):.4f}, log10 q >= {mp.nstr(exp(1/(1-la))/LN10, 8)}")
            continue
        print(f"  e0={float(e)}: H(lambda(q)) = {name} at log10 q = {fmt10(rr)} ; the buffer charge 6D0/T there = "
              + str([round(float(buf(r, e)), 5) for r in rr]))
    if MODE == "old":
        break
if MODE == "new":
    for e in EPS:
        x = mpf(833)
        print(f"  e0={float(e)}: at log q = 833: 2/3 - H = {float(mpf(2)/3 - H(lam(x,e))):.5f} ; (2/3) C LL/log q = {float(lead(x,e)):.5f}")
    print("  Taylor check: 2/3 - H(1-d) - (2/3)d - d^2 at d = 0.01:", mp.nstr(mpf(2)/3 - H(mpf('0.99')) - mpf(2)/300 - mpf('0.0001'), 5))

print()
print("=== Section 1 crossovers on q >= 10 (log10 q in [1, 400]): congruence term, buffer 6D0/T, leading deficit 2/3 - H ===")
for e in EPS:
    dfc = lambda x: mpf(2)/3 - H(lam(x, e)) if lam(x, e) > mpf('0.05') else NAN
    r1 = roots10(lambda x: offd(x, e) - dfc(x), 1.0, 400, 40000)
    r2 = roots10(lambda x: offd(x, e) - buf(x, e), 1.0, 400, 40000)
    r3 = roots10(lambda x: buf(x, e) - dfc(x), 1.0, 400, 40000)
    xs = [mpf(v)*LN10 for v in np.linspace(4.0, 400.0, 20000) if lam(mpf(v)*LN10, e) > mpf('0.05')]
    mx1 = max((offd(x, e)/buf(x, e), x) for x in xs)
    mx2 = max((offd(x, e)/dfc(x), x) for x in xs)
    mx3 = max((buf(x, e)/dfc(x), x) for x in xs)
    print(f"  e0={float(e)}: offd = 2/3-H at {fmt10(r1)} ; offd = buf at {fmt10(r2)} ; buf = 2/3-H at {fmt10(r3)}")
    print(f"           q >= 1e4: max offd/buf = {float(mx1[0]):.4f} (10^{float(mx1[1]/LN10):.2f}) ; max offd/(2/3-H) = {float(mx2[0]):.4f} ;"
          f" max buf/(2/3-H) = {float(mx3[0]):.4f} (10^{float(mx3[1]/LN10):.2f})")
    for xv in (100, 362, 1000, 10000):
        x = mpf(xv)*LN10
        print(f"           log10 q = {xv}: 2/3-H = {float(dfc(x)):.3e} ; buf = {float(buf(x,e)):.3e} ; offd = {float(offd(x,e)):.3e}")

print()
print("=== Cor 4.5: lambda >= 8/9 and lambda >= 1/2 (largest roots) ===")
for e in EPS:
    r89 = roots10(lambda x: lam(x, e) - mpf(8)/9, 0.5, 4000, 40000)
    r12 = roots10(lambda x: lam(x, e) - mpf(1)/2, 0.5, 4000, 40000)
    print(f"  e0={float(e)}: lambda = 8/9 at log10 q {[round(float(r/LN10),3) for r in r89]} ; lambda = 1/2 at log10 q {[round(float(r/LN10),4) for r in r12]} (log q {[round(float(r),3) for r in r12]})")

print()
print("=== Lemma 4.3 / Prop G3(c): m(lambda_1) - m(lambda) at log q = 100 ===")
for e in (mpf('0.5'), mpf(1)):
    x = mpf(100)
    la, LLv = lam(x, e), L(x, e)
    ell1 = l(x, e) + 2*log(2) - 1
    la1 = LLv/ell1
    diff = m(la1) - m(la)
    ident = (2*log(2) - 1)/LLv*(1 - la*la1/3)
    dfc = mpf(2)/3 - H(la)
    print(f"  e0={float(e)}: lambda={float(la):.5f} L={float(LLv):.4f} m(l1)-m(l) = {float(diff):.6e} (identity {float(ident):.6e}) ;"
          f" 2/3 - H = {float(dfc):.5f} ; ratio = {float(dfc/diff):.2f} ; old-style 1/LL ratio = {float((1/log(x))/diff):.2f}")

print()
print("=== B.7: X/(qTl) exponent at large log q (e0 = 0.5) ===")
for e in (mpf('0.5'),):
    for x in (mpf(100), mpf(10)**4, mpf(10)**8):
        val = exp(L(x, e) - x)/(T(x, e)*l(x, e))
        print(f"  log q = {mp.nstr(x,4)}: X/(qTl) = (log q)^{float(log(val)/log(x)):.4f} ; -C-1 = {float(-Cc(e)-1) if MODE=='new' else 'n/a'}")
