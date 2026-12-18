"""Honest numeric constants for the envelope-generic tail rewrite.

Ingham window: mu = conv_k (2a_k)^{-1} 1_[-a_k,a_k], a_k = c0*w/(k log^2(k+2)),
sum a_k = w. Crude certificate (three lines, no asymptotics):
  S(x) = sum_{k: a_k x >= e} log(a_k x) >= K(x) >= c0*w*x/(e*log^2(2+w*x)) - 1
so with Phi(x) := max(0, c0*w*x/(e*log^2(2+w*x)) - 1):
  |phihat(x-iy)|^2 <= e^{L|y|} * 4 x^{-2} e^{-2 Phi(x)}   (F(x) := 4x^-2 e^-2Phi)

This script computes, at w = 1:
  c0 (normalizer), and the three convergent sums/integrals the rewrite cites:
  C4 := sum_{j>=1} log(5j) * sqrt(G(j)),  C5 := sum_{j>=1} sqrt(G(j)),
  where G(D) := int_D^inf F(u) du  (computed by quadrature + tail bound),
  Cdbl := sup_{D>=1} F(D)/F(D+1)  (doubling constant),
  Cdy  := sup_{D>=100} [ (G(D) + int_D^inf G) / e^{-2 Phi(D)} ]  (H-collection).
Exact same Phi is used in the manuscript text; no asymptotic shortcuts.
"""
import math

W = 1.0
# c0: normalize sum a_k = w
S0 = sum(1.0/(k*math.log(k+2)**2) for k in range(1, 10**7))
# tail: int_{10^7}^inf dx/(x log^2 x) = 1/log(10^7)
S0 += 1.0/math.log(10**7)
c0 = 1.0/S0

def Phi(x):
    if x <= 0: return 0.0
    v = c0*W*x/(math.e*math.log(2+W*x)**2) - 1.0
    return max(0.0, v)

def F(x):
    return 4.0/x**2 * math.exp(-2*Phi(x))

def G(D, step=0.05, cap=200000.0):
    # int_D^inf F: quadrature to cap, then analytic tail 4/cap (Phi>=Phi(cap))
    s = 0.0
    x = D
    while x < cap:
        h = min(step*max(1.0, x/20), cap-x)
        s += 0.5*(F(x)+F(x+h))*h
        x += h
    s += 4.0/cap*math.exp(-2*Phi(cap))
    return s

# C4, C5
C4 = C5 = 0.0
j = 1
while j <= 500000:
    g = math.sqrt(G(j)) if j < 5000 else 2.0/j*math.exp(-Phi(j))  # G(D)<=F above.. use bound G<=4e^{-2Phi}/D -> sqrt = 2 e^{-Phi}/sqrt(D)... use safe bound
    if j >= 5000:
        g = 2.0*math.exp(-Phi(j))/math.sqrt(j)
    C4 += math.log(5*j)*g
    C5 += g
    if j >= 5000 and g < 1e-30: break
    j += 1
print(f"c0        = {c0:.4f}   (sum normalizer S0 = {S0:.4f})")
print(f"c_cert    = c0/e = {c0/math.e:.4f}")
print(f"C4 (sum log(5j) sqrt(G(j))) = {C4:.3f}")
print(f"C5 (sum sqrt(G(j)))         = {C5:.3f}")

# doubling constant on D >= 1
Cdbl = max(F(D)/F(D+1) for D in [1+0.1*t for t in range(0, 2000)])
print(f"Cdbl (sup_{{D>=1}} F(D)/F(D+1)) = {Cdbl:.3f}")

# H-collection constant on D >= 100: (G(D) + int_D^inf G du) / e^{-2Phi(D)}
def intG(D, cap=100000.0):
    s = 0.0; x = D
    while x < cap:
        h = min(0.5*max(1.0, x/50), cap-x)
        s += 0.5*(G(x)+G(x+h))*h
        x += h
    return s
worst = 0.0
for D in [100, 150, 200, 300, 500, 800, 1200, 2000, 4000, 8000]:
    val = (G(D) + intG(D)) / math.exp(-2*Phi(D))
    worst = max(worst, val)
    print(f"  D={D:>5}: Phi={Phi(D):8.3f}  (G+intG)/e^-2Phi = {val:.3f}")
print(f"Cdy (max over grid, D>=100) = {worst:.3f}")

# Phi monotonicity check: d/du [u/log^2(2+u)] > 0  <=>  2u/((2+u)log(2+u)) < 1
m = max(2*u/((2+u)*math.log(2+u)) for u in [0.1*t for t in range(1, 100000)])
print(f"sup 2u/((2+u)log(2+u)) = {m:.4f}  (< 1 => Phi increasing)")

# Implicit D0 at eps0 = 1, 2 for a few l values: 2 Phi(D0) = (lam*l/2)(1+eps0/4)
def D0_root(l, eps0, lam):
    target = (lam*l/2.0)*(1+eps0/4.0)
    lo, hi = 10.0, 1e9
    for _ in range(200):
        mid = math.sqrt(lo*hi)
        if 2*Phi(mid) < target: lo = mid
        else: hi = mid
    return hi
for eps0 in (1, 2):
    for l in (100, 200, 400):
        lam = 1 - 1/math.log(l)   # crude lam(q) proxy: loglog q ~ log l
        print(f"eps0={eps0} l={l}: D0 = {D0_root(l, eps0, lam):.3e}  (l^2 = {l*l:.1e}, l*log^2 l = {l*math.log(l)**2:.2e})")
