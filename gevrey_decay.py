"""
The Gevrey taper: rho_G(x) = f(x)/(f(x)+f(1-x)), f = exp(-1/x)  (Gevrey-2).
Measures  I(beta) = int_0^1 rho_G(y) e^{-i beta y} dy  and checks that
|I| << exp(-c sqrt(beta)) -- the key property for family Theorem E
(Remark 7.2(iii)): the tails in the ordinate direction are crushed
superpolynomially despite compact support, so T = polylog(q) suffices.
Compare the C3 taper rho(x) = x - sin(2pi x)/2pi, whose transform ~ beta^{-2}.
"""
import numpy as np

def rho_G(x):
    x = np.clip(x, 1e-300, 1.0)
    with np.errstate(over="ignore", divide="ignore"):
        f = np.where(x > 0, np.exp(-1.0 / np.maximum(x, 1e-12)), 0.0)
        f1 = np.where(x < 1, np.exp(-1.0 / np.maximum(1 - x, 1e-12)), 0.0)
    return f / (f + f1)

def rho_C3(x):
    x = np.clip(x, 0.0, 1.0)
    return x - np.sin(2 * np.pi * x) / (2 * np.pi)

# NB: the right object is the derivative rho' -- a true Gevrey bump vanishing
# at both ends (the boundary term from rho itself cancels the flat top in the
# full window). Analytically: rho_G' = (f'(x) f(1-x) + f(x) f'(1-x)) / d^2.
def drho_G(x):
    x = np.clip(x, 1e-9, 1 - 1e-9)
    f = np.exp(-1.0 / x); f1 = np.exp(-1.0 / (1 - x))
    df = f / x**2; df1 = f1 / (1 - x)**2
    return (df * f1 + f * df1) / (f + f1)**2

def drho_C3(x):
    x = np.clip(x, 0.0, 1.0)
    return 1 - np.cos(2 * np.pi * x)

N = 2_000_001
y = np.linspace(0, 1, N)
w = np.ones(N); w[1:-1:2] = 4; w[2:-1:2] = 2
w *= (y[1] - y[0]) / 3

betas = np.unique(np.round(np.logspace(np.log10(20), np.log10(2500), 160)))
print(f"{'beta':>8} {'|I_G|':>12} {'|I_C3|':>12} {'-log|I_G|/sqrt(beta)':>21}")
vals_G, vals_C = [], []
gG, gC = w * drho_G(y), w * drho_C3(y)
for b in betas:
    ph = np.exp(-1j * b * y)
    IG = np.abs(np.sum(gG * ph))
    IC = np.abs(np.sum(gC * ph))
    vals_G.append(IG); vals_C.append(IC)
vals_G = np.array(vals_G); vals_C = np.array(vals_C)

# envelope via running max (drops the oscillation dips)
def envelope(v, k=5):
    return np.array([v[max(0, i - k):i + k + 1].max() for i in range(len(v))])
eG, eC = envelope(vals_G), envelope(vals_C)

for i in range(0, len(betas), 20):
    b = betas[i]
    print(f"{b:8.0f} {eG[i]:12.3e} {eC[i]:12.3e} {-np.log(eG[i])/np.sqrt(b):21.3f}")

# fit the log envelope: log|I_G| = log A - c*sqrt(beta) on [100, 2000]
m = (betas >= 100) & (betas <= 2000) & (eG > 1e-12)
Amat = np.vstack([np.ones(m.sum()), np.sqrt(betas[m])]).T
coef, res, *_ = np.linalg.lstsq(Amat, np.log(eG[m]), rcond=None)
pred = Amat @ coef
r2 = 1 - np.sum((np.log(eG[m]) - pred)**2) / np.sum((np.log(eG[m]) - np.log(eG[m]).mean())**2)
print(f"\nfit log|I_G| = {coef[0]:.2f} - {-coef[1]:.4f}*sqrt(beta),  R^2 = {r2:.5f}")
# and a beta^{-p} law as contrast (should fit badly for Gevrey, well for C3)
Bmat = np.vstack([np.ones(m.sum()), np.log(betas[m])]).T
cG, *_ = np.linalg.lstsq(Bmat, np.log(eG[m]), rcond=None)
cC, *_ = np.linalg.lstsq(Bmat, np.log(eC[m]), rcond=None)
print(f"power-law exponent: Gevrey {cG[1]:.2f} (bad fit: curved), C3 {cC[1]:.2f} (should be ~ -2)")
