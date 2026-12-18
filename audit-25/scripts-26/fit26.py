# Batch 2.6, M11: J(beta) = |int_0^1 rho_B'(y) e^{-i beta y} dy|, rho_B' = h(y)h(1-y)/I_b, h = exp(-1/t).
# Pointwise fit against fit of the local maxima, log J = a - b sqrt(beta), on 20 <= beta <= 400.
import numpy as np
xg, wg = np.polynomial.legendre.leggauss(40)
NP = 4000
cuts = np.linspace(0.0, 1.0, NP + 1)
mid, half = 0.5*(cuts[:-1]+cuts[1:]), 0.5*(cuts[1:]-cuts[:-1])
S = (mid[:, None] + half[:, None]*xg[None, :]).ravel()
W = (half[:, None]*wg[None, :]).ravel()
with np.errstate(divide='ignore', over='ignore'):
    G = np.exp(-1.0/S - 1.0/(1.0 - S))
Ib = (G*W).sum()
print('I_b =', repr(Ib))
G = G/Ib
def J(betas):
    out = np.empty(len(betas))
    for i, b in enumerate(betas):
        out[i] = abs(((G*W)*np.exp(-1j*b*S)).sum())
    return out
betas = np.arange(20.0, 400.0001, 0.25)
vals = J(betas)
def fit(b, v):
    A = np.vstack([np.ones(len(b)), np.sqrt(b)]).T
    y = np.log(v)
    c, *_ = np.linalg.lstsq(A, y, rcond=None)
    pred = A @ c
    r2 = 1 - ((y-pred)**2).sum()/((y-y.mean())**2).sum()
    return c[0], -c[1], r2
a, b, r2 = fit(betas, np.maximum(vals, 1e-300))
print('all sampled points (n = %d): log J = %.4f - %.4f sqrt(beta), R^2 = %.5f' % (len(betas), a, b, r2))
loc = [i for i in range(1, len(betas)-1) if vals[i] >= vals[i-1] and vals[i] >= vals[i+1]]
a2, b2, r22 = fit(betas[loc], vals[loc])
print('local maxima (n = %d): log J = %.4f - %.4f sqrt(beta), R^2 = %.5f' % (len(loc), a2, b2, r22))
print('ratio of exponents 1.53/(2/3) = %.3f ; fitted %.4f/(2/3) = %.3f' % (1.53/(2/3), b2, b2/(2/3)))
for bb in (50.0, 100.0, 200.0):
    v = J(np.array([bb]))[0]
    print('beta = %5.0f: log J = %.3f ; printed fit gives %.3f' % (bb, np.log(v), 2.88 - 1.53*np.sqrt(bb)))
print('smallest value of J on the grid: %.3e at beta = %.2f (double-precision floor ~1e-16)' % (vals.min(), betas[vals.argmin()]))
# dependence of the maxima fit on the sampling step
for step in (0.5, 0.25, 0.1, 0.05):
    bs = np.arange(20.0, 400.0001, step)
    vs = J(bs)
    lc = [i for i in range(1, len(bs)-1) if vs[i] >= vs[i-1] and vs[i] >= vs[i+1]]
    a3, b3, r23 = fit(bs[lc], vs[lc])
    print('step %.2f: %d maxima, log J = %.4f - %.4f sqrt(beta), R^2 = %.5f' % (step, len(lc), a3, b3, r23))
