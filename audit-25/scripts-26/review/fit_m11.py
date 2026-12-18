#!/usr/bin/env python3
"""M11, independent: J(beta) = int_0^1 rho_B'(y) e^{-i beta y} dy, rho_B' = h(y)h(1-y)/I_b.
Trapezoid rule (spectrally accurate here: the integrand is C^infty and flat at both ends),
checked against mpmath at a few beta. Local maxima of |J| by dense sampling + parabolic refinement."""
import numpy as np, mpmath as mp
N = 1 << 18
y = (np.arange(1, N)) / N
f = np.exp(-1.0/y - 1.0/(1.0-y))
Ib = f.sum()/N
print("I_b =", repr(Ib))
def J(beta):
    return abs((f*np.exp(-1j*beta*y)).sum()/N)/Ib
# mpmath cross-check
mp.mp.dps = 40
g = lambda t: mp.exp(-1/t - 1/(1-t))
Ibm = mp.quad(g, mp.linspace(0, 1, 9))
for b in (20, 50, 137.3, 400):
    val = abs(mp.quad(lambda t: g(t)*mp.exp(-1j*b*t), mp.linspace(0, 1, 201)))/Ibm
    print(" beta=%7.2f numpy log|J| = %.6f  mpmath log|J| = %.6f" % (b, np.log(J(b)), float(mp.log(val))))
for step in (0.5, 0.1, 0.02):
    betas = np.arange(20.0, 400.0 + 1e-9, step)
    v = np.array([np.log(J(b)) for b in betas])
    # all points
    A = np.vstack([np.ones_like(betas), np.sqrt(betas)]).T
    c, res, *_ = np.linalg.lstsq(A, v, rcond=None)
    r2 = 1 - ((v - A@c)**2).sum()/((v - v.mean())**2).sum()
    # local maxima, parabolic refinement
    idx = [i for i in range(1, len(v)-1) if v[i] > v[i-1] and v[i] >= v[i+1]]
    bm, vm = [], []
    for i in idx:
        d = (v[i-1] - v[i+1])/(2*(v[i-1] - 2*v[i] + v[i+1]))
        bm.append(betas[i] + d*step); vm.append(v[i] - 0.25*(v[i-1]-v[i+1])*d)
    bm, vm = np.array(bm), np.array(vm)
    Am = np.vstack([np.ones_like(bm), np.sqrt(bm)]).T
    cm, *_ = np.linalg.lstsq(Am, vm, rcond=None)
    r2m = 1 - ((vm - Am@cm)**2).sum()/((vm - vm.mean())**2).sum()
    # unrefined maxima (grid values)
    bg, vg = betas[idx], v[idx]
    Ag = np.vstack([np.ones_like(bg), np.sqrt(bg)]).T
    cg, *_ = np.linalg.lstsq(Ag, vg, rcond=None)
    r2g = 1 - ((vg - Ag@cg)**2).sum()/((vg - vg.mean())**2).sum()
    print("step %.2f: all points %.4f %+.4f sqrt(beta), R2=%.5f | %d maxima (refined) %.4f %+.4f sqrt(beta), R2=%.6f | maxima (grid) %.4f %+.4f, R2=%.6f"
          % (step, c[0], c[1], r2, len(idx), cm[0], cm[1], r2m, cg[0], cg[1], r2g))
print("at beta=50: log|J| = %.3f ; 2.88-1.53*sqrt(50) = %.3f ; 2.89-... = %.3f" % (np.log(J(50.0)), 2.88-1.53*np.sqrt(50), 2.89-1.53*np.sqrt(50)))
print("factor 1.53/(2/3) =", 1.53/(2/3), " slope/(2/3) with fitted slope:", -cm[1]/(2/3))
