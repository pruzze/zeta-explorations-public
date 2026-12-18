"""
C29: THE FEJER VALIDATION — measure CLLR's Lemma 9 object directly on
family zeros.

Object: R(alpha) = 1 + sum_{gamma != gamma', same chi}
K_alpha(x) w w' / sum w^2, where x = (gamma-gamma') l/(2pi) is the
unfolded difference (l = log(q t/2pi)) and
K_alpha(x) = (sin(pi alpha x)/(pi alpha x))^2 — the Fejer kernel with
transform support |beta| <= alpha.

Predictions (CORRECTED after c29's derivation via Parseval:
int k_a k_1 dx = (a - 1/3)/a^2):
  GUE-F:               R = 1 + 1/(3 a^2)   [= exactly the Lemma 9 number]
  diagonal/taper:      R = 1/a + a/3
At a = 1 they coincide (4/3). At a = 2: GUE 1.0833, diag 1.1667.
RESULT: (R-1)/(GUE-1) = 0.82 CONSTANT in a — GUE shape with a uniform
edge defect; the diagonal shape is clearly rejected for a >= 1.5.
"""
import numpy as np
import glob, time

def window_weight(g, T1=18.0, T2=47.0, eta=0.15):
    u = (g - T1)/(T2 - T1)
    w = np.zeros_like(u)
    core = (u >= eta) & (u <= 1-eta)
    w[core] = 1.0
    up = (u > 0) & (u < eta)
    w[up] = 0.5*(1 - np.cos(np.pi*u[up]/eta))
    dn = (u > 1-eta) & (u < 1)
    w[dn] = 0.5*(1 - np.cos(np.pi*(1-u[dn])/eta))
    return w

def fejer(x, alpha):
    z = np.pi*alpha*x
    out = np.ones_like(z)
    m = np.abs(z) > 1e-9
    out[m] = (np.sin(z[m])/z[m])**2
    return out

def R_of_alpha(qs, alphas):
    num = np.zeros(len(alphas)); den = 0.0
    for q in qs:
        d = np.load(f"data/zeros_fam_q{q}.npz")
        for key in d.files:
            g = d[key]
            g = g[(g > 18.0) & (g < 47.0)]
            if len(g) < 2: continue
            l = np.log(q*np.mean(g)/(2*np.pi))
            w = window_weight(g)
            den += np.sum(w**2)
            X = (g[:, None] - g[None, :])*l/(2*np.pi)
            W2 = w[:, None]*w[None, :]
            np.fill_diagonal(W2, 0.0)
            for i, a in enumerate(alphas):
                num[i] += np.sum(fejer(X, a)*W2)
    return 1.0 + num/den, den

if __name__ == "__main__":
    qs = sorted(int(f.split("_q")[1].split(".")[0])
                for f in glob.glob("data/zeros_fam_q*.npz"))
    alphas = np.array([1.0, 1.25, 1.5, 1.75, 2.0])
    t0 = time.time()
    R, den = R_of_alpha(qs, alphas)
    # Output strings kept in Swedish verbatim: the archived run log
    # (fejer_check.log) is tracked evidence.
    print(f"{len(qs)} ledare, sum w^2 = {den:.0f}, {time.time()-t0:.0f}s")
    print(f"{'alpha':>6} {'R_matt':>8} {'GUE':>8} {'diag':>8}")
    for a, r in zip(alphas, R):
        gue = 1 + 1/(3*a*a)
        dia = 1/a + a/3
        print(f"{a:>6.2f} {r:>8.4f} {gue:>8.4f} {dia:>8.4f}")
