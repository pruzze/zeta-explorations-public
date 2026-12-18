"""
The G2 demo: the tail estimate (Prop 4.2) with C3 vs Gevrey taper, w = 1.

TailSum(D0) = Sum_{dist(gamma,I) >= D0} ||u_rho||^2, u_rho,k = phihat(gamma-tau_k),
I = [600, 1200]. C3: polynomial ~ D0^{-3}. Gevrey-2: ~ e^{-2c sqrt(D0)},
c = 1.30. The contrast is the heart of family Theorem E: the strip factor
X^{1/2} (a power of q) is beaten by Gevrey but never by any C^k taper.

IBP form (no cancellation): phihat(r) = (2/r) Im[ e^{irL/2} J(rw) ],
J(beta) = int_0^1 rho'(y) e^{-i beta y} dy.
C3: J in closed form. Gevrey: Simpson with 700k nodes (abs error ~1e-13).
"""
import numpy as np

T = 600.0
L = np.log(T / (2 * np.pi))
w = 1.0
h = 2 * np.pi / L
d = int(np.floor(L * T / (2 * np.pi)))
tau = T + h * np.arange(d)
c_fit = 1.30

def J_C3(beta):
    """int_0^1 (1-cos 2pi y) e^{-i beta y} dy, closed form."""
    beta = np.asarray(beta, float)
    def E(b):
        b = np.where(np.abs(b) < 1e-9, 1e-9, b)
        return (1 - np.exp(-1j * b)) / (1j * b)
    return E(beta) - 0.5 * (E(beta - 2 * np.pi) + E(beta + 2 * np.pi))

def J_G(beta_grid):
    NY = 700001
    y = np.linspace(0, 1, NY)
    wq = np.ones(NY); wq[1:-1:2] = 4; wq[2:-1:2] = 2
    wq *= (y[1] - y[0]) / 3
    x = np.clip(y, 1e-9, 1 - 1e-9)
    f = np.exp(-1.0 / x); f1 = np.exp(-1.0 / (1 - x))
    dr = (f / x**2 * f1 + f * f1 / (1 - x)**2) / (f + f1)**2
    g = wq * dr
    out = np.empty(len(beta_grid), dtype=complex)
    for i0 in range(0, len(beta_grid), 40):
        i1 = min(i0 + 40, len(beta_grid))
        ph = np.exp(-1j * np.outer(beta_grid[i0:i1], y))
        out[i0:i1] = ph @ g
    return out

rg = np.arange(1.0, 400.0, 0.02)
tab = {}
tab["C3"] = (2 / rg) * np.imag(np.exp(1j * rg * L / 2) * J_C3(rg * w))
print("building Gevrey table (700k-node Simpson) ...", flush=True)
tab["G"] = (2 / rg) * np.imag(np.exp(1j * rg * L / 2) * J_G(rg * w))

zeros = np.loadtxt("data/zeros1.txt")
RCUT = 380.0

print(f"window [600, 1200], w = {w}, d = {d}")
print(f"{'D0':>5} {'Tail C3':>11} {'Tail Gevrey':>12} {'ratio':>9} "
      f"{'~e^(-2c*sqrt(D0))':>17}")
for D0 in [10.0, 20.0, 40.0, 80.0, 160.0]:
    far = zeros[((zeros < T - D0) | (zeros > 2 * T + D0))
                & (zeros > T - RCUT) & (zeros < 2 * T + RCUT)]
    dist = np.abs(far[:, None] - tau[None, :])
    res = {}
    for name in ("C3", "G"):
        v = np.interp(dist, rg, tab[name], left=0, right=0)
        res[name] = np.sum(v**2)
    # C3 tail beyond RCUT (polynomial -- cannot be cut off): analytic remainder
    # |phihat| <= 2*|J|/r, |J_C3| <= C/beta^3 => contribution ~ integral,
    # negligible against the leading term for D0 << RCUT; not listed separately.
    pred = np.exp(-2 * c_fit * np.sqrt(w * D0))
    print(f"{D0:5.0f} {res['C3']:11.3e} {res['G']:12.3e} "
          f"{res['C3'] / max(res['G'], 1e-300):9.1e} {pred:17.1e}")
