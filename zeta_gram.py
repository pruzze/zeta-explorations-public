"""
Reproduction of §8(1) in "More than two thirds of the zeros of the Riemann
zeta function lie on the critical line" (Claude, 2026-08-10).

Builds the Gram matrix G_kl = W(f_k, f_l) in two independent ways:
  - the zero side:  G_kl = sum_rho m_rho phihat(g-t_k) phihat(g-t_l)
  - the prime side: G_kl = int phihat(t-t_k) phihat(t-t_l) nu_X(t) dt
and compares. Window I=[600,1200], lambda=1, C3 taper rho(x)=x-sin(2pi x)/2pi.
"""
import numpy as np

# ---------------- parameters (as §8(1), but C3 taper instead of Kaiser) ---
T = 600.0
lam = 1.0
l_ = np.log(T / (2 * np.pi))          # l = log(T/2pi)
L = lam * l_                           # L = lambda*l = 4.559
X = np.exp(L)                          # = (T/2pi)^lambda = 95.49
eta = 0.2
w = eta * L / 2                        # ramp width
c_flat = L / 2 - w                     # the flat part [0, L/2-w]
h = 2 * np.pi / L
d = int(np.floor(L * T / (2 * np.pi)))
tau = T + h * np.arange(d)             # centre frequencies in [T, 2T]

# ---------------- phihat in closed form ----------------------------------
# phi(u) = 1 on [0, L/2-w], ramp rho((L/2-|u|)/w) on [L/2-w, L/2], even.
# phihat(r) = 2 sin(r c)/r + 2w [cos(rL/2) A(rw) + sin(rL/2) B(rw)]
# A(a) = f1(a) - g1(a),  B(a) = f2(a) + g2(a)  with
# f1 = (cos a + a sin a - 1)/a^2         (Taylor at 0)
# f2 = (sin a - a cos a)/a^2
# g1 = (1 - cos a)/(4pi^2 - a^2)          (removable singularity at a=2pi)
# g2 = sin a / (4pi^2 - a^2)

def _f1(a):
    small = np.abs(a) < 1e-2
    a_safe = np.where(small, 1.0, a)
    full = (np.cos(a_safe) + a_safe * np.sin(a_safe) - 1.0) / a_safe**2
    ser = 0.5 - a**2 / 8 + a**4 / 144
    return np.where(small, ser, full)

def _f2(a):
    small = np.abs(a) < 1e-2
    a_safe = np.where(small, 1.0, a)
    full = (np.sin(a_safe) - a_safe * np.cos(a_safe)) / a_safe**2
    ser = a / 3 - a**3 / 30
    return np.where(small, ser, full)

def _g1(a):
    eps = a - 2 * np.pi
    near = np.abs(eps) < 1e-2
    a_safe = np.where(near, 0.0, a)
    full = (1.0 - np.cos(a_safe)) / (4 * np.pi**2 - a_safe**2)
    ser = -eps * (1 - eps**2 / 12) / (2 * (4 * np.pi + eps))
    # the mirror singularity at a=-2pi (needed for negative r)
    eps2 = a + 2 * np.pi
    near2 = np.abs(eps2) < 1e-2
    ser2 = eps2 * (1 - eps2**2 / 12) / (2 * (4 * np.pi - eps2))
    out = np.where(near, ser, full)
    return np.where(near2, ser2, out)

def _g2(a):
    eps = a - 2 * np.pi
    near = np.abs(eps) < 1e-2
    a_safe = np.where(near, 0.0, a)
    full = np.sin(a_safe) / (4 * np.pi**2 - a_safe**2)
    ser = -(1 - eps**2 / 6) / (4 * np.pi + eps) * (1 + 0 * eps)
    eps2 = a + 2 * np.pi
    near2 = np.abs(eps2) < 1e-2
    ser2 = (1 - eps2**2 / 6) / (4 * np.pi - eps2)
    out = np.where(near, ser, full)
    return np.where(near2, ser2, out)

def phihat(r):
    r = np.asarray(r)
    if not np.iscomplexobj(r):
        r = r.astype(float)
    a = r * w
    sinc_part = 2 * c_flat * np.sinc(r * c_flat / np.pi)
    A = _f1(a) - _g1(a)
    B = _f2(a) + _g2(a)
    return sinc_part + 2 * w * (np.cos(r * L / 2) * A + np.sin(r * L / 2) * B)

# sanity: phihat(0) = L - w; the a-constant a = (1/L) int phi^2
assert abs(phihat(np.array([0.0]))[0] - (L - w)) < 1e-12
u = np.linspace(0, L / 2, 200001)
phi_u = np.where(u <= c_flat, 1.0,
                 np.clip((L / 2 - u) / w, 0, 1)
                 - np.sin(2 * np.pi * np.clip((L / 2 - u) / w, 0, 1)) / (2 * np.pi))
a_const = 2 * np.trapezoid(phi_u**2, u) / L

# numerical cross-check of phihat against direct quadrature — including the
# singular points a=0, a=+-2pi (r = +-2pi/w) and both signs
_sing = 2 * np.pi / w
for r_test in [0.3, 2.0, 6.2831, 13.7, 17.0, 40.0, 100.0,
               _sing, -_sing, _sing + 0.005 / w, -_sing - 0.005 / w,
               _sing - 0.005 / w, 0.004 / w, -0.004 / w,
               -0.3, -13.7, -40.0]:
    direct = 2 * np.trapezoid(phi_u * np.cos(r_test * u), u)
    closed = phihat(np.array([r_test]))[0]
    assert abs(direct - closed) < 5e-9, (r_test, direct, closed)

# ---------------- the zero side ------------------------------------------
zeros = np.loadtxt("data/zeros1.txt")       # the first 100k zeros (Odlyzko)
gam = zeros[zeros < 2600.0]            # plenty of margin around [600,1200]
NI = int(np.sum((gam > T) & (gam <= 2 * T)))

B_mat = phihat(gam[None, :] - tau[:, None])          # d x n
G_zero = B_mat @ B_mat.T

# ---------------- the prime side -----------------------------------------
def stirling_digamma(zr, zi):
    """Re psi(zr + i zi) via Stirling (|z| large)."""
    z = zr + 1j * zi
    s = np.log(z) - 1 / (2 * z) - 1 / (12 * z**2) + 1 / (120 * z**4) - 1 / (252 * z**6)
    return s.real

def nu_X(t):
    mu = stirling_digamma(0.25, t / 2) / (2 * np.pi) - np.log(np.pi) / (2 * np.pi)
    # Pi_X = 1/(2pi(1/4+t^2)) + (1/pi) Re (X^s - 1)/s , s = 1/2 + i t
    s = 0.5 + 1j * t
    Xs = np.sqrt(X) * np.exp(1j * t * L)
    Pi = 1 / (2 * np.pi * (0.25 + t**2)) + ((Xs - 1) / s).real / np.pi
    # P_X = -(1/pi) sum_{n<=X} Lambda(n)/sqrt(n) cos(t log n)
    P = np.zeros_like(t)
    for n, lam_n in prime_powers:
        P -= lam_n / np.sqrt(n) * np.cos(t * np.log(n))
    P /= np.pi
    return mu + Pi + P

# Lambda(n) for n <= X via a simple sieve
Xi = int(np.floor(X))
is_p = np.ones(Xi + 1, bool); is_p[:2] = False
for i in range(2, int(Xi**0.5) + 1):
    if is_p[i]:
        is_p[i * i::i] = False
primes = np.nonzero(is_p)[0]
prime_powers = []
for p in primes:
    pk = p
    while pk <= Xi:
        prime_powers.append((pk, np.log(p)))
        pk *= p
prime_powers.sort()

# Simpson on [T-250, 2T+250], dt = 0.01
dt = 0.01
t_grid = np.arange(T - 250, 2 * T + 250 + dt / 2, dt)
M = len(t_grid)
if M % 2 == 0:
    t_grid = t_grid[:-1]; M -= 1
simp = np.ones(M); simp[1:-1:2] = 4; simp[2:-1:2] = 2
simp *= dt / 3

nu_vals = nu_X(t_grid)
weighted = simp * nu_vals

# G_prime = Phi diag(weighted) Phi^T, accumulated in chunks (memory budget)
G_prime = np.zeros((d, d))
chunk = 20000
for i0 in range(0, M, chunk):
    i1 = min(i0 + chunk, M)
    Phi_c = phihat(t_grid[None, i0:i1] - tau[:, None])
    G_prime += (Phi_c * weighted[None, i0:i1]) @ Phi_c.T

# ---------------- comparison and certificate -----------------------------
scale = np.abs(G_zero).max()
disc = np.abs(G_prime - G_zero).max() / scale
disc_fro = np.linalg.norm(G_prime - G_zero) / np.linalg.norm(G_zero)

# normalisation: isolated simple zero -> eigenvalue 1  (unit a*L^2)
Ghat_zero = G_zero / (a_const * L**2)
Ghat_prime = G_prime / (a_const * L**2)
eig = np.linalg.eigvalsh(Ghat_zero)

C_zero = np.trace(G_zero)**2 / np.trace(G_zero @ G_zero)
C_prime = np.trace(G_prime)**2 / np.trace(G_prime @ G_prime)

print(f"parameters: T={T:.0f}, I=({T:.0f},{2*T:.0f}], lambda={lam}, "
      f"L={L:.4f}, X={X:.2f}, d={d}, eta={eta}, w={w:.4f}, a={a_const:.6f}")
print(f"number of zeros in I: N(I) = {NI}   (the paper: 472)")
print(f"number of zeros used (gamma<2600): {len(gam)}")
print()
print(f"max|G_prime - G_zero| / max|G_zero|  =  {disc:.3e}")
print(f"relative Frobenius discrepancy       =  {disc_fro:.3e}")
print()
print(f"tr Ghat (zero)  = {np.trace(Ghat_zero):10.4f}")
print(f"tr Ghat (prime) = {np.trace(Ghat_prime):10.4f}")
print(f"C (zero side)  = {C_zero:8.2f}")
print(f"C (prime side) = {C_prime:8.2f}   (the paper, Kaiser: 351.3/351.4)")
print(f"C / N(I)       = {C_zero / NI:.4f}   (F(1) = 0.750)")
print()
print(f"eigenvalues of Ghat_zero: min = {eig.min():.3e}, max = {eig.max():.4f}, "
      f"number <= 0: {int(np.sum(eig <= 0))}  of {d}")
np.save("G_zero.npy", G_zero)
np.save("tau.npy", tau)
np.save("meta.npy", np.array([T, lam, L, X, w, a_const, NI], dtype=float))
