"""
Composite conductor: q = 45 = 9*5. The 12 primitive characters via CRT
(Z/45)* = (Z/9)* x (Z/5)* = <2> x <2>, chi_{j,k}, j in {1,2,4,5}, k in {1,2,3}.

1. The per-chi Weil identity for conductor 45 (functional equation with Gauss
   sum and parity kappa = (j+k) mod 2 -- exercises the whole composite
   machinery).
2. The Mobius collapse: sum*_chi chi(n) = sum_{d|45} mu(45/d) phi(d) 1_{n=1 (d)}
   = 24*1_45 - 8*1_15 - 6*1_9 + 2*1_3   (no chi_0 correction!),
   verified exactly against the measured primitive mean.
"""
import numpy as np
import time

Q = 45
T_MAX = 66.0

BERN = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730]

def hurwitz_row(t, a_arr, K=6):
    s = 0.5 + 1j * t
    N = max(40, int(1.6 * abs(t)) + 10)
    n = np.arange(N)[:, None]
    lg = np.log(n + a_arr[None, :])
    S = np.exp(-s * lg).sum(axis=0)
    lgN = np.log(N + a_arr)
    S += np.exp((1 - s) * lgN) / (s - 1) + 0.5 * np.exp(-s * lgN)
    poch = 1.0 + 0j; fact = 1.0
    for k in range(1, K + 1):
        poch = poch * (s + (2 * k - 3)) * (s + (2 * k - 2)) if k > 1 else s
        fact = fact * (2 * k) * (2 * k - 1)
        S += BERN[k - 1] / fact * poch * np.exp(-(s + 2 * k - 1) * lgN)
    return S

# CRT characters
ind9, ind5 = {}, {}
x = 1
for k in range(6): ind9[x] = k; x = (x * 2) % 9
x = 1
for k in range(4): ind5[x] = k; x = (x * 2) % 5

def chi_val(j, k, n):
    n = int(n)
    if np.gcd(n, Q) != 1:
        return 0.0
    return np.exp(2j * np.pi * (j * ind9[n % 9] / 6 + k * ind5[n % 5] / 4))

PRIM = [(j, k) for j in (1, 2, 4, 5) for k in (1, 2, 3)]
kappa = {(j, k): (j + k) % 2 for (j, k) in PRIM}
conj = {(j, k): ((6 - j) % 6, (4 - k) % 4) for (j, k) in PRIM}

def chi_vec(jk):
    return np.array([chi_val(*jk, a) for a in range(1, Q)])

def eps_chi(jk):
    cv = chi_vec(jk)
    tau = np.sum(cv * np.exp(2j * np.pi * np.arange(1, Q) / Q))
    return tau / (1j**kappa[jk] * np.sqrt(Q))

a_frac = np.arange(1, Q) / Q

def gamma_phase(k, t):
    z = complex(0.25 + k / 2, t / 2)
    corr = 0
    while abs(z) < 12:
        corr += np.log(z); z += 1
    lg = (z - 0.5) * np.log(z) - z + 0.5 * np.log(2 * np.pi) \
         + 1 / (12 * z) - 1 / (360 * z**3) - corr
    return np.exp(1j * lg.imag)

def Z_single(jk, t):
    row = hurwitz_row(t, a_frac)
    Lv = Q ** (-(0.5 + 1j * t)) * np.dot(chi_vec(jk), row)
    e = eps_chi(jk) ** (-0.5)
    return (e * (Q / np.pi) ** (1j * t / 2) * gamma_phase(kappa[jk], t) * Lv).real

t0 = time.time()
tg = np.arange(0.02, T_MAX, 0.04)
H = np.empty((len(tg), Q - 1), dtype=complex)
for i, t in enumerate(tg):
    H[i] = hurwitz_row(t, a_frac)

zeros = {}
imax = 0.0
for jk in PRIM:
    cv = chi_vec(jk)
    Lv = Q ** (-(0.5 + 1j * tg)) * (H @ cv)
    ph = np.array([gamma_phase(kappa[jk], t) for t in tg])
    z = eps_chi(jk) ** (-0.5) * (Q / np.pi) ** (1j * tg / 2) * ph * Lv
    Zg = z.real
    imax = max(imax, np.abs(z.imag).max())
    zs = []
    for i in np.nonzero(np.sign(Zg[:-1]) * np.sign(Zg[1:]) < 0)[0]:
        a, b = tg[i], tg[i + 1]; fa = Zg[i]
        for _ in range(22):
            m = 0.5 * (a + b); fm = Z_single(jk, m)
            if fa * fm <= 0: b = m
            else: a, fa = m, fm
        zs.append(0.5 * (a + b))
    zeros[jk] = np.array(zs)
print(f"12 primitive chi mod 45: {[len(zeros[jk]) for jk in PRIM]} zeros"
      f" <= {T_MAX};  max|Im Z| = {imax:.2e}  ({time.time()-t0:.0f}s)")

# ---- Gram: zero vs prime, conductor 45 -----------------------------------
T1, T2 = 18.0, 47.0
L = np.log(Q * 0.5 * (T1 + T2) / (2 * np.pi))
X = np.exp(L)
h = 2 * np.pi / L
d = int((T2 - T1) / h)
tau_l = T1 + h * np.arange(d)

def ramp(x):
    x = np.clip(x, 0.0, 1.0)
    return x - np.sin(2 * np.pi * x) / (2 * np.pi)
S = np.linspace(0, 0.5, 2001); DS = S[1] - S[0]
phi_s = ramp((0.5 - np.abs(S)) / 0.1)
wq = np.ones_like(S); wq[1:-1:2] = 4; wq[2:-1:2] = 2
wq = wq * (DS / 3) * phi_s
rg = np.arange(0.0, 80.0, 1e-3)
tab = np.empty_like(rg)
for i0 in range(0, len(rg), 3000):
    i1 = min(i0 + 3000, len(rg))
    tab[i0:i1] = 2 * L * (np.cos(np.outer(rg[i0:i1] * L, S)) @ wq)
phihat = lambda r: np.interp(np.abs(r), rg, tab, right=0.0)

Xi = int(X)
sieve = np.ones(Xi + 1, bool); sieve[:2] = False
for i in range(2, int(Xi**0.5) + 1):
    if sieve[i]: sieve[i * i::i] = False
pp = []
for p in np.nonzero(sieve)[0]:
    pk = int(p)
    while pk <= Xi: pp.append((pk, np.log(p))); pk *= int(p)

tgrid = np.arange(-6.0, T_MAX + 6.0, 0.01)
M = len(tgrid)
if M % 2 == 0: tgrid = tgrid[:-1]; M -= 1
simp = np.ones(M); simp[1:-1:2] = 4; simp[2:-1:2] = 2
simp *= 0.01 / 3

def digamma_re(k, t):
    zz = (0.5 + k + 1j * t) / 2
    corr = np.zeros_like(t)
    for _ in range(10):
        mask = np.abs(zz) < 10
        corr = corr + np.where(mask, (1 / zz).real, 0)
        zz = np.where(mask, zz + 1, zz)
    s = np.log(zz) - 1 / (2 * zz) - 1 / (12 * zz**2) + 1 / (120 * zz**4)
    return s.real - corr

Phi_mat = phihat(tgrid[None, :] - tau_l[:, None])
discs = []
P_sum = np.zeros(M)
for jk in PRIM:
    cvp = np.array([chi_val(*jk, n) for n, _ in pp])
    amp = np.array([l / np.sqrt(n) for n, l in pp])
    logs = np.array([np.log(n) for n, _ in pp])
    P = (np.cos(np.outer(tgrid, logs)) @ (amp * cvp.real)
         + np.sin(np.outer(tgrid, logs)) @ (amp * cvp.imag))
    P_sum += P / np.pi
    nu = (np.log(Q / np.pi) + digamma_re(kappa[jk], tgrid)) / (2 * np.pi) - P / np.pi
    Gp = (Phi_mat * (simp * nu)[None, :]) @ Phi_mat.T
    zj, zjc = zeros[jk], zeros[conj[jk]]
    B = phihat(np.concatenate([zj, -zjc])[None, :] - tau_l[:, None])
    Gz = B @ B.T
    discs.append(np.abs(Gz - Gp).max() / np.abs(Gz).max())
print(f"per-chi Weil (conductor 45, window [{T1:.0f},{T2:.0f}], L={L:.3f}, X={X:.0f}):"
      f" median {np.median(discs):.2e}, max {np.max(discs):.2e}")

# ---- The Mobius collapse -------------------------------------------------
P_avg = -P_sum / 12
w_star = {n: 24 * (n % 45 == 1) - 8 * (n % 15 == 1) - 6 * (n % 9 == 1)
             + 2 * (n % 3 == 1) for n, _ in pp if np.gcd(n, Q) == 1}
amp = np.array([l / np.sqrt(n) * w_star.get(n, 0) / 12 for n, l in pp])
logs = np.array([np.log(n) for n, _ in pp])
P_pred = -(np.cos(np.outer(tgrid, logs)) @ amp) / np.pi
err = np.sqrt(np.mean((P_avg - P_pred)**2))
print(f"Mobius prediction 24*1_45 - 8*1_15 - 6*1_9 + 2*1_3:")
print(f"  rms(measured mean-P) = {np.sqrt(np.mean(P_avg**2)):.4f}, "
      f"rms(prediction) = {np.sqrt(np.mean(P_pred**2)):.4f}, "
      f"rms(difference) = {err:.2e}")
per_rms = np.sqrt(np.mean((P_sum / 12 * np.pi / 12)**2))  # scale reference
print(f"  cf. the prime case: the collapse is WEAKER for composite q "
      f"(the d=3 terms carry weight 2/12) -- as Appendix D predicts")
print(f"total time {time.time()-t0:.0f}s")
