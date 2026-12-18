"""
The family lab: Dirichlet L-functions mod q = 19 (prime).

1. Compute the zeros of all 17 non-principal characters up to
   t = 66 via Hurwitz zeta (mpmath), sharing one cache on the t-grid.
2. Verify the Weil identity PER CHARACTER: zero-side Gram = prime side
   (mu_chi + P_{X,chi}, no pole term) for the window [18, 47], lambda ~ 1.
3. The family average: show that (1/17) Sum_chi P_{X,chi} collapses
   (character orthogonality: no prime powers n = 1 mod 19 below X!)
   and that the mean Gram matches the near-purely-archimedean density
   -- the mechanism behind Remark 7.2(iii).

Results are written to data/dirichlet_q19.npz.
"""
import numpy as np
import mpmath as mp
import json, time

mp.mp.dps = 12
Q = 19
G = 2                                     # primitive root mod 19
T_MAX = 66.0

# ---------- characters ----------------------------------------------------
ind = {}
x = 1
for k in range(18):
    ind[x] = k
    x = (x * G) % Q

def chi(j, n):
    n %= Q
    if n == 0:
        return 0.0
    return np.exp(2j * np.pi * j * ind[n] / 18)

kappa = {j: (0 if j % 2 == 0 else 1) for j in range(18)}

# ---------- L, Z and zeros ------------------------------------------------
def L_vals(t_arr):
    """Hurwitz-cache: H[a-1, i] = zeta(1/2+i t_i, a/19)."""
    H = np.empty((Q - 1, len(t_arr)), dtype=complex)
    for i, t in enumerate(t_arr):
        s = mp.mpc(0.5, t)
        for a in range(1, Q):
            H[a - 1, i] = complex(mp.zeta(s, mp.mpf(a) / Q))
    return H

def eps_chi(j):
    tau = sum(chi(j, a) * np.exp(2j * np.pi * a / Q) for a in range(1, Q))
    return tau / (1j**kappa[j] * np.sqrt(Q))

def Z_from_H(j, t_arr, H):
    """Real rotated Z(t) for chi_j from the Hurwitz cache."""
    cvec = np.array([chi(j, a) for a in range(1, Q)])
    Lv = (Q ** (-(0.5 + 1j * t_arr))) * (cvec @ H)
    k = kappa[j]
    # phase factor: eps^{-1/2} (q/pi)^{it/2} Gamma(..)/|Gamma(..)|
    ph = np.empty(len(t_arr), dtype=complex)
    for i, t in enumerate(t_arr):
        g = complex(mp.gamma(mp.mpc(0.25 + k / 2, t / 2)))
        ph[i] = (Q / np.pi) ** (1j * t / 2) * g / abs(g)
    e = eps_chi(j) ** (-0.5)
    z = e * ph * Lv
    return z.real, np.abs(z.imag).max()

def L_single(j, t):
    s = mp.mpc(0.5, t)
    tot = mp.mpc(0)
    for a in range(1, Q):
        tot += complex(chi(j, a)) * mp.zeta(s, mp.mpf(a) / Q)
    Lv = complex(Q ** (-(0.5 + 1j * t)) * complex(tot))
    k = kappa[j]
    g = complex(mp.gamma(mp.mpc(0.25 + k / 2, t / 2)))
    e = eps_chi(j) ** (-0.5)
    return (e * (Q / np.pi) ** (1j * t / 2) * g / abs(g) * Lv).real

t0 = time.time()
tg = np.arange(0.02, T_MAX, 0.04)
# Output strings kept in Swedish verbatim throughout this file: the
# archived run log (dirichlet_family.log) is tracked evidence.
print(f"bygger Hurwitz-cache ({len(tg)} punkter) ...", flush=True)
H = L_vals(tg)
print(f"  klart {time.time()-t0:.0f}s", flush=True)

zeros = {}
imax_all = 0.0
for j in range(1, 18):
    Z, imax = Z_from_H(j, tg, H)
    imax_all = max(imax_all, imax)
    zs = []
    sc = np.nonzero(np.sign(Z[:-1]) * np.sign(Z[1:]) < 0)[0]
    for i in sc:
        a, b = tg[i], tg[i + 1]
        fa = Z[i]
        for _ in range(40):
            m = 0.5 * (a + b)
            fm = L_single(j, m)
            if fa * fm <= 0:
                b = m
            else:
                a, fa = m, fm
            if b - a < 1e-7:
                break
        zs.append(0.5 * (a + b))
    zeros[j] = np.array(zs)
    print(f"  chi_{j:2d} (kappa={kappa[j]}): {len(zs)} nollstallen <= {T_MAX}"
          f"  [forsta: {zs[0]:.4f}]", flush=True)
print(f"max |Im Z| pa gridden (ska vara ~0): {imax_all:.2e}")
print(f"nollstallssokning klar {time.time()-t0:.0f}s", flush=True)

np.savez("data/dirichlet_q19.npz",
         **{f"chi{j}": zeros[j] for j in zeros})

# ---------- Gram matrices: zero side vs prime side ------------------------
T1, T2 = 18.0, 47.0
tmid = 0.5 * (T1 + T2)
L_band = np.log(Q * tmid / (2 * np.pi))          # lambda ~ 1 at mid-frequency
X = np.exp(L_band)
h = 2 * np.pi / L_band
d = int(np.floor((T2 - T1) / h))
tau = T1 + h * np.arange(d)

# C3 taper (same as the zeta lab), numerical phihat
def ramp(x):
    x = np.clip(x, 0.0, 1.0)
    return x - np.sin(2 * np.pi * x) / (2 * np.pi)

S = np.linspace(0, 0.5, 3001); DS = S[1] - S[0]
eta = 0.2
phi_s = ramp((0.5 - np.abs(S)) / (eta / 2))
wq = np.ones_like(S); wq[1:-1:2] = 4; wq[2:-1:2] = 2
wq = wq * (DS / 3) * phi_s
rg = np.arange(0.0, 80.0, 1e-3)
ph_tab = np.empty_like(rg)
for i0 in range(0, len(rg), 3000):
    i1 = min(i0 + 3000, len(rg))
    ph_tab[i0:i1] = 2 * L_band * (np.cos(np.outer(rg[i0:i1] * L_band, S)) @ wq)

def phihat(r):
    return np.interp(np.abs(r), rg, ph_tab, right=0.0)

# prime powers <= X weighted by Lambda
Xi = int(X)
sieve = np.ones(Xi + 1, bool); sieve[:2] = False
for i in range(2, int(Xi**0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = False
pp = []
for p in np.nonzero(sieve)[0]:
    pk = int(p)
    while pk <= Xi:
        pp.append((pk, np.log(p)))
        pk *= int(p)

tgrid = np.arange(-6.0, T_MAX + 6.0, 0.01)
M = len(tgrid)
if M % 2 == 0:
    tgrid = tgrid[:-1]; M -= 1
simp = np.ones(M); simp[1:-1:2] = 4; simp[2:-1:2] = 2
simp *= 0.01 / 3

def digamma_re(k, t):
    z = (0.5 + k + 1j * t) / 2
    # Stirling with recursion for small |z|
    shift = 0
    zz = z.astype(complex)
    corr = np.zeros_like(t)
    for _ in range(8):
        mask = np.abs(zz) < 9
        corr = corr + np.where(mask, (1 / zz).real, 0)
        zz = np.where(mask, zz + 1, zz)
    s = np.log(zz) - 1 / (2 * zz) - 1 / (12 * zz**2) + 1 / (120 * zz**4)
    return s.real - corr

def nu_chi(j, t):
    k = kappa[j]
    mu = (np.log(Q / np.pi) + digamma_re(k, t)) / (2 * np.pi)
    P = np.zeros_like(t)
    for n, ln in pp:
        c = chi(j, n)
        if c == 0:
            continue
        P += ln / np.sqrt(n) * (c * np.exp(-1j * t * np.log(n))).real
    return mu - P / np.pi

Phi_mat = phihat(tgrid[None, :] - tau[:, None])

def gram_prime(j):
    w = simp * nu_chi(j, tgrid)
    return (Phi_mat * w[None, :]) @ Phi_mat.T

def gram_zero(j):
    zj = zeros[j]
    zjc = zeros[(18 - j) % 18] if j != 9 else zeros[9]   # chi-bar = chi_{18-j}
    g_all = np.concatenate([zj, -zjc])
    B = phihat(g_all[None, :] - tau[:, None])
    return B @ B.T

print()
print(f"Gram-fonster [{T1:.0f}, {T2:.0f}], L = {L_band:.3f}, X = {X:.1f}, d = {d}")
print(f"{'chi':>6} {'N_w':>4} | {'max rel.diff zero/prime':>24} | {'tr/unit':>8}")
discs, Gsum_z, Gsum_p = [], np.zeros((d, d)), np.zeros((d, d))
a_const = 2 * np.trapezoid(phi_s**2, S)
unit = a_const * L_band**2
for j in range(1, 18):
    Gz, Gp = gram_zero(j), gram_prime(j)
    Gsum_z += Gz; Gsum_p += Gp
    dsc = np.abs(Gz - Gp).max() / np.abs(Gz).max()
    discs.append(dsc)
    Nw = int(np.sum((zeros[j] > T1) & (zeros[j] <= T2)))
    print(f"chi_{j:2d} {Nw:4d} | {dsc:24.2e} | {np.trace(Gz)/unit:8.3f}")

print(f"\nmedian per-chi-diskrepans: {np.median(discs):.2e}")

# ---------- family average -----------------------------------------------
Gz_avg, Gp_avg = Gsum_z / 17, Gsum_p / 17
print()
print("FAMILJEMEDELVARDE (1/17) Sum_chi G_chi:")
print(f"  diskrepans medel-zero vs medel-prime: "
      f"{np.abs(Gz_avg - Gp_avg).max() / np.abs(Gz_avg).max():.2e}")
# prime part of the average: Sum_{chi != chi0} chi(n) = 18*[n=1 mod 19] - 1
n1 = [n for n, _ in pp if n % Q == 1]
print(f"  primtalspotenser n = 1 (mod 19) under X = {X:.0f}: {n1}  (inga!)")
# mean prime density = mean mu - (1/17)*(-1)*P_zeta-restr => nearly archimedean
P_res = np.zeros_like(tgrid)
for n, ln in pp:
    if n % Q != 0:
        P_res += ln / np.sqrt(n) * np.cos(tgrid * np.log(n))
mu_avg = sum((np.log(Q / np.pi) + digamma_re(kappa[j], tgrid)) / (2 * np.pi)
             for j in range(1, 18)) / 17
full_prime_rms = np.sqrt(np.mean((P_res / np.pi)**2))
avg_prime_rms = full_prime_rms / 17
print(f"  rms av primtalstermen: per-chi-skala {full_prime_rms:.3f}"
      f"  ->  i medlet {avg_prime_rms:.4f}  (reduktion x17)")
print(f"  rms av arkimediska tatheten: {np.sqrt(np.mean(mu_avg**2)):.3f}")
tr_pred = np.trace(Gz_avg) / unit
Nw_avg = np.mean([np.sum((zeros[j] > T1) & (zeros[j] <= T2)) for j in range(1, 18)])
print(f"  medel tr Ghat = {tr_pred:.3f}   medel N_w = {Nw_avg:.3f}")
fro_avg = np.mean([np.sum((gram_zero(j) / unit)**2) for j in range(1, 18)])
print(f"  medel ||Ghat||_F^2 / medel N_w = {fro_avg / Nw_avg:.4f}"
      f"   (Montgomery-mal (1/lam + lam/3) ~ 1.33 + andlig-q-korr.)")
print(f"\ntotal tid {time.time()-t0:.0f}s")
