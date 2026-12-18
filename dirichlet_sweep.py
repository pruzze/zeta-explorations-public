"""
The q-sweep: the family lab for q = 19, 43, 101, 163 (primes).

Engine: vectorised Euler-Maclaurin Hurwitz in numpy (validated against
mpmath), ~1000x faster than the mpmath route -- the whole sweep in minutes.

Measures, per q:
  - the per-chi Weil identity (median over the family)
  - the orthogonality collapse: rms(mean prime term)/rms(per-chi term)
    against the prediction 1/(q-2)
  - the n = 1 (mod q) terms in the trace average (first at q=43: 173)
  - mean ||Ghat||_F^2 / N against the Montgomery target 4/3, as a
    function of the family L = log(q*t_mid/2pi)
"""
import numpy as np
import time

BERN = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730]

def hurwitz_row(t, a_arr, K=6):
    """zeta(1/2+it, a) for all a in a_arr, Euler-Maclaurin, vectorised."""
    s = 0.5 + 1j * t
    N = max(40, int(1.6 * abs(t)) + 10)
    n = np.arange(N)[:, None]
    base = n + a_arr[None, :]                      # N x A
    lg = np.log(base)
    S = np.exp(-s * lg).sum(axis=0)
    Na = N + a_arr
    lgN = np.log(Na)
    S += np.exp((1 - s) * lgN) / (s - 1) + 0.5 * np.exp(-s * lgN)
    poch = 1.0 + 0j
    fact = 1.0
    for k in range(1, K + 1):
        # (s)_{2k-1} = s(s+1)...(s+2k-2);  B_{2k}/(2k)!
        poch = poch * (s + (2 * k - 3)) * (s + (2 * k - 2)) if k > 1 else s
        fact = fact * (2 * k) * (2 * k - 1)
        S += BERN[k - 1] / fact * poch * np.exp(-(s + 2 * k - 1) * lgN)
    return S

def primitive_root(q):
    fac = []
    m = q - 1
    d = 2
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        fac.append(m)
    for g in range(2, q):
        if all(pow(g, (q - 1) // p, q) != 1 for p in fac):
            return g
    raise ValueError

def family(q, T_MAX=66.0, T1=18.0, T2=47.0, verbose=False):
    t0 = time.time()
    g = primitive_root(q)
    ind = {}
    x = 1
    for k in range(q - 1):
        ind[x] = k
        x = (x * g) % q
    a_frac = np.arange(1, q) / q
    ords = np.array([ind[a] for a in range(1, q)])

    def chi_vec(j):                                # chi_j(a), a = 1..q-1
        return np.exp(2j * np.pi * j * ords / (q - 1))

    kap = {j: (0 if (j * ((q - 1) // 2)) % (q - 1) == 0 else 1)
           for j in range(q - 1)}                  # chi(-1) = e^{pi i j} for q-1 even

    # --- L on the t-grid via Hurwitz cache ------------------------------
    tg = np.arange(0.02, T_MAX, 0.04)
    H = np.empty((len(tg), q - 1), dtype=complex)
    for i, t in enumerate(tg):
        H[i] = hurwitz_row(t, a_frac)

    import math
    def gamma_phase(k, t):
        # Gamma((1/2+k+it)/2)/|.| via lngamma (numpy has no complex
        # lngamma: Stirling with shift); a scipy-free variant suffices:
        z = complex(0.25 + k / 2, t / 2)
        corr = 0
        while abs(z) < 12:
            corr += np.log(z)
            z += 1
        lg = (z - 0.5) * np.log(z) - z + 0.5 * np.log(2 * np.pi) \
             + 1 / (12 * z) - 1 / (360 * z**3) - corr
        return np.exp(1j * lg.imag)

    def eps_chi(j):
        cv = chi_vec(j)
        tau = np.sum(cv * np.exp(2j * np.pi * np.arange(1, q) / q))
        return tau / (1j**kap[j] * np.sqrt(q))

    def L_of(j, t):
        row = hurwitz_row(t, a_frac)
        return q ** (-(0.5 + 1j * t)) * np.dot(chi_vec(j), row)

    def Z_grid(j):
        cv = chi_vec(j)
        Lv = q ** (-(0.5 + 1j * tg)) * (H @ cv)
        k = kap[j]
        ph = np.array([gamma_phase(k, t) for t in tg])
        e = eps_chi(j) ** (-0.5)
        z = e * (q / np.pi) ** (1j * tg / 2) * ph * Lv
        return z.real, np.abs(z.imag).max()

    def Z_single(j, t):
        k = kap[j]
        e = eps_chi(j) ** (-0.5)
        return (e * (q / np.pi) ** (1j * t / 2) * gamma_phase(k, t)
                * L_of(j, t)).real

    zeros = {}
    imax = 0.0
    for j in range(1, q - 1):
        Z, im = Z_grid(j)
        imax = max(imax, im)
        zs = []
        sc = np.nonzero(np.sign(Z[:-1]) * np.sign(Z[1:]) < 0)[0]
        for i in sc:
            a, b = tg[i], tg[i + 1]
            fa = Z[i]
            for _ in range(22):
                m = 0.5 * (a + b)
                fm = Z_single(j, m)
                if fa * fm <= 0:
                    b = m
                else:
                    a, fa = m, fm
            zs.append(0.5 * (a + b))
        zeros[j] = np.array(zs)

    # --- Gram: zero vs prime ---------------------------------------------
    tmid = 0.5 * (T1 + T2)
    L = np.log(q * tmid / (2 * np.pi))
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
    ph_tab = np.empty_like(rg)
    for i0 in range(0, len(rg), 3000):
        i1 = min(i0 + 3000, len(rg))
        ph_tab[i0:i1] = 2 * L * (np.cos(np.outer(rg[i0:i1] * L, S)) @ wq)
    phihat = lambda r: np.interp(np.abs(r), rg, ph_tab, right=0.0)
    a_const = 2 * np.trapezoid(phi_s**2, S)
    unit = a_const * L**2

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
    pp_n = np.array([n for n, _ in pp])
    pp_l = np.array([l for _, l in pp])

    tgrid = np.arange(-6.0, T_MAX + 6.0, 0.01)
    M = len(tgrid)
    if M % 2 == 0:
        tgrid = tgrid[:-1]; M -= 1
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

    cosmat = np.cos(np.outer(tgrid, np.log(pp_n)))     # M x npp
    sinmat = np.sin(np.outer(tgrid, np.log(pp_n)))
    amp = pp_l / np.sqrt(pp_n)
    mu_of = {k: (np.log(q / np.pi) + digamma_re(k, tgrid)) / (2 * np.pi)
             for k in (0, 1)}
    Phi_mat = phihat(tgrid[None, :] - tau_l[:, None])

    discs, P_rms = [], []
    Gz_sum = np.zeros((d, d)); fro_sum = 0.0; Nw_sum = 0
    P_avg = np.zeros(M)
    wmask = (tgrid >= T1) & (tgrid <= T2)   # windowed rms: avoid tau~0 spike
    for j in range(1, q - 1):
        cv_pp = np.array([np.exp(2j * np.pi * j * ind[int(n) % q] / (q - 1))
                          if n % q != 0 else 0.0 for n in pp_n])
        P = (cosmat @ (amp * cv_pp.real) + sinmat @ (amp * cv_pp.imag))
        nu = mu_of[kap[j]] - P / np.pi
        P_rms.append(np.sqrt(np.mean((P[wmask] / np.pi)**2)))
        P_avg += -(P / np.pi) / (q - 2)
        Gp = (Phi_mat * (simp * nu)[None, :]) @ Phi_mat.T
        zj = zeros[j]; zjc = zeros[(q - 1 - j) % (q - 1)]
        g_all = np.concatenate([zj, -zjc])
        B = phihat(g_all[None, :] - tau_l[:, None])
        Gz = B @ B.T
        discs.append(np.abs(Gz - Gp).max() / np.abs(Gz).max())
        Gz_sum += Gz
        fro_sum += np.sum((Gz / unit)**2)
        Nw_sum += int(np.sum((zj > T1) & (zj <= T2)))

    nfam = q - 2
    n1 = [(int(n), float(l / np.sqrt(n))) for n, l in pp if n % q == 1]
    res = dict(q=q, L=L, X=X, d=d, imax=imax,
               med_disc=float(np.median(discs)),
               collapse=float(np.sqrt(np.mean(P_avg[wmask]**2)) / np.mean(P_rms)),
               pred=1 / nfam,
               fro_ratio=float(fro_sum / nfam / (Nw_sum / nfam)),
               Nw=Nw_sum / nfam, n1=n1,
               nz=np.mean([len(zeros[j]) for j in zeros]),
               time=time.time() - t0)
    return res

# validation of the numpy Hurwitz against mpmath
import mpmath as mp
mp.mp.dps = 16
err = 0.0
for t in [0.5, 13.3, 41.7, 65.9]:
    row = hurwitz_row(t, np.array([1 / 7, 3 / 7, 6 / 7]))
    for i, a in enumerate([1 / 7, 3 / 7, 6 / 7]):
        ref = complex(mp.zeta(mp.mpc(0.5, t), mp.mpf(a)))
        err = max(err, abs(row[i] - ref) / abs(ref))
# Output strings kept in Swedish verbatim: the archived run logs
# (dirichlet_sweep_windowed.log, attic/dirichlet_sweep.log) are
# tracked evidence.
print(f"numpy-Hurwitz vs mpmath: max relfel = {err:.2e}\n")

print(f"{'q':>4} {'L':>5} {'X':>5} {'d':>3} | {'per-chi Weil':>12} "
      f"{'kollaps':>8} {'1/(q-2)':>8} | {'fro/N':>6} {'n=1-termer':>18} {'tid':>5}")
import sys
qlist = [int(x) for x in sys.argv[1:]] or [19, 43, 101, 163]
for q in qlist:
    r = family(q)
    n1s = ",".join(f"{n}" for n, _ in r["n1"]) if r["n1"] else "inga"
    print(f"{r['q']:4d} {r['L']:5.2f} {r['X']:5.0f} {r['d']:3d} | "
          f"{r['med_disc']:12.1e} {r['collapse']:8.4f} {r['pred']:8.4f} | "
          f"{r['fro_ratio']:6.3f} {n1s:>18} {r['time']:4.0f}s")
