"""
THE LAMBDA EXPERIMENT: is the family window open beyond lambda = 1?

Measures the zero-side second moment ||Ghat||_F^2 / N at lambda = 1.0
... 1.5 (window width L = lambda * log(q*t_mid/2pi)) for many primes q,
and compares against the Montgomery form (b + lambda^2 J)/(lambda a^2)
(taper-corrected version of 1/lambda + lambda/3).

Diagnostics (the Ozluk mechanism):
  - individual q at lambda > 1 should drift UPWARD (q^(lambda-1) terms)
  - the q-AVERAGE should track the curve if averaging opens the window
Comparing the ratio R(lambda)/R(1) against pred(lambda)/pred(1) cancels
finite-size effects to first order.

Zeros are cached in data/zeros_fam_q<q>.npz.
"""
import numpy as np
import os, sys, time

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

def primitive_root(q):
    fac = []; m = q - 1; d = 2
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0: m //= d
        d += 1
    if m > 1: fac.append(m)
    return next(g for g in range(2, q) if all(pow(g, (q-1)//p, q) != 1 for p in fac))

def gamma_phase(k, t):
    z = complex(0.25 + k / 2, t / 2)
    corr = 0
    while abs(z) < 12:
        corr += np.log(z); z += 1
    lg = (z - 0.5) * np.log(z) - z + 0.5 * np.log(2 * np.pi) \
         + 1 / (12 * z) - 1 / (360 * z**3) - corr
    return np.exp(1j * lg.imag)

def zeros_for_family(q, T_MAX=66.0):
    """Zeros of every non-principal chi mod q; cached as npz."""
    cache = f"data/zeros_fam_q{q}.npz"
    if os.path.exists(cache):
        d = np.load(cache)
        return {int(k[1:]): d[k] for k in d.files}
    g = primitive_root(q)
    ind = {}; x = 1
    for k in range(q - 1):
        ind[x] = k; x = (x * g) % q
    a_frac = np.arange(1, q) / q
    ords = np.array([ind[a] for a in range(1, q)])
    kap = {j: (0 if j % 2 == 0 else 1) for j in range(q - 1)}
    tg = np.arange(0.02, T_MAX, 0.04)
    H = np.empty((len(tg), q - 1), dtype=complex)
    for i, t in enumerate(tg):
        H[i] = hurwitz_row(t, a_frac)

    def chi_vec(j):
        return np.exp(2j * np.pi * j * ords / (q - 1))

    def eps_chi(j):
        cv = chi_vec(j)
        tau = np.sum(cv * np.exp(2j * np.pi * np.arange(1, q) / q))
        return tau / (1j**kap[j] * np.sqrt(q))

    def Z_single(j, t):
        row = hurwitz_row(t, a_frac)
        Lv = q ** (-(0.5 + 1j * t)) * np.dot(chi_vec(j), row)
        return (eps_chi(j) ** (-0.5) * (q / np.pi) ** (1j * t / 2)
                * gamma_phase(kap[j], t) * Lv).real

    zeros = {}
    for j in range(1, q - 1):
        cv = chi_vec(j)
        Lv = q ** (-(0.5 + 1j * tg)) * (H @ cv)
        ph = np.array([gamma_phase(kap[j], t) for t in tg])
        Z = (eps_chi(j) ** (-0.5) * (q / np.pi) ** (1j * tg / 2) * ph * Lv).real
        zs = []
        for i in np.nonzero(np.sign(Z[:-1]) * np.sign(Z[1:]) < 0)[0]:
            a, b = tg[i], tg[i + 1]; fa = Z[i]
            for _ in range(22):
                m = 0.5 * (a + b); fm = Z_single(j, m)
                if fa * fm <= 0: b = m
                else: a, fa = m, fm
            zs.append(0.5 * (a + b))
        zeros[j] = np.array(zs)
    np.savez(cache, **{f"j{j}": zeros[j] for j in zeros})
    return zeros

# ---- window and taper constants -----------------------------------------
def ramp(x):
    x = np.clip(x, 0.0, 1.0)
    return x - np.sin(2 * np.pi * x) / (2 * np.pi)

S = np.linspace(0, 0.5, 2001); DS = S[1] - S[0]
ETA = 0.2
phi_s = ramp((0.5 - np.abs(S)) / (ETA / 2))
v_s = phi_s**2
a_const = 2 * np.trapezoid(v_s, S)
b_const = 2 * np.trapezoid(v_s**2, S)
sf, sg2 = np.meshgrid(S, S)
J_const = 2 * (np.trapezoid(np.trapezoid(np.abs(sf - sg2) * v_s[None, :] * v_s[:, None], S), S)
               + np.trapezoid(np.trapezoid((sf + sg2) * v_s[None, :] * v_s[:, None], S), S))

def pred(lam):
    return (b_const + lam**2 * J_const) / (lam * a_const**2)

def fro_over_N(q, zeros, lam, T1=18.0, T2=47.0):
    """Family average of ||Ghat||_F^2 / N at a given lambda."""
    tmid = 0.5 * (T1 + T2)
    L = lam * np.log(q * tmid / (2 * np.pi))
    h = 2 * np.pi / L
    d = int((T2 - T1) / h)
    tau_l = T1 + h * np.arange(d)
    wq = np.ones_like(S); wq[1:-1:2] = 4; wq[2:-1:2] = 2
    wq = wq * (DS / 3) * phi_s
    rg = np.arange(0.0, 80.0, 1e-3)
    tab = np.empty_like(rg)
    for i0 in range(0, len(rg), 3000):
        i1 = min(i0 + 3000, len(rg))
        tab[i0:i1] = 2 * L * (np.cos(np.outer(rg[i0:i1] * L, S)) @ wq)
    unit = a_const * L**2
    fro_sum, Nw_sum = 0.0, 0
    for j in zeros:
        zj = zeros[j]
        zjc = zeros[(q - 1 - j) % (q - 1)]
        g_all = np.concatenate([zj, -zjc])
        B = np.interp(np.abs(g_all[None, :] - tau_l[:, None]), rg, tab, right=0.0)
        Gz = B @ B.T
        fro_sum += np.sum((Gz / unit)**2)
        Nw_sum += int(np.sum((zj > T1) & (zj <= T2)))
    return fro_sum / max(Nw_sum, 1), Nw_sum

if __name__ == "__main__":
    qlist = [int(x) for x in sys.argv[1:]] or \
        [101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
         151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
    lams = [1.0, 1.1, 1.2, 1.35, 1.5]
    t0 = time.time()
    # Output strings kept in Swedish verbatim: the archived run logs
    # (lambda_run1.log, lambda_run2.log) are tracked evidence.
    results = {}
    for q in qlist:
        z = zeros_for_family(q)
        row = []
        for lam in lams:
            R, Nw = fro_over_N(q, z, lam)
            row.append(R)
        results[q] = row
        print(f"q={q:4d}: " + "  ".join(f"{r:.4f}" for r in row)
              + f"   ({time.time()-t0:.0f}s)", flush=True)
    arr = np.array([results[q] for q in qlist])
    mean = arr.mean(axis=0)
    sem = arr.std(axis=0, ddof=1) / np.sqrt(len(qlist))
    print()
    print(f"{'lambda':>7} {'q-medel R':>10} {'s.e.':>7} {'pred (taper)':>12} "
          f"{'R/R(1)':>8} {'pred-kvot':>9}")
    for i, lam in enumerate(lams):
        print(f"{lam:7.2f} {mean[i]:10.4f} {sem[i]:7.4f} {pred(lam):12.4f} "
              f"{mean[i]/mean[0]:8.4f} {pred(lam)/pred(1.0):9.4f}")
    print()
    print(f"idealform 1/lam + lam/3: " +
          "  ".join(f"{1/l + l/3:.4f}" for l in lams))
    print(f"total tid {time.time()-t0:.0f}s")
