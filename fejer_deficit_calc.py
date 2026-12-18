"""
THE FEJER DEFICIT 0.82 — theory + numerics (see fejer-deficit-analysis.md).

The statistic (fejer_check.py):
  R(a) = 1 + sum_{gamma != gamma', same chi} K_a(x) w w' / sum w^2,
  x = (gamma-gamma') l/(2pi), l = log(q mean(g)/2pi) per character,
  K_a(x) = sinc^2(a x),  Khat_a(b) = (1/a)(1-|b|/a)_+  (support |b| <= a).
  Window (18,47), cos-taper eta = 0.15. GUE reference: R-1 = 1/(3a^2).

Parts:
  A) CENSUS: empirical count/character vs density; the unfolding bias
     l_script = log(q mean(g)/2pi) vs the true mean density
     l_true = log(q t_g/2pi), t_g = exp(mean of log t) (Jensen bias).
  B) WINDOWED GUE EXPECTATION (semi-analytic, exact):
     E[R]-1 = int A(s) K_a(s d_scr) R2(s d_true) d_true ds / int w^2 dt,
     A = the autocorrelation of the window w. Catches the edge loss
     (the Fejer kernel's 1/x^2 tail outside the window) + the density bias.
     Variant with finite-N CUE form factor (task (a)).
  C) CUE MONTE CARLO through fejer_check's OWN functions: synthetic
     zeros with the true local density (unfolded CUE), exactly the same
     pipeline (window, per-character l, pooling). GUE truth + all the
     mechanics => if 0.82 reproduces, the deficit is mechanical.
  D) ARITHMETIC DIAGONAL CORRECTION (task (b)): exact
     Lambda^2 prime sum through Khat_a on |b| < 1 minus its smooth
     limit (F = |b|), per q, pooled.

  E) INVERSION: fit the deviation profile G_dev(b) = F_true - F_GUE
     against the residual (measured - MC) over the five alphas.

Run:  python3 fejer_deficit_calc.py [n_MC_seeds]        (default 12)
      python3 fejer_deficit_calc.py gen Q               (generate zeros
        for a new prime Q into data/zeros_ext_qQ.npz — NOT touched by
        fejer_check.py's glob 'zeros_fam_q*')
"""
import numpy as np
import glob, math, os, sys, time

ROOT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT)
import fejer_check as fc

T1, T2 = 18.0, 47.0
TWOPI = 2 * np.pi
ALPHAS = np.array([1.0, 1.25, 1.5, 1.75, 2.0])

def gue1(a):
    return 1.0 / (3.0 * a * a)

def qlist():
    qs = [int(f.split("_q")[1].split(".")[0])
          for f in glob.glob(os.path.join(ROOT, "data", "zeros_fam_q*.npz"))]
    qs += [int(f.split("_q")[1].split(".")[0])
           for f in glob.glob(os.path.join(ROOT, "data", "zeros_ext_q*.npz"))]
    return sorted(qs)

def datafile(q):
    p = os.path.join(ROOT, "data", f"zeros_fam_q{q}.npz")
    return p if os.path.exists(p) else os.path.join(ROOT, "data",
                                                    f"zeros_ext_q{q}.npz")

# ------------------------------------------------------------------ A: census
def census():
    tg = math.exp((T2 * math.log(T2) - T2 - T1 * math.log(T1) + T1) / (T2 - T1))
    info = {}
    print("A) CENSUS  (t_g = %.3f: true mean density = log(q t_g/2pi)/2pi)" % tg)
    print(f"{'q':>4} {'nchi':>5} {'l_scr':>7} {'l_true':>7} {'N_obs':>7} "
          f"{'N_pred':>7} {'obs/pred':>8}")
    for q in qlist():
        d = np.load(datafile(q))
        ells, cnt, den = [], [], 0.0
        for k in d.files:
            g = d[k]
            g = g[(g > T1) & (g < T2)]
            if len(g) < 2:
                continue
            ells.append(np.log(q * np.mean(g) / TWOPI))
            cnt.append(len(g))
            den += np.sum(fc.window_weight(g) ** 2)
        ell_true = math.log(q * tg / TWOPI)
        npred = ell_true / TWOPI * (T2 - T1)
        info[q] = dict(nchar=len(cnt), ell=float(np.mean(ells)),
                       ell_true=ell_true, cnt=float(np.mean(cnt)), den=den)
        if q in (29, 61, 101, 151, 199, 251, 307, 503, 701, 1009):
            print(f"{q:>4} {len(cnt):>5} {info[q]['ell']:>7.3f} {ell_true:>7.3f} "
                  f"{np.mean(cnt):>7.2f} {npred:>7.2f} {np.mean(cnt)/npred:>8.4f}")
    ells = np.array([r["ell"] for r in info.values()])
    ellt = np.array([r["ell_true"] for r in info.values()])
    print(f"mean l_script/l_true = {np.mean(ells/ellt):.5f}  "
          f"(density bias c = l_true/l_script, c^2 effect on R-1)")
    return info

# ------------------------------------------- B: windowed GUE (semi-analytic)
def cue_R2(x, N):
    """CUE(N) two-point correlation (unfolded, N-periodic)."""
    z = np.pi * x / N
    s = N * np.sin(z)
    out = np.ones_like(x)
    m = np.abs(np.sin(z)) > 1e-12
    out[m] = 1.0 - (np.sin(np.pi * x[m]) / s[m]) ** 2
    out[~m] = 0.0
    return out

def windowed_gue(info, alphas=ALPHAS, h=0.005, finite_N=False, use_bias=True):
    """E[R]-1 per q and pooled, under sine-kernel GUE (or CUE(N))
    through exactly the same window/kernel as the script."""
    t = np.arange(T1, T2 + h / 2, h)
    w = fc.window_weight(t)
    A = np.correlate(w, w, "full") * h
    s = (np.arange(len(A)) - (len(A) - 1) // 2) * h
    W2 = np.sum(w * w) * h
    num_pool = np.zeros(len(alphas))
    den_pool = 0.0
    per_q = {}
    for q, r in info.items():
        d_scr = (r["ell"] if use_bias else r["ell_true"]) / TWOPI
        d_tru = r["ell_true"] / TWOPI
        x_tru = s * d_tru
        if finite_N:
            R2 = cue_R2(x_tru, N=int(round((T2 - T1 + 10.0) * d_tru)))
        else:
            R2 = 1.0 - np.sinc(x_tru) ** 2
        Iq = np.empty(len(alphas))
        for i, a in enumerate(alphas):
            K = fc.fejer(s * d_scr, a)
            Iq[i] = d_tru * np.sum(A * K * R2) * h / W2
        wgt = r["nchar"] * d_tru * W2
        num_pool += wgt * Iq
        den_pool += wgt
        per_q[q] = Iq
    return num_pool / den_pool, per_q

def selftest_B(h=0.005):
    """A == constant (infinite window) shall give 1/(3a^2)."""
    x = np.arange(-4000.0, 4000.0, h)
    R2 = 1.0 - np.sinc(x) ** 2
    for a in ALPHAS:
        I = np.sum(fc.fejer(x, a) * R2) * h
        assert abs(I - gue1(a)) < 2e-3, (a, I, gue1(a))
    print("   [self-test B: infinite window -> 1/(3a^2), OK]")

# ------------------------------------------------------- C: CUE-Monte-Carlo
def cue_phases(N, rng):
    A = (rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))) / np.sqrt(2)
    Q, R = np.linalg.qr(A)
    Q = Q * (np.diagonal(R) / np.abs(np.diagonal(R)))
    return np.sort(np.angle(np.linalg.eigvals(Q)))

def mc_run(info, alphas=ALPHAS, seeds=12, buf=5.0):
    """Synthetic families: CUE unfolded to the true local density
    d(t) = log(qt/2pi)/2pi, then EXACTLY the script's pipeline
    (via fc.window_weight/fc.fejer, per-character l, pooling)."""
    grids = {}
    for q, r in info.items():
        grid = np.linspace(T1 - buf, T2 + buf, 2001)
        dens = np.log(q * grid / TWOPI) / TWOPI
        D = np.concatenate([[0.0],
                            np.cumsum((dens[1:] + dens[:-1]) / 2 * np.diff(grid))])
        grids[q] = (grid, D, D[-1])
    out = []
    per_q = {q: [] for q in info}
    for seed in range(seeds):
        rng = np.random.default_rng(1000 + seed)
        num = np.zeros(len(alphas))
        den = 0.0
        for q, r in info.items():
            grid, D, Ntot = grids[q]
            N = int(round(Ntot))
            nq = np.zeros(len(alphas))
            dq = 0.0
            for _ in range(r["nchar"]):
                ph = cue_phases(N, rng)
                u = (ph + np.pi) / TWOPI * Ntot        # arc position, D units
                g = np.interp(u, D, grid)              # unfold: t = D^{-1}(u)
                g = g[(g > T1) & (g < T2)]
                if len(g) < 2:
                    continue
                l = np.log(q * np.mean(g) / TWOPI)     # exactly as the script
                w = fc.window_weight(g)
                dq += np.sum(w ** 2)
                X = (g[:, None] - g[None, :]) * l / TWOPI
                W2 = w[:, None] * w[None, :]
                np.fill_diagonal(W2, 0.0)
                for i, a in enumerate(alphas):
                    nq[i] += np.sum(fc.fejer(X, a) * W2)
            num += nq
            den += dq
            per_q[q].append(nq / dq)
        out.append(num / den)
    return np.array(out), {q: np.array(v) for q, v in per_q.items()}

# ------------------------------------- D: arithmetic diagonal (Lambda^2-sum)
def lambda_sieve(nmax):
    lam = np.zeros(nmax + 1)
    sieve = np.ones(nmax + 1, bool)
    sieve[:2] = False
    for i in range(2, int(nmax ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    primes = np.nonzero(sieve)[0]
    lam[primes] = np.log(primes)
    for p in primes[primes <= int(nmax ** 0.5) + 1]:
        pk = int(p) * int(p)
        while pk <= nmax:
            lam[pk] = math.log(p)
            pk *= int(p)
    return lam

def arith_correction(info, alphas=ALPHAS):
    """delta(a,q) = (2/l^2) sum_{2<=n<=e^l, (n,q)=1} Lambda(n)^2/n Khat_a(log n/l)
                    - (1/a)(1 - 2/(3a))          [smooth limit, F = |b|, b<1]
    (reference: full diagonal continuation sum_{n<=e^{2l}} vs a/3)."""
    lmax = max(r["ell"] for r in info.values())
    nmax = int(math.exp(lmax)) + 2          # enough for the |b| < 1 part
    lam = lambda_sieve(nmax)
    n = np.arange(nmax + 1, dtype=float)
    n[0] = 1.0
    base = lam ** 2 / n                      # Lambda(n)^2/n
    logn = np.log(np.maximum(n, 1.0))
    delta_pool = np.zeros(len(alphas))
    wsum = 0.0
    per_q = {}
    for q, r in info.items():
        ell = r["ell"]
        cut = int(math.exp(ell))
        idx = np.arange(2, min(cut, nmax) + 1)
        idx = idx[idx % q != 0]
        b = logn[idx] / ell
        dq = np.empty(len(alphas))
        for i, a in enumerate(alphas):
            khat = np.maximum(0.0, 1.0 - np.abs(b) / a) / a
            S = 2.0 / ell ** 2 * np.sum(base[idx] * khat)
            smooth = (1.0 / a) * (1.0 - 2.0 / (3.0 * a))
            dq[i] = S - smooth
        wgt = r["nchar"] * r["ell_true"]
        delta_pool += wgt * dq
        wsum += wgt
        per_q[q] = dq
    return delta_pool / wsum, per_q

# --------------------------------------------------- measure R on real data
def measured(info, alphas=ALPHAS, nboot=400):
    """R-1 pooled + per q, with bootstrap s.e. per q (resampling of
    characters with replacement)."""
    num = np.zeros(len(alphas))
    den = 0.0
    per_q, boot_q = {}, {}
    bs_num = np.zeros((nboot, len(alphas)))
    bs_den = np.zeros(nboot)
    rng = np.random.default_rng(4711)
    for q in qlist():
        d = np.load(datafile(q))
        rows, dens = [], []
        for k in d.files:
            g = d[k]
            g = g[(g > T1) & (g < T2)]
            if len(g) < 2:
                continue
            l = np.log(q * np.mean(g) / TWOPI)
            w = fc.window_weight(g)
            X = (g[:, None] - g[None, :]) * l / TWOPI
            W2 = w[:, None] * w[None, :]
            np.fill_diagonal(W2, 0.0)
            rows.append([np.sum(fc.fejer(X, a) * W2) for a in alphas])
            dens.append(np.sum(w ** 2))
        rows = np.array(rows)
        dens = np.array(dens)
        num += rows.sum(axis=0)
        den += dens.sum()
        per_q[q] = rows.sum(axis=0) / dens.sum()
        idx = rng.integers(0, len(dens), size=(nboot, len(dens)))
        bs_n = rows[idx].sum(axis=1)
        bs_d = dens[idx].sum(axis=1)
        boot_q[q] = (bs_n / bs_d[:, None]).std(axis=0)
        bs_num += bs_n
        bs_den += bs_d
    boot_pool = (bs_num / bs_den[:, None]).std(axis=0)
    return num / den, per_q, boot_q, boot_pool

# -------------------------------- E: inversion of the deviation profile
def invert_profile(resid, alphas=ALPHAS):
    """Model G_dev(b) = -(A + B b) on 0<b<1,  +C on b>1.
    resid(a) = -A I0(a) - B I1(a) + C I2(a) with
      I0 = (2/a)(1-1/(2a)), I1 = (1/a)(1-2/(3a)), I2 = ((a-1)/a)^2."""
    a = alphas
    I0 = (2 / a) * (1 - 1 / (2 * a))
    I1 = (1 / a) * (1 - 2 / (3 * a))
    I2 = ((a - 1) / a) ** 2
    M = np.stack([-I0, -I1, I2], axis=1)
    coef, res, *_ = np.linalg.lstsq(M, resid, rcond=None)
    fit = M @ coef
    return coef, fit

# ---------------------------------- generator: zeros for new (larger) primes q
# Engine copied from dirichlet_sweep.py (validated there against mpmath,
# rel. error 1.5e-13; per-chi Weil ~5e-7). Only the zero-finding part.
BERN = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730]

def hurwitz_row(t, a_arr, K=6):
    s = 0.5 + 1j * t
    N = max(40, int(1.6 * abs(t)) + 10)
    n = np.arange(N)[:, None]
    base = n + a_arr[None, :]
    lg = np.log(base)
    S = np.exp(-s * lg).sum(axis=0)
    Na = N + a_arr
    lgN = np.log(Na)
    S += np.exp((1 - s) * lgN) / (s - 1) + 0.5 * np.exp(-s * lgN)
    poch = 1.0 + 0j
    fact = 1.0
    for k in range(1, K + 1):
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

def generate_zeros(q, T_MAX=66.0, n_iter=14):
    """All non-principal chi mod q (prime), zeros 0 < gamma < T_MAX.
    Saves data/zeros_ext_q{q}.npz with keys j1..j{q-2}."""
    t0 = time.time()
    g0 = primitive_root(q)
    ind = {}
    x = 1
    for k in range(q - 1):
        ind[x] = k
        x = (x * g0) % q
    a_frac = np.arange(1, q) / q
    ords = np.array([ind[a] for a in range(1, q)])

    def chi_vec(j):
        return np.exp(2j * np.pi * j * ords / (q - 1))

    kap = {j: (0 if (j * ((q - 1) // 2)) % (q - 1) == 0 else 1)
           for j in range(q - 1)}

    tg = np.arange(0.02, T_MAX, 0.04)
    H = np.empty((len(tg), q - 1), dtype=complex)
    for i, t in enumerate(tg):
        H[i] = hurwitz_row(t, a_frac)
    print(f"  q={q}: Hurwitz cache done {time.time()-t0:.0f}s", flush=True)

    def gamma_phase(k, t):
        z = complex(0.25 + k / 2, t / 2)
        corr = 0
        while abs(z) < 12:
            corr += np.log(z)
            z += 1
        lgm = (z - 0.5) * np.log(z) - z + 0.5 * np.log(2 * np.pi) \
            + 1 / (12 * z) - 1 / (360 * z ** 3) - corr
        return np.exp(1j * lgm.imag)

    def eps_chi(j):
        cv = chi_vec(j)
        tau = np.sum(cv * np.exp(2j * np.pi * np.arange(1, q) / q))
        return tau / (1j ** kap[j] * np.sqrt(q))

    zeros = {}
    for j in range(1, q - 1):
        cv = chi_vec(j)
        Lv = q ** (-(0.5 + 1j * tg)) * (H @ cv)
        k = kap[j]
        ph = np.array([gamma_phase(k, t) for t in tg])
        e = eps_chi(j) ** (-0.5)
        Z = (e * (q / np.pi) ** (1j * tg / 2) * ph * Lv).real

        def Z_single(t):
            row = hurwitz_row(t, a_frac)
            Lv1 = q ** (-(0.5 + 1j * t)) * np.dot(cv, row)
            return (e * (q / np.pi) ** (1j * t / 2)
                    * gamma_phase(k, t) * Lv1).real

        zs = []
        sc = np.nonzero(np.sign(Z[:-1]) * np.sign(Z[1:]) < 0)[0]
        for i in sc:
            a, b = tg[i], tg[i + 1]
            fa = Z[i]
            for _ in range(n_iter):
                m = 0.5 * (a + b)
                fm = Z_single(m)
                if fa * fm <= 0:
                    b = m
                else:
                    a, fa = m, fm
            zs.append(0.5 * (a + b))
        zeros[j] = np.array(zs)
        if j % 100 == 0:
            print(f"  chi {j}/{q-2}  ({time.time()-t0:.0f}s)", flush=True)
    path = os.path.join(ROOT, "data", f"zeros_ext_q{q}.npz")
    np.savez(path, **{f"j{j}": zeros[j] for j in zeros})
    ell = math.log(q * 32.5 / TWOPI)
    nbar = np.mean([len(z) for z in zeros.values()])
    npred = (T_MAX / TWOPI) * (math.log(q * T_MAX / TWOPI) - 1)
    print(f"  q={q}: {q-2} characters, mean {nbar:.1f} zeros "
          f"(pred {npred:.1f}), l = {ell:.2f}, {time.time()-t0:.0f}s -> {path}",
          flush=True)

# -------------------------------------------------------------------- main run
def main(seeds=12):
    t0 = time.time()
    info = census()
    print()

    print("B) WINDOWED GUE EXPECTATION (semi-analytic)")
    selftest_B()
    predB, perB = windowed_gue(info)
    predBN, _ = windowed_gue(info, finite_N=True)
    predB_nobias, _ = windowed_gue(info, use_bias=False)
    g1 = gue1(ALPHAS)
    print(f"{'alpha':>6} {'E[R]-1':>9} {'ratio':>7} {'CUE-N ratio':>11} "
          f"{'no l-bias':>12}")
    for i, a in enumerate(ALPHAS):
        print(f"{a:>6.2f} {predB[i]:>9.4f} {predB[i]/g1[i]:>7.4f} "
              f"{predBN[i]/g1[i]:>11.4f} {predB_nobias[i]/g1[i]:>12.4f}")
    print(f"   ({time.time()-t0:.0f}s)\n")

    print("D) ARITHMETIC DIAGONAL CORRECTION (|b| < 1)")
    dpool, perD = arith_correction(info)
    print(f"{'alpha':>6} {'delta':>9} {'delta/GUE1':>11}")
    for i, a in enumerate(ALPHAS):
        print(f"{a:>6.2f} {dpool[i]:>9.4f} {dpool[i]/g1[i]:>11.4f}")
    print(f"   ({time.time()-t0:.0f}s)\n")

    print("MEASURED ON REAL DATA (identical pipeline, per q):")
    meas, perM, bootM, bootP = measured(info)
    print(f"{'alpha':>6} {'R-1':>9} {'+-boot':>8} {'ratio':>7}")
    for i, a in enumerate(ALPHAS):
        print(f"{a:>6.2f} {meas[i]:>9.4f} {bootP[i]:>8.4f} "
              f"{meas[i]/g1[i]:>7.4f}")
    print()

    print(f"C) CUE MONTE CARLO through the script's pipeline ({seeds} seeds)")
    mc, mcQ = mc_run(info, seeds=seeds)
    mcm = mc.mean(axis=0)
    mcs = mc.std(axis=0) / math.sqrt(seeds)
    print(f"{'alpha':>6} {'R-1 (MC)':>10} {'ratio':>7} {'+-':>7}")
    for i, a in enumerate(ALPHAS):
        print(f"{a:>6.2f} {mcm[i]:>10.4f} {mcm[i]/g1[i]:>7.4f} "
              f"{mcs[i]/g1[i]:>7.4f}")
    print(f"   ({time.time()-t0:.0f}s)\n")

    print("E) RESIDUAL (measured - MC) vs arithmetic diagonal, pooled")
    resid = meas - mcm
    coef, fit = invert_profile(resid)
    print(f"{'alpha':>6} {'residual':>9} {'delta_D':>9} {'fit':>9}")
    for i, a in enumerate(ALPHAS):
        print(f"{a:>6.2f} {resid[i]:>9.4f} {dpool[i]:>9.4f} {fit[i]:>9.4f}")
    print(f"   inversion G_dev: -(A + B b) on b<1, +C on b>1:"
          f"  A = {coef[0]:.4f}, B = {coef[1]:.4f}, C = {coef[2]:.4f}\n")

    print("SYNTHESIS: ratio (R-1)/(GUE-1) per alpha")
    print(f"{'alpha':>6} {'meas':>7} {'B: windowed GUE':>16} "
          f"{'MC+D':>7} {'C: MC':>7}")
    for i, a in enumerate(ALPHAS):
        print(f"{a:>6.2f} {meas[i]/g1[i]:>7.4f} {predB[i]/g1[i]:>16.4f} "
              f"{(mcm[i]+dpool[i])/g1[i]:>7.4f} {mcm[i]/g1[i]:>7.4f}")

    print("\nPER-q DRIFT: ratio (R-1)/(GUE-1), measured +- boot s.e. vs "
          "MC (mechanics) and MC+delta_D(q)")
    for a_show in (1.0, 1.5, 2.0):
        i_a = list(ALPHAS).index(a_show)
        print(f"  alpha = {a_show}")
        print(f"{'q':>5} {'measured':>8} {'+-':>7} {'MC':>7} {'MC+-':>6} "
              f"{'MC+D':>7}")
        for q in qlist():
            if q in (29, 43, 61, 89, 127, 163, 199, 241, 307, 503, 701, 1009):
                mq = perM[q][i_a] / g1[i_a]
                sq = bootM[q][i_a] / g1[i_a]
                mcq = mcQ[q][:, i_a].mean() / g1[i_a]
                mcqs = mcQ[q][:, i_a].std() / math.sqrt(len(mcQ[q])) / g1[i_a]
                tot = (mcQ[q][:, i_a].mean() + perD[q][i_a]) / g1[i_a]
                print(f"{q:>5} {mq:>8.4f} {sq:>7.4f} {mcq:>7.4f} "
                      f"{mcqs:>6.4f} {tot:>7.4f}")
    print(f"\ntotal time {time.time()-t0:.0f}s")

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "gen":
        generate_zeros(int(sys.argv[2]))
    else:
        main(int(sys.argv[1]) if len(sys.argv) > 1 else 12)
