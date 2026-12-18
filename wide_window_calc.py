"""
THE WIDE-WINDOW DISCRIMINATOR (fixed q, growing t window).

See fejer-deficit-analysis.md, the section "Wide-window discriminator".
Idea: the mechanical window/kernel loss depends only on the window length
L (in mean spacings) and dies like ln L/L; the arithmetic correction
depends only on ell = log(q t/2pi), which grows logarithmically with the
top of the window. Widening the window at FIXED q therefore separates the
mechanisms, unlike raising q (where both drift at once).

Window: (18,47) standard, (18,76) doubled, (18,134) quadrupled.
Alpha: 1.0, 1.5, 2.0.

Run:
  python3 wide_window_calc.py time Q          # per-character timing (5 chi)
  python3 wide_window_calc.py predict Q       # PREREGISTRATION -> JSON
  python3 wide_window_calc.py gen Q [TMAX]    # -> data/zeros_wide_qQ.npz
  python3 wide_window_calc.py measure Q       # measure + compare vs JSON

New data in data/zeros_wide_q*.npz — ITS OWN namespace, not picked up by
fejer_check.py's glob (zeros_fam_q*) or fejer_deficit_calc.qlist()
(zeros_fam_q* + zeros_ext_q*). No existing files are touched.
"""
import numpy as np
import json, math, os, sys, time

ROOT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT)
import fejer_check as fc
import fejer_deficit_calc as fdc

TWOPI = 2 * np.pi
WINDOWS = [(18.0, 47.0), (18.0, 76.0), (18.0, 134.0)]
ALPHAS = np.array([1.0, 1.5, 2.0])
PREDJSON = os.path.join(
    "/private/tmp/claude-501/-Users-pruzze-Dev-artifacts/"
    "5643f027-509e-4971-addb-76c6b1820f0f/scratchpad",
    "wide_window_preregistration_q{q}.json")

def gue1(a):
    return 1.0 / (3.0 * a * a)

# -------------------------------------------------- window characteristics
def window_chars(q, T1, T2):
    """ell_script (pred), ell_true, L (window length in mean spacings)."""
    h = 0.001
    t = np.arange(T1, T2 + h / 2, h)
    dens = np.log(q * t / TWOPI) / TWOPI
    mean_g = np.sum(t * dens) / np.sum(dens)          # density-weighted mean(gamma)
    ell_scr = math.log(q * mean_g / TWOPI)
    tg = math.exp((T2 * math.log(T2) - T2 - T1 * math.log(T1) + T1) / (T2 - T1))
    ell_true = math.log(q * tg / TWOPI)
    L = (T2 - T1) * ell_true / TWOPI                  # window length, mean spacings
    return ell_scr, ell_true, L

# ----------------------------------- mechanics: semi-analytic windowed GUE
def mech_semi(q, T1, T2, alphas=ALPHAS, h=0.005):
    """(E[R]-1)/(GUE-1) under sine-kernel GUE through the script's window
    and kernel, generalized from fejer_deficit_calc.windowed_gue to
    arbitrary (T1,T2). Includes the ell bias (the script's ell in the
    kernel argument)."""
    ell_scr, ell_true, _ = window_chars(q, T1, T2)
    t = np.arange(T1, T2 + h / 2, h)
    w = fc.window_weight(t, T1=T1, T2=T2)
    A = np.correlate(w, w, "full") * h
    s = (np.arange(len(A)) - (len(A) - 1) // 2) * h
    W2 = np.sum(w * w) * h
    d_scr = ell_scr / TWOPI
    d_tru = ell_true / TWOPI
    R2 = 1.0 - np.sinc(s * d_tru) ** 2
    out = np.empty(len(alphas))
    for i, a in enumerate(alphas):
        K = fc.fejer(s * d_scr, a)
        out[i] = d_tru * np.sum(A * K * R2) * h / W2 / gue1(a)
    return out

# --------------------------------------- arithmetic: exact Lambda^2-diagonal
def delta_D(q, ell, alphas=ALPHAS):
    """delta_D(a, ell)/(GUE-1): the staircase against the smooth limit
    on |b|<1, same formula as fejer_deficit_calc.arith_correction."""
    nmax = int(math.exp(ell)) + 2
    lam = fdc.lambda_sieve(nmax)
    n = np.arange(nmax + 1, dtype=float)
    n[0] = 1.0
    base = lam ** 2 / n
    logn = np.log(np.maximum(n, 1.0))
    idx = np.arange(2, nmax + 1)
    idx = idx[idx % q != 0]
    b = logn[idx] / ell
    out = np.empty(len(alphas))
    for i, a in enumerate(alphas):
        khat = np.maximum(0.0, 1.0 - np.abs(b) / a) / a
        S = 2.0 / ell ** 2 * np.sum(base[idx] * khat)
        smooth = (1.0 / a) * (1.0 - 2.0 / (3.0 * a))
        out[i] = (S - smooth) / gue1(a)
    return out

# ------------------------------------------ mechanics: CUE-MC per window
def mech_mc(q, nchar, T1, T2, alphas=ALPHAS, seeds=12, buf=5.0):
    """Pipeline MC: CUE phases unfolded to the true local density, run
    through exactly the script's pipeline (window_weight(T1,T2),
    per-chi ell)."""
    grid = np.linspace(max(T1 - buf, 1.0), T2 + buf, 4001)
    dens = np.log(q * grid / TWOPI) / TWOPI
    D = np.concatenate([[0.0],
                        np.cumsum((dens[1:] + dens[:-1]) / 2 * np.diff(grid))])
    Ntot = D[-1]
    N = int(round(Ntot))
    out = []
    for seed in range(seeds):
        rng = np.random.default_rng(2000 + seed)
        num = np.zeros(len(alphas))
        den = 0.0
        for _ in range(nchar):
            ph = fdc.cue_phases(N, rng)
            u = (ph + np.pi) / TWOPI * Ntot
            g = np.interp(u, D, grid)
            g = g[(g > T1) & (g < T2)]
            if len(g) < 2:
                continue
            l = np.log(q * np.mean(g) / TWOPI)
            w = fc.window_weight(g, T1=T1, T2=T2)
            den += np.sum(w ** 2)
            X = (g[:, None] - g[None, :]) * l / TWOPI
            W2 = w[:, None] * w[None, :]
            np.fill_diagonal(W2, 0.0)
            for i, a in enumerate(alphas):
                num[i] += np.sum(fc.fejer(X, a) * W2)
        out.append(num / den)
    out = np.array(out) / gue1(alphas)[None, :]
    return out.mean(axis=0), out.std(axis=0) / math.sqrt(seeds)

# ------------------------------------------------------- PREREGISTRATION
# Un-refitted drift fit (49 q, the standard window) from the analysis table:
RIGID_FIT = {1.0: (1.038, -1.27), 1.5: (1.089, -1.87), 2.0: (1.071, -1.75)}

def predict(q, seeds=12):
    t0 = time.time()
    nchar = q - 2
    pred = dict(q=q, nchar=nchar, date=time.strftime("%Y-%m-%d %H:%M"),
                alphas=list(ALPHAS), windows=[list(w) for w in WINDOWS],
                note="PRE-REGISTERED before zeros_wide_q%d was generated. "
                     "Models: mech = semi-analytic windowed GUE (paper "
                     "sec 2a) and pipeline CUE-MC; arith = exact "
                     "Lambda^2 diagonal -kappa/ell scale (sec 2b) at "
                     "per-window ell; rigid = c0+c1/ell with (c0,c1) from "
                     "the 49-q fit in the standard window." % q,
                per_window={})
    for (T1, T2) in WINDOWS:
        ell_scr, ell_true, L = window_chars(q, T1, T2)
        mech = mech_semi(q, T1, T2)
        dd = delta_D(q, ell_scr)
        mcm, mcs = mech_mc(q, nchar, T1, T2, seeds=seeds)
        rigid = np.array([RIGID_FIT[a][0] + RIGID_FIT[a][1] / ell_scr
                          for a in ALPHAS])
        key = f"({T1:g},{T2:g})"
        pred["per_window"][key] = dict(
            ell_script=round(ell_scr, 4), ell_true=round(ell_true, 4),
            L_mean_spacings=round(L, 2),
            mech_semi=[round(v, 4) for v in mech],
            mech_mc=[round(v, 4) for v in mcm],
            mech_mc_se=[round(v, 4) for v in mcs],
            delta_D_over_gue1=[round(v, 4) for v in dd],
            pred_pure_mech=[round(v, 4) for v in mech],
            pred_rigid_1_over_ell=[round(v, 4) for v in rigid],
            pred_combined=[round(m + d, 4) for m, d in zip(mech, dd)],
            pred_combined_mc=[round(m + d, 4) for m, d in zip(mcm, dd)])
        print(f"window {key}: ell = {ell_scr:.3f}, L = {L:.1f}  "
              f"({time.time()-t0:.0f}s)")
        for i, a in enumerate(ALPHAS):
            pw = pred["per_window"][key]
            print(f"  a={a:.1f}: mech {mech[i]:.4f} (MC {mcm[i]:.4f}"
                  f"+-{mcs[i]:.4f})  dD {dd[i]:+.4f}  "
                  f"comb {pw['pred_combined'][i]:.4f}  "
                  f"rigid {rigid[i]:.4f}")
    path = PREDJSON.format(q=q)
    with open(path, "w") as f:
        json.dump(pred, f, indent=1)
    print(f"saved -> {path}  ({time.time()-t0:.0f}s)")

# ------------------------------------------------------------- generator
def generate_wide(q, T_MAX=140.0, n_iter=14, jsel=None):
    """As fejer_deficit_calc.generate_zeros but with parametrized T_MAX,
    saving to data/zeros_wide_q{q}.npz (new namespace). jsel: list of
    chi indices (for timing); None = all non-principal."""
    t0 = time.time()
    g0 = fdc.primitive_root(q)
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
        H[i] = fdc.hurwitz_row(t, a_frac)
    print(f"  q={q}: Hurwitz cache ({len(tg)} pts) done "
          f"{time.time()-t0:.0f}s", flush=True)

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

    js = jsel if jsel is not None else range(1, q - 1)
    zeros = {}
    for j in js:
        cv = chi_vec(j)
        Lv = q ** (-(0.5 + 1j * tg)) * (H @ cv)
        k = kap[j]
        ph = np.array([gamma_phase(k, t) for t in tg])
        e = eps_chi(j) ** (-0.5)
        Z = (e * (q / np.pi) ** (1j * tg / 2) * ph * Lv).real

        def Z_single(t):
            row = fdc.hurwitz_row(t, a_frac)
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
        if j % 25 == 0:
            print(f"  chi {j}/{q-2}  ({time.time()-t0:.0f}s)", flush=True)
    if jsel is not None:                       # timing mode: don't save
        per = (time.time() - t0)
        print(f"  TIMING q={q}, T_MAX={T_MAX}: {len(list(js))} chi in "
              f"{per:.1f}s total", flush=True)
        return zeros
    path = os.path.join(ROOT, "data", f"zeros_wide_q{q}.npz")
    np.savez(path, **{f"j{j}": zeros[j] for j in zeros})
    nbar = np.mean([len(z) for z in zeros.values()])
    npred = (T_MAX / TWOPI) * (math.log(q * T_MAX / TWOPI) - 1)
    print(f"  q={q}: {len(zeros)} characters, mean {nbar:.1f} zeros "
          f"(pred {npred:.1f}), {time.time()-t0:.0f}s -> {path}", flush=True)

# -------------------------------------------------------- measurement
def measure(q, nboot=400):
    d = np.load(os.path.join(ROOT, "data", f"zeros_wide_q{q}.npz"))
    with open(PREDJSON.format(q=q)) as f:
        pred = json.load(f)
    print(f"q = {q}, {len(d.files)} characters in zeros_wide_q{q}.npz")
    # sanity: compare against the existing fam data in (18,47)
    dfam = np.load(os.path.join(ROOT, "data", f"zeros_fam_q{q}.npz"))
    g_new = d[d.files[0]]
    g_old = dfam["j1"]
    ncmp = min(len(g_old), np.sum(g_new < g_old.max() + 0.1))
    dev = np.max(np.abs(g_new[:ncmp] - g_old[:ncmp]))
    print(f"sanity vs zeros_fam_q{q} (j1, {ncmp} zeros): "
          f"max|diff| = {dev:.2e}")
    results = {}
    rng = np.random.default_rng(4711)
    for (T1, T2) in WINDOWS:
        rows, dens, cnts = [], [], []
        for kkey in d.files:
            g = d[kkey]
            g = g[(g > T1) & (g < T2)]
            if len(g) < 2:
                continue
            l = np.log(q * np.mean(g) / TWOPI)
            w = fc.window_weight(g, T1=T1, T2=T2)
            X = (g[:, None] - g[None, :]) * l / TWOPI
            W2 = w[:, None] * w[None, :]
            np.fill_diagonal(W2, 0.0)
            rows.append([np.sum(fc.fejer(X, a) * W2) for a in ALPHAS])
            dens.append(np.sum(w ** 2))
            cnts.append(len(g))
        rows = np.array(rows)
        dens = np.array(dens)
        ratio = rows.sum(axis=0) / dens.sum() / gue1(ALPHAS)
        idx = rng.integers(0, len(dens), size=(nboot, len(dens)))
        bs = (rows[idx].sum(axis=1) / dens[idx].sum(axis=1)[:, None]) \
            / gue1(ALPHAS)[None, :]
        se = bs.std(axis=0)
        key = f"({T1:g},{T2:g})"
        pw = pred["per_window"][key]
        npred_win = (pw["ell_true"] / TWOPI) * (T2 - T1)
        print(f"\nwindow {key}: L = {pw['L_mean_spacings']}, "
              f"ell = {pw['ell_script']}, "
              f"N/chi = {np.mean(cnts):.1f} (pred {npred_win:.1f}, "
              f"ratio {np.mean(cnts)/npred_win:.4f})")
        print(f"{'a':>4} {'meas':>7} {'+-':>6} | {'mech':>6} {'mechMC':>7} "
              f"{'rigid':>6} {'comb':>6} {'combMC':>7} | sigma(mech/rigid/comb)")
        for i, a in enumerate(ALPHAS):
            sig = lambda p: (ratio[i] - p) / se[i]
            print(f"{a:>4.1f} {ratio[i]:>7.4f} {se[i]:>6.4f} | "
                  f"{pw['pred_pure_mech'][i]:>6.3f} {pw['mech_mc'][i]:>7.3f} "
                  f"{pw['pred_rigid_1_over_ell'][i]:>6.3f} "
                  f"{pw['pred_combined'][i]:>6.3f} "
                  f"{pw['pred_combined_mc'][i]:>7.3f} | "
                  f"{sig(pw['pred_pure_mech'][i]):+5.1f} "
                  f"{sig(pw['pred_rigid_1_over_ell'][i]):+5.1f} "
                  f"{sig(pw['pred_combined_mc'][i]):+5.1f}")
        results[key] = dict(measured=[round(v, 4) for v in ratio],
                            se=[round(v, 4) for v in se],
                            n_per_chi=round(float(np.mean(cnts)), 1))
    out = dict(pred, measured=results)
    path = PREDJSON.format(q=q).replace("preregistration", "results")
    with open(path, "w") as f:
        json.dump(out, f, indent=1)
    print(f"\nresults -> {path}")

if __name__ == "__main__":
    cmd = sys.argv[1]
    q = int(sys.argv[2])
    if cmd == "time":
        generate_wide(q, T_MAX=float(sys.argv[3]) if len(sys.argv) > 3
                      else 140.0, jsel=[1, 2, 3, 4, 5])
    elif cmd == "predict":
        predict(q)
    elif cmd == "gen":
        generate_wide(q, T_MAX=float(sys.argv[3]) if len(sys.argv) > 3
                      else 140.0)
    elif cmd == "measure":
        measure(q)
