"""
THE WIDE-WINDOW DISCRIMINATOR, MEASUREMENT STEP (fixed q = 151, growing
t-windows).

Completes the run that stopped after data generation: the data
(data/zeros_wide_q151.npz) exists, but the measurement was never run.
The preregistration sits in the scratchpad JSON (see PREDJSON).

This script TOUCHES NO existing file — it only reads
data/zeros_wide_q151.npz, data/zeros_fam_q151.npz and the JSON, and
imports fejer_check / fejer_deficit_calc / wide_window_calc as
libraries.

What is measured:
  ratio(alpha, window) = (R-1)/(GUE-1) through EXACTLY fejer_check.py's
  pipeline (window_weight, fejer, ONE ell per character, pooling over
  characters), for the windows (18,47), (18,76), (18,134) and
  alpha in {1, 1.5, 2}.

The key test is NOT the level (the off-diagonal gives a known constant
offset at alpha >= 1.5) but the INCREASE between windows at fixed q:
  - the "pure mechanical-L" model (mech_mc(L) + delta_D(ell)): the
    mechanics dies as ln L/L as L grows 30 -> 136 mean spacings, while
    ell grows only 6.67 -> 7.54, so the ratio should rise markedly.
  - the "rigid 1/ell" model (c0 + c1/ell from the 49-q fit): only ell
    moves, so the ratio should barely rise.
The character bootstrap uses the SAME resampling for all three windows,
so the s.e. of the increases accounts for the windows being nested.

Run:
  python3 fejer_wide_analysis.py            # everything (~10 s)
"""
import numpy as np
import json, math, os, sys

ROOT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT)
import fejer_check as fc
import wide_window_calc as wwc

TWOPI = 2 * np.pi
Q = 151
WINDOWS = wwc.WINDOWS                      # [(18,47), (18,76), (18,134)]
ALPHAS = wwc.ALPHAS                        # [1.0, 1.5, 2.0]
NBOOT = 2000
PREDJSON = wwc.PREDJSON


def gue1(a):
    return 1.0 / (3.0 * a * a)


def n_pred(q, T1, T2):
    """Riemann-von-Mangoldt for Dirichlet-L: int_T1^T2 log(qt/2pi)/2pi dt."""
    f = lambda t: 0.0 if t <= 0 else (t * math.log(q * t / TWOPI) - t) / TWOPI
    return f(T2) - f(T1)


# ------------------------------------------------------------------ census
def census(d):
    print("=" * 72)
    print(f"A. DATA CHECK  data/zeros_wide_q{Q}.npz")
    print("=" * 72)
    keys = list(d.files)
    lens = np.array([len(d[k]) for k in keys])
    allz = np.concatenate([d[k] for k in keys])
    print(f"characters: {len(keys)} (expected q-2 = {Q-2})   "
          f"zeros in total: {len(allz)}")
    print(f"gamma range: [{allz.min():.4f}, {allz.max():.4f}]   "
          f"per character: min {lens.min()}, mean {lens.mean():.2f}, "
          f"max {lens.max()}")
    for tmax in (47.0, 76.0, 134.0, 140.0):
        obs = np.mean([np.sum(d[k] < tmax) for k in keys])
        pr = n_pred(Q, 0.0, tmax)
        print(f"  t < {tmax:6.1f}: N/chi obs {obs:7.2f}  pred {pr:7.2f}  "
              f"ratio {obs/pr:.4f}")
    # monotonicity + duplicates
    bad = sum(1 for k in keys if np.any(np.diff(d[k]) <= 0))
    mind = min(np.min(np.diff(d[k])) for k in keys)
    print(f"  non-monotone characters: {bad}   smallest gap: {mind:.2e}")
    # cross-check against the existing fam data in the standard window
    dfam = np.load(os.path.join(ROOT, "data", f"zeros_fam_q{Q}.npz"))
    devs, ncmp = [], 0
    for k in keys:
        if k not in dfam.files:
            continue
        a, b = d[k], dfam[k]
        m = min(np.sum(a < 47.0), np.sum(b < 47.0))
        devs.append(np.max(np.abs(a[:m] - b[:m])))
        ncmp += m
    print(f"  vs zeros_fam_q{Q} (t < 47, {len(devs)} chi, {ncmp} zeros): "
          f"max|diff| = {max(devs):.3e}")
    return lens


# -------------------------------------------------------------- measurement
def measure(d):
    """Per window: rows (num per chi, per alpha) and dens (sum w^2 per chi).
    Same character ordering in every window -> a common bootstrap."""
    keys = list(d.files)
    per_win = {}
    for (T1, T2) in WINDOWS:
        rows, dens, cnts = [], [], []
        for k in keys:
            g = d[k]
            g = g[(g > T1) & (g < T2)]
            if len(g) < 2:
                continue
            l = np.log(Q * np.mean(g) / TWOPI)
            w = fc.window_weight(g, T1=T1, T2=T2)
            X = (g[:, None] - g[None, :]) * l / TWOPI
            W2 = w[:, None] * w[None, :]
            np.fill_diagonal(W2, 0.0)
            rows.append([np.sum(fc.fejer(X, a) * W2) for a in ALPHAS])
            dens.append(np.sum(w ** 2))
            cnts.append(len(g))
        per_win[(T1, T2)] = (np.array(rows), np.array(dens), np.array(cnts))
    return per_win


def ratios_and_boot(per_win):
    nchi = len(per_win[WINDOWS[0]][1])
    rng = np.random.default_rng(4711)
    idx = rng.integers(0, nchi, size=(NBOOT, nchi))
    rat, boot = {}, {}
    for w in WINDOWS:
        rows, dens, _ = per_win[w]
        assert len(dens) == nchi, "different character counts between windows"
        rat[w] = rows.sum(axis=0) / dens.sum() / gue1(ALPHAS)
        bs = (rows[idx].sum(axis=1) / dens[idx].sum(axis=1)[:, None]) \
            / gue1(ALPHAS)[None, :]
        boot[w] = bs
    return rat, boot


# ------------------------------------------------------------------- report
def main():
    d = np.load(os.path.join(ROOT, "data", f"zeros_wide_q{Q}.npz"))
    census(d)
    with open(PREDJSON.format(q=Q)) as f:
        pred = json.load(f)
    print(f"\npreregistration: {PREDJSON.format(q=Q)}")
    print(f"  dated {pred['date']}, note: {pred['note'][:60]}...")

    per_win = measure(d)
    rat, boot = ratios_and_boot(per_win)

    print("\n" + "=" * 72)
    print("B. LEVELS PER WINDOW: predicted vs measured")
    print("=" * 72)
    for (T1, T2) in WINDOWS:
        key = f"({T1:g},{T2:g})"
        pw = pred["per_window"][key]
        rows, dens, cnts = per_win[(T1, T2)]
        npw = n_pred(Q, T1, T2)
        print(f"\nwindow {key}: ell = {pw['ell_script']}, "
              f"L = {pw['L_mean_spacings']} mean spacings, "
              f"N/chi = {cnts.mean():.2f} (pred {npw:.2f}, "
              f"ratio {cnts.mean()/npw:.4f}), {len(dens)} chi")
        print(f"{'alpha':>5} {'measured':>8} {'+-':>6} | {'mech':>6} "
              f"{'mechMC':>7} {'rigid':>6} {'combMC':>7} | "
              f"{'s(mech)':>8} {'s(rigid)':>9} {'s(comb)':>8}")
        se = boot[(T1, T2)].std(axis=0)
        for i, a in enumerate(ALPHAS):
            sg = lambda p: (rat[(T1, T2)][i] - p) / se[i]
            print(f"{a:>5.1f} {rat[(T1,T2)][i]:>8.4f} {se[i]:>6.4f} | "
                  f"{pw['pred_pure_mech'][i]:>6.3f} {pw['mech_mc'][i]:>7.3f} "
                  f"{pw['pred_rigid_1_over_ell'][i]:>6.3f} "
                  f"{pw['pred_combined_mc'][i]:>7.3f} | "
                  f"{sg(pw['pred_pure_mech'][i]):>+8.1f} "
                  f"{sg(pw['pred_rigid_1_over_ell'][i]):>+9.1f} "
                  f"{sg(pw['pred_combined_mc'][i]):>+8.1f}")

    print("\n" + "=" * 72)
    print("C. THE DISCRIMINATOR: the increase at fixed q (nested bootstrap)")
    print("=" * 72)
    w0 = WINDOWS[0]
    for w in WINDOWS[1:]:
        k0 = f"({w0[0]:g},{w0[1]:g})"
        k1 = f"({w[0]:g},{w[1]:g})"
        p0, p1 = pred["per_window"][k0], pred["per_window"][k1]
        dboot = boot[w] - boot[w0]
        dmeas = rat[w] - rat[w0]
        dse = dboot.std(axis=0)
        print(f"\nDelta {k1} - {k0}   (L: {p0['L_mean_spacings']} -> "
              f"{p1['L_mean_spacings']}, ell: {p0['ell_script']} -> "
              f"{p1['ell_script']})")
        print(f"{'alpha':>5} {'D_meas':>8} {'+-':>6} | "
              f"{'D_mechMC':>9} {'D_arith':>8} {'D_comb':>7} {'D_rigid':>8} | "
              f"{'s(comb)':>8} {'s(rigid)':>9}")
        for i, a in enumerate(ALPHAS):
            d_mech = p1["mech_mc"][i] - p0["mech_mc"][i]
            d_ar = p1["delta_D_over_gue1"][i] - p0["delta_D_over_gue1"][i]
            d_komb = p1["pred_combined_mc"][i] - p0["pred_combined_mc"][i]
            d_rig = (p1["pred_rigid_1_over_ell"][i]
                     - p0["pred_rigid_1_over_ell"][i])
            print(f"{a:>5.1f} {dmeas[i]:>+8.4f} {dse[i]:>6.4f} | "
                  f"{d_mech:>+9.4f} {d_ar:>+8.4f} {d_komb:>+7.4f} "
                  f"{d_rig:>+8.4f} | "
                  f"{(dmeas[i]-d_komb)/dse[i]:>+8.1f} "
                  f"{(dmeas[i]-d_rig)/dse[i]:>+9.1f}")

    print("\n" + "=" * 72)
    print("D. POST-HOC: the off-diagonal calibrated in the standard window")
    print("=" * 72)
    print("model: ratio(w) = combMC(w) + C(alpha)*ell_0/ell(w), where")
    print("C(alpha) = measured(w0) - combMC(w0) (off-diag remainder, ~1/ell).")
    for w in WINDOWS:
        k = f"({w[0]:g},{w[1]:g})"
        pw = pred["per_window"][k]
        p0 = pred["per_window"][f"({w0[0]:g},{w0[1]:g})"]
        se = boot[w].std(axis=0)
        line = []
        for i, a in enumerate(ALPHAS):
            C = rat[w0][i] - p0["pred_combined_mc"][i]
            adj = pw["pred_combined_mc"][i] + C * p0["ell_script"] / pw["ell_script"]
            line.append(f"a={a:.1f}: pred {adj:.4f} meas {rat[w][i]:.4f} "
                        f"({(rat[w][i]-adj)/se[i]:+.1f}s)")
        print(f"  {k:>10}  " + "  ".join(line))

    out = {"q": Q, "windows": [list(w) for w in WINDOWS],
           "alphas": list(ALPHAS),
           "measured": {f"({w[0]:g},{w[1]:g})":
                        {"ratio": [round(v, 4) for v in rat[w]],
                         "se": [round(v, 4) for v in boot[w].std(axis=0)],
                         "n_per_chi": round(float(per_win[w][2].mean()), 2)}
                        for w in WINDOWS},
           "preregistration": pred}
    path = PREDJSON.format(q=Q).replace("preregistration", "measured")
    with open(path, "w") as f:
        json.dump(out, f, indent=1)
    print(f"\nresults -> {path}")


if __name__ == "__main__":
    main()
