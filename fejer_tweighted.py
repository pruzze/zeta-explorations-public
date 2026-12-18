"""
T-WEIGHTED delta_D: the diagonal prediction with the LOCAL density.

Motivation (fejer-deficit-analysis.md, "Wide-window discriminator",
verdict item 3): the script `fejer_check.py` unfolds with ONE
ell = log(q*mean(gamma)/2pi) per character, while the true local density
d(t) = ell(t)/2pi, ell(t) = log(q t/2pi), varies by 33 % across the wide
window (18,134). The rigid delta_D(alpha, ell_script) therefore evaluates
an arithmetic sum at a single ell that no point of the window actually
has. This script replaces it by the properly t-weighted version and asks
whether the additive model mech(L) + arith(ell) is restored.

-----------------------------------------------------------------------
DERIVATION (the full argument; the numbers below depend on every step)
-----------------------------------------------------------------------
Notation: window (T1,T2), taper w, script unfolding constant
ell_s = log(q*mean(gamma)/2pi), local log-conductor ell(t) = log(q t/2pi),
local density d(t) = ell(t)/2pi.  Khat_a(b) = (1/a)(1-|b|/a)_+.

(1) LOCALISATION.  The statistic is
      N = sum_{g != g'} K_a(x_s) w(g) w(g'),  x_s = (g-g') ell_s/2pi,
      den = sum_g w(g)^2.
    Pair correlation is a local object: both zeros of a contributing pair
    sit near a common height t. With rho_2(t,t') = d(t)d(t') R2(x),
    x = (t-t') d(t) the LOCAL unfolded separation, and w(t+s/2)w(t-s/2)
    ~ w(t)^2 on the kernel's scale (the correction is exactly the
    mechanical window/edge loss, which is what the CUE MC measures and is
    NOT re-derived here),

      E[N] = int dt w(t)^2 d(t) int dx R2(x) K_a( x * ell_s/ell(t) ),
      den  = int dt w(t)^2 d(t).

    So the prediction is a d-weighted average over the window of a LOCAL
    prediction, and the only trace of the script's rigid unfolding is the
    kernel argument being rescaled by ell_s/ell(t).

(2) THE RESCALING IS AN ALPHA SHIFT.  With kappa(t) = ell_s/ell(t),
      K_a(kappa x)  <->  (1/kappa) Khat_a(b/kappa)
                      = (1/(kappa a))(1 - |b|/(kappa a))_+
                      = Khat_{kappa a}(b).
    Hence rescaling the unfolding is EXACTLY replacing alpha by

      alpha_eff(t) = alpha * ell_s / ell(t).

    (For (18,134) at q = 151: ell(t) runs 6.070 -> 8.077, ell_s = 7.540,
    so alpha_eff/alpha runs 1.242 -> 0.934. A +-15 % spread in alpha.)

(3) THE LOCAL FORM FACTOR.  Locally at height t the diagonal prime side
    of the family average is the measure
      F_diag(b;t) db = (1/ell(t)^2) sum_{n>=2,(n,q)=1} (Lambda(n)^2/n)
                        [delta(b - log n/ell(t)) + delta(b + log n/ell(t))],
    whose smooth limit is |b| (since sum_{n<=x} Lambda^2(n)/n ~ (log x)^2/2
    gives measure ell^2 |b| d|b|).  The arithmetic deviation is confined to
    |b| < 1, i.e. log n <= ell(t) -- a t-DEPENDENT cutoff, not e^{ell_s}.
    Beyond |b| = 1 the GUE saturation F = 1 takes over (sec 2c).

(4) THE LOCAL DIAGONAL DEVIATION.  Insert (3) into (2):
      int Khat_{alpha_eff(t)}(b) F_diag(b;t) db
        = (2/ell(t)^2) * (ell(t)/(a ell_s))
          sum_n (Lambda^2/n) (1 - log n/(a ell_s))_+
        = (2/(ell_s ell(t))) sum_n (Lambda^2(n)/n) Khat_a(log n / ell_s).
    Two things happen and only two:
      * the NORMALISATION 2/ell_s^2 becomes 2/(ell_s ell(t));
      * the KERNEL WEIGHT stays Khat_a(log n/ell_s) -- the script's own
        ell_s sets the frequency scale, so the support cut log n <= a ell_s
        is unchanged; but the |b|<1 cut becomes log n <= ell(t).
    The effective cut is therefore c(t) = min(ell(t), a*ell_s).
    The matching smooth reference (same substitution applied to |b|):
      int_{|b|<1} Khat_{alpha_eff}(b) |b| db
        = (2/(ell_s ell(t))) int_0^{c(t)} y Khat_a(y/ell_s) dy.

    LOCAL t-WEIGHTED DIAGONAL CORRECTION:

      delta_D^loc(t) = (2/(ell_s ell(t))) *
         [ sum_{2<=n<=e^{c(t)}, (n,q)=1} (Lambda^2(n)/n) Khat_a(log n/ell_s)
           - int_0^{c(t)} y Khat_a(y/ell_s) dy ],
      delta_D^tw(alpha) = int dmu(t) delta_D^loc(t),
      dmu(t) = w(t)^2 ell(t) dt / int w^2 ell dt.

(5) CONSISTENCY.  Put ell(t) == ell_s (the rigid limit).  Then c = ell_s
    for a >= 1, the prefactor is 2/ell_s^2, and
      int_0^{ell_s} y Khat_a(y/ell_s) dy = ell_s^2 (1/(2a))(1 - 2/(3a)),
    so delta_D^tw reduces to
      (2/ell_s^2) sum_{n<=e^{ell_s}} (Lambda^2/n) Khat_a(log n/ell_s)
        - (1/a)(1 - 2/(3a)),
    which is VERBATIM fejer_deficit_calc.arith_correction /
    wide_window_calc.delta_D.  This is asserted numerically in
    selftest_rigid() below.

(6) WHAT IS *NOT* IN delta_D^tw.  The same t-weighting applied to the GUE
    part gives E[R]-1 = <1/(3 alpha_eff^2)> = (1/(3a^2)) <(ell/ell_s)^2>,
    a purely mechanical effect of the rigid unfolding.  The CUE Monte
    Carlo (fejer_deficit_calc.mc_run / wide_window_calc.mech_mc) already
    generates zeros at the true local density and runs them through the
    script's own per-character-ell pipeline, so it ALREADY contains this.
    Adding mech_MC + delta_D^tw therefore double counts nothing; the
    <(ell/ell_s)^2> factor is reported for information only.

Run:
  python3 fejer_tweighted.py            # everything (~2-3 min, MC dominates)
  python3 fejer_tweighted.py fast       # skip the per-q CUE MC (~1 min)
"""
import numpy as np
import json, math, os, sys, time

ROOT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT)
import fejer_check as fc
import fejer_deficit_calc as fdc
import wide_window_calc as wwc
import fejer_wide_analysis as fwa

TWOPI = 2 * np.pi
ALPHAS_STD = fdc.ALPHAS                     # 1, 1.25, 1.5, 1.75, 2
ALPHAS_WIDE = wwc.ALPHAS                    # 1, 1.5, 2
Q_WIDE = 151
WINDOWS = wwc.WINDOWS                       # (18,47), (18,76), (18,134)
NGRID = 4001


def gue1(a):
    return 1.0 / (3.0 * a * a)


# ------------------------------------------------------------- prime tables
_TAB = {}


def prime_table(q, ymax):
    """Sorted (log n, cum Lambda^2/n, cum Lambda^2 log n / n) for
    2 <= n <= e^ymax with (n,q) = 1."""
    nmax = int(math.exp(ymax)) + 2
    key = (q, nmax)
    if key in _TAB:
        return _TAB[key]
    lam = fdc.lambda_sieve(nmax)
    idx = np.nonzero(lam > 0)[0]
    idx = idx[idx % q != 0]
    y = np.log(idx.astype(float))
    a = lam[idx] ** 2 / idx.astype(float)
    o = np.argsort(y)
    y, a = y[o], a[o]
    _TAB[key] = (y, np.cumsum(a), np.cumsum(a * y))
    return _TAB[key]


def _cum(tab, c):
    """(A(c), B(c)) = cumulative sums over log n <= c, c may be an array."""
    y, cA, cB = tab
    j = np.searchsorted(y, np.atleast_1d(c), side="right")
    k = np.maximum(j - 1, 0)
    A = np.where(j > 0, cA[k], 0.0)
    B = np.where(j > 0, cB[k], 0.0)
    return A, B


# --------------------------------------------------- the t-weighted delta_D
def delta_D_profile(q, ell_s, ell, alphas):
    """delta_D^loc(t) for an array of local ell(t) values (step (4))."""
    tab = prime_table(q, float(np.max(ell)))
    out = np.empty((len(alphas), len(ell)))
    for i, a in enumerate(alphas):
        c = np.minimum(ell, a * ell_s)
        A, B = _cum(tab, c)
        S = (A - B / (a * ell_s)) / a                     # sum Lam^2/n Khat
        I = (c ** 2 / 2 - c ** 3 / (3 * a * ell_s)) / a   # smooth reference
        out[i] = 2.0 / (ell_s * ell) * (S - I)
    return out


def delta_D_tw(q, ell_s, T1, T2, alphas, ngrid=NGRID):
    """t-weighted delta_D(alpha) plus window diagnostics."""
    t = np.linspace(T1, T2, ngrid)
    w = fc.window_weight(t, T1=T1, T2=T2)
    ell = np.log(q * t / TWOPI)
    mu = w ** 2 * ell
    mu = mu / mu.sum()
    prof = delta_D_profile(q, ell_s, ell, alphas)
    diag = dict(ell_mean=float(np.sum(mu * ell)),
                ell_harm=float(1.0 / np.sum(mu / ell)),
                ell_lo=float(ell[0]), ell_hi=float(ell[-1]),
                ell_ratio2=float(np.sum(mu * (ell / ell_s) ** 2)))
    return prof @ mu, diag


def delta_D_rigid(q, ell_s, alphas):
    """The single-ell model -- identical to fejer_deficit_calc's formula."""
    ell = np.array([ell_s])
    return delta_D_profile(q, ell_s, ell, alphas)[:, 0]


def selftest_rigid():
    """Step (5): at ell(t) == ell_s the t-weighted formula must collapse to
    the published single-ell delta_D.  Checked twice:
      (i) against the closed form (2/ell^2) sum_{n<=e^ell} ... - (1/a)(1-2/(3a))
          written out independently here -- must agree to machine precision;
      (ii) against the running code wide_window_calc.delta_D -- agrees to
          ~1e-4, the whole difference being that script's loose upper limit
          int(exp(ell)) + 2 (it keeps one or two primes just past e^ell,
          where Khat is nearly zero at alpha = 1 and ~0.25/alpha above).
    """
    worst_i = worst_ii = 0.0
    for q, ell in ((151, 6.671), (307, 7.380), (1009, 8.568)):
        mine = delta_D_rigid(q, ell, ALPHAS_STD)
        lam = fdc.lambda_sieve(int(math.exp(ell)))
        nn = np.nonzero(lam > 0)[0]
        nn = nn[nn % q != 0]
        closed = np.array([
            2.0 / ell ** 2 * np.sum(lam[nn] ** 2 / nn
                                    * np.maximum(0.0, 1 - np.log(nn) / (a * ell)) / a)
            - (1.0 / a) * (1 - 2.0 / (3 * a)) for a in ALPHAS_STD])
        ref = np.array([wwc.delta_D(q, ell, np.array([a]))[0] * gue1(a)
                        for a in ALPHAS_STD])
        worst_i = max(worst_i, np.max(np.abs(mine - closed)))
        worst_ii = max(worst_ii, np.max(np.abs(mine - ref)))
    assert worst_i < 1e-13, worst_i
    assert worst_ii < 5e-4, worst_ii
    print(f"   [selftest: t-weighted formula at ell(t) == ell_s reproduces "
          f"the single-ell delta_D; vs closed form {worst_i:.1e}, "
          f"vs wide_window_calc.delta_D {worst_ii:.1e} (cutoff convention)]")


def effective_ell(q, target, alphas, lo=3.0, hi=20.0):
    """ell_bar such that delta_D_rigid(alpha, ell_bar) == delta_D^tw(alpha).
    delta_D is negative and ~ -kappa/ell, so it is increasing in ell."""
    out = np.empty(len(alphas))
    for i, a in enumerate(alphas):
        aa = np.array([a])
        f = lambda L: delta_D_rigid(q, L, aa)[0] - target[i]
        x0, x1 = lo, hi
        if f(x0) * f(x1) > 0:
            out[i] = np.nan
            continue
        for _ in range(60):
            m = 0.5 * (x0 + x1)
            if f(x0) * f(m) <= 0:
                x1 = m
            else:
                x0 = m
        out[i] = 0.5 * (x0 + x1)
    return out


def q_equivalent(ell, T1=18.0, T2=47.0, qref=300):
    """Which q has this ell in the standard window (18,47)?"""
    mean_g = math.exp(wwc.window_chars(qref, T1, T2)[0]) * TWOPI / qref
    return math.exp(ell) * TWOPI / mean_g


# ============================================================ PART 1: q = 151
def part1_wide():
    print("=" * 74)
    print("1. WIDE WINDOWS AT FIXED q = 151")
    print("=" * 74)
    d = np.load(os.path.join(ROOT, "data", f"zeros_wide_q{Q_WIDE}.npz"))
    with open(wwc.PREDJSON.format(q=Q_WIDE)) as f:
        pred = json.load(f)

    per_win = fwa.measure(d)
    rat, boot = fwa.ratios_and_boot(per_win)

    # empirical ell_script per window (mean over characters)
    ell_emp = {}
    for (T1, T2) in WINDOWS:
        es = []
        for k in d.files:
            g = d[k]
            g = g[(g > T1) & (g < T2)]
            if len(g) >= 2:
                es.append(math.log(Q_WIDE * np.mean(g) / TWOPI))
        ell_emp[(T1, T2)] = float(np.mean(es))

    res = {}
    print(f"\n{'window':>10} {'ell_s(emp)':>10} {'ell_s(thy)':>10} "
          f"{'ell_lo':>7} {'ell_hi':>7} {'<ell>_mu':>9} {'ell_harm':>9} "
          f"{'<(l/ls)^2>':>11}")
    for (T1, T2) in WINDOWS:
        key = f"({T1:g},{T2:g})"
        ell_s = ell_emp[(T1, T2)]
        dtw, dg = delta_D_tw(Q_WIDE, ell_s, T1, T2, ALPHAS_WIDE)
        drig = delta_D_rigid(Q_WIDE, ell_s, ALPHAS_WIDE)
        res[key] = dict(ell_s=ell_s, tw=dtw, rigid=drig, diag=dg)
        print(f"{key:>10} {ell_s:>10.4f} "
              f"{pred['per_window'][key]['ell_script']:>10.4f} "
              f"{dg['ell_lo']:>7.3f} {dg['ell_hi']:>7.3f} "
              f"{dg['ell_mean']:>9.4f} {dg['ell_harm']:>9.4f} "
              f"{dg['ell_ratio2']:>11.4f}")

    print("\ndelta_D / (GUE-1):  rigid single-ell  vs  t-weighted")
    print(f"{'window':>10} {'alpha':>6} {'rigid':>9} {'t-weighted':>11} "
          f"{'change':>9} {'ell_bar_eff':>12} {'q_equiv':>8}")
    for (T1, T2) in WINDOWS:
        key = f"({T1:g},{T2:g})"
        r = res[key]
        eb = effective_ell(Q_WIDE, r["tw"], ALPHAS_WIDE)
        r["ell_eff"] = eb
        for i, a in enumerate(ALPHAS_WIDE):
            g = gue1(a)
            print(f"{key:>10} {a:>6.1f} {r['rigid'][i]/g:>9.4f} "
                  f"{r['tw'][i]/g:>11.4f} "
                  f"{(r['tw'][i]-r['rigid'][i])/g:>+9.4f} "
                  f"{eb[i]:>12.4f} {q_equivalent(eb[i]):>8.0f}")

    print("\nLEVELS: measured vs mech_MC + delta_D  (rigid vs t-weighted)")
    print(f"{'window':>10} {'alpha':>6} {'measured':>9} {'+-':>7} "
          f"{'mechMC':>7} {'comb_rig':>9} {'comb_tw':>8} "
          f"{'s(rig)':>7} {'s(tw)':>7} {'rigidfit':>9}")
    for (T1, T2) in WINDOWS:
        key = f"({T1:g},{T2:g})"
        r = res[key]
        pw = pred["per_window"][key]
        se = boot[(T1, T2)].std(axis=0)
        r["measured"] = rat[(T1, T2)]
        r["se"] = se
        r["mech"] = np.array(pw["mech_mc"])
        r["comb_rig"] = r["mech"] + r["rigid"] / gue1(ALPHAS_WIDE)
        r["comb_tw"] = r["mech"] + r["tw"] / gue1(ALPHAS_WIDE)
        for i, a in enumerate(ALPHAS_WIDE):
            print(f"{key:>10} {a:>6.1f} {rat[(T1,T2)][i]:>9.4f} "
                  f"{se[i]:>7.4f} {r['mech'][i]:>7.4f} "
                  f"{r['comb_rig'][i]:>9.4f} {r['comb_tw'][i]:>8.4f} "
                  f"{(rat[(T1,T2)][i]-r['comb_rig'][i])/se[i]:>+7.1f} "
                  f"{(rat[(T1,T2)][i]-r['comb_tw'][i])/se[i]:>+7.1f} "
                  f"{pw['pred_rigid_1_over_ell'][i]:>9.4f}")

    print("\nTHE DISCRIMINATOR: increase at fixed q (nested bootstrap)")
    w0 = WINDOWS[0]
    k0 = f"({w0[0]:g},{w0[1]:g})"
    for w in WINDOWS[1:]:
        k1 = f"({w[0]:g},{w[1]:g})"
        dboot = boot[w] - boot[w0]
        dse = dboot.std(axis=0)
        dmeas = rat[w] - rat[w0]
        print(f"\n  Delta {k1} - {k0}")
        print(f"{'alpha':>6} {'D_meas':>8} {'+-':>7} {'D_mech':>8} "
              f"{'D_dD_rig':>9} {'D_dD_tw':>9} {'D_comb_rig':>11} "
              f"{'D_comb_tw':>10} {'s(rig)':>7} {'s(tw)':>7}")
        for i, a in enumerate(ALPHAS_WIDE):
            g = gue1(a)
            dm = res[k1]["mech"][i] - res[k0]["mech"][i]
            dr = (res[k1]["rigid"][i] - res[k0]["rigid"][i]) / g
            dt = (res[k1]["tw"][i] - res[k0]["tw"][i]) / g
            print(f"{a:>6.1f} {dmeas[i]:>+8.4f} {dse[i]:>7.4f} "
                  f"{dm:>+8.4f} {dr:>+9.4f} {dt:>+9.4f} "
                  f"{dm+dr:>+11.4f} {dm+dt:>+10.4f} "
                  f"{(dmeas[i]-dm-dr)/dse[i]:>+7.1f} "
                  f"{(dmeas[i]-dm-dt)/dse[i]:>+7.1f}")
    return res


# ================================================= PART 2: standard-window q
def part2_standard(do_mc=True, seeds=12):
    print("\n" + "=" * 74)
    print("2. STANDARD WINDOW (18,47), PER-q SERIES  q = 29 ... 1009")
    print("=" * 74)
    info = fdc.census()
    meas, perM, bootM, bootP = fdc.measured(info)
    mcQ = None
    if do_mc:
        t0 = time.time()
        _, mcQ = fdc.mc_run(info, seeds=seeds)
        print(f"   [CUE MC through the script's pipeline, {seeds} seeds, "
              f"{time.time()-t0:.0f}s]")

    rows = {}
    for q in fdc.qlist():
        ell_s = info[q]["ell"]
        tw, dg = delta_D_tw(q, ell_s, fdc.T1, fdc.T2, ALPHAS_STD)
        rig = delta_D_rigid(q, ell_s, ALPHAS_STD)
        rows[q] = dict(ell=ell_s, tw=tw, rigid=rig, diag=dg,
                       meas=perM[q], se=bootM[q],
                       mech=(mcQ[q].mean(axis=0) if mcQ is not None else None))

    show = [29, 43, 61, 89, 127, 151, 163, 199, 241, 307, 503, 701, 1009]
    g = gue1(ALPHAS_STD)
    print("\ndelta_D/(GUE-1): rigid vs t-weighted, and the effective ell_bar")
    print(f"{'q':>5} {'ell_s':>7} {'<ell>':>7} {'ellharm':>8} | "
          + " ".join(f"a={a:g}:rig/tw".rjust(16) for a in (1.0, 1.5, 2.0)))
    for q in show:
        r = rows[q]
        cells = []
        for a in (1.0, 1.5, 2.0):
            i = list(ALPHAS_STD).index(a)
            cells.append(f"{r['rigid'][i]/g[i]:>7.4f}/{r['tw'][i]/g[i]:>8.4f}")
        print(f"{q:>5} {r['ell']:>7.3f} {r['diag']['ell_mean']:>7.3f} "
              f"{r['diag']['ell_harm']:>8.3f} | " + " ".join(cells))

    for a in (1.0, 1.5, 2.0):
        i = list(ALPHAS_STD).index(a)
        print(f"\nalpha = {a}:  measured vs mech_MC + delta_D")
        print(f"{'q':>5} {'ell':>7} {'measured':>9} {'+-':>7} {'mechMC':>7} "
              f"{'comb_rig':>9} {'comb_tw':>8} {'s(rig)':>7} {'s(tw)':>7}")
        for q in show:
            r = rows[q]
            m = r["meas"][i] / g[i]
            s = r["se"][i] / g[i]
            if r["mech"] is None:
                print(f"{q:>5} {r['ell']:>7.3f} {m:>9.4f} {s:>7.4f} "
                      f"{'-':>7} {'-':>9} {'-':>8}")
                continue
            mech = r["mech"][i] / g[i]
            cr = mech + r["rigid"][i] / g[i]
            ct = mech + r["tw"][i] / g[i]
            print(f"{q:>5} {r['ell']:>7.3f} {m:>9.4f} {s:>7.4f} "
                  f"{mech:>7.4f} {cr:>9.4f} {ct:>8.4f} "
                  f"{(m-cr)/s:>+7.1f} {(m-ct)/s:>+7.1f}")

    if mcQ is not None:
        print(f"\nSUMMARY over all {len(rows)} conductors: pull "
              f"(measured - model)/s.e.")
        print(f"{'alpha':>6} {'mean(rig)':>10} {'rms(rig)':>9} "
              f"{'mean(tw)':>9} {'rms(tw)':>8} {'rms|rig-tw|/s.e.':>17} "
              f"{'rms|rig-tw|':>12}")
        for i, a in enumerate(ALPHAS_STD):
            pr, pt, dd = [], [], []
            for q, r in rows.items():
                s = r["se"][i] / g[i]
                mech = r["mech"][i] / g[i]
                m = r["meas"][i] / g[i]
                pr.append((m - mech - r["rigid"][i] / g[i]) / s)
                pt.append((m - mech - r["tw"][i] / g[i]) / s)
                dd.append((r["tw"][i] - r["rigid"][i]) / g[i])
            pr, pt, dd = map(np.array, (pr, pt, dd))
            sez = np.array([r["se"][i] / g[i] for r in rows.values()])
            print(f"{a:>6.2f} {pr.mean():>+10.2f} {np.sqrt((pr**2).mean()):>9.2f} "
                  f"{pt.mean():>+9.2f} {np.sqrt((pt**2).mean()):>8.2f} "
                  f"{np.sqrt(((dd/sez)**2).mean()):>17.2f} "
                  f"{np.sqrt((dd**2).mean()):>12.4f}")
    return rows


def drift_fit(rows, i_alpha):
    """Weighted LSQ ratio = c0 + c1/ell over all q (the analysis's rigid fit)."""
    g = gue1(ALPHAS_STD[i_alpha])
    L = np.array([r["ell"] for r in rows.values()])
    y = np.array([r["meas"][i_alpha] / g for r in rows.values()])
    s = np.array([r["se"][i_alpha] / g for r in rows.values()])
    X = np.stack([np.ones_like(L), 1.0 / L], axis=1) / s[:, None]
    c, *_ = np.linalg.lstsq(X, y / s, rcond=None)
    chi2 = np.sum(((X @ c) - y / s) ** 2) / (len(L) - 2)
    return c, chi2


def part3_equivalence(wide, std):
    print("\n" + "=" * 74)
    print("3. THE EQUIVALENCE QUESTION: which standard-window q does the")
    print("   wide window at fixed q = 151 imitate?")
    print("=" * 74)
    k = "(18,134)"
    r = wide[k]
    print(f"window (18,134), q = 151: ell_script = {r['ell_s']:.4f} -> "
          f"standard-window q_equiv = {q_equivalent(r['ell_s']):.0f}")
    print(f"  local ell(t) spans {r['diag']['ell_lo']:.3f} .. "
          f"{r['diag']['ell_hi']:.3f}  (local density varies "
          f"{100*(r['diag']['ell_hi']/r['diag']['ell_lo']-1):.0f} %)")
    print(f"  t-weighted <ell>_mu = {r['diag']['ell_mean']:.4f}   "
          f"harmonic 1/<1/ell> = {r['diag']['ell_harm']:.4f}   "
          f"<(ell/ell_s)^2> = {r['diag']['ell_ratio2']:.4f}")
    print(f"  => the 33 % density swing collapses to a "
          f"{100*(1-r['diag']['ell_mean']/r['ell_s']):.2f} % shift in the "
          f"mean of ell (Jensen gap only)")

    print(f"\n{'alpha':>6} {'ell_bar_tw':>11} {'q_equiv':>8} {'shift':>8} | "
          f"{'std fit at ell_s':>17} {'at ell_bar_tw':>14} "
          f"{'measured wide':>14} {'ell implied':>12} {'q implied':>10}")
    for i, a in enumerate(ALPHAS_WIDE):
        j = list(ALPHAS_STD).index(a)
        c, chi2 = drift_fit(std, j)
        f = lambda L: c[0] + c[1] / L
        m = r["measured"][i]
        se = r["se"][i]
        ell_imp = c[1] / (m - c[0])
        print(f"{a:>6.1f} {r['ell_eff'][i]:>11.4f} "
              f"{q_equivalent(r['ell_eff'][i]):>8.0f} "
              f"{r['ell_eff'][i]-r['ell_s']:>+8.4f} | "
              f"{f(r['ell_s']):>17.4f} {f(r['ell_eff'][i]):>14.4f} "
              f"{m:>8.4f}+-{se:<5.4f} {ell_imp:>12.4f} "
              f"{q_equivalent(ell_imp):>10.0f}")
        print(f"       (49-q drift fit c0 = {c[0]:.4f}, c1 = {c[1]:.4f}, "
              f"chi2/dof = {chi2:.2f};  measured wide vs fit at ell_s: "
              f"{(m-f(r['ell_s']))/se:+.1f} sigma, at ell_bar_tw: "
              f"{(m-f(r['ell_eff'][i]))/se:+.1f} sigma)")

    print("\nHOW MUCH OF THE ADDITIVITY GAP DOES t-WEIGHTING CLOSE?")
    print("(gap = measured increase (18,47)->(18,134) minus mech+arith "
          "increase)")
    w0, w1 = "(18,47)", "(18,134)"
    print(f"{'alpha':>6} {'gap(rigid)':>11} {'gap(t-w)':>10} {'closed':>8}")
    for i, a in enumerate(ALPHAS_WIDE):
        g = gue1(a)
        dm = wide[w1]["mech"][i] - wide[w0]["mech"][i]
        dmeas = wide[w1]["measured"][i] - wide[w0]["measured"][i]
        dr = (wide[w1]["rigid"][i] - wide[w0]["rigid"][i]) / g
        dt = (wide[w1]["tw"][i] - wide[w0]["tw"][i]) / g
        gr, gt = dmeas - dm - dr, dmeas - dm - dt
        print(f"{a:>6.1f} {gr:>+11.4f} {gt:>+10.4f} "
              f"{100*(1-gt/gr):>7.1f}%")


def main(do_mc=True):
    t0 = time.time()
    selftest_rigid()
    wide = part1_wide()
    std = part2_standard(do_mc=do_mc)
    part3_equivalence(wide, std)
    print(f"\ntotal {time.time()-t0:.0f}s")


if __name__ == "__main__":
    main(do_mc=not (len(sys.argv) > 1 and sys.argv[1] == "fast"))
