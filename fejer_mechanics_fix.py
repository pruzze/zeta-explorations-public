"""
MECHANICS MODEL RESOLUTION: why the two mechanical models disagreed by
0.026 in the wide window, and the corrected semi-analytic formula.

Motivation (fejer-deficit-analysis.md, "t-weighted delta_D refinement",
final caveat): across the three q = 151 windows the semi-analytic
windowed-GUE formula `wide_window_calc.mech_semi` gives

    0.9455 -> 0.9545 -> 0.9511   (L = 30.6 -> 64.2 -> 136.4)

while the CUE Monte Carlo through the identical measurement pipeline
gives 0.9462 -> 0.9667 -> 0.9770.  The semi-analytic model is not merely
offset: it is NON-MONOTONE in L, which is impossible for a window loss
that must die as ln L / L.  Something in it grows with the window width.

-----------------------------------------------------------------------
1. WHAT THE OLD FORMULA DOES
-----------------------------------------------------------------------
`mech_semi` (= `fejer_deficit_calc.windowed_gue` generalised to (T1,T2))
computes

    E[R]-1 = d_tru * int A(s) K_a(s * ell_s/2pi) R2(s * d_tru) ds / ||w||^2

with A = w (*) w the taper autocorrelation, and ONE constant density
d_tru = ell_true/2pi throughout, where

    ell_true = log(q t_g/2pi),  t_g = exp( (1/(T2-T1)) int_{T1}^{T2} log t dt ).

Two distinct roles are being served by that one number: it sets the
scale of the correlation hole R2, and — through the mismatch with the
script's own unfolding constant ell_s = log(q*mean(gamma)/2pi) — it sets
the "wrong-unfolding" penalty.  Factorise it: substituting u = s*d_tru
turns K_a(s*ell_s/2pi) into K_{a*kappa}(u) with

    kappa = ell_s / ell_true,

so for a long window

    ratio_old  ~  C_win(L) * (ell_true/ell_s)^2 ,                     (*)

C_win(L) = 1 - O(ln L / L) the genuine taper/tail loss.  Numerically at
q = 151 (checked in `ladder()`): C_win = 0.9586/0.9799/0.9905 and
(ell_true/ell_s)^2 = 0.9863/0.9740/0.9602, and their product reproduces
the published 0.9455/0.9545/0.9511 to 1e-4.  So the whole non-monotonic
behaviour lives in the second factor.

-----------------------------------------------------------------------
2. THE MISSING PIECE
-----------------------------------------------------------------------
The unfolding penalty is a LOCAL object.  `fejer_tweighted.py` step (2)
already established that unfolding a pair at height t with the rigid
ell_s is exactly the substitution alpha -> alpha_eff(t) = alpha*ell_s/ell(t).
Its GUE part is 1/(3 alpha_eff^2), i.e. the local penalty is
(ell(t)/ell_s)^2, and the correct statement is the AVERAGE of the local
penalty over the window with the statistic's own weight
dmu ∝ w(t)^2 d(t) dt (that weight is the denominator sum w^2):

    ratio_true  ~  C_win(L) * < ell(t)^2 >_mu / ell_s^2 .             (**)

The old formula instead evaluates the penalty at ONE ell, and not even
at the mu-mean: t_g is the geometric mean of t over the window with
UNIFORM weight, so ell_true = <ell(t)>_flat.  Comparing (*) with (**),
the old model uses <ell>_flat^2 where the truth is <ell^2>_mu.  Two
errors compound, both of them one-sided:

  (i)  WRONG WEIGHT.  <ell>_mu > <ell>_flat, because the density d(t)
       and, more weakly, the taper reweight the window towards larger t.
       For (18,134): 7.4573 vs 7.3887.
  (ii) JENSEN.  <ell^2>_mu > <ell>_mu^2 by Var_mu(ell).
       For (18,134): sqrt(<ell^2>_mu) = 7.4678 vs 7.4573.

Both raise the ratio, and both grow with the window width, which is why
the defect was invisible in the standard window and 0.02 in the wide one.
The penalty factor goes 0.9602 -> 0.9809 at (18,134).

That is the whole of it in leading order, but the corrected code below
does not use (**): it drops the constant-density approximation entirely.

-----------------------------------------------------------------------
3. THE CORRECTED FORMULA
-----------------------------------------------------------------------
Under sine-kernel GUE with slowly varying density d(t) = log(q t/2pi)/2pi
the expectation of the script's pooled statistic is exactly

    E[num] = int int_W w(t)w(t') d(t)d(t') R2(D(t)-D(t'))
                              * K_a( (t-t') ell_s/2pi )  dt dt'
    E[den] = int_W w(t)^2 d(t) dt
    ratio  = (E[num]/E[den]) / (1/(3 alpha^2))

with D(t) = int^t d = (t log(qt/2pi) - t)/2pi the unfolded coordinate
(so D(t)-D(t') is the EXACT unfolded separation, not (t-t')d(t)), and
R2(x) = 1 - sinc(x)^2.  No density is held constant anywhere; the taper,
the hard truncation at both window edges and the Fejer 1/x^2 tail are all
handled exactly by the double integral over the compact window.
`mech_exact()` evaluates it in O(n^2) with an offset loop, ~1 s at
h = 0.01 for the widest window; h = 0.02 agrees to 1e-4.

-----------------------------------------------------------------------
4. THE OTHER 18 %: A BIAS IN THE MC ITSELF
-----------------------------------------------------------------------
Correcting the semi-analytic model closes ~0.021 of the 0.026 gap.  The
remainder is a bias in the Monte Carlo, not in the formula.  The
pipeline MC (`wide_window_calc.mech_mc`, `fejer_deficit_calc.mc_run`)
draws N = round(Ntot) CUE eigenphases and maps them onto the buffered
height range with total unfolded measure Ntot, so the realised mean
density is N/Ntot times the intended d(t).  A relative density error eps
acts exactly like an unfolding error and shifts the ratio by (1+eps)^2.
For the three windows N/Ntot = 1.0024/1.0013/1.0027, i.e. +0.5/+0.3/+0.5
percentage points of spurious ratio — and it does not cancel between
windows.  `mc_fixed()` removes it by nudging the upper buffer edge until
Ntot is exactly the integer N (`unfold_map`), which costs nothing and
leaves the sampler otherwise identical to the published one.

-----------------------------------------------------------------------
5. WHAT IS *NOT* THE CULPRIT (all four were tested one at a time)
-----------------------------------------------------------------------
(a) Taper/edge treatment of C(x): exact in both models (np.correlate on
    the compact window, resp. the double integral).  Contribution 0.
(b) Discreteness / finite-N: replacing the sine kernel by the CUE(N)
    two-point function at the MC's own N changes the ratio by <= 3e-4
    even at N/L = 1.08 (`ladder()`, column CUE(N)).  The *rounding* of N
    matters (sec. 4); the finite-N correlations do not.
(c) Per-character ell jitter: freezing ell to its expectation in the MC
    moves nothing (sd(ell) = 0.011/0.008/0.005; the effect is < 1e-4,
    see `jitter_test()`).
(d) The Fejer 1/x^2 tail cut at the window edge: also exact in both
    (finite support of A / of the double integral).  It is the L
    dependence C_win(L) = 0.9586 -> 0.9905, and both models agree on it.

Run:
    python3 fejer_mechanics_fix.py            # everything (~8 min)
    python3 fejer_mechanics_fix.py fast       # skip the heavy MC (~40 s)

Reads only existing data (data/zeros_wide_q151.npz, data/zeros_fam_q*,
data/zeros_ext_q*) and imports fejer_check / fejer_deficit_calc /
wide_window_calc / fejer_wide_analysis / fejer_tweighted as libraries.
No existing file is modified.
"""
import numpy as np
import math, os, sys, time

ROOT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT)
import fejer_check as fc
import fejer_deficit_calc as fdc
import wide_window_calc as wwc
import fejer_wide_analysis as fwa
import fejer_tweighted as ftw

TWOPI = 2 * np.pi
Q = 151
WINDOWS = wwc.WINDOWS                    # (18,47), (18,76), (18,134)
AW = wwc.ALPHAS                          # 1.0, 1.5, 2.0
AS_ = fdc.ALPHAS                         # 1.0, 1.25, 1.5, 1.75, 2.0


def gue1(a):
    return 1.0 / (3.0 * a * a)


def Ncum(q, t):
    """int^t log(q u/2pi)/2pi du — the unfolded coordinate D(t)."""
    t = np.asarray(t, dtype=float)
    return (t * np.log(q * t / TWOPI) - t) / TWOPI


# ------------------------------------------------------------ characteristics
def window_stats(q, T1, T2, h=0.001):
    """ell_s (script), ell_flat (= old ell_true), the mu-weighted moments
    of ell(t) with dmu ∝ w^2 ell dt, and L in mean spacings."""
    t = np.arange(T1, T2 + h / 2, h)
    w = fc.window_weight(t, T1=T1, T2=T2)
    ell = np.log(q * t / TWOPI)
    ell_s = math.log(q * (np.sum(t * ell) / np.sum(ell)) / TWOPI)
    tg = math.exp((T2 * math.log(T2) - T2 - T1 * math.log(T1) + T1) / (T2 - T1))
    ell_flat = math.log(q * tg / TWOPI)
    mu = w ** 2 * ell
    m1 = float(np.sum(mu * ell) / np.sum(mu))
    m2 = float(np.sum(mu * ell ** 2) / np.sum(mu))
    L = float(Ncum(q, T2) - Ncum(q, T1))
    return dict(ell_s=ell_s, ell_flat=ell_flat, ell_mu=m1, ell2_mu=m2, L=L)


# ------------------------------------------------- the corrected semi-analytic
def mech_exact(q, T1, T2, alphas=AW, h=0.01, ell_s=None, dens="exact",
               cue_N=None):
    """(E[R]-1)/(GUE-1) for the script's pipeline under sine-kernel GUE
    with the TRUE varying density.

    dens: 'exact'      — d(t) = log(qt/2pi)/2pi                [the fix]
          'const_flat'  — d ≡ ell_flat/2pi                     [old model]
          'const_mu'    — d ≡ <ell>_mu/2pi                     [half-fix]
    cue_N: if given, use the CUE(N) two-point function instead of sinc.
    """
    st = window_stats(q, T1, T2)
    if ell_s is None:
        ell_s = st["ell_s"]
    t = np.arange(T1, T2 + h / 2, h)
    w = fc.window_weight(t, T1=T1, T2=T2)
    if dens == "exact":
        d = np.log(q * t / TWOPI) / TWOPI
        D = Ncum(q, t) - Ncum(q, T1)
    else:
        c = st["ell_flat"] if dens == "const_flat" else st["ell_mu"]
        d = np.full_like(t, c / TWOPI)
        D = (t - T1) * c / TWOPI
    wd = w * d
    den = float(np.sum(w ** 2 * d) * h)
    nk = len(t)
    ker = np.array([[fc.fejer(np.array([k * h * ell_s / TWOPI]), a)[0]
                     for a in alphas] for k in range(nk)])
    out = np.zeros(len(alphas))
    for k in range(nk):
        x = D[k:] - D[:nk - k]
        R2 = (1.0 - np.sinc(x) ** 2) if cue_N is None else fdc.cue_R2(x, cue_N)
        core = float(np.sum(wd[k:] * wd[:nk - k] * R2)) * h * h
        out += (2.0 if k else 1.0) * core * ker[k]
    return out / den / np.array([gue1(a) for a in alphas])


def C_win(q, T1, T2, alphas=AW, h=0.01):
    """The pure taper/tail loss: exact model run with ell_s set to the
    value that makes the unfolding perfect on average (no penalty)."""
    st = window_stats(q, T1, T2)
    return mech_exact(q, T1, T2, alphas, h=h, ell_s=st["ell_flat"],
                      dens="const_flat")


# --------------------------------------------------------------- the fixed MC
def unfold_map(q, T1, T2, buf, npts=20001):
    """Buffered height range whose total unfolded measure is EXACTLY the
    integer N, so the CUE sampler realises the intended density d(t)."""
    lo = max(T1 - buf, 1.0)
    hi = T2 + buf
    N = int(round(float(Ncum(q, hi) - Ncum(q, lo))))
    for _ in range(60):
        f = float(Ncum(q, hi) - Ncum(q, lo)) - N
        hi -= f / (math.log(q * hi / TWOPI) / TWOPI)
    grid = np.linspace(lo, hi, npts)
    return grid, Ncum(q, grid) - Ncum(q, lo), N


def mc_fixed(q, nchar, T1, T2, alphas=AW, seeds=24, buf=5.0, seed0=2000,
             fixed_ell=None, round_N=False):
    """The published pipeline MC with the density-rounding bias removed.
    round_N=True reinstates the bias (= wide_window_calc.mech_mc)."""
    if round_N:
        grid = np.linspace(max(T1 - buf, 1.0), T2 + buf, 4001)
        dens = np.log(q * grid / TWOPI) / TWOPI
        D = np.concatenate([[0.0],
                            np.cumsum((dens[1:] + dens[:-1]) / 2 * np.diff(grid))])
        Ntot = D[-1]
        N = int(round(Ntot))
        D = D / Ntot * N                    # sampler puts N points on [0,Ntot]
    else:
        grid, D, N = unfold_map(q, T1, T2, buf)
    out, ns, els = [], [], []
    for seed in range(seeds):
        rng = np.random.default_rng(seed0 + seed)
        num = np.zeros(len(alphas))
        den = 0.0
        for _ in range(nchar):
            ph = fdc.cue_phases(N, rng)
            g = np.interp((ph + np.pi) / TWOPI * N, D, grid)
            g = g[(g > T1) & (g < T2)]
            if len(g) < 2:
                continue
            ns.append(len(g))
            l = np.log(q * np.mean(g) / TWOPI) if fixed_ell is None else fixed_ell
            els.append(l)
            w = fc.window_weight(g, T1=T1, T2=T2)
            den += np.sum(w ** 2)
            X = (g[:, None] - g[None, :]) * l / TWOPI
            W2 = w[:, None] * w[None, :]
            np.fill_diagonal(W2, 0.0)
            for i, a in enumerate(alphas):
                num[i] += np.sum(fc.fejer(X, a) * W2)
        out.append(num / den)
    out = np.array(out) / np.array([gue1(a) for a in alphas])[None, :]
    return dict(mean=out.mean(0), se=out.std(0) / math.sqrt(seeds),
                nbar=float(np.mean(ns)), ellbar=float(np.mean(els)),
                ellsd=float(np.std(els)), N=N)


# ------------------------------------------------------------------ self-tests
def selftest():
    print("=" * 74)
    print("0. SELF-TESTS")
    print("=" * 74)
    # (i) infinite window -> 1/(3 alpha^2)
    h = 0.005
    x = np.arange(-4000.0, 4000.0, h)
    R2 = 1.0 - np.sinc(x) ** 2
    e = max(abs(float(np.sum(fc.fejer(x, a) * R2) * h) - gue1(a)) for a in AS_)
    print(f"   (i)   infinite window -> 1/(3a^2): max|err| = {e:.2e}")
    assert e < 2e-3
    # (ii) constant density reproduces the published semi-analytic exactly
    worst = 0.0
    for (T1, T2) in WINDOWS:
        old = wwc.mech_semi(Q, T1, T2, alphas=AW)
        new = mech_exact(Q, T1, T2, dens="const_flat", h=0.005)
        worst = max(worst, float(np.max(np.abs(old - new))))
    print(f"   (ii)  dens='const_flat' == wide_window_calc.mech_semi: "
          f"max|diff| = {worst:.2e}")
    assert worst < 2e-3
    # (iii) grid convergence of the corrected formula
    a = mech_exact(Q, 18.0, 134.0, h=0.02)
    b = mech_exact(Q, 18.0, 134.0, h=0.01)
    c = mech_exact(Q, 18.0, 134.0, h=0.005)
    print(f"   (iii) h = 0.02/0.01/0.005 at (18,134), a=1: "
          f"{a[0]:.5f}/{b[0]:.5f}/{c[0]:.5f}")
    assert abs(b[0] - c[0]) < 2e-4
    # (iv) flat-density unit test: the formula against a clean CUE MC in
    #      unfolded coordinates (d == 1, perfect unfolding).  Uses a huge
    #      fictitious q so that log(q t/2pi) is constant to 1e-4.
    print("   (iv)  flat-window unit test (see docstring sec. 3) — in "
          "verify_flat()")
    print()


def verify_flat(seeds=40, nchar=150):
    """Unit test of the corrected formula in unfolded coordinates: a flat
    window of L mean spacings, perfect unfolding, CUE(N) sampler."""
    print("=" * 74)
    print("1. FLAT-WINDOW UNIT TEST  (d == 1, perfect unfolding)")
    print("=" * 74)
    print("   the only surviving effect is C_win(L); the MC is exact CUE(N)")
    print(f"{'L':>6} {'N':>5} | {'formula':>8} | {'MC':>8} {'+-':>7} | {'sig':>5}")
    for (L, N, sd) in [(30.0, 41, seeds), (30.0, 92, seeds),
                       (136.0, 148, max(seeds // 2, 12))]:
        h = 0.005
        t = np.arange(0.0, L + h / 2, h)
        w = fc.window_weight(t, T1=0.0, T2=L)
        nk = len(t)
        den = float(np.sum(w ** 2) * h)
        val = 0.0
        for k in range(nk):
            xx = k * h
            core = float(np.sum(w[k:] * w[:nk - k])) * h * h
            val += (2.0 if k else 1.0) * core * (1.0 - np.sinc(xx) ** 2) \
                * fc.fejer(np.array([xx]), 1.0)[0]
        form = val / den / gue1(1.0)
        num = 0.0
        dn = 0.0
        vals = []
        for seed in range(sd):
            rng = np.random.default_rng(9000 + seed)
            num = 0.0
            dn = 0.0
            for _ in range(nchar):
                ph = fdc.cue_phases(N, rng)
                g = (ph + np.pi) / TWOPI * N - (N - L) / 2.0
                g = g[(g > 0.0) & (g < L)]
                if len(g) < 2:
                    continue
                ww = fc.window_weight(g, T1=0.0, T2=L)
                dn += np.sum(ww ** 2)
                X = g[:, None] - g[None, :]
                W2 = ww[:, None] * ww[None, :]
                np.fill_diagonal(W2, 0.0)
                num += np.sum(fc.fejer(X, 1.0) * W2)
            vals.append(num / dn / gue1(1.0))
        vals = np.array(vals)
        m, se = vals.mean(), vals.std() / math.sqrt(len(vals))
        print(f"{L:>6.0f} {N:>5} | {form:>8.4f} | {m:>8.4f} {se:>7.4f} | "
              f"{(m-form)/se:>+5.1f}")
    print()


# ---------------------------------------------------------------- the ladder
def ladder():
    print("=" * 74)
    print("2. THE LADDER: where the 0.026 lives  (q = 151, alpha = 1)")
    print("=" * 74)
    print(f"{'window':>10} {'L':>7} {'ell_s':>7} {'ell_flat':>8} {'ell_mu':>7} "
          f"{'sq<l2>':>7}")
    S = {}
    for (T1, T2) in WINDOWS:
        st = window_stats(Q, T1, T2)
        S[(T1, T2)] = st
        print(f"{f'({T1:g},{T2:g})':>10} {st['L']:>7.1f} {st['ell_s']:>7.4f} "
              f"{st['ell_flat']:>8.4f} {st['ell_mu']:>7.4f} "
              f"{math.sqrt(st['ell2_mu']):>7.4f}")
    print()
    print(f"{'window':>10} | {'C_win':>7} {'pen_old':>8} {'pen_mu':>7} "
          f"{'pen_new':>8} | {'M0 old':>7} {'M1':>7} {'M2 new':>7} "
          f"{'CUE(N)':>7} | {'C*pen':>7}")
    for (T1, T2) in WINDOWS:
        st = S[(T1, T2)]
        cw = C_win(Q, T1, T2)[0]
        p_old = (st["ell_flat"] / st["ell_s"]) ** 2
        p_mu = (st["ell_mu"] / st["ell_s"]) ** 2
        p_new = st["ell2_mu"] / st["ell_s"] ** 2
        m0 = mech_exact(Q, T1, T2, dens="const_flat")[0]
        m1 = mech_exact(Q, T1, T2, dens="const_mu")[0]
        m2 = mech_exact(Q, T1, T2, dens="exact")[0]
        _, _, N = unfold_map(Q, T1, T2, 5.0)
        mN = mech_exact(Q, T1, T2, dens="exact", cue_N=N)[0]
        print(f"{f'({T1:g},{T2:g})':>10} | {cw:>7.4f} {p_old:>8.4f} "
              f"{p_mu:>7.4f} {p_new:>8.4f} | {m0:>7.4f} {m1:>7.4f} "
              f"{m2:>7.4f} {mN:>7.4f} | {cw*p_new:>7.4f}")
    print()
    print("   C_win  = taper/tail loss alone (no unfolding penalty)")
    print("   pen_old = (<ell>_flat/ell_s)^2  [what mech_semi uses]")
    print("   pen_new = <ell^2>_mu/ell_s^2    [the truth, dmu ∝ w^2 ell dt]")
    print("   M0 = published semi-analytic, M1 = const density at <ell>_mu,")
    print("   M2 = corrected (varying density, exact D), CUE(N) = M2 with")
    print("        the finite-N two-point function at the MC's own N.")
    print()


# ------------------------------------------------------------- MC diagnostics
def mc_diagnostics(seeds=24, nchar=149):
    print("=" * 74)
    print("3. THE MC's OWN BIAS: integer-N density rounding")
    print("=" * 74)
    print(f"{'window':>10} {'N':>5} {'L':>8} {'nbar_old':>9} {'nbar_fix':>9} "
          f"{'N/Ntot':>8} | {'MC old':>8} {'MC fix':>8} {'(1+e)^2':>8}")
    for (T1, T2) in WINDOWS:
        st = window_stats(Q, T1, T2)
        old = mc_fixed(Q, nchar, T1, T2, seeds=seeds, round_N=True)
        new = mc_fixed(Q, nchar, T1, T2, seeds=seeds)
        eps = old["nbar"] / st["L"]
        print(f"{f'({T1:g},{T2:g})':>10} {new['N']:>5} {st['L']:>8.3f} "
              f"{old['nbar']:>9.3f} {new['nbar']:>9.3f} {eps:>8.5f} | "
              f"{old['mean'][0]:>8.4f} {new['mean'][0]:>8.4f} "
              f"{eps**2:>8.4f}", flush=True)
    print("   nbar = realised zeros per character in the window; L = the")
    print("   intended count.  The published sampler runs (N/Ntot) too dense,")
    print("   which acts like an unfolding error and inflates the ratio by")
    print("   (1+eps)^2.")
    print()


def jitter_test(seeds=12, nchar=149):
    print("=" * 74)
    print("4. CANDIDATE (c): per-character ell jitter")
    print("=" * 74)
    for (T1, T2) in WINDOWS:
        st = window_stats(Q, T1, T2)
        a = mc_fixed(Q, nchar, T1, T2, seeds=seeds)
        b = mc_fixed(Q, nchar, T1, T2, seeds=seeds, fixed_ell=st["ell_s"])
        print(f"   ({T1:g},{T2:g}): sd(ell) = {a['ellsd']:.4f}, "
              f"<ell> = {a['ellbar']:.4f} (ell_s = {st['ell_s']:.4f});  "
              f"free {a['mean'][0]:.4f} vs frozen {b['mean'][0]:.4f}  "
              f"(diff {a['mean'][0]-b['mean'][0]:+.5f})", flush=True)
    print()


# -------------------------------------------------------------- verification
def verify_wide(seeds=(96, 64, 48), nchar=149, blocks=(2000, 5000, 8000)):
    """The per-seed s.e. is optimistic at alpha = 2 — three independent
    64-seed blocks at (18,76) scatter by ~2x the quoted value — so the MC
    error here is the scatter BETWEEN independent seed blocks."""
    print("=" * 74)
    print("5. VERIFICATION, WIDE WINDOWS: corrected formula vs fixed MC")
    print("=" * 74)
    print(f"   {len(blocks)} independent seed blocks per window; the quoted "
          "s.e. is the block scatter")
    res = {}
    for (T1, T2), sd in zip(WINDOWS, seeds):
        f = mech_exact(Q, T1, T2, alphas=AW)
        vals = np.array([mc_fixed(Q, nchar, T1, T2, alphas=AW, seeds=sd,
                                  seed0=b)["mean"] for b in blocks])
        m = vals.mean(axis=0)
        se = vals.std(axis=0, ddof=1) / math.sqrt(len(blocks))
        res[(T1, T2)] = (f, dict(mean=m, se=se))
        print(f"({T1:g},{T2:g})  {len(blocks)} x {sd} seeds x {nchar} chars")
        for i, a in enumerate(AW):
            print(f"   a={a:.1f}: formula {f[i]:.4f}   MC {m[i]:.4f} "
                  f"+- {se[i]:.4f}   {(m[i]-f[i])/se[i]:+.1f} sigma   [blocks "
                  + " ".join(f"{v:.4f}" for v in vals[:, i]) + "]", flush=True)
    return res


def verify_standard(qs=(29, 101, 307, 701, 1009), seeds=48, nchar=200):
    print()
    print("=" * 74)
    print("6. VERIFICATION, STANDARD WINDOW (18,47): corrected vs fixed MC")
    print("=" * 74)
    print(f"{'q':>5} {'ell_s':>7} | " +
          " | ".join(f"{'a='+format(a,'.2f'):>21}" for a in AS_))
    rows = {}
    for q in qs:
        st = window_stats(q, 18.0, 47.0)
        f = mech_exact(q, 18.0, 47.0, alphas=AS_)
        m = mc_fixed(q, nchar, 18.0, 47.0, alphas=AS_, seeds=seeds)
        rows[q] = (f, m)
        cells = [f"{f[i]:.4f}/{m['mean'][i]:.4f} {((m['mean'][i]-f[i])/m['se'][i]):+.1f}s"
                 for i in range(len(AS_))]
        print(f"{q:>5} {st['ell_s']:>7.4f} | " + " | ".join(f"{c:>21}" for c in cells),
              flush=True)
    print("   cells: formula / MC  (deviation in sigma of the MC)")
    pooled_standard()
    old = fdc.windowed_gue({q: dict(nchar=1, ell=window_stats(q, 18., 47.)["ell_s"],
                                    ell_true=window_stats(q, 18., 47.)["ell_flat"])
                            for q in qs}, alphas=AS_)[1]
    print()
    print("   published semi-analytic (fejer_deficit_calc.windowed_gue) for "
          "the same q:")
    for q in qs:
        print(f"     q={q:>5}: " + " ".join(f"{v:.4f}" for v in old[q]))
    return rows


def pooled_standard():
    """The paper's pooled mechanical baseline (sec. 2a / sec. 4 tables),
    recomputed with the corrected formula.  Weight = nchar * ell (= the
    expected sum w^2 per q), i.e. the weight windowed_gue() uses."""
    qs = fdc.qlist()
    num = np.zeros(len(AS_))
    wsum = 0.0
    for q in qs:
        d = np.load(fdc.datafile(q))
        nch = sum(1 for k in d.files if np.sum((d[k] > 18.0) & (d[k] < 47.0)) >= 2)
        st = window_stats(q, 18.0, 47.0)
        v = mech_exact(q, 18.0, 47.0, alphas=AS_)
        wgt = nch * st["ell_flat"]
        num += wgt * v
        wsum += wgt
    print()
    print(f"   POOLED over {len(qs)} conductors, standard window (18,47):")
    print("     corrected : " + "  ".join(f"a={a:.2f} {v:.4f}"
                                          for a, v in zip(AS_, num / wsum)))
    print("     published : mech_semi 0.9487 / CUE-MC 0.9534-0.9539 "
          "(sec. 2a), constant in alpha")


# ------------------------------------------- the wide-window verdict, redone
def rerun_verdict(mech_new):
    print()
    print("=" * 74)
    print("7. THE WIDE-WINDOW MODEL COMPARISON, REDONE")
    print("=" * 74)
    d = np.load(os.path.join(ROOT, "data", f"zeros_wide_q{Q}.npz"))
    per_win = fwa.measure(d)
    rat, boot = fwa.ratios_and_boot(per_win)
    dd, ddtw, mech, se = {}, {}, {}, {}
    for w in WINDOWS:
        st = window_stats(Q, w[0], w[1])
        mech[w] = mech_new[w]
        dd[w] = wwc.delta_D(Q, st["ell_s"], alphas=AW)
        ddtw[w] = ftw.delta_D_tw(Q, st["ell_s"], w[0], w[1], AW)[0] \
            / np.array([gue1(a) for a in AW])
        se[w] = boot[w].std(axis=0)
    print("\nLEVELS  (measured vs mech + delta_D)")
    print(f"{'window':>10} {'a':>4} {'measured':>9} {'+-':>7} | "
          f"{'mech_old':>8} {'mech_new':>8} | {'comb_old':>8} {'comb_new':>8} "
          f"{'comb_tw':>8} | {'s_old':>6} {'s_new':>6}")
    for w in WINDOWS:
        key = f"({w[0]:g},{w[1]:g})"
        pw = json_pred()["per_window"][key]
        for i, a in enumerate(AW):
            mo = pw["mech_mc"][i]
            co = mo + dd[w][i]
            cn = mech[w][i] + dd[w][i]
            ct = mech[w][i] + ddtw[w][i]
            print(f"{key:>10} {a:>4.1f} {rat[w][i]:>9.4f} {se[w][i]:>7.4f} | "
                  f"{mo:>8.4f} {mech[w][i]:>8.4f} | {co:>8.4f} {cn:>8.4f} "
                  f"{ct:>8.4f} | {(rat[w][i]-co)/se[w][i]:>+6.1f} "
                  f"{(rat[w][i]-cn)/se[w][i]:>+6.1f}")
    print("\nTHE DISCRIMINATOR: the increase at fixed q (nested bootstrap)")
    w0 = WINDOWS[0]
    for w in WINDOWS[1:]:
        key = f"({w[0]:g},{w[1]:g}) - ({w0[0]:g},{w0[1]:g})"
        dse = (boot[w] - boot[w0]).std(axis=0)
        dme = rat[w] - rat[w0]
        p0 = json_pred()["per_window"][f"({w0[0]:g},{w0[1]:g})"]
        p1 = json_pred()["per_window"][f"({w[0]:g},{w[1]:g})"]
        print(f"\n{key}")
        print(f"{'a':>4} {'D_meas':>8} {'+-':>7} | {'D_mech_old':>10} "
              f"{'D_mech_new':>10} {'D_arith':>8} | {'D_comb_old':>10} "
              f"{'D_comb_new':>10} {'D_rigid':>8} | {'s_old':>6} {'s_new':>6} "
              f"{'s_rig':>6}")
        for i, a in enumerate(AW):
            dmo = p1["mech_mc"][i] - p0["mech_mc"][i]
            dmn = mech[w][i] - mech[w0][i]
            da = dd[w][i] - dd[w0][i]
            dco, dcn = dmo + da, dmn + da
            drg = p1["pred_rigid_1_over_ell"][i] - p0["pred_rigid_1_over_ell"][i]
            print(f"{a:>4.1f} {dme[i]:>+8.4f} {dse[i]:>7.4f} | {dmo:>+10.4f} "
                  f"{dmn:>+10.4f} {da:>+8.4f} | {dco:>+10.4f} {dcn:>+10.4f} "
                  f"{drg:>+8.4f} | {(dme[i]-dco)/dse[i]:>+6.1f} "
                  f"{(dme[i]-dcn)/dse[i]:>+6.1f} {(dme[i]-drg)/dse[i]:>+6.1f}")
    print("\nPOST-HOC off-diagonal, recalibrated on the corrected mechanics")
    print("   model: ratio(w) = mech_new(w) + delta_D(w) + C(a)*ell_0/ell(w),")
    print("   C(a) = measured(w0) - comb_new(w0)")
    st0 = window_stats(Q, w0[0], w0[1])
    C = np.array([rat[w0][i] - (mech[w0][i] + dd[w0][i]) for i in range(len(AW))])
    print(f"   C(alpha) = " + " ".join(f"{c:+.4f}" for c in C))
    for w in WINDOWS:
        stw = window_stats(Q, w[0], w[1])
        cells = []
        for i, a in enumerate(AW):
            p = mech[w][i] + dd[w][i] + C[i] * st0["ell_s"] / stw["ell_s"]
            cells.append(f"a={a:.1f}: pred {p:.4f} meas {rat[w][i]:.4f} "
                         f"({(rat[w][i]-p)/se[w][i]:+.1f}s)")
        print(f"   ({w[0]:g},{w[1]:g}):  " + "  ".join(cells))
    print()


_PRED = {}


def json_pred():
    if not _PRED:
        import json
        with open(wwc.PREDJSON.format(q=Q)) as f:
            _PRED.update(json.load(f))
    return _PRED


def main(fast=False):
    t0 = time.time()
    selftest()
    ladder()
    if not fast:
        verify_flat()
        mc_diagnostics()
        jitter_test()
        mech_new = {w: v[0] for w, v in verify_wide().items()}
        verify_standard()
    else:
        mech_new = {w: mech_exact(Q, w[0], w[1], alphas=AW) for w in WINDOWS}
    rerun_verdict(mech_new)
    print(f"total {time.time()-t0:.0f}s")


if __name__ == "__main__":
    main(fast=(len(sys.argv) > 1 and sys.argv[1] == "fast"))
