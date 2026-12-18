"""
HUGHES-RUDNICK CROSS-VALIDATION  (see hughes-rudnick-crossval.md)

Hughes & Rudnick, "Linear statistics of low-lying zeros of L-functions",
Q. J. Math. 54 (2003) 309-333, arXiv:math/0208230.  Their family is
EXACTLY ours: the q-2 non-principal Dirichlet characters mod a prime q.

Their object (their §2.2):
    W_f(chi) = sum_j f( (log q / 2pi) * gamma_{chi,j} ),
the sum over ALL non-trivial zeros (both signs of height).
f "admissible" (Def 2.1): real, even, fhat compactly supported,
f(r) << (1+|r|)^{-1-delta}.

  Thm 3.1 (UNCONDITIONAL, supp fhat subset [-2,2]):
      <W_f>_q = int f(x) dx + O(1/log q)
  Thm 4.1 (UNCONDITIONAL, supp fhat subset [-1,1]):
      Var_chi(W_f) -> int_{-1}^{1} |u| fhat(u)^2 du

APPLICABILITY.  Our raw data (data/zeros_{fam,ext}_q*.npz) has ALL
zeros with 0 < gamma < 66 for ALL q-2 characters, q = 29..1009.
That includes the low-lying ones (gamma ~ 1/log q).  The Fejer work in
the repo uses the window (18,47) -- that is NOT H-R's regime -- but the
raw data is.  So Thm 3.1/4.1 are directly testable.  Two bridges needed:

  (i) Negative heights.  L(s,chibar) = conj(L(sbar,chi)), so the zeros
      at negative height for chi are the mirror of the positive ones
      for chibar:
          W_f(chi) = S(chi) + S(chibar),  S(chi) = sum_{gamma>0} f(x_gamma)
      (f even).  The conjugate of chi_j is chi_{q-1-j} (chi_j(n) =
      e(j*ind(n)/(q-1))).  Note W_f(chi) = W_f(chibar) identically: the
      q-2 values come in identical pairs, so the bootstrap is done over
      conjugate CLASSES, not over characters (otherwise the SE is
      underestimated by a factor sqrt(2)).

  (ii) Truncation at gamma < 66.  We compare LIKE WITH LIKE: the
      archimedean main term is integrated over the same range.  The
      tail is reported separately.

What is actually tested is the sharp finite-q form, not just the
asymptote (at q = 1009, log log q / log q = 0.28 -- the asymptote
"int f dx" is ~25% off the truth, so a naked comparison against int f dx
says almost nothing).  The explicit formula gives the identity

      W_f(chi) = Wbar_f(chi) + W_f^osc(chi)

  Wbar_f(chi) = int f(x) * rho_a(2pi x/log q) * (2pi/log q) dx,
      rho_a(r) = (1/2pi)[ log(q/pi) + Re psi(1/4 + a/2 + i r/2) ],
      a = a(chi) in {0,1} (even/odd character; a(chi_j) = j mod 2).
      [This is H-R's (2.1) with log q + G_chi(r); the asymptotic
       form is the RvM density log(q|r|/2pi)/2pi.]

  <W_f^osc>_q = -(2/log q) sum_n (Lambda(n)/sqrt n) fhat(log n/log q)
                            * <chi(n)>_q,
      <chi(n)>_q = 1 (n=1 mod q), 0 (q|n), -1/(q-2) otherwise.
      The sum is finite: n <= q^alpha.

Thm 3.1 says exactly that <W_f^osc>_q -> 0 for alpha <= 2.  So we
measure three things per q:
  (a) MEASURED - ARCHIMEDEAN  vs  COMPUTED PRIME SIDE  (identity test)
  (b) COMPUTED PRIME SIDE -> 0                         (H-R's theorem)
  (c) MEASURED -> int f dx                             (the asymptote)

And for the variance the sharp finite-q form from H-R's (4.2):
      Var ~ (2/(log q)^2) [ S1 + S2 ],
      S1 = sum_{2<=n<q} Lambda(n)^2/n * fhat(log n/log q)^2
      S2 = sum_{2<=n<q} Lambda(n)Lambda(nbar)/sqrt(n*nbar)
                        * fhat(log n/log q) fhat(log nbar/log q)
with asymptote int_{-1}^1 |u| fhat^2 du.

Run:  python3 hr_crossval.py
"""
import numpy as np
import glob, math, os, sys, time

ROOT = os.path.dirname(os.path.abspath(__file__))
TWOPI = 2.0 * np.pi
T_MAX = 66.0                      # the data's truncation in gamma
NBOOT = 4000
RNG = np.random.default_rng(20260815)


# --------------------------------------------------------------- test functions
class TestFunction:
    """f admissible per H-R Def 2.1; fhat supported in [-alpha, alpha]."""

    def __init__(self, name, alpha, f, fhat, intf):
        self.name, self.alpha = name, alpha
        self.f, self.fhat, self.intf = f, fhat, intf


def _fejer(alpha):
    """f(x) = (sin(pi a x)/(pi a x))^2,  fhat(u) = (1/a)(1-|u|/a)_+.
    int f = 1/a.  Decay x^{-2}: admissible."""
    def f(x):
        z = np.pi * alpha * np.asarray(x, dtype=float)
        out = np.ones_like(z)
        m = np.abs(z) > 1e-12
        out[m] = (np.sin(z[m]) / z[m]) ** 2
        return out

    def fhat(u):
        u = np.abs(np.asarray(u, dtype=float))
        return np.where(u <= alpha, (1.0 - u / alpha) / alpha, 0.0)

    return TestFunction(f"fejer-a{alpha:g}", alpha, f, fhat, 1.0 / alpha)


def _raised_cos(alpha):
    """fhat(u) = cos^2(pi u/(2a)) on [-a,a] (C^1, fhat'(+-a)=0),
    f(x) = sin(2 pi a x) / (2 pi x (1 - 4 a^2 x^2)).
    int f = fhat(0) = 1, f(0) = a.  Decay x^{-3}: admissible.
    Unlike Fejer, f is NOT non-negative -- a genuinely different test
    of the same theorem."""
    def f(x):
        x = np.asarray(x, dtype=float)
        out = np.empty_like(x)
        z = 2 * np.pi * alpha * x
        den = 2 * np.pi * x * (1.0 - 4 * alpha * alpha * x * x)
        m0 = np.abs(x) < 1e-8                       # x -> 0
        m1 = np.abs(np.abs(x) - 1.0 / (2 * alpha)) < 1e-8   # x -> +-1/(2a)
        m = ~(m0 | m1)
        out[m] = np.sin(z[m]) / den[m]
        out[m0] = alpha
        out[m1] = alpha / 2.0                       # l'Hopital
        return out

    def fhat(u):
        u = np.abs(np.asarray(u, dtype=float))
        return np.where(u <= alpha, np.cos(np.pi * u / (2 * alpha)) ** 2, 0.0)

    return TestFunction(f"rcos-a{alpha:g}", alpha, f, fhat, 1.0)


TESTFUNCS = [_fejer(1.0), _raised_cos(1.0), _fejer(2.0), _raised_cos(2.0)]


# ------------------------------------------------------------------- digamma
_B2N = np.array([1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6])


def digamma_c(z):
    """psi(z) for complex z, Re z > 0.  Recursion up to |z|>16 + asymptotics."""
    z = np.asarray(z, dtype=complex)
    acc = np.zeros_like(z)
    while np.any(np.abs(z) < 16.0):
        m = np.abs(z) < 16.0
        acc[m] -= 1.0 / z[m]
        z = np.where(m, z + 1.0, z)
    out = np.log(z) - 0.5 / z
    z2 = z * z
    zp = z2.copy()
    for k, b in enumerate(_B2N, start=1):
        out = out - b / (2 * k) / zp
        zp = zp * z2
    return out + acc


def arch_density(r, q, a):
    """rho_a(r) = (1/2pi)[log(q/pi) + Re psi(1/4 + a/2 + i r/2)]
    = density of zeros at height r for L(s,chi) with parity a.
    Asymptotically (1/2pi) log(q|r|/2pi) -- Riemann-von Mangoldt."""
    return (math.log(q / math.pi)
            + np.real(digamma_c(0.25 + a / 2.0 + 0.5j * np.asarray(r)))) / TWOPI


# --------------------------------------------------------------- prime sieve
def build_lambda(nmax):
    """Lambda(n) for n <= nmax via a smallest-prime-factor sieve."""
    spf = np.zeros(nmax + 1, dtype=np.int64)
    for p in range(2, int(nmax ** 0.5) + 1):
        if spf[p] == 0:
            spf[p * p::p] = np.where(spf[p * p::p] == 0, p, spf[p * p::p])
    for p in range(2, nmax + 1):
        if spf[p] == 0:
            spf[p] = p
    lam = np.zeros(nmax + 1)
    for n in range(2, nmax + 1):
        p, m = spf[n], n
        while m % p == 0:
            m //= p
        if m == 1:
            lam[n] = math.log(p)
    return lam


# --------------------------------------------------------------------- data
def qlist():
    qs = [int(f.split("_q")[1].split(".")[0])
          for f in glob.glob(os.path.join(ROOT, "data", "zeros_fam_q*.npz"))]
    qs += [int(f.split("_q")[1].split(".")[0])
           for f in glob.glob(os.path.join(ROOT, "data", "zeros_ext_q*.npz"))]
    return sorted(set(qs))


def datafile(q):
    p = os.path.join(ROOT, "data", f"zeros_fam_q{q}.npz")
    return p if os.path.exists(p) else os.path.join(ROOT, "data",
                                                    f"zeros_ext_q{q}.npz")


LOWFIX = os.path.join(ROOT, "data", "zeros_lowfix.npz")
T_LOW = 0.02          # generators' t-grid starts at 0.02 => gamma < 0.02 missing


def load_family(q, lowfix=None):
    """dict j -> array of gamma>0 (gamma < T_MAX), j = 1..q-2.
    lowfix: dict from zeros_lowfix.npz that re-inserts zeros with
    gamma < T_LOW (see lowscan())."""
    d = np.load(datafile(q))
    z = {}
    for k in d.files:
        j = int(k[1:])
        g = np.asarray(d[k], dtype=float)
        z[j] = g[(g > 0.0) & (g < T_MAX)]
    assert set(z) == set(range(1, q - 1)), f"q={q}: unexpected character set"
    if lowfix is not None:
        key = f"q{q}"
        if key in lowfix:
            for j, g in lowfix[key]:
                z[j] = np.sort(np.append(z[j], g))
    return z


# ---------------------------------------------------- low scan (gamma < 0.02)
# The generators (dirichlet_family.py, fejer_deficit_calc.generate_zeros) lay
# their t-grid as np.arange(0.02, 66, 0.04).  Zeros with 0 < gamma < 0.02 are
# therefore SYSTEMATICALLY missing.  The effect is invisible in the census (the
# expectation is ~0.25 zeros per q-family at q=101, ~10 at q=1009) but shows up
# exactly in the H-R identity: the residual becomes -2k*f(0)/(q-2) with
# k = the number missing, independent of test function.  This routine hunts
# them down with the same engine.
def lowscan(qs, hi=T_LOW, step=2e-4):
    import fejer_deficit_calc as F
    out = {}
    for q in qs:
        g0 = F.primitive_root(q)
        ind = {}
        x = 1
        for k in range(q - 1):
            ind[x] = k
            x = (x * g0) % q
        a_frac = np.arange(1, q) / q
        ords = np.array([ind[a] for a in range(1, q)])
        kap = np.array([(0 if (j * ((q - 1) // 2)) % (q - 1) == 0 else 1)
                        for j in range(q - 1)])

        def gphase(k, t):
            z = complex(0.25 + k / 2, t / 2)
            corr = 0.0
            while abs(z) < 12:
                corr += np.log(z)
                z += 1
            lg = ((z - 0.5) * np.log(z) - z + 0.5 * np.log(TWOPI)
                  + 1 / (12 * z) - 1 / (360 * z ** 3) + 1 / (1260 * z ** 5))
            g = np.exp(lg - corr)
            return g / abs(g)

        js = np.arange(1, q - 1)
        CV = np.exp(2j * np.pi * np.outer(ords, js) / (q - 1))     # (q-1) x (q-2)
        roots = np.exp(2j * np.pi * np.arange(1, q) / q)
        with np.errstate(all="ignore"):      # spurious BLAS warnings, complex matmul
            tau = roots @ CV
        assert np.all(np.isfinite(tau))
        E = (tau / (1j ** kap[js] * math.sqrt(q))) ** (-0.5)

        # log-sparse near 0 (q=101, chi_15 has a zero at gamma ~ 5e-5:
        # |L(1/2,chi_15)| = 1.4e-4 against the median 1.05 -- a genuinely
        # small first zero of exactly the sort H-R's §8 is about) + linear
        # up to hi.
        tg = np.concatenate([np.logspace(-8, math.log10(step), 40)[:-1],
                             np.arange(step, hi + step / 2, step)])
        H = np.array([F.hurwitz_row(t, a_frac) for t in tg])       # nt x (q-1)
        with np.errstate(all="ignore"):   # spurious BLAS warnings, complex matmul
            L = (q ** (-(0.5 + 1j * tg)))[:, None] * (H @ CV)
        PH = np.array([[gphase(k, t) for k in (0, 1)] for t in tg])
        Z = np.real(E[None, :] * (q / np.pi) ** (1j * tg[:, None] / 2)
                    * PH[:, kap[js]] * L)
        assert np.all(np.isfinite(Z))

        def Zs(j, t):
            row = F.hurwitz_row(t, a_frac)
            cv = CV[:, j - 1]
            Lv = q ** (-(0.5 + 1j * t)) * np.dot(cv, row)
            return float((E[j - 1] * (q / np.pi) ** (1j * t / 2)
                          * gphase(kap[j], t) * Lv).real)

        found = []
        for c in range(Z.shape[1]):
            sc = np.nonzero(np.sign(Z[:-1, c]) * np.sign(Z[1:, c]) < 0)[0]
            for i in sc:
                a, b, fa = tg[i], tg[i + 1], Z[i, c]
                for _ in range(30):
                    m = 0.5 * (a + b)
                    fm = Zs(c + 1, m)
                    if fa * fm <= 0:
                        b = m
                    else:
                        a, fa = m, fm
                found.append((c + 1, 0.5 * (a + b)))
        out[f"q{q}"] = found
        print(f"  q={q}: {len(found)} zeros with gamma < {hi}", flush=True)
    np.savez(LOWFIX, **{k: np.array(v, dtype=float).reshape(-1, 2)
                        for k, v in out.items()})
    return out


def load_lowfix():
    if not os.path.exists(LOWFIX):
        return None
    d = np.load(LOWFIX)
    return {k: [(int(j), g) for j, g in d[k]] for k in d.files}


# ------------------------------------------------------ W_f per character
def W_per_char(q, zeros, tf):
    """W_f(chi_j) = S_j + S_{q-1-j}, S_j = sum_{gamma>0 of chi_j} f(x_gamma).
    Returns (W (length q-2, index j-1), class id for the bootstrap)."""
    lq = math.log(q)
    S = np.array([tf.f(zeros[j] * lq / TWOPI).sum() for j in range(1, q - 1)])
    conj = np.array([(q - 1 - j) - 1 for j in range(1, q - 1)])   # 0-based
    W = S + S[conj]
    cls = np.minimum(np.arange(q - 2), conj)      # conjugate-class id
    return W, cls


# ------------------------------------------------ archimedean main term
def arch_mean(q, tf, rmax=T_MAX, h=2.5e-4):
    """<Wbar_f>_q with the integral truncated at rmax (like with like against
    the data).  Both signs of height => factor 2 (f even, rho_a even in r)."""
    lq = math.log(q)
    r = np.arange(0.5 * h, rmax, h)
    fv = tf.f(r * lq / TWOPI)
    n_even = (q - 3) // 2          # non-principal even: j even, j != 0
    n_odd = (q - 1) // 2           # odd: j odd
    w_e, w_o = n_even / (q - 2), n_odd / (q - 2)
    rho = w_e * arch_density(r, q, 0) + w_o * arch_density(r, q, 1)
    return 2.0 * float(np.sum(fv * rho) * h)


def arch_tail(q, tf, rmax=T_MAX, rfar=4000.0):
    """The mass the truncation at rmax throws away (archimedean)."""
    return arch_mean(q, tf, rmax=rfar, h=2.5e-3) - arch_mean(q, tf, rmax=rmax)


# ----------------------------------------------------------- the prime side
def prime_mean(q, tf, lam):
    """<W_f^osc>_q exactly (finite sum, n <= q^alpha)."""
    lq = math.log(q)
    nmax = int(math.floor(math.exp(tf.alpha * lq))) + 1
    nmax = min(nmax, len(lam) - 1)
    n = np.arange(2, nmax + 1)
    L = lam[2:nmax + 1]
    nz = L > 0
    n, L = n[nz], L[nz]
    fh = tf.fhat(np.log(n) / lq)
    base = L / np.sqrt(n) * fh
    resid = n % q
    c = np.where(resid == 1, 1.0, np.where(resid == 0, 0.0, -1.0 / (q - 2)))
    return -2.0 / lq * float(np.sum(base * c))


# -------------------------------------------------- variance: finite-q form
def var_pred_finite(q, tf, lam):
    """H-R (4.2): Var ~ (2/(log q)^2)[S1 + S2].  Requires alpha <= 1."""
    lq = math.log(q)
    n = np.arange(2, q)
    L = lam[2:q]
    fh = tf.fhat(np.log(n) / lq)
    S1 = float(np.sum(L * L / n * fh * fh))
    inv = np.zeros(q, dtype=np.int64)
    for a in range(1, q):
        inv[a] = pow(a, q - 2, q)
    nb = inv[n]
    Lb = lam[nb]
    fhb = np.where(nb >= 2, tf.fhat(np.log(np.maximum(nb, 2)) / lq), 0.0)
    S2 = float(np.sum(L * Lb / np.sqrt(n * nb) * fh * fhb))
    return 2.0 / (lq * lq) * (S1 + S2), S1, S2


def var_asym(tf, h=1e-5):
    """int_{-1}^{1} |u| fhat(u)^2 du."""
    u = np.arange(0.5 * h, 1.0, h)
    return 2.0 * float(np.sum(u * tf.fhat(u) ** 2) * h)


# -------------------------------------------------------------- bootstrap
def boot_stats(W, cls, nboot=NBOOT):
    """Bootstrap over conjugate classes: (mean, se_mean, var, se_var)."""
    order = np.argsort(cls, kind="stable")
    Ws, cs = W[order], cls[order]
    bounds = np.searchsorted(cs, np.unique(cs))
    groups = np.split(Ws, bounds[1:])
    sizes = np.array([len(g) for g in groups])
    sums = np.array([g.sum() for g in groups])
    sqs = np.array([(g * g).sum() for g in groups])
    ng, N = len(groups), len(W)
    m = W.mean()
    v = W.var(ddof=1)
    idx = RNG.integers(0, ng, size=(nboot, ng))
    n_b = sizes[idx].sum(axis=1)
    s_b = sums[idx].sum(axis=1)
    q_b = sqs[idx].sum(axis=1)
    mb = s_b / n_b
    vb = (q_b - n_b * mb * mb) / (n_b - 1)
    return m, float(mb.std(ddof=1)), v, float(vb.std(ddof=1)), N, ng


# ------------------------------------------------------------------- main
def main():
    qs = qlist()
    t0 = time.time()
    nmax = max(int(math.exp(2.0 * math.log(q))) + 1 for q in qs)
    print(f"sieving Lambda(n) up to {nmax} ...", flush=True)
    lam = build_lambda(nmax)
    print(f"  done {time.time()-t0:.0f}s\n", flush=True)

    if not os.path.exists(LOWFIX):
        print("low scan gamma < 0.02 (one-off -> data/zeros_lowfix.npz) ...",
              flush=True)
        lowscan(qs)
    lf = load_lowfix()
    nlow = sum(len(v) for v in lf.values())
    print(f"lowfix: {nlow} zeros with gamma < {T_LOW} re-inserted "
          f"(the generators' t-grid starts at 0.02)\n")
    zeros = {q: load_family(q, lf) for q in qs}

    # --- sanity: zero census against the archimedean density
    print("=" * 78)
    print("0) CENSUS  (zeros with 0<gamma<66 per character vs archimedean)")
    print("=" * 78)
    print(f"{'q':>5} {'nchi':>6} {'N_obs':>9} {'N_arch':>9} {'obs/arch':>9}")
    for q in qs:
        nobs = np.mean([len(zeros[q][j]) for j in zeros[q]])
        r = np.arange(1e-4, T_MAX, 1e-3)
        w_e = ((q - 3) // 2) / (q - 2)
        w_o = ((q - 1) // 2) / (q - 2)
        narch = float(np.sum(w_e * arch_density(r, q, 0)
                             + w_o * arch_density(r, q, 1)) * 1e-3)
        if q in (29, 61, 101, 151, 199, 251, 307, 503, 701, 1009):
            print(f"{q:>5} {len(zeros[q]):>6} {nobs:>9.3f} {narch:>9.3f} "
                  f"{nobs/narch:>9.5f}")

    # --- Theorem 3.1
    for tf in TESTFUNCS:
        print()
        print("=" * 78)
        print(f"1) THEOREM 3.1  <W_f>_q = int f + O(1/log q)   [{tf.name}, "
              f"supp fhat = [-{tf.alpha:g},{tf.alpha:g}], int f = {tf.intf:.4f}]")
        if tf.alpha > 2:
            print("   WARNING: alpha > 2, outside the theorem's "
                  "unconditional range")
        print("=" * 78)
        # 'svans' kept verbatim: hughes-rudnick-crossval.md names this column.
        print(f"{'q':>5} {'<W_f> meas':>11} {'+-boot':>8} {'archimed':>9} "
              f"{'meas-arch':>9} {'primeside':>9} {'diff/SE':>8} "
              f"{'svans':>8} {'meas-int f':>10}")
        rows = []
        for q in qs:
            W, cls = W_per_char(q, zeros[q], tf)
            m, se, _, _, N, ng = boot_stats(W, cls)
            A = arch_mean(q, tf)
            P = prime_mean(q, tf, lam)
            tail = arch_tail(q, tf)
            rows.append((q, m, se, A, m - A, P, (m - A - P) / se, tail,
                         m - tf.intf))
            if q in (29, 61, 101, 151, 199, 251, 307, 503, 701, 1009):
                print(f"{q:>5} {m:>11.5f} {se:>8.5f} {A:>9.5f} {m-A:>9.5f} "
                      f"{P:>9.5f} {(m-A-P)/se:>8.2f} {tail:>8.5f} "
                      f"{m-tf.intf:>10.5f}")
        R = np.array([r[6] for r in rows])
        print(f"   -> identity residual (meas-arch-primeside)/SE over all "
              f"{len(qs)} q: mean {R.mean():+.2f}, std {R.std(ddof=1):.2f}, "
              f"max|.| {np.abs(R).max():.2f}")
        Pp = np.array([r[5] for r in rows])
        lq_all = np.array([math.log(q) for q in qs])
        ok = np.abs(Pp) > 1e-12
        slope = np.polyfit(lq_all[ok], np.log(np.abs(Pp[ok])), 1)[0]
        print(f"   -> prime side <W^osc>_q: max|.| = {np.abs(Pp).max():.2e}, "
              f"|P_q| ~ q^{slope:+.3f} (thm 3.1: -> 0; H-R's proved "
              f"bound q^{tf.alpha/2-1:+.2f}/log q)")
        D = np.array([r[8] for r in rows])
        lqs = np.array([math.log(q) for q in qs])
        print(f"   -> asymptote: (meas - int f)*log q  mean {np.mean(D*lqs):+.4f}"
              f", std {np.std(D*lqs, ddof=1):.4f}  (O(1/log q) => constant)")

    # --- Theorem 4.1
    for tf in TESTFUNCS:
        if tf.alpha > 1.0:
            continue
        print()
        print("=" * 78)
        print(f"2) THEOREM 4.1  Var_chi(W_f) -> int|u|fhat^2   [{tf.name}, "
              f"supp fhat = [-1,1]]")
        print("=" * 78)
        va = var_asym(tf)
        print(f"   asymptotic prediction int_{{-1}}^{{1}} |u| fhat(u)^2 du "
              f"= {va:.6f}")
        print(f"{'q':>5} {'Var meas':>10} {'+-boot':>8} {'Var (4.2)':>10} "
              f"{'asympt':>8} {'(m-4.2)/SE':>11} {'(m-as)/SE':>10}")
        Z1, Z2 = [], []
        for q in qs:
            W, cls = W_per_char(q, zeros[q], tf)
            _, _, v, sev, _, _ = boot_stats(W, cls)
            vp, S1, S2 = var_pred_finite(q, tf, lam)
            Z1.append((v - vp) / sev)
            Z2.append((v - va) / sev)
            if q in (29, 61, 101, 151, 199, 251, 307, 503, 701, 1009):
                print(f"{q:>5} {v:>10.5f} {sev:>8.5f} {vp:>10.5f} "
                      f"{va:>8.5f} {(v-vp)/sev:>11.2f} {(v-va)/sev:>10.2f}")
        Z1, Z2 = np.array(Z1), np.array(Z2)
        print(f"   -> vs (4.2):   mean z {Z1.mean():+.2f}, std "
              f"{Z1.std(ddof=1):.2f}, max|z| {np.abs(Z1).max():.2f}")
        print(f"   -> vs asympt:  mean z {Z2.mean():+.2f}, std "
              f"{Z2.std(ddof=1):.2f}, max|z| {np.abs(Z2).max():.2f}")

    print(f"\ntotal {time.time()-t0:.0f}s")


if __name__ == "__main__":
    main()
