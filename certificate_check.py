"""
certificate_check.py -- EMPIRICAL TEST OF THE RANK-TRACE CERTIFICATE
====================================================================

The lowest-level empirical check of Theorem 1.1 that exists: build the
Gram matrix of the Weil Hermitian form against the Gabor lattice states
directly from real Dirichlet zeros, and evaluate the certificate of
latex/family-theorem.tex, Lemma 3.2 (`lem:ranktrace`, = proof-audit A2):

    s_1(chi)  >=  4 tr(Ahat_chi) - 2 N_chi(I') - ||Ahat_chi||_F^2 .

Averaging termwise over the q-2 non-principal characters and inserting
Lemma 4.1 (`lem:trace`, tr -> avgN) and Lemma 4.3 (`lem:diag`,
||.||_F^2 -> (1/lam + lam/3) avgN) gives the theorem's

    avg s_1 / avg N  >=  4 - 2 - (1/lam + lam/3) - o(1) = H(lam) - o(1),
    H(1) = 2/3.

--------------------------------------------------------------------
DEFINITIONS AND NORMALIZATION CHOICES (each verified against the text)
--------------------------------------------------------------------
Section references are to latex/family-theorem.tex.

(N1) Window/lattice (Sec.\ref{sec:setup}).  I = (T, 2T];
     l = log(qT/2pi);  L = lambda*l;  X = e^L;  d = floor(LT/2pi);
     tau_k = T + 2 pi k / L, 0 <= k < d.  We keep the article's l
     (evaluated at the window's LEFT endpoint T), not the window mean
     l_1 = l + 2log2 - 1; the article uses l for L and l_1 only inside
     the count N(T,2T).  Deviation from the article: the article's
     T = (log q)^{2+eps0} is far outside the data range, so we take T
     FIXED (T = 20, and T = 40 for the wide q=151 set).  This is the
     one hypothesis of Theorem 1.1 we cannot honour; its consequence
     (D_0 = o(T) fails) is measured and reported explicitly.

(N2) Window function (Sec.\ref{sec:setup}).  phi is the Gevrey flat-top
     supported in [-L/2, L/2]:
         phi(u) = 1                          for |u| <= L/2 - w,
         phi(u) = rho_B((L/2 - |u|)/w)       for L/2 - w <= |u| <= L/2,
     with the integral-of-bump ramp
         rho_B(x) = I_b^{-1} int_0^x h(t) h(1-t) dt,  h(t)=e^{-1/t}1_{t>0},
         I_b = int_0^1 h(t)h(1-t) dt.
     Computed here: I_b = 7.0298584e-3  (article: 7.0299e-3).  OK.

(N3) RAMP WIDTH -- THE ONE GENUINE AMBIGUITY.  Lemma 3.3
     (`lem:gevrey`) and Corollary 3.5 (`cor:tail`) both say
     "w = 1 in our normalization" -- an ABSOLUTE ramp width, which is
     what makes the tail exponent e^{-2c_rho sqrt(w D_0)} L-free.  The
     source paper's Sec.8 numerics (repository zeta_gram.py) instead
     used a PROPORTIONAL ramp w = eta L / 2 with eta = 0.2.  At the
     accessible L (~3 to 8) the two differ materially, because
     2w/L = 0.25..0.7 for w = 1 but is 0.2 by construction for the
     proportional ramp.  BOTH ARE COMPUTED here and reported side by
     side ("mode A" = w = 1, the article; "mode B" = w = 0.1 L).
     Asymptotically (L -> infinity) mode A -> the perfect flat top and
     mode B keeps a fixed 10% ramp on each side; the article's H(lambda)
     is the mode-A limit.

(N4) a := L^{-1} int phi^2  (Sec.\ref{sec:setup}).  Exactly
     a = 1 - (2w/L)(1 - int_0^1 rho_B^2),  int_0^1 rho_B^2 = 0.4209649.
     No ambiguity.

(N5) Gram matrix.  Lemma 3.1/3.2 Step 2 give, for zeros on the line
     (all our data zeros are on the line and simple -- the generator
     solves for sign changes of the completed real-valued Z-function),
         Ghat_chi = (a L^2)^{-1} sum_rho m_rho u_rho u_rho^T,
         u_rho = ( phihat(gamma_rho - tau_k) )_{0<=k<d},
     and Ahat_chi is the same sum restricted to gamma_rho in I'.  The
     normalization (aL^2)^{-1} is exactly the one under which an
     isolated on-line zero of multiplicity m contributes eigenvalue m,
     via the full-grid Poisson identity
         sum_{k in Z} phihat(tau - tau_k)^2 = a L^2   (paper Lemma 2.2),
     which is verified numerically below.  phihat(r) = int phi(u)
     e^{-i r u} du is real and even.

(N6) Buffer D_0.  Corollary 3.5: D_0 = (3 lambda/8)^2 (1+eps0/4)^2 l^2.
     We take eps0 = 1 (the article's own specialization), so
     D_0 = 0.2197 lambda^2 l^2, and I' = (T - D_0, 2T + D_0].  The
     certificate is EXACT for every D_0 >= 0 (it is an identity about
     the truncation at I'), so we additionally sweep D_0 and report the
     optimum.  This matters: the article needs D_0 = o(T), which at
     T = 20, l ~ 6..8 is violated by a factor of order 1.

(N7) s_1(chi).  All zeros in the data are simple and on the line, so
     s_1(chi) = N_chi(I') exactly; the certificate test is therefore
     literally "is RHS <= the zero count".  (A violation would be an
     implementation/normalization bug, not a refutation.)

(N8) Which N?  Theorem 1.1 normalizes by N_chi(T,2T) =: N_I.  The
     certificate carries N_chi(I') =: N_Ip.  We report
       RHS_exact = 4 trA - 2 N_Ip - F2A       (the literal certificate)
       RHS_asym  = 4 trA - 2 N_I  - F2A       (the assembly's limit form,
                                               using N_Ip = N_I(1+o(1)))
     and normalize both by avg N_I.  Only RHS_asym/avgN can converge to
     H(lambda); RHS_exact/avgN carries the finite-size buffer penalty
     2(N_Ip - N_I)/N_I ~ 4 D_0/T.

Data: data/zeros_fam_q*.npz, data/zeros_ext_q*.npz (gamma < 66),
data/zeros_wide_q151.npz (gamma < 140); keys 'j1'..'j{q-2}', one array
of positive ordinates per non-principal character.  data/zeros_lowfix.npz
only re-inserts zeros with gamma < 0.02 and is irrelevant here (our
windows start at gamma >= 5).

Run:  python3 certificate_check.py            (full run, ~minutes)
      python3 certificate_check.py selftest   (normalization checks only)
"""

import glob
import math
import os
import sys
import time

import numpy as np

ROOT = os.path.dirname(os.path.abspath(__file__))
TWOPI = 2.0 * np.pi
EPS0 = 1.0                      # the article's specialization for D_0
GAMMA_MAX_DEFAULT = 66.0        # data truncation of zeros_fam/zeros_ext
GAMMA_MAX_WIDE = 140.0          # data truncation of zeros_wide_q151

# --------------------------------------------------------------- the ramp
_NG = 1 << 17


def _build_ramp():
    """rho_B on a uniform grid + I_b.  The integrand h(t)h(1-t) is C^oo
    with every derivative vanishing at both endpoints, so the uniform
    trapezoid rule converges faster than any power (Euler-Maclaurin)."""
    t = np.linspace(0.0, 1.0, _NG + 1)
    inner = t[1:-1]
    hh = np.zeros_like(t)
    hh[1:-1] = np.exp(-1.0 / inner - 1.0 / (1.0 - inner))
    cum = np.concatenate([[0.0], np.cumsum((hh[1:] + hh[:-1]) * 0.5) / _NG])
    return t, cum, cum[-1]


_T_GRID, _CUM, I_B = _build_ramp()
_RHO_GRID = _CUM / I_B
INT_RHO2 = float(np.trapezoid(_RHO_GRID ** 2, _T_GRID))     # 0.4209649...
INT_RHO = float(np.trapezoid(_RHO_GRID, _T_GRID))           # 1/2 by symmetry


def rho_B(x):
    return np.interp(np.asarray(x, float), _T_GRID, _RHO_GRID)


# ------------------------------------------------------------- the window
class Window:
    """Gevrey flat-top of half-support L/2 with ramp width w.

    phihat(r) = 2 sin(r c)/r + 2 w int_0^1 rho_B(x) cos(r (L/2 - w x)) dx,
    c = L/2 - w.  The second integral is done by Gauss-Legendre; rho_B is
    C^oo so the rule converges spectrally (checked in selftest()).
    """

    def __init__(self, L, w, rmax=64.0, ngl=None):
        if w >= L / 2:
            raise ValueError(f"ramp width w={w} >= L/2={L/2}")
        self.L, self.w = float(L), float(w)
        self.c = L / 2.0 - w
        self.a = 1.0 - (2.0 * w / L) * (1.0 - INT_RHO2)
        # the ramp integrand oscillates rmax*w/(2pi) times over [0,1];
        # Gauss-Legendre needs O(few) nodes per oscillation, so the node
        # count MUST scale with rmax (a fixed 192 silently returns garbage
        # for |r| >~ 200).  Convergence is checked in selftest().
        if ngl is None:
            ngl = max(192, int(2.5 * rmax * self.w) + 120)
        self.ngl = ngl
        x, wt = np.polynomial.legendre.leggauss(ngl)
        self.x = 0.5 * (x + 1.0)                 # nodes on [0,1]
        self.wt = 0.5 * wt
        self.rho = rho_B(self.x)
        self.coef = self.wt * self.rho           # (ngl,)
        self.arg = L / 2.0 - w * self.x          # (ngl,)

    def phihat(self, r, block=1 << 16):
        """Vectorized phihat on an arbitrary-shape real array r."""
        r = np.asarray(r, float)
        shape = r.shape
        flat = r.ravel()
        out = np.empty_like(flat)
        n = flat.size
        # numpy 2.0 on macOS raises spurious FP warnings out of BLAS matmul
        # (verified: the results agree with einsum to 1e-16).
        with np.errstate(all="ignore"):
            for i0 in range(0, n, block):
                rr = flat[i0:i0 + block]
                ramp = np.cos(rr[:, None] * self.arg[None, :]) @ self.coef
                out[i0:i0 + block] = (2.0 * self.c
                                      * np.sinc(rr * self.c / np.pi)
                                      + 2.0 * self.w * ramp)
        return out.reshape(shape)


def ramp_width(L, mode):
    """(N3): the two candidate normalizations."""
    if mode == "A":        # the article: absolute width, w = 1
        return 1.0
    if mode == "B":        # source-paper Sec.8 style: eta = 0.2, w = eta L/2
        return 0.1 * L
    raise ValueError(mode)


# ------------------------------------------------------------------- data
def datafile(q, wide=False):
    if wide:
        p = os.path.join(ROOT, "data", f"zeros_wide_q{q}.npz")
        if os.path.exists(p):
            return p
    p = os.path.join(ROOT, "data", f"zeros_fam_q{q}.npz")
    return p if os.path.exists(p) else os.path.join(ROOT, "data",
                                                    f"zeros_ext_q{q}.npz")


def available_q():
    qs = set()
    for pat in ("zeros_fam_q*.npz", "zeros_ext_q*.npz"):
        for f in glob.glob(os.path.join(ROOT, "data", pat)):
            qs.add(int(f.split("_q")[1].split(".")[0]))
    return sorted(qs)


def load_family(q, wide=False):
    """list of gamma-arrays, one per non-principal character."""
    d = np.load(datafile(q, wide))
    keys = sorted(d.files, key=lambda k: int(k[1:]))
    zz = [np.asarray(d[k], float) for k in keys]
    assert len(zz) == q - 2, f"q={q}: {len(zz)} characters, expected {q-2}"
    return zz


# ---------------------------------------------------------------- the run
def D0_article(lam, l):
    """Corollary 3.5 with eps0 = EPS0."""
    return (3.0 * lam / 8.0) ** 2 * (1.0 + EPS0 / 4.0) ** 2 * l * l


def _re_digamma(zr, zi):
    """Re psi(zr + i zi) by Stirling; |z| >= 5 here, error < 1e-12."""
    z = zr + 1j * zi
    s = (np.log(z) - 1 / (2 * z) - 1 / (12 * z ** 2) + 1 / (120 * z ** 4)
         - 1 / (252 * z ** 6))
    return s.real


def mu_kappa(tau, q, kappa):
    """Archimedean zero density of L(s,chi), chi of parity kappa
    (Lemma 4.1 Step 1):  mu = (1/2pi)[log(q/pi) + Re psi(1/4+kappa/2+i tau/2)].
    Check: mu ~ (1/2pi) log(q|tau|/2pi) for large |tau|."""
    return (math.log(q / math.pi)
            + _re_digamma(0.25 + kappa / 2.0, np.abs(tau) / 2.0)) / TWOPI


def trace_archimedean(win, tau_grid_k, T, q, kappa, span=45.0, h=0.0025):
    """The archimedean half of tr Ghat:  int S(tau) mu_kappa(tau) dtau with
    S(tau) = (a L^2)^{-1} sum_{k<d} phihat(tau - tau_k)^2  (Lemma 4.1 Step 1).

    Whatever the measured tr Ghat exceeds this by IS the family-averaged
    prime sum -- i.e. exactly the quantity Lemma 4.1 Step 3 bounds by
    O(sqrt(X)/q + q^{-1/2}).  Also returns N_theory = int_T^{2T} mu."""
    lo, hi = max(0.05, T - span), 2 * T + span
    t = np.arange(lo, hi, h)
    aL2 = win.a * win.L ** 2
    S = np.zeros_like(t)
    for tk in tau_grid_k:
        S += win.phihat(t - tk) ** 2
    S /= aL2
    mu = mu_kappa(t, q, kappa)
    tr = float(np.trapezoid(S * mu, t))
    sel = (t >= T) & (t <= 2 * T)
    Nth = float(np.trapezoid(mu[sel], t[sel]))
    Sint = float(np.trapezoid(S, t))
    return tr, Nth, Sint


def run_case(q, T, lam, mode="A", D0_list=None, wide=False,
             gamma_max=None, zz=None):
    """Full per-character evaluation for one (q, T, lambda, ramp mode).

    Returns dict with per-D_0 aggregates and the D_0-free 'full Gram'
    diagnostics (all data zeros, the best available proxy for Ghat).
    """
    if zz is None:
        zz = load_family(q, wide)
    if gamma_max is None:
        gamma_max = GAMMA_MAX_WIDE if wide else GAMMA_MAX_DEFAULT
    l = math.log(q * T / TWOPI)
    L = lam * l
    w = ramp_width(L, mode)
    if w >= L / 2:
        return None
    rmax = max(gamma_max - T, 2.0 * T) + 1.0
    win = Window(L, w, rmax=rmax)
    d = int(math.floor(L * T / TWOPI))
    if d < 1:
        return None
    tau = T + TWOPI * np.arange(d) / L
    aL2 = win.a * L * L
    if D0_list is None:
        D0_list = [D0_article(lam, l)]
    D0_list = [x for x in D0_list if T - x > 0.0 and 2 * T + x <= gamma_max]

    # one phihat pass over every zero in the data, per character
    nchi = len(zz)
    rec = {D0: dict(NI=[], NIp=[], trA=[], F2A=[], F2Ad=[], mmin=[])
           for D0 in D0_list}
    trG, F2G, NI_all = [], [], []
    for g in zz:
        g = g[(g > 0.0) & (g < gamma_max)]
        B = win.phihat(g[None, :] - tau[:, None])       # (d, n)
        with np.errstate(all="ignore"):                 # spurious BLAS flags
            M = (B.T @ B) / aL2                         # (n, n) = Ahat's Gram
        diag = np.diag(M)
        NI = int(np.count_nonzero((g > T) & (g <= 2 * T)))
        NI_all.append(NI)
        trG.append(float(diag.sum()))
        F2G.append(float(np.sum(M * M)))
        for D0 in D0_list:
            sel = (g > T - D0) & (g <= 2 * T + D0)
            Ms = M[np.ix_(sel, sel)]
            r = rec[D0]
            r["NI"].append(NI)
            r["NIp"].append(int(sel.sum()))
            r["trA"].append(float(np.trace(Ms)))
            r["F2A"].append(float(np.sum(Ms * Ms)))
            r["F2Ad"].append(float(np.sum(np.diag(Ms) ** 2)))
            r["mmin"].append(float(diag[sel].max()) if sel.any() else 0.0)

    out = dict(q=q, T=T, lam=lam, mode=mode, l=l, L=L, w=w, a=win.a, d=d,
               nchi=nchi, X=math.exp(L), frac=L * T / TWOPI - d,
               win=win, tau=tau,
               trG=np.array(trG), F2G=np.array(F2G),
               NI=np.array(NI_all, float), per_D0={})
    for D0 in D0_list:
        r = rec[D0]
        NI = np.array(r["NI"], float)
        NIp = np.array(r["NIp"], float)
        trA = np.array(r["trA"])
        F2A = np.array(r["F2A"])
        F2Ad = np.array(r["F2Ad"])
        s1 = NIp                                   # (N7)
        rhs_exact = 4 * trA - 2 * NIp - F2A
        rhs_asym = 4 * trA - 2 * NI - F2A
        out["per_D0"][D0] = dict(
            D0=D0, NI=NI, NIp=NIp, trA=trA, F2A=F2A, s1=s1,
            F2diag=F2Ad, F2off=F2A - F2Ad,
            rhs_exact=rhs_exact, rhs_asym=rhs_asym,
            slack=s1 - rhs_exact,
            maxdiag=np.array(r["mmin"]),
        )
    _tally_hook(out)
    return out


def _tally_hook(out):
    g = globals()
    if "TALLY" in g:
        tally(out)


# ------------------------------------------------------------- self-tests
def selftest():
    print("=" * 72)
    print("SELF-TESTS OF THE NORMALIZATIONS")
    print("=" * 72)
    print(f"  I_b                       = {I_B:.9e}   (article 7.0299e-3)")
    assert abs(I_B - 7.0299e-3) < 1e-7
    print(f"  int_0^1 rho_B  (=1/2)     = {INT_RHO:.12f}")
    print(f"  int_0^1 rho_B^2           = {INT_RHO2:.9f}")
    assert abs(INT_RHO - 0.5) < 1e-10

    RM = 400.0
    for (L, w) in [(7.0, 1.0), (5.0, 1.0), (7.0, 0.7), (12.0, 1.2)]:
        win = Window(L, w, rmax=RM)
        # (i) phihat(0) = L - w  (exact, because int rho_B = 1/2)
        p0 = float(win.phihat(np.array([0.0]))[0])
        err0 = abs(p0 - (L - w))
        # (ii) Gauss-Legendre convergence
        win2 = Window(L, w, ngl=2 * win.ngl)
        rs = np.array([0.3, 1.0, 3.7, 8.0, 17.0, 33.0, -12.0, 180.0, -390.0])
        gl = float(np.max(np.abs(win.phihat(rs) - win2.phihat(rs))))
        # (iii) direct quadrature of int phi(u) e^{-iru} du
        u = np.linspace(0.0, L / 2, 2000001)
        phi = np.where(u <= win.c, 1.0, rho_B((L / 2 - u) / w))
        direct = np.array([2.0 * np.trapezoid(phi * np.cos(r * u), u)
                           for r in rs])
        dq = float(np.max(np.abs(direct - win.phihat(rs))))
        # (iv) a = L^{-1} int phi^2
        a_num = 2.0 * float(np.trapezoid(phi ** 2, u)) / L
        # (v) full-grid Poisson identity sum_k phihat(tau-tau_k)^2 = a L^2
        k = np.arange(-int(RM * L / TWOPI), int(RM * L / TWOPI) + 1)
        pois = []
        for tt in [0.0, 0.31, 1.7, -0.9]:
            s = np.sum(win.phihat(tt - TWOPI * k / L) ** 2)
            pois.append(abs(s / (win.a * L * L) - 1.0))
        # (vi) Parseval (1/2pi) int phihat^2 = int phi^2 = a L
        rr = np.linspace(-RM, RM, 400001)
        pars = float(np.trapezoid(win.phihat(rr) ** 2, rr)) / TWOPI
        print(f"  L={L:5.2f} w={w:4.2f} ngl={win.ngl}: "
              f"phihat(0)-(L-w)={err0:.2e}  "
              f"GL-doubling={gl:.2e}  vs-quadrature={dq:.2e}")
        print(f"               a={win.a:.9f} (num {a_num:.9f}, "
              f"diff {abs(a_num-win.a):.2e})  Poisson dev={max(pois):.2e}  "
              f"Parseval rel={abs(pars/(win.a*L)-1):.2e}")
        assert err0 < 1e-10 and gl < 1e-11 and dq < 1e-8
        assert abs(a_num - win.a) < 1e-9 and max(pois) < 1e-9
        assert abs(pars / (win.a * L) - 1) < 1e-6

    # (vii) the mathematical guarantee behind the certificate:
    #       M_jj <= 1 for every zero (truncated grid sum <= full grid sum),
    #       whence slack = sum_j (1-M_jj)(3-M_jj) + off-diagonal >= 0.
    r = run_case(101, 20.0, 0.9, "A")
    D0 = list(r["per_D0"])[0]
    md = r["per_D0"][D0]["maxdiag"].max()
    print(f"  max_j M_jj over q=101, lam=0.9  = {md:.9f}   (must be <= 1)")
    assert md <= 1.0 + 1e-12
    print("  ALL SELF-TESTS PASS")
    print()


# ------------------------------------------------------------ presentation
def H(lam):
    return 2.0 - 1.0 / lam - lam / 3.0


def m_lam(lam):
    return 1.0 / lam + lam / 3.0


def ascii_plot(xs, series, width=64, height=18, xlabel="", title=""):
    """series: list of (label, ys, char)."""
    xs = np.asarray(xs, float)
    allys = np.concatenate([np.asarray(y, float) for _, y, _ in series])
    y0, y1 = float(allys.min()), float(allys.max())
    if y1 - y0 < 1e-12:
        y1 = y0 + 1.0
    pad = 0.06 * (y1 - y0)
    y0, y1 = y0 - pad, y1 + pad
    x0, x1 = float(xs.min()), float(xs.max())
    if x1 - x0 < 1e-12:
        x1 = x0 + 1.0
    grid = [[" "] * width for _ in range(height)]
    for label, ys, ch in series:
        for x, y in zip(xs, np.asarray(ys, float)):
            cx = int(round((x - x0) / (x1 - x0) * (width - 1)))
            cy = int(round((y1 - y) / (y1 - y0) * (height - 1)))
            if 0 <= cx < width and 0 <= cy < height:
                grid[cy][cx] = ch
    lines = []
    if title:
        lines.append("  " + title)
    for i, row in enumerate(grid):
        yv = y1 - (y1 - y0) * i / (height - 1)
        lines.append(f"  {yv:8.4f} |" + "".join(row))
    lines.append("  " + " " * 9 + "+" + "-" * width)
    lines.append("  " + " " * 10 + f"{x0:<10.4f}"
                 + " " * max(0, width - 20) + f"{x1:>10.4f}")
    if xlabel:
        lines.append("  " + " " * 10 + xlabel)
    lines.append("  legend: " + ", ".join(f"{ch} = {lab}"
                                          for lab, _, ch in series))
    return "\n".join(lines)


def phi2_hat_factory(L, w, rmax):
    """widehat{phi^2}(Delta) = int phi(u)^2 e^{-i Delta u} du, same shape as
    phihat but with rho_B replaced by rho_B^2."""
    win = Window(L, w, rmax=rmax)
    win.coef = win.wt * win.rho ** 2
    return win


def predict_ratios(L, w, l, rmax=125.0, dmax=120.0, ngrid=120001):
    """Infinite-lattice, constant-density, GUE prediction for the two
    prime-side ratios, with the EXACT finite-L window (ramp included).

    Uses M_{rho rho'} = k(gamma-gamma') EXACTLY, k(D) = phi2hat(D)/(aL)
    (Poisson, full grid; proved in the docstring of run_case's caller).
    Then, with mean density l/2pi and GUE 2-point function
    R_2(x) = 1 - sinc(x)^2 in unfolded x = D l /2pi,
        tr/N        -> k(0) = 1                            (exactly),
        ||A||_F^2/N -> 1 + (l/2pi) int k(D)^2 R_2(D l/2pi) dD.
    In the flat-top limit w -> 0 this is exactly 1/lambda + lambda/3.
    """
    w2 = phi2_hat_factory(L, w, rmax)
    a = w2.a
    D = np.linspace(-dmax, dmax, ngrid)
    k = w2.phihat(D) / (a * L)
    x = D * l / TWOPI
    R2 = 1.0 - np.sinc(x) ** 2
    off = (l / TWOPI) * float(np.trapezoid(k * k * R2, D))
    tot = (l / TWOPI) * float(np.trapezoid(k * k, D))
    return dict(k0=float(w2.phihat(np.array([0.0]))[0] / (a * L)),
                F2=1.0 + off, off=off, kk=tot)


def summarize(res, D0):
    p = res["per_D0"][D0]
    N = p["NI"].mean()
    return dict(
        d=res["d"], l=res["l"], L=res["L"], a=res["a"], w=res["w"],
        X=res["X"], nchi=res["nchi"], D0=D0,
        avgN=N, avgNIp=p["NIp"].mean(),
        ratio_Np=p["NIp"].mean() / N,
        tr_r=p["trA"].mean() / N,
        F2_r=p["F2A"].mean() / N,
        F2d_r=p["F2diag"].mean() / N,
        F2o_r=p["F2off"].mean() / N,
        frac=res["frac"],
        trG_r=res["trG"].mean() / N,
        F2G_r=res["F2G"].mean() / N,
        rhs_e=p["rhs_exact"].mean() / N,
        rhs_a=p["rhs_asym"].mean() / N,
        slack_min=p["slack"].min(),
        slack_mean=p["slack"].mean(),
        viol=int(np.count_nonzero(p["slack"] < -1e-9)),
    )


# ------------------------------------------------------------------- main
HEADLINE = [(101, 20.0, False), (307, 20.0, False),
            (701, 20.0, False), (1009, 20.0, False),
            (151, 40.0, True)]
LAMS = [0.5, 0.7, 0.9, 1.0]


def lam_endgame(q):
    return 1.0 - 1.0 / math.log(math.log(q))


def hdr(s):
    print()
    print("=" * 78)
    print(s)
    print("=" * 78)


TALLY = dict(configs=0, chars=0, viol=0, minslack=float("inf"))


def tally(res):
    for D0, p in res["per_D0"].items():
        TALLY["configs"] += 1
        TALLY["chars"] += len(p["slack"])
        TALLY["viol"] += int(np.count_nonzero(p["slack"] < -1e-9))
        TALLY["minslack"] = min(TALLY["minslack"], float(p["slack"].min()))


def main():
    t00 = time.time()
    selftest()

    # ---------------------------------------------------------- section 1
    hdr("1. THE CERTIFICATE ON REAL ZEROS  (mode A: w = 1, article Sec.3.3)\n"
        "   D_0 = (3lam/8)^2 (1+eps0/4)^2 l^2, eps0 = 1  (Corollary 3.5)\n"
        "   s1 = N(I') exactly (all data zeros simple + on the line);\n"
        "   RHS_exact = 4trA - 2N(I') - ||A||_F^2 ;  slack = s1 - RHS_exact")
    print(f"{'q':>5} {'T':>4} {'lam':>6} {'l':>6} {'L':>6} {'d':>4} {'a':>7} "
          f"{'nchi':>5} {'<N_I>':>7} {'<N_I>/d':>7} {'N(I,)/N':>8} "
          f"{'minslack':>9} {'viol':>5}")
    store = {}
    for (q, T, wide) in HEADLINE:
        zz = load_family(q, wide)
        for lam in LAMS + [lam_endgame(q)]:
            r = run_case(q, T, lam, "A", wide=wide, zz=zz)
            if r is None:
                print(f"{q:>5} {T:>4.0f} {lam:>6.4f}   -- not accessible: "
                      f"L = lam*l < 2w = 2 (window is all ramp)")
                continue
            D0 = list(r["per_D0"])[0]
            s = summarize(r, D0)
            store[(q, T, lam)] = (r, D0, s)
            print(f"{q:>5} {T:>4.0f} {lam:>6.4f} {s['l']:>6.3f} {s['L']:>6.3f} "
                  f"{s['d']:>4} {s['a']:>7.4f} {s['nchi']:>5} "
                  f"{s['avgN']:>7.2f} {s['avgN']/s['d']:>7.3f} "
                  f"{s['ratio_Np']:>8.3f} "
                  f"{s['slack_min']:>9.3f} {s['viol']:>5}")

    # ---------------------------------------------------------- section 2
    hdr("2. THE FAMILY AVERAGES vs THE THEOREM   (mode A, article D_0)\n"
        "   RHS_asym = 4trA - 2N(I) - ||A||_F^2   (the assembly's limit form)\n"
        "   RHS_exact = 4trA - 2N(I') - ||A||_F^2 (the literal certificate)")
    print(f"{'q':>5} {'lam':>6} {'D_0':>6} {'trA/N':>7} {'F2/N':>7} "
          f"{'m(lam)':>7} {'F2pred':>7} {'RHSa/N':>8} {'H(lam)':>8} "
          f"{'gap':>7} {'RHSe/N':>8} {'2/3':>6}")
    for (q, T, wide) in HEADLINE:
        for lam in LAMS + [lam_endgame(q)]:
            key = (q, T, lam)
            if key not in store:
                continue
            r, D0, s = store[key]
            p = predict_ratios(s["L"], s["w"], s["l"])
            print(f"{q:>5} {lam:>6.4f} {D0:>6.2f} {s['tr_r']:>7.4f} "
                  f"{s['F2_r']:>7.4f} {m_lam(lam):>7.4f} {p['F2']:>7.4f} "
                  f"{s['rhs_a']:>8.4f} {H(lam):>8.4f} "
                  f"{s['rhs_a']-H(lam):>7.4f} {s['rhs_e']:>8.4f} "
                  f"{2/3:>6.4f}")

    # --------------------------------------------------------- section 2b
    hdr("2b. WHERE THE DEVIATIONS COME FROM -- the two prime-side lemmas\n"
        "   TRACE (Lemma 4.1): tr Ghat = archimedean + family-averaged prime\n"
        "     tr_arch = int S(tau) mu_kappa(tau) dtau, exactly computed;\n"
        "     prime residual = <tr Ghat>_meas - tr_arch  (Step 3 bounds it by\n"
        "     O(sqrt(X)/q + q^{-1/2}) * N).  'frac' = LT/2pi - d is the\n"
        "     lattice-truncation phase: the top (1+frac) grid spacings of\n"
        "     (T,2T] carry no lattice point, which is the whole archimedean\n"
        "     deficit at these d.\n"
        "   SECOND MOMENT (Lemma 4.3): ||A||_F^2 = diagonal(rho=rho') +\n"
        "     off-diagonal; off/N -> m(lam)-1 and the GUE+exact-window value\n"
        "     is predicted analytically ('offpred').")
    print(f"{'q':>5} {'lam':>6} {'frac':>5} {'trG':>7} {'tr_arch':>8} "
          f"{'prime':>8} {'prime/N':>9} {'bound':>8} | "
          f"{'N_meas':>7} {'N_theo':>7} | {'F2d/N':>6} {'F2o/N':>6} "
          f"{'offpred':>7} {'meas/pred':>9}")
    for (q, T, wide) in HEADLINE:
        for lam in LAMS:
            key = (q, T, lam)
            if key not in store:
                continue
            r, D0, s = store[key]
            kap0, Nth0, _ = trace_archimedean(r["win"], r["tau"], T, q, 0)
            kap1, Nth1, _ = trace_archimedean(r["win"], r["tau"], T, q, 1)
            tra = 0.5 * (kap0 + kap1)
            Nth = 0.5 * (Nth0 + Nth1)
            trm = r["trG"].mean()
            p = predict_ratios(s["L"], s["w"], s["l"])
            bound = math.sqrt(s["X"]) / q + q ** -0.5
            print(f"{q:>5} {lam:>6.2f} {s['frac']:>5.3f} {trm:>7.3f} "
                  f"{tra:>8.3f} {trm-tra:>8.4f} {(trm-tra)/s['avgN']:>9.5f} "
                  f"{bound:>8.4f} | {s['avgN']:>7.3f} {Nth:>7.3f} | "
                  f"{s['F2d_r']:>6.4f} {s['F2o_r']:>6.4f} {p['off']:>7.4f} "
                  f"{s['F2o_r']/p['off']:>9.4f}")

    # --------------------------------------------------------- section 2c
    hdr("2c. THE LATTICE-TRUNCATION PHASE.  d = floor(LT/2pi) leaves the top\n"
        "   (1+frac) grid spacings of (T,2T] without a lattice point.  Sweep\n"
        "   T at fixed q, lam: every finite-size deficit tracks frac, and the\n"
        "   amplitude is the predicted (1+frac)*h/T = (1+frac)*2pi/(L T).")
    print(f"  {'T':>5} {'d':>4} {'frac':>6} {'(1+frac)h/T':>12} "
          f"{'1-trA/N':>9} {'1-F2d/N':>9} {'F2o/offpred':>12}")
    for TT in np.arange(18.0, 22.01, 0.25):
        r = run_case(307, float(TT), 0.9, "A")
        D0 = list(r["per_D0"])[0]
        s = summarize(r, D0)
        p = predict_ratios(s["L"], s["w"], s["l"])
        h = TWOPI / s["L"]
        print(f"  {TT:>5.2f} {s['d']:>4} {s['frac']:>6.3f} "
              f"{(1+s['frac'])*h/TT:>12.4f} {1-s['tr_r']:>9.4f} "
              f"{1-s['F2d_r']:>9.4f} {s['F2o_r']/p['off']:>12.4f}")

    # ---------------------------------------------------------- section 3
    hdr("3. D_0 SENSITIVITY  (the certificate is exact for EVERY D_0 >= 0;\n"
        "   the article's D_0 ~ l^2 is only there to make Ghat = Ahat + tiny)")
    for (q, T, wide, lam) in [(1009, 20.0, False, 0.9), (1009, 20.0, False, 0.7),
                              (151, 40.0, True, 0.9)]:
        l = math.log(q * T / TWOPI)
        gmax = GAMMA_MAX_WIDE if wide else GAMMA_MAX_DEFAULT
        D0s = sorted(set([0.0, 1.0, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 20.0,
                          round(D0_article(lam, l), 4)]))
        r = run_case(q, T, lam, "A", D0_list=D0s, wide=wide)
        print(f"\n  q={q}, T={T:.0f}, lam={lam}, l={l:.3f}, "
              f"article D_0={D0_article(lam,l):.3f}, "
              f"tail decay e^(-4/3 sqrt(D_0))")
        print(f"  {'D_0':>7} {'N(I,)/N':>8} {'trA/N':>7} {'F2/N':>7} "
              f"{'RHSe/N':>8} {'RHSa/N':>8} {'minslack':>9} {'viol':>5} "
              f"{'trA/trG':>8}")
        for D0 in sorted(r["per_D0"]):
            s = summarize(r, D0)
            tg = r["trG"].mean()
            print(f"  {D0:>7.3f} {s['ratio_Np']:>8.3f} {s['tr_r']:>7.4f} "
                  f"{s['F2_r']:>7.4f} {s['rhs_e']:>8.4f} {s['rhs_a']:>8.4f} "
                  f"{s['slack_min']:>9.3f} {s['viol']:>5} "
                  f"{r['per_D0'][D0]['trA'].mean()/tg:>8.6f}")

    # ---------------------------------------------------------- section 4
    hdr("4. THE RAMP-WIDTH AMBIGUITY (N3):  mode A (w = 1, the article) vs\n"
        "   mode B (w = 0.1 L, the source paper's Sec.8 proportional taper)")
    print(f"{'q':>5} {'lam':>5} {'mode':>5} {'w':>6} {'2w/L':>6} {'a':>7} "
          f"{'trA/N':>7} {'F2/N':>7} {'F2pred':>7} {'m(lam)':>7} "
          f"{'RHSa/N':>8} {'H(lam)':>8}")
    for (q, T, wide) in HEADLINE:
        for lam in [0.7, 0.9]:
            for mode in ("A", "B"):
                r = run_case(q, T, lam, mode, wide=wide)
                if r is None:
                    continue
                D0 = list(r["per_D0"])[0]
                s = summarize(r, D0)
                p = predict_ratios(s["L"], s["w"], s["l"])
                print(f"{q:>5} {lam:>5.2f} {mode:>5} {s['w']:>6.3f} "
                      f"{2*s['w']/s['L']:>6.3f} {s['a']:>7.4f} "
                      f"{s['tr_r']:>7.4f} {s['F2_r']:>7.4f} {p['F2']:>7.4f} "
                      f"{m_lam(lam):>7.4f} {s['rhs_a']:>8.4f} {H(lam):>8.4f}")

    # ---------------------------------------------------------- section 5
    hdr("5. CONVERGENCE IN q  (T = 20 fixed, mode A, article D_0)\n"
        "   the asymptotic parameter is L = lam*l = lam*log(qT/2pi) -> oo;\n"
        "   the leading finite-size correction is the ramp, O(w/L)")
    conv = {}
    for lam in (0.7, 0.9):
        rows = []
        for q in available_q():
            try:
                r = run_case(q, 20.0, lam, "A")
            except AssertionError:
                continue
            if r is None:
                continue
            D0 = list(r["per_D0"])[0]
            s = summarize(r, D0)
            p = predict_ratios(s["L"], s["w"], s["l"])
            rows.append((q, s, p))
        conv[lam] = rows
        print(f"\n  lambda = {lam},  m(lam) = {m_lam(lam):.4f}, "
              f"H(lam) = {H(lam):.4f}")
        print(f"  {'q':>5} {'l':>6} {'L':>6} {'1/L':>6} {'d':>4} {'frac':>5} "
              f"{'<N>':>6} "
              f"{'trA/N':>7} {'1-trA/N':>8} {'F2o/N':>7} {'offpred':>8} "
              f"{'o/pred':>7} {'F2/N-m':>8} "
              f"{'F2pred-m':>9} {'RHSa/N':>8} {'-H':>8}")
        for (q, s, p) in rows:
            if q in (29, 43, 61, 89, 101, 137, 181, 227, 271, 307, 503,
                     701, 1009):
                print(f"  {q:>5} {s['l']:>6.3f} {s['L']:>6.3f} "
                      f"{1/s['L']:>6.4f} {s['d']:>4} {s['frac']:>5.3f} "
                      f"{s['avgN']:>6.2f} "
                      f"{s['tr_r']:>7.4f} {1-s['tr_r']:>8.5f} "
                      f"{s['F2o_r']:>7.4f} {p['off']:>8.4f} "
                      f"{s['F2o_r']/p['off']:>7.4f} "
                      f"{s['F2_r']-m_lam(lam):>8.4f} "
                      f"{p['F2']-m_lam(lam):>9.4f} "
                      f"{s['rhs_a']:>8.4f} {s['rhs_a']-H(lam):>8.4f}")
        xs = np.array([1.0 / s["L"] for _, s, _ in rows])
        e_tr = np.array([1 - s["tr_r"] for _, s, _ in rows])
        e_f2 = np.array([s["F2_r"] - m_lam(lam) for _, s, _ in rows])
        e_pr = np.array([p["F2"] - m_lam(lam) for _, _, p in rows])
        e_rs = np.array([s["rhs_a"] - H(lam) for _, s, _ in rows])
        print()
        print(ascii_plot(xs, [("F2/N - m(lam)  [measured]", e_f2, "o"),
                              ("F2pred - m(lam) [finite-window GUE]", e_pr, "."),
                              ("RHSasym/N - H(lam)", e_rs, "x")],
                         xlabel="1/L", title=f"lambda = {lam}: deviations "
                                             f"vs 1/L (o(1) test)"))
        print()
        print(ascii_plot(xs, [("1 - trA/N (trace deficit)", e_tr, "o")],
                         xlabel="1/L",
                         title=f"lambda = {lam}: trace deficit vs 1/L"))
        # linear fits through the origin in 1/L
        for name, y in (("1-trA/N", e_tr), ("F2/N-m", e_f2),
                        ("F2pred-m", e_pr), ("RHSa/N-H", e_rs)):
            slope = float(np.sum(xs * y) / np.sum(xs * xs))
            resid = float(np.sqrt(np.mean((y - slope * xs) ** 2)))
            # and a free two-parameter fit y = A + B/L
            Amat = np.vstack([np.ones_like(xs), xs]).T
            coef, *_ = np.linalg.lstsq(Amat, y, rcond=None)
            print(f"  fit {name:>10}:  y = {slope:+.4f}/L   (rms {resid:.5f})"
                  f"   |  free: y = {coef[0]:+.5f} {coef[1]:+.4f}/L")
        ratio = np.array([s["F2o_r"] / p["off"] for _, s, p in rows])
        print(f"  off-diagonal measured/GUE-with-exact-window: "
              f"mean {ratio.mean():.4f}, sd {ratio.std():.4f}, "
              f"last 4 q: {np.round(ratio[-4:], 4).tolist()}   "
              f"(fejer_check.py reported 0.82 for the pooled family)")

    # --------------------------------------------------------- section 5b
    hdr("5b. THE BEST CERTIFICATE VALUE THE DATA SUPPORTS.  D_0 = 0 (legal:\n"
        "   the certificate is exact for every D_0) and lambda free.  NOTE\n"
        "   lambda > 1 is OUTSIDE Theorem 1.1's hypotheses -- the certificate\n"
        "   itself still holds (it is pure inertia), but Lemmas 4.1/4.3 that\n"
        "   evaluate tr and ||.||_F^2 are unavailable there, so those rows\n"
        "   are a zero-side measurement only, not a proof route.")
    print(f"  {'q':>5} {'lam':>5} {'d':>4} {'trA/N':>7} {'F2/N':>7} "
          f"{'RHS/N':>8} {'H(lam)':>8} {'note':>14}")
    for q in (101, 307, 701, 1009):
        zz = load_family(q)
        for lam in (0.8, 0.9, 0.95, 1.0, 1.1, 1.2):
            r = run_case(q, 20.0, lam, "A", D0_list=[0.0], zz=zz)
            if r is None:
                continue
            s = summarize(r, 0.0)
            note = "" if lam < 1.0 else ("lam = 1 endpoint" if lam == 1.0
                                         else "OUTSIDE Thm 1.1")
            print(f"  {q:>5} {lam:>5.2f} {s['d']:>4} {s['tr_r']:>7.4f} "
                  f"{s['F2_r']:>7.4f} {s['rhs_a']:>8.4f} {H(lam):>8.4f} "
                  f"{note:>14}")

    hdr("6. VERDICT")
    print(f"  certificate instances evaluated : "
          f"{TALLY['configs']} (q, T, lambda, ramp mode, D_0) configurations")
    print(f"  character-level tests           : {TALLY['chars']}")
    print(f"  VIOLATIONS of "
          f"s1 >= 4trA - 2N(I') - ||A||_F^2  : {TALLY['viol']}")
    print(f"  smallest slack seen (any config): {TALLY['minslack']:.4f}")

    hdr(f"DONE in {time.time()-t00:.1f}s")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "selftest":
        selftest()
    else:
        main()
