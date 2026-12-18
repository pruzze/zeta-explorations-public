"""
ff_tail.py -- The certificate tail against REAL zeros of F_q[t] L-functions.

Two experiments (results feed FF-WALL.md sections 4c and 4d):

(1) BLIND vs TRUE tail.  Take actual L-polynomials (q = 3, d = 10, odd
    primitive characters: all d-1 = 9 inverse roots on |alpha| = sqrt(q),
    verified in ff_lfunc).  Window: trapezoid coefficients on degrees 1..N
    (ramp width w', plateau at 1), the FF analogue of the article's window
    class.  For the window arc centered at tau = 0 and a margin D0, compare

      true_tail(D0)  = sum over zeros with |theta_j| >= D0 of |W(e^{i theta_j})|^2
                       [what the tail actually is, given Weil]
      blind_tail(D0) = same sum with each zero charged
                       sup_{|y| <= 1/2} |W(q^y e^{i theta_j})|^2
                       [what the architecture must budget while premise (2)
                        -- the blind strip -- is in force: the zero's radius
                        q^{-sigma} is unknown, sigma in [0,1]]

    normalized by main = |W(1)|^2 = (sum w_n)^2 (the kernel's peak value).
    The ratio blind/true per zero is the price of premise (2).

(2) WEIL-INFORMED ARC COUNTING (premise (2) dropped).  With all zeros known
    to sit on the circle, the explicit formula turns prime sums of degree
    <= N into power sums P_n = sum_j e^{i n theta_j} = -q^{-n/2} c_n(chi),
    and a Fejer-smoothed arc indicator of bandwidth N counts zeros in an arc
    with error O(d/N).  This is the certificate architecture WORKING over
    F_q[t] once the strip charge is capped by RH-as-input.  The c_n are
    obtained from the L-coefficients by Newton's identities -- an algebraic
    identity independently verified against literal prime-power enumeration
    in ff_lfunc.py (PASS at 1e-14).
"""

import numpy as np, math, json, sys, random
import ff_lfunc as ff

TWO_PI = 2 * math.pi


def trapezoid_window(N, wp):
    w = np.ones(N + 1)          # index n = 0..N ; w[0] unused (set 0)
    w[0] = 0.0
    for i in range(1, wp + 1):
        w[i] = i / (wp + 1)
        w[N + 1 - i] = i / (wp + 1)
    return w[1:]                # w_n for n = 1..N


def Wval(w, z):
    """W(z) = sum_{n=1}^N w_n z^n, Horner."""
    acc = 0.0 + 0.0j
    for c in w[::-1]:
        acc = acc * z + c
    return acc * z


def experiment_blind_vs_true(log, q=3, d=10, N=24, wp=2, nchars=8, seed=5):
    log(f"\n== (1) blind vs true tail:  q={q}, d={d}, N={N}, w'={wp}, "
        f"L = N log q = {N*math.log(q):.1f} ==")
    P = ff.find_irreducible(q, d, seed=11)
    M = q ** d - 1
    g = ff.find_generator(q, P, seed=12)
    tbl = ff.dlog_table(g, P, q)
    dlogs = ff.dlogs_by_degree(q, P, tbl, d - 1)
    rng = random.Random(seed)
    achars = []
    while len(achars) < nchars:
        a = rng.randrange(1, M)
        if a % (q - 1) != 0:      # odd characters only: all zeros on circle
            achars.append(a)

    w = trapezoid_window(N, wp)
    main = float(np.sum(w)) ** 2
    ygrid = np.linspace(-0.5, 0.5, 41)
    log(f"   window: trapezoid, plateau {N - 2*wp} cells; main = |W(1)|^2 = "
        f"{main:.1f}; resolution cell 2pi/N = {TWO_PI/N:.3f} rad")
    log(f"   {'D0':>6} {'D0/cell':>8} {'true/main':>12} {'blind/main':>12} "
        f"{'blind/true':>11}  (max over {nchars} odd characters)")

    all_angles = []
    for a in achars:
        A = ff.lpoly(a, M, dlogs, d)
        al = ff.inverse_roots(A)
        # Weil guarantees |al| = sqrt(q); angles are exact zero positions
        all_angles.append(np.sort(np.angle(al)))
    rows = []
    for k in (1, 2, 3, 4, 6, 8, 10, 12):
        D0 = k * TWO_PI / N
        if D0 >= math.pi:
            break
        worst_true = worst_blind = worst_ratio = 0.0
        for th in all_angles:
            sel = np.abs(th) >= D0
            tt = bb = 0.0
            for t in th[sel]:
                zv = abs(Wval(w, np.exp(1j * t))) ** 2
                # bv is literally sup_y |W(q^y e^{i t})|^2 -- the raw blind
                # charge; no envelope factorization is imposed (favorable to
                # the architecture: any (E1)-type envelope only exceeds it).
                bv = max(abs(Wval(w, q ** y * np.exp(1j * t))) ** 2
                         for y in ygrid)
                tt += zv
                bb += bv
            worst_true = max(worst_true, tt)
            worst_blind = max(worst_blind, bb)
            if tt > 0:
                worst_ratio = max(worst_ratio, bb / tt)
        rows.append(dict(D0=D0, k=k, true_over_main=worst_true / main,
                         blind_over_main=worst_blind / main,
                         blind_over_true=worst_ratio))
        log(f"   {D0:>6.3f} {k:>8} {worst_true/main:>12.3e} "
            f"{worst_blind/main:>12.3e} {worst_ratio:>11.3e}")
    log(f"   [q^N = {q**N:.3e}: the blind strip charge; the architecture "
        f"must budget it as long as premise (2) is in force]")
    return rows


def experiment_weil_informed_count(log, q=3, d=8, nchars=6, seed=7):
    log(f"\n== (2) Weil-informed arc counting (premise (2) dropped): "
        f"q={q}, d={d} ==")
    P = ff.find_irreducible(q, d, seed=21)
    M = q ** d - 1
    g = ff.find_generator(q, P, seed=22)
    tbl = ff.dlog_table(g, P, q)
    dlogs = ff.dlogs_by_degree(q, P, tbl, d - 1)
    rng = random.Random(seed)
    achars = []
    while len(achars) < nchars:
        a = rng.randrange(1, M)
        if a % (q - 1) != 0:
            achars.append(a)
    arcs = [(-math.pi / 4, math.pi / 4), (0.3, 1.7), (-2.0, -0.5),
            (1.0, 1.4)]
    log("   count* = (d-1)|I|/2pi + sum_{1<=n<=N} Fejer(n) 2 Re[hat1_I(n) P_n],")
    log("   P_n = -q^{-n/2} c_n(chi)  (prime sums; identity verified in ff_lfunc)")
    log(f"   {'N':>4} {'max |count* - exact|':>22}  (over {nchars} odd chars x "
        f"{len(arcs)} arcs)")
    out = []
    for N in (8, 16, 32, 64):
        worst = 0.0
        for a in achars:
            A = ff.lpoly(a, M, dlogs, d)
            al = ff.inverse_roots(A)
            th = np.angle(al)
            pn = ff.newton_prime_sums(A, N)      # p_n = sum alpha^n = -c_n
            Pn = np.array([pn[n - 1] / q ** (n / 2) for n in range(1, N + 1)])
            # sanity: P_n should equal sum_j e^{in theta_j} (Weil)
            Pn_check = np.array([np.sum(np.exp(1j * n * th))
                                 for n in range(1, N + 1)])
            assert np.max(np.abs(Pn - Pn_check)) < 1e-8
            for (aa, bb) in arcs:
                exact = int(np.sum((th >= aa) & (th <= bb)))
                cnt = (d - 1) * (bb - aa) / TWO_PI
                for n in range(1, N + 1):
                    hat1 = (np.exp(-1j * n * aa) - np.exp(-1j * n * bb)) \
                           / (TWO_PI * 1j * n)
                    fej = 1 - n / (N + 1)
                    cnt += 2 * (hat1 * Pn[n - 1]).real * fej
                worst = max(worst, abs(cnt - exact))
        log(f"   {N:>4} {worst:>22.3f}")
        out.append(dict(N=N, worst_err=worst))
    log("   [bandwidth N a small multiple of d suffices to localize zero"
        " counts in arcs -- the architecture works once the strip is capped]")
    return out


def main():
    logf = open(sys.path[0] + "/ff_tail.log", "w")
    def log(s):
        print(s); logf.write(s + "\n"); logf.flush()
    log("ff_tail: certificate tail vs real zeros; Weil-informed counting")
    r1 = experiment_blind_vs_true(log)
    r1b = experiment_blind_vs_true(log, q=3, d=10, N=24, wp=8)
    r2 = experiment_weil_informed_count(log)
    with open(sys.path[0] + "/results_tail.json", "w") as f:
        json.dump(dict(blind_vs_true_wp2=r1, blind_vs_true_wp8=r1b,
                       weil_informed=r2), f, indent=1)
    log("\ndone.")


if __name__ == "__main__":
    main()
