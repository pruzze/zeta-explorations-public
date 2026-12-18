"""
ff_budget.py -- The suppression-budget experiment (the crux of FF-WALL.md).

Question.  Over F_q[t] the certificate window is a finite coefficient vector
w = (w_1..w_N), its "transform" the polynomial W(z) = sum w_n z^n restricted
to the unit circle z = e^{i theta} (where Weil's zeros live).  The
number-field wall's lower half rests on the Poisson/log-integral budget for
compactly supported windows.  The finite analogue is JENSEN / subharmonicity
of log|W| on the disk, and it yields (derivation in FF-WALL.md section 3):

  FF budget theorem (candidate).  For any window in the article's class
  (0 <= w_n <= 1, plateau w_n = 1 reaching degree >= N - w', monotone ramps,
  so TV(w) <= 2), the total suppression budget obeys

      integral over the circle of (-log|W(e^{i theta})|)^+ d theta
          <=  B(w') := (p+/p-) * 2 pi (1 + log 2)  +  (2 pi / p-) w' log 2
           =  95.77 + 13.06 w'          [evaluation point z0 = 1/2, p+/p- = 9]

  independent of N.  Suppression at level e^{-S} on a tail set of angular
  measure m therefore forces  m * S <= B(w'):  the achievable suppression
  SATURATES in N, while the blind-strip demand S = L/4 = (N log q)/4 grows
  linearly.  This script MEASURES the truth by linear programming and checks
  it against the cap and against the demand.

Classes:
  A  article class: plateau [w'+1, N-w'] fixed at 1, monotone ramps in [0,1].
  B  relaxed:       0 <= w_n <= 1 free, only w_{N-w'} = 1 pinned (tests how
                    much the plateau/monotonicity structure matters).
  C  leading-coefficient class: w_n in [-1, 1] free, w_N = 1
                    (Jensen-formula bound predicts S <= ((2pi-m)/m) log N,
                    i.e. logarithmic growth in N, still << L/4).

LP formulation: minimize t subject to
  Re(e^{-i phi_k} W(e^{i theta_j})) <= t  for theta_j in the tail grid
  [D0, pi] (one side suffices: w real => |W(-theta)| = |W(theta)|) and
  K = 24 directions phi_k.  Then max|W| <= t / cos(pi/K); we report the
  a-posteriori true max of |W| on a 6000-point fine tail grid.
"""

import numpy as np, json, math, sys, time
from scipy.optimize import linprog

TWO_PI = 2 * math.pi

def budget_cap(wp, cls, N, m):
    """Analytic caps on S = -log(max tail |W|), per class (see memo sec 3)."""
    if cls == "A":
        B = 9 * TWO_PI * (1 + math.log(2)) / TWO_PI * TWO_PI  # = 9*2pi(1+log2)
        # simplify: (p+/p-) * 2pi(1+log2) with z0=1/2 -> 9 * 10.6407 = 95.77
        B = 9 * TWO_PI * (1 + math.log(2))
        B = B / 1  # keep explicit
        B = 9 * (TWO_PI * (1 + math.log(2)))
        return (B + (TWO_PI / (1/3)) * wp * math.log(2)) / m
    if cls == "B":
        # TV can be as large as ~N: log+ |W| <= log N term replaces 2pi(1+log2)
        return (9 * TWO_PI * math.log(max(N, 2)) +
                (TWO_PI / (1/3)) * wp * math.log(2)) / m
    if cls == "C":
        # mean log|W| >= log|w_N| = 0; sup <= N
        return (TWO_PI - m) / m * math.log(max(N, 2))
    raise ValueError(cls)

def solve_lp(N, D0, wp, cls, ngrid=600, K=24):
    thetas = np.linspace(D0, math.pi, ngrid)
    phis = np.arange(K) * TWO_PI / K
    n = np.arange(1, N + 1)
    # constraint rows: sum_n w_n cos(n theta_j - phi_k) - t <= 0
    ang = np.subtract.outer(np.outer(thetas, n), 0)          # (ngrid, N)
    rows = []
    for phi in phis:
        rows.append(np.cos(np.outer(thetas, n) - phi))
    A = np.vstack(rows)                                       # (ngrid*K, N)
    A = np.hstack([A, -np.ones((A.shape[0], 1))])
    b = np.zeros(A.shape[0])
    c = np.zeros(N + 1); c[-1] = 1.0

    bounds = []
    if cls == "A":
        for i in range(1, N + 1):
            if wp + 1 <= i <= N - wp:
                bounds.append((1.0, 1.0))
            else:
                bounds.append((0.0, 1.0))
    elif cls == "B":
        for i in range(1, N + 1):
            if i == N - wp:
                bounds.append((1.0, 1.0))
            else:
                bounds.append((0.0, 1.0))
    elif cls == "C":
        for i in range(1, N + 1):
            if i == N:
                bounds.append((1.0, 1.0))
            else:
                bounds.append((-1.0, 1.0))
    bounds.append((0.0, None))   # t

    A_extra = []
    if cls == "A" and wp >= 2:
        # monotone ramps: w_1 <= ... <= w_{wp} ; w_{N-wp+1} >= ... >= w_N
        for i in range(1, wp):
            r = np.zeros(N + 1); r[i - 1] = 1.0; r[i] = -1.0
            A_extra.append(r)
        for i in range(N - wp + 1, N):
            r = np.zeros(N + 1); r[i] = 1.0; r[i - 1] = -1.0
            A_extra.append(r)
    if A_extra:
        A = np.vstack([A] + [np.array(A_extra)])
        b = np.concatenate([b, np.zeros(len(A_extra))])

    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    assert res.success, res.message
    w = res.x[:N]
    # a-posteriori true max on fine grid
    tf = np.linspace(D0, math.pi, 6000)
    Wv = np.exp(1j * np.outer(tf, n)) @ w
    eps_true = float(np.max(np.abs(Wv)))
    # realized budget integral over the whole circle (for the cap check)
    tg = np.linspace(1e-4, math.pi, 20000)
    Wg = np.exp(1j * np.outer(tg, n)) @ w
    logneg = np.clip(-np.log(np.maximum(np.abs(Wg), 1e-300)), 0, None)
    budget_realized = 2 * float(np.trapz(logneg, tg))   # both sides
    return dict(N=N, D0=float(D0), wp=wp, cls=cls,
                t_lp=float(res.x[-1]), eps_true=eps_true,
                S_star=-math.log(eps_true) if eps_true > 0 else float("inf"),
                m=float(2 * (math.pi - D0)),
                budget_realized=budget_realized)

def main():
    logf = open(sys.path[0] + "/ff_budget.log", "w")
    def log(s):
        print(s); logf.write(s + "\n"); logf.flush()

    log("ff_budget: measured max suppression S* = -log max_{tail}|W| vs")
    log("  Jensen cap  S <= B/m  and blind-strip demand S = L/4 = N log(q)/4")
    log(f"  analytic budget constant B(w') = 9*2pi(1+log2) + 6pi*log2*w'"
        f" = {9*TWO_PI*(1+math.log(2)):.2f} + {6*math.pi*math.log(2):.2f}*w'")
    out = []

    log("\n-- class A (article window class: plateau + monotone ramps), w'=2 --")
    log(f"{'N':>4} {'D0/pi':>6} {'m':>6} {'S*':>8} {'cap B/m':>8} "
        f"{'S*.m':>7} {'L/4 q=2':>8} {'L/4 q=3':>8} {'L/4 q=5':>8} feas(q2,q3,q5)")
    for N in (32, 64, 128, 256):
        for f0 in (0.25, 0.5, 0.75):
            r = solve_lp(N, f0 * math.pi, 2, "A")
            cap = budget_cap(2, "A", N, r["m"])
            dem = {qq: N * math.log(qq) / 4 for qq in (2, 3, 5)}
            feas = ",".join("Y" if r["S_star"] >= dem[qq] else "n"
                            for qq in (2, 3, 5))
            log(f"{N:>4} {f0:>6.2f} {r['m']:>6.3f} {r['S_star']:>8.3f} "
                f"{cap:>8.2f} {r['S_star']*r['m']:>7.2f} "
                f"{dem[2]:>8.2f} {dem[3]:>8.2f} {dem[5]:>8.2f}  {feas}")
            r["cap"] = cap; r["demand"] = dem; out.append(r)

    log("\n-- class A, ramp-width sweep at N=128, D0 = pi/2 --")
    for wp in (1, 2, 4, 8):
        r = solve_lp(128, math.pi / 2, wp, "A")
        cap = budget_cap(wp, "A", 128, r["m"])
        log(f"  w'={wp}: S* = {r['S_star']:.3f}   cap = {cap:.2f}   "
            f"S*.m = {r['S_star']*r['m']:.2f}   realized budget int = "
            f"{r['budget_realized']:.2f}")
        r["cap"] = cap; out.append(r)

    log("\n-- class B (0<=w<=1 free, one pinned cell near top), w'=2 --")
    for N in (32, 64, 128, 256):
        r = solve_lp(N, math.pi / 2, 2, "B")
        cap = budget_cap(2, "B", N, r["m"])
        log(f"  N={N}: S* = {r['S_star']:.3f}   cap = {cap:.2f}   "
            f"S*.m = {r['S_star']*r['m']:.2f}")
        r["cap"] = cap; out.append(r)

    log("\n-- class C (w in [-1,1], leading coefficient w_N = 1), D0 = pi/2 --")
    for N in (32, 64, 128, 256):
        r = solve_lp(N, math.pi / 2, 0, "C")
        cap = budget_cap(0, "C", N, r["m"])
        log(f"  N={N}: S* = {r['S_star']:.3f}   cap ((2pi-m)/m)logN = {cap:.2f}"
            f"   S*/log N = {r['S_star']/math.log(N):.3f}")
        r["cap"] = cap; out.append(r)

    log("\n-- feasibility frontier: largest N with S*(N) >= N log(q)/4, "
        "class A, w'=2, D0 = pi/2 (bisection over the N grid) --")
    frontier = {}
    for qq in (2, 3, 5):
        lastN = None
        for N in (8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384):
            r = solve_lp(N, math.pi / 2, 2, "A", ngrid=400)
            if r["S_star"] >= N * math.log(qq) / 4:
                lastN = N
            out.append(dict(r, frontier_q=qq))
        frontier[qq] = lastN
        log(f"  q={qq}: last feasible N on grid = {lastN}   "
            f"(demand slope log(q)/4 = {math.log(qq)/4:.4f} per unit N)")

    with open(sys.path[0] + "/results_budget.json", "w") as f:
        json.dump(dict(runs=out, frontier=frontier), f, indent=1)
    log("\ndone.")

if __name__ == "__main__":
    main()
