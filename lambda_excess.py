"""
C10: PER-Q EXCESS ANALYSIS — hunting the 1/q pattern in saturation.

Hypothesis (from reading CLLR): at small q the family second moment is
diagonal-dominated and the GUE saturation terms (the singular series)
carry coefficients ~ 1/q. Then the excess in the ratio diagnostic,

    D(q, lam) := R(q, lam)/R(q, 1) - pred(lam)/pred(1),

should fall off like beta/q. We fit D = alpha + beta/q (weighted LS,
weight = N_q, the number of window zeros) per lambda and report alpha,
beta, significance. alpha ~ 0 with beta > 0 supports saturation;
alpha > 0 would mean a genuine (q-independent) break with Montgomery.
"""
import sys, time
import numpy as np
from dirichlet_lambda import zeros_for_family, fro_over_N, pred

LAMS = [1.0, 1.4, 1.73]
Q_SMALL = [29, 37, 43, 53, 61, 71, 79, 89]
Q_CACHED = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
            151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
            211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
            271, 277, 281, 283, 293, 307]

def main():
    qlist = Q_SMALL + Q_CACHED
    if len(sys.argv) > 1:
        qlist = [int(x) for x in sys.argv[1:]]
    t0 = time.time()
    rows = []   # (q, N, R(1.0), R(1.4), R(1.73))
    # Output strings kept in Swedish verbatim: the archived run log
    # (lambda_excess.log) is tracked evidence.
    for q in qlist:
        z = zeros_for_family(q)
        Rs, N = [], 0
        for lam in LAMS:
            r, N = fro_over_N(q, z, lam)
            Rs.append(r)
        rows.append((q, N) + tuple(Rs))
        print(f"q={q:4d}  N={N:5d}  " +
              "  ".join(f"{r:.4f}" for r in Rs) +
              f"   ({time.time()-t0:.0f}s)", flush=True)

    rows = np.array(rows)
    q_arr, N_arr = rows[:, 0], rows[:, 1]
    pr = {lam: pred(lam) / pred(1.0) for lam in LAMS}
    print("\n  fit D(q,lam) = alpha + beta/q   (vikt = N_q)")
    print("  lambda    alpha      s.e.      beta      s.e.    beta/s.e.")
    for i, lam in enumerate(LAMS[1:], start=1):
        D = rows[:, 2 + i] / rows[:, 2] - pr[lam]
        X = np.column_stack([np.ones_like(q_arr), 1.0 / q_arr])
        W = np.diag(N_arr)
        XtWX = X.T @ W @ X
        beta_hat = np.linalg.solve(XtWX, X.T @ W @ D)
        resid = D - X @ beta_hat
        dof = len(D) - 2
        s2 = (resid @ W @ resid) / (np.trace(W) * dof / len(D))
        cov = s2 * np.linalg.inv(XtWX)
        se = np.sqrt(np.diag(cov))
        print(f"  {lam:5.2f}   {beta_hat[0]:+.5f}  {se[0]:.5f}  "
              f"{beta_hat[1]:+.4f}  {se[1]:.4f}   {beta_hat[1]/se[1]:+.1f}")
    # unadjusted control: constant model (beta = 0)
    print("\n  kontroll: viktat medel av D per lambda (konstantmodell)")
    for i, lam in enumerate(LAMS[1:], start=1):
        D = rows[:, 2 + i] / rows[:, 2] - pr[lam]
        m = np.average(D, weights=N_arr)
        s = np.sqrt(np.average((D - m) ** 2, weights=N_arr) / (len(D) - 1))
        print(f"  {lam:5.2f}   medel D = {m:+.5f} +- {s:.5f}")
    np.savez("data/lambda_excess.npz", rows=rows, lams=np.array(LAMS))

if __name__ == "__main__":
    main()
