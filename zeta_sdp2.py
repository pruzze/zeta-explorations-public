"""
Track A v2: R[r] = rhat(0) + int_{-1}^{1}|a| rhat  minimized over
piecewise linear even rhat with r(0)=1, rhat<=0 outside [-1,1],
and positivity: (i) r(x)>=0 on R  (RH regime),
                (ii) also Re r(x+i d)>=0 for 0<=d<=d1  (unconditional regime).
Reference: Fejer gives R=4/3. CGdL20 (SDP, RH): R=1.3208. MT value: 1.3275.
"""
import numpy as np
from scipy.optimize import linprog

def solve_R(A_max, deltas, knot=0.02, XMAX=60.0, NX=2401):
    knots = np.round(np.arange(0.0, A_max + knot / 2, knot), 10)
    nk = len(knots)
    # fine quadrature grid on [0, A]
    fine = np.linspace(0, A_max, 12 * (nk - 1) + 1)
    dfa = fine[1] - fine[0]
    # hat basis on the fine grid: B[k, j] = hat_k(fine_j)
    B = np.maximum(0.0, 1 - np.abs(fine[None, :] - knots[:, None]) / knot)
    wf = np.full(len(fine), dfa); wf[0] = wf[-1] = dfa / 2
    wfull = 2 * wf; wfull[0] = dfa                # int over R by evenness

    int_full = B @ wfull                          # int_R hat_k
    in1 = fine <= 1.0 + 1e-12
    int_abs1 = B @ (np.abs(fine) * wfull * in1)   # int_{-1}^{1} |a| hat_k

    c = int_abs1.copy()
    c[0] += 1.0                                   # + rhat(0) = t_0

    A_eq = int_full[None, :]; b_eq = np.array([1.0])

    xg = np.linspace(0, XMAX, NX)
    rows = []
    for d in deltas:
        kernel = np.cos(2 * np.pi * np.outer(xg, fine)) \
                 * np.cosh(2 * np.pi * fine * d)[None, :] * wfull[None, :]
        rows.append(-(kernel @ B.T))              # -Re r(x+id) <= 0
    A_ub = np.vstack(rows); b_ub = np.zeros(A_ub.shape[0])

    bounds = [(None, None) if knots[k] < 1.0 else (None, 0.0) for k in range(nk)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
                  bounds=bounds, method="highs")
    return (res.fun, res) if res.success else (np.nan, res)

print("R values (Fejer 4/3 = 1.33333, CGdL20 on RH: 1.3208)")
print()
print("--- (i) real positivity (RH regime) ---")
for A in [1.0, 1.1, 1.2, 1.5, 2.0, 3.0]:
    R, res = solve_R(A, [0.0])
    tag = "" if np.isfinite(R) else f"  [{res.message}]"
    print(f"  A = {A:.1f}:  R = {R:.5f}   simple >= {2-R:.5f}{tag}")

print()
print("--- (ii) + strip positivity d <= d1 (unconditional regime) ---")
for A in [1.1, 1.2, 1.5]:
    for d1 in [0.1, 0.25, 0.5, 1.0]:
        R, res = solve_R(A, np.linspace(0, d1, 6))
        tag = "" if np.isfinite(R) else f"  [{res.message}]"
        print(f"  A = {A:.1f}, d1 = {d1:4.2f}:  R = {R:.5f}   simple >= {2-R:.5f}{tag}")
