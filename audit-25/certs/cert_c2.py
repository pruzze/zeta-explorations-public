"""Certificate C2 for the Zeta session, rigorous ball arithmetic (Arb via python-flint 0.9.0).

For kappa in {0, 1}, alpha = 1/4 + kappa/2, tau real with |tau| >= 1:
    F(tau) = (tau^2 / 2 pi) |Re psi(alpha + i tau/2) - log(|tau|/2)|.
Claim: sup F <= 0.02981 (attained near tau = 1, kappa = 0). F is even in tau, so tau >= 1 suffices.

Compact part tau in [1, TAU0]: adaptive bisection; on each subinterval F is enclosed by evaluating acb.digamma on
the complex ball alpha + i*[a, b]/2 (Arb functions enclose the range over the input ball). A piece is accepted
when the enclosure's upper end is <= 0.02981.

Tail tau >= TAU0. Binet (DLMF 5.9.13): for Re z > 0,
    psi(z) = log z - 1/(2z) - int_0^inf phi(t) e^{-zt} dt,   phi(t) = 1/(e^t - 1) - 1/t + 1/2.
phi(0) = 0, phi'(0) = 1/12, phi''(0) = 0 (phi(t) = sum_k B_{2k} t^{2k-1}/(2k)!); phi is bounded (it tends to 1/2)
and its derivatives tend to 0 at infinity, while |e^{-zt}| = e^{-alpha t}, so the boundary terms at infinity vanish
and three integrations by parts give
    int_0^inf phi e^{-zt} dt = 1/(12 z^2) + z^{-3} int_0^inf phi'''(t) e^{-zt} dt,
and the last term is bounded by M3 / |z|^3 with M3 = int_0^inf |phi'''(t)| dt (|e^{-zt}| <= 1).
With z = alpha + i tau/2, s = 1/tau, |z| >= tau/2:
    tau^2 (Re psi(z) - log(tau/2)) = Q(s) + R,   |R| <= 8 M3 s,
    Q(s) = log(1 + 4 alpha^2 s^2)/(2 s^2) - 2 alpha/(1 + 4 alpha^2 s^2) - (4 alpha^2 s^2 - 1)/(3 (1 + 4 alpha^2 s^2)^2),
where log(1+x)/(2s^2) with x = 4 alpha^2 s^2 lies in [2 alpha^2 - 4 alpha^4 s^2, 2 alpha^2] (x - x^2/2 <= log(1+x) <= x).
So F <= (|Q(s)| + 8 M3 s) / (2 pi) for s in (0, 1/TAU0], enclosed with interval arithmetic in s.

M3 is bounded above by a Riemann upper sum of |phi'''| over subintervals (ball evaluation): the Bernoulli series on
[0, 1] (with an explicit truncation bound), the closed form phi''' = -q(q^2+4q+1)/(q-1)^4 + 6/t^4, q = e^t, on
[1, T], and int_T^inf |phi'''| <= 2/T^3 + 2 e^{-T} (|(1/(e^t-1))'''| = sum k^3 e^{-kt}).
"""
import time
from flint import arb, acb, ctx, fmpq

ctx.prec = 128
t0 = time.time()
log = lambda s: print(f"[{time.time()-t0:6.1f}s] {s}", flush=True)
PI = arb.pi()
BOUND = arb("0.02981")
TAU0 = 20


def F_ball(alpha, a, b):
    T = arb.union(arb(a), arb(b))
    z = acb(alpha, T / 2)
    D = z.digamma().real - (T / 2).log()
    return T ** 2 / (2 * PI) * abs(D)


# ---------- M3 ----------
NB = 40
bern = {k: arb(fmpq.bernoulli(2 * k)) for k in range(2, NB + 1)}
fact = {}
f = arb(1)
for n in range(1, 2 * NB + 1):
    f *= n; fact[n] = f
series_tail = sum((4 * arb(2 * k) ** 3 / (2 * PI) ** (2 * k) for k in range(NB + 1, NB + 60)), arb(0)) * 2


def phi3_series(T):  # T inside [0, 1]
    s = arb(0)
    for k in range(2, NB + 1):
        s += bern[k] * (2 * k - 1) * (2 * k - 2) * (2 * k - 3) * T ** (2 * k - 4) / fact[2 * k]
    return s + arb(0, series_tail.upper())


def phi3_closed(T):  # T inside [1, inf)
    q = T.exp()
    return -q * (q * q + 4 * q + 1) / (q - 1) ** 4 + 6 / T ** 4


M3 = arb(0)
n0 = 2000
for k in range(n0):
    a, b = arb(k) / n0, arb(k + 1) / n0
    M3 += (b - a) * abs(phi3_series(arb.union(a, b))).upper()
Tmax, step = 40, arb(1) / 200
x = arb(1)
while bool(x < Tmax):
    M3 += step * abs(phi3_closed(arb.union(x, x + step))).upper()
    x += step
M3 += 2 / arb(Tmax) ** 3 + 2 * arb(-Tmax).exp()
M3 = M3.upper()
log(f"M3 = int |phi'''| <= {M3.str(10)}")
# sanity: series and closed form agree at t = 1
log(f"phi'''(1): series {phi3_series(arb(1)).str(15, radius=True)}, closed {phi3_closed(arb(1)).str(15, radius=True)}")

results = {}
for kappa in (0, 1):
    alpha = arb(1) / 4 + arb(kappa) / 2
    # compact part
    stack = [(arb(1), arb(TAU0))]
    pieces = 0; worst_upper = arb(0); best_lower = arb(0); best_at = None
    while stack:
        a, b = stack.pop()
        v = F_ball(alpha, a, b)
        if bool(v.upper() <= BOUND) and bool((b - a) < 1):
            pieces += 1
            worst_upper = arb.max(worst_upper, v.upper())
            continue
        if bool((b - a) < arb(2) ** -40):
            raise SystemExit(f"cannot certify near tau = {a.str(15)} (kappa {kappa}): enclosure {v.str(10, radius=True)}")
        m = (a + b) / 2
        stack += [(m, b), (a, m)]
    # point values at tau = 1 for reporting
    p1 = F_ball(alpha, arb(1), arb(1))
    # tail
    s0 = arb(1) / TAU0
    tail_upper = arb(0); ns = 400
    for k in range(ns):
        S = arb.union(s0 * k / ns, s0 * (k + 1) / ns)
        x = 4 * alpha ** 2 * S ** 2
        Lt = arb.union(2 * alpha ** 2 - 4 * alpha ** 4 * S ** 2, 2 * alpha ** 2)
        Q = Lt - 2 * alpha / (1 + x) - (x - 1) / (3 * (1 + x) ** 2)
        tail_upper = arb.max(tail_upper, ((abs(Q) + 8 * M3 * S) / (2 * PI)).upper())
    results[kappa] = (worst_upper, p1, tail_upper, pieces)
    log(f"kappa = {kappa}: compact [1, {TAU0}] in {pieces} pieces, max upper bound {worst_upper.str(10)}; "
        f"F(1) = {p1.str(15, radius=True)}; tail tau >= {TAU0}: F <= {tail_upper.str(10)}")

# sanity check of the tail formula against digamma at tau = 40 and 200
for kappa in (0, 1):
    alpha = arb(1) / 4 + arb(kappa) / 2
    for tau in (40, 200):
        tau = arb(tau); s = 1 / tau; x = 4 * alpha ** 2 * s ** 2
        Q = (1 + x).log() / (2 * s ** 2) - 2 * alpha / (1 + x) - (x - 1) / (3 * (1 + x) ** 2)
        D = tau ** 2 * (acb(alpha, tau / 2).digamma().real - (tau / 2).log())
        ok = bool(abs(D - Q).upper() <= 8 * M3 / tau)
        log(f"  check kappa {kappa}, tau {int(tau.mid().unique_fmpz())}: tau^2 D = {D.str(12)}, Q = {Q.str(12)}, |diff| <= 8 M3 s: {ok}")

sup_upper = arb.max(arb.max(results[0][0], results[0][2]), arb.max(results[1][0], results[1][2]))
print("C2 RESULT")
for kappa in (0, 1):
    w, p1, tu, n = results[kappa]
    print(f"  kappa={kappa}: sup over [1,{TAU0}] <= {w.str(10)} ({n} pieces); sup over tau >= {TAU0} <= {tu.str(10)}; F(1) = {p1.str(15, radius=True)}")
print(f"  overall sup F <= {sup_upper.str(10)};  claim sup <= 0.02981: {'YES' if bool(sup_upper <= BOUND) else 'NO'}")
log("done")
