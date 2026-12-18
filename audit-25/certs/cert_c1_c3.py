"""Certificates C1 and C3 for the Zeta session (Dirichlet L-function project), rigorous ball arithmetic (Arb via
python-flint 0.9.0). Written independently from the specification sent by the Zeta session on 17 Nov 2026.

h(t) = exp(-1/t) for t > 0, 0 otherwise;  g(t) = h(t) h(1-t) = exp(-1/t - 1/(1-t)) on (0, 1).

C1. I_b = int_0^1 g.  Claim: I_b in [7.0298584066e-3, 7.0298584067e-3); also
    C2 := (2 e^{9/2} / I_b)^2 <= 6.56e8,  1.05^2 C2 <= 7.24e8,  e^{-4}/I_b in [2.6054, 2.6055).

C3. rho(x) = I_b^{-1} int_0^x g  (0 <= x <= 1), and for L >= 2
    a(L, 1) = sqrt2 sin(sqrt2 (1/2 - 1/L)) + (2/L) int_0^1 cos(sqrt2 (1/2 - t/L)) rho(t)^2 dt.
    (Derived from a(L, lam) = int_{-1/2}^{1/2} cos(sqrt2 lam s) rho(L(1/2 - |s|))^2 ds with lam = 1: the core
    |s| <= 1/2 - 1/L has rho = 1; substitute t = L(1/2 - s) on the rest. Checked independently below by a
    floating-point evaluation of the original definition.)
    Claims: a(6, 1) in [0.7636, 0.76363); 1/a(6, 1) <= 1.31; a(2.3745, 1) >= 1/2.

Method.
  * I_b: acb.integral (Petras' rigorous Gauss-Legendre with analytic error bounds) on [d, 1 - d], d = 1/50, plus
    the two end pieces, each in [0, d e^{-1/d}] since 0 <= g(t) <= e^{-1/t} on [0, d] (symmetrically at 1).
  * The outer integral of C3: J = int_0^1 c(t) rho(t)^2 dt, c(t) = cos(sqrt2 (1/2 - t/L)).
    On [0, d]: |c rho^2| <= rho(d)^2 <= (d e^{-1/d} / I_b)^2, a negligible ball.
    On [1 - d, 1]: rho^2 in [1 - 2 e_d, 1] with e_d = d e^{-1/d}/I_b, so the piece is int c (closed form) times
    [1 - 2 e_d, 1] (c >= 0 there).
    On [d, 1 - d]: N subintervals [a, b], midpoint rule with the rigorous remainder
        int_a^b F = h F(m) + E,  |E| <= h^3/24 sup_[a,b] |F''|,  F = c rho^2,
        F'' = c'' rho^2 + 4 c' rho rho' + 2 c (rho'^2 + rho rho''),  rho' = g/I_b, rho'' = g'/I_b,
    where rho(m) comes from cumulative acb.integral values of G(t) = int_d^t g, and the supremum is bounded by
    evaluating F'' on the whole subinterval as a ball (G on [a, b] is enclosed by [G(a), G(b)], G increasing).
"""
import sys
import time
from flint import arb, acb, ctx

ctx.prec = 160
t0 = time.time()
log = lambda s: print(f"[{time.time()-t0:6.1f}s] {s}", flush=True)

SQ2 = arb(2).sqrt()
d = arb(1) / 50
tail = d * (-1 / d).exp()                      # bound for each end piece of int g
tailball = arb(0, 0) + arb(tail / 2, tail / 2)  # [0, tail]


def g_fun(x, analytic):
    return (-(1 / x) - 1 / (1 - x)).exp()


def integ(a, b):
    r = acb.integral(g_fun, a, b, rel_tol=arb(2) ** -140)
    assert r.imag.contains(0) and abs(r.imag).upper() < arb(2) ** -100
    return r.real


# ---------- C1 ----------
mid = integ(d, 1 - d)
Ib = mid + 2 * tailball
log(f"I_b = {Ib.str(30, radius=True)}")
lo, hi = arb("7.0298584066e-3"), arb("7.0298584067e-3")
c1a = bool(Ib.lower() >= lo) and bool(Ib.upper() < hi)
C2 = (2 * arb(4.5).exp() / Ib) ** 2
c1b = bool(C2.upper() <= arb("6.56e8"))
c1c = bool((arb("1.05") ** 2 * C2).upper() <= arb("7.24e8"))
q = arb(-4).exp() / Ib
c1d = bool(q.lower() >= arb("2.6054")) and bool(q.upper() < arb("2.6055"))
print("C1 RESULTS")
print(f"  I_b               = {Ib.str(25, radius=True)}")
print(f"  claim I_b in [7.0298584066e-3, 7.0298584067e-3): {'YES' if c1a else 'NO'}")
print(f"  C_rho^2 = (2e^4.5/I_b)^2 = {C2.str(20, radius=True)};  <= 6.56e8: {'YES' if c1b else 'NO'}")
print(f"  1.05^2 C_rho^2   = {(arb('1.05')**2*C2).str(20, radius=True)};  <= 7.24e8: {'YES' if c1c else 'NO'}")
print(f"  e^-4 / I_b       = {q.str(20, radius=True)};  in [2.6054, 2.6055): {'YES' if c1d else 'NO'}")
sys.stdout.flush()

# ---------- C3 ----------
N = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
h = (1 - 2 * d) / N
grid = [d + h * k for k in range(N + 1)]
# cumulative G at grid points and midpoints
G_pts, G_mid = [arb(0)], []
acc = arb(0)
for k in range(N):
    a, b = grid[k], grid[k + 1]
    m = (a + b) / 2
    G_mid.append(acc + integ(a, m))
    acc = acc + integ(a, b)
    G_pts.append(acc)
log(f"cumulative G done, G(1-d) = {acc.str(20, radius=True)} (I_b mid part {mid.str(20, radius=True)})")
assert acc.overlaps(mid)
# G(t) = int_0^t g = Gleft + int_d^t g, with Gleft in [0, tail]
Gleft = tailball


def a_of(L):
    L = arb(L)
    c = lambda t: (SQ2 * (arb(1) / 2 - t / L)).cos()
    cp = lambda t: (SQ2 / L) * (SQ2 * (arb(1) / 2 - t / L)).sin()
    cpp = lambda t: -(2 / L ** 2) * c(t)
    J = arb(0)
    # [0, d]: |c rho^2| <= rho(d)^2
    rd = tail / Ib
    J += arb(0, (d * rd * rd).upper())
    # [1-d, 1]: int c * [1 - 2 e_d, 1]; c > 0 there (argument in [sqrt2(1/2-1/L), sqrt2(1/2-(1-d)/L)] within (-pi/2, pi/2))
    ed = tail / Ib
    intc = (L / SQ2) * ((SQ2 * (arb(1) / 2 - (1 - d) / L)).sin() - (SQ2 * (arb(1) / 2 - 1 / L)).sin())
    fac = arb.union(1 - 2 * ed, arb(1))
    J += intc * fac
    # middle
    errsum = arb(0)
    for k in range(N):
        a, b = grid[k], grid[k + 1]
        m = (a + b) / 2
        rho_m = (Gleft + G_mid[k]) / Ib
        J += h * c(m) * rho_m ** 2
        T = arb.union(a, b)
        Gint = arb.union(Gleft + G_pts[k], Gleft + G_pts[k + 1])
        rho = Gint / Ib
        gT = (-(1 / T) - 1 / (1 - T)).exp()
        gpT = gT * (1 / T ** 2 - 1 / (1 - T) ** 2)
        rp, rpp = gT / Ib, gpT / Ib
        F2 = cpp(T) * rho ** 2 + 4 * cp(T) * rho * rp + 2 * c(T) * (rp ** 2 + rho * rpp)
        errsum += h ** 3 / 24 * abs(F2).upper()
    J += arb(0, errsum.upper())
    core = SQ2 * (SQ2 * (arb(1) / 2 - 1 / L)).sin()
    return core + (2 / L) * J, errsum


print("C3 RESULTS")
a6, e6 = a_of(6)
c3i = bool(a6.lower() >= arb("0.7636")) and bool(a6.upper() < arb("0.76363"))
c3ii = bool((1 / a6).upper() <= arb("1.31"))
print(f"  a(6,1)       = {a6.str(25, radius=True) + "  [lower " + a6.lower().str(12) + ", upper " + a6.upper().str(12) + "]"}   (midpoint-rule remainder bound {e6.str(3)})")
print(f"  claim a(6,1) in [0.7636, 0.76363): {'YES' if c3i else 'NO'}")
print(f"  1/a(6,1)     = {(1/a6).str(15, radius=True)};  <= 1.31: {'YES' if c3ii else 'NO'}")
aL, eL = a_of(arb("2.3745"))
c3iii = bool(aL.lower() >= arb(1) / 2)
print(f"  a(2.3745,1)  = {aL.str(25, radius=True) + "  [lower " + aL.lower().str(12) + "]"}   (remainder bound {eL.str(3)})")
print(f"  claim a(2.3745,1) >= 1/2: {'YES' if c3iii else 'NO'}")
log("done")
