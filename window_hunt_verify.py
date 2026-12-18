"""Adversarial verification of window-hunt.md -- INDEPENDENT routes only.
sympy exact symbolic integration (not used by window_hunt.py) + mpmath 60-80 dps.
Nothing imported from the repo.
"""
import functools
import signal
import sympy as sp
import mpmath as mp

print = functools.partial(print, flush=True)
u, v = sp.symbols('u v', real=True)
half = sp.Rational(1, 2)


def Kf_at_u(f_of_v):
    """(K f)(u) = int |u-v| f(v) dv over [-1/2,1/2], split at v=u, exact."""
    return (sp.integrate((u - v) * f_of_v, (v, -half, u))
            + sp.integrate((v - u) * f_of_v, (v, u, half)))


def c(n, x):
    return sp.cos(n * sp.pi * (x + half))


class _SimplifyTimeout(Exception):
    pass


def _alarm(signum, frame):
    raise _SimplifyTimeout


def is_zero(expr, dps=80, tmax=60):
    """Exact if simplify manages within tmax s; else 80-dps numeric evaluation
    of the SAME exact symbolic expression (integrals are exact either way)."""
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(tmax)
    try:
        if sp.simplify(expr) == 0:
            return True, "exact"
    except (_SimplifyTimeout, Exception):
        pass
    finally:
        signal.alarm(0)
    val = abs(sp.N(expr, dps))
    return val < sp.Float(10) ** (-(dps - 10)), f"|.|={sp.N(val, 3)} @ {dps}dps"


print("=" * 72)
print("[A] EXACT matrix elements of K in c_n = cos(n pi (u+1/2)), all parities")
print("=" * 72)
K1 = Kf_at_u(sp.Integer(1))
val = sp.simplify(sp.integrate(K1, (u, -half, half)))
print(f"  <K1,1> = {val} (claim 1/3): {'OK' if val == sp.Rational(1,3) else 'FAIL'}")
assert val == sp.Rational(1, 3)

for n in range(1, 7):
    val = sp.integrate(K1 * c(n, u), (u, -half, half))
    claim = 2 / (n * sp.pi) ** 2 if n % 2 == 0 else sp.Integer(0)
    ok, how = is_zero(val - claim)
    print(f"  <K1,c_{n}> vs {claim}: {'OK' if ok else 'FAIL'} ({how})")
    assert ok

allok = True
for n in range(1, 6):
    Kcn = Kf_at_u(c(n, v))
    for m in range(1, 6):
        val = sp.integrate(Kcn * c(m, u), (u, -half, half))
        claim = -1 / (n * sp.pi) ** 2 if n == m else sp.Integer(0)
        ok, how = is_zero(val - claim)
        allok &= ok
        tag = f"n={n},m={m} ({'ee' if n%2==0 and m%2==0 else 'oo' if n%2 and m%2 else 'cross'})"
        print(f"  <Kc_n,c_m> {tag}: {'OK' if ok else 'FAIL ' + str(sp.simplify(val))} ({how})")
assert allok
print("  -> kernel diagonal on ALL of L^2 incl. odd and cross-parity blocks")

print()
print("=" * 72)
print("[B] m_1(psi_MT) by exact symbolic integration (no identity, no quadrature)")
print("=" * 72)
psi, psiv = sp.cos(sp.sqrt(2) * u), sp.cos(sp.sqrt(2) * v)
S = sp.integrate(psi, (u, -half, half))
B = sp.integrate(psi ** 2, (u, -half, half))
inner = (sp.integrate((u - v) * psiv, (v, -half, u))
         + sp.integrate((v - u) * psiv, (v, u, half)))
C2 = sp.integrate(inner * psi, (u, -half, half))
target = half + sp.cos(1 / sp.sqrt(2)) / (sp.sqrt(2) * sp.sin(1 / sp.sqrt(2)))
diff = (B + C2) - target * S ** 2          # zero iff m_1 = target
ok, how = is_zero(diff)
print(f"  m_1(cos(sqrt2 u)) = 1/2 + 2^-1/2 cot(2^-1/2): {'OK' if ok else 'FAIL'} ({how})")
print(f"  numeric m_1 = {sp.N((B + C2) / S**2, 30)}")
assert ok

lam = sp.Rational(9, 10)
psiL, psiLv = sp.cos(sp.sqrt(2) * lam * u), sp.cos(sp.sqrt(2) * lam * v)
S = sp.integrate(psiL, (u, -half, half))
B = sp.integrate(psiL ** 2, (u, -half, half))
inner = (sp.integrate((u - v) * psiLv, (v, -half, u))
         + sp.integrate((v - u) * psiLv, (v, u, half)))
C2 = sp.integrate(inner * psiL, (u, -half, half))
th = lam / sp.sqrt(2)
tgt = (sp.cos(th) / sp.sin(th) + th) / sp.sqrt(2)
diff = (B / lam + lam * C2) - tgt * S ** 2
ok, how = is_zero(diff)
print(f"  m_0.9(cos(0.9 sqrt2 u)) = (cot th + th)/sqrt2: {'OK' if ok else 'FAIL'} ({how})")
assert ok

print()
print("=" * 72)
print("[C] Cotangent identity at 60 dps + the 30-digit ceilings")
print("=" * 72)
mp.mp.dps = 60
ser = mp.nsum(lambda k: 8 / ((2 * k * mp.pi) ** 2 * ((2 * k * mp.pi) ** 2 - 2)),
              [1, mp.inf])
lhs = mp.mpf(4) / 3 - ser
rhs = mp.mpf(1) / 2 + mp.cot(1 / mp.sqrt(2)) / mp.sqrt(2)
print(f"  4/3 - series = {mp.nstr(lhs, 40)}")
print(f"  closed form  = {mp.nstr(rhs, 40)}")
print(f"  |diff| = {mp.nstr(abs(lhs - rhs), 5)}")
assert abs(lhs - rhs) < mp.mpf(10) ** -55
# hand-proof intermediates: 4 sum 1/((2k pi)^2-2) = 1 - 2^-1/2 cot 2^-1/2 ;
#                           4 sum 1/(2k pi)^2 = 1/6
p1 = 4 * mp.nsum(lambda k: 1 / ((2 * k * mp.pi) ** 2 - 2), [1, mp.inf])
p2 = 4 * mp.nsum(lambda k: 1 / (2 * k * mp.pi) ** 2, [1, mp.inf])
assert abs(p1 - (1 - mp.cot(1 / mp.sqrt(2)) / mp.sqrt(2))) < mp.mpf(10) ** -55
assert abs(p2 - mp.mpf(1) / 6) < mp.mpf(10) ** -55
print("  partial-fraction intermediates of the hand proof: OK to 1e-55")
print(f"  2 - m*   = {mp.nstr(2 - rhs, 31)}")
print(f"  (3-m*)/2 = {mp.nstr((3 - rhs) / 2, 31)}")
print(f"  4/3 - m* = {mp.nstr(mp.mpf(4)/3 - rhs, 21)}")

print()
print("=" * 72)
print("[D] Minimiser coefficients of cos(sqrt2 u)/S0 vs -4/((n pi)^2-2)")
print("=" * 72)
S0 = sp.sqrt(2) * sp.sin(1 / sp.sqrt(2))
for n in range(1, 9):
    an = 2 * sp.integrate(sp.cos(sp.sqrt(2) * u) * c(n, u), (u, -half, half)) / S0
    claim = sp.Integer(0) if n % 2 else -4 / ((n * sp.pi) ** 2 - 2)
    ok, how = is_zero(an - claim)
    print(f"  n={n}: {'OK' if ok else 'FAIL'} ({how})")
    assert ok

print()
print("=" * 72)
print("[E] Per-mode minimisation of the separable form (exact)")
print("=" * 72)
n_, a_ = sp.symbols('n a', positive=True), sp.symbols('a', real=True)
n_ = sp.symbols('n', positive=True)
q = (half - 1 / (n_ * sp.pi) ** 2) * a_ ** 2 + 4 * a_ / (n_ * sp.pi) ** 2
astar = sp.solve(sp.diff(q, a_), a_)[0]
qmin = q.subs(a_, astar)
d1 = sp.simplify(astar + 4 / ((n_ * sp.pi) ** 2 - 2))
d2 = sp.simplify(qmin + 8 / ((n_ * sp.pi) ** 2 * ((n_ * sp.pi) ** 2 - 2)))
print(f"  a* - (-4/((n pi)^2-2))            = {d1}")
print(f"  qmin - (-8/((n pi)^2((n pi)^2-2))) = {d2}")
assert d1 == 0 and d2 == 0

print()
print("ALL INDEPENDENT CHECKS PASSED")
