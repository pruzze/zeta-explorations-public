"""Independent recomputation of the 2.4.7 buffer numbers, written from the
manuscript's own definitions (Section 1, Cor. 3.4, Table 1), not from
audit-242/scripts. mpmath at 30 digits; roots by dense scan + bisection."""
from mpmath import mp, mpf, log, exp, pi, sqrt, findroot
mp.dps = 30
L10 = log(10)

def params(x, e):            # x = log10 q
    lq = x * L10
    LL = log(lq)
    lam = 1 - 1 / LL
    T = lq ** (2 + e)
    l = log(lq * 0 + 1) + lq + (2 + e) * log(lq) - log(2 * pi)   # l = log(qT/2pi)
    D0 = (3 * lam / 8) ** 2 * (1 + e / 4) ** 2 * l ** 2
    H = 2 - 1 / lam - lam / 3
    return lq, LL, lam, T, l, D0, H

def offd(x, e):
    lq, LL, lam, T, l, D0, H = params(x, e)
    return 8 * pi ** 2 * lam * (lam * l + 2) / T

def buf(x, e, k):
    lq, LL, lam, T, l, D0, H = params(x, e)
    return k * D0 / T

def a8(x, e, k):
    lq, LL, lam, T, l, D0, H = params(x, e)
    return offd(x, e) + k * D0 / T + 4 * l / T + 4 * exp(-lq / 2) - H

def roots(f, lo, hi, n):
    xs = [lo + (hi - lo) * i / n for i in range(n + 1)]
    vs = [f(x) for x in xs]
    out = []
    for i in range(n):
        if vs[i] == 0:
            out.append(xs[i])
        elif vs[i] * vs[i + 1] < 0:
            a, b, fa = xs[i], xs[i + 1], vs[i]
            for _ in range(120):
                m = (a + b) / 2
                fm = f(m)
                if fa * fm <= 0:
                    b = m
                else:
                    a, fa = m, fm
            out.append((a + b) / 2)
    return out

lo, hi, n = mpf("1.2"), mpf(1000), 40000          # q from ~15.8 (LL>1) to 10^1000
for e in (mpf("0.5"), mpf(1), mpf(2)):
    print(f"eps0 = {e}")
    for k in (4, 6):
        r = roots(lambda x: a8(x, e, k), lo, hi, n)
        print(f"  A8 (buffer x{k}) sign changes at log10 q =", [mp.nstr(t, 6) for t in r],
              " sign at 10^1000:", mp.nstr(a8(hi, e, k), 3))
        r2 = roots(lambda x: offd(x, e) - buf(x, e, k), lo, hi, n)
        print(f"  offdiag = buffer x{k}: log10 q =", [mp.nstr(t, 6) for t in r2],
              " (offd - buf) at 10^1000:", mp.nstr(offd(hi, e) - buf(hi, e, k), 3))
    r3 = roots(lambda x: offd(x, e) - mpf(2) / 3 / log(x * L10), lo, hi, n)
    print("  offdiag = (2/3)/LL: log10 q =", [mp.nstr(t, 6) for t in r3])
    # buffer x6 vs (2/3)/LL: maximise the ratio over the scan
    best = max(((buf(x, e, 6) * log(x * L10) / (mpf(2) / 3), x)
                for x in [lo + (hi - lo) * i / n for i in range(n + 1)]))
    xm = findroot(lambda x: mp.diff(lambda y: buf(y, e, 6) * log(y * L10), x), best[1]) if True else best[1]
    print("  max of 6D0/T over (2/3)/LL on the scan:", mp.nstr(best[0], 5), "at log10 q =", mp.nstr(best[1], 4),
          "; refined:", mp.nstr(buf(xm, e, 6) * log(xm * L10) / (mpf(2) / 3), 6), "at", mp.nstr(xm, 5))
    # D0/T max for q >= 10^4 (the A6 sentence, unchanged but adjacent)
    bestD = max(((buf(x, e, 1), x) for x in [mpf(4) + (hi - 4) * i / n for i in range(n + 1)]))
    print("  max D0/T for q >= 10^4:", mp.nstr(bestD[0], 5), "at log10 q =", mp.nstr(bestD[1], 4))
    # A7 root (unchanged) for the D.7 'seventy to three hundred fifty orders' sentence
    Ib = mp.quad(lambda t: exp(-1 / t) * exp(-1 / (1 - t)), [0, mpf(1) / 2, 1])
    Crho = 2 * exp(mpf(9) / 2) / Ib
    def a7(x):
        lq, LL, lam, T, l, D0, H = params(x, e)
        return log(Crho ** 2) + log(lam * l) + log(D0) + log(lq + (2 + e) * log(lq)) - lam * e * l / 8
    r7 = roots(a7, mpf(10), hi, n)
    print("  A7 largest root log10 q =", [mp.nstr(t, 6) for t in r7])
print()
print("eps0 = 0 limits: (3/8)^2 =", mpf(9) / 64, "; 6*(9/64) =", 6 * mpf(9) / 64, "= 27/32 =", mpf(27) / 32)
print("2 - 27/32 - 4/3 =", 2 - mpf(27) / 32 - mpf(4) / 3, "= -17/96 =", -mpf(17) / 96)
print("H(1) - 6 D0/T <= 0  <=>  D0/T >= (2/3)/6 =", mpf(2) / 3 / 6)
# eps0 = 0: D0/T at finite q, to see the approach to 9/64 from below
for x in (10, 100, 1000, 10 ** 4, 10 ** 6):
    lq, LL, lam, T, l, D0, H = params(mpf(x), mpf(0))
    print(f"  eps0=0, log10 q = {x}: D0/T = {mp.nstr(D0 / T, 6)}, 6D0/T = {mp.nstr(6 * D0 / T, 6)}, H = {mp.nstr(H, 6)}")
