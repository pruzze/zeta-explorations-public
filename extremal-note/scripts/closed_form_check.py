#!/usr/bin/env python3
"""Numerical check of Theorem 1 of extremal-note.tex (not part of its proof).

For 1 <= beta <= 2 the note asserts that

    p(beta) = (10 - beta)/6 - (4 a cos(alpha) - cos(mu)) / (3 (4 a sin(alpha) + sqrt2 sin(mu))),
    alpha = (beta-1)/2, gamma = sqrt3 (beta-1)/2, mu = (2-beta)/sqrt2,
    a = (sqrt3 cos(mu) cos(gamma) - sqrt2 sin(mu) sin(gamma)) / (sqrt3 cos(alpha) cos(gamma) + sin(alpha) sin(gamma)),

is the value 2 - inf Q of the extremal problem with kernel min(|x-y|, 1) at
support beta, attained at the explicit profile phi_beta.  This script

  1. builds phi_beta and evaluates (A phi)(x) = phi(x) + int phi - (Lambda * phi)(x)
     by quadrature at several x, printing its oscillation (should vanish),
     min phi (should be positive), and 2 - (A phi)(0)/int phi;
  2. compares with the closed form;
  3. compares with the exact rational enclosures of
     johns-assessment/pc_enclosure_1320.log (hard-coded below);
  4. compares the end points with the Montgomery-Taylor constant and with
     Sono's expression (Bull. Aust. Math. Soc. 93 (2016), Remark 1.2(2)).

Usage: /usr/bin/python3 closed_form_check.py      (needs mpmath)
"""
from mpmath import mp, mpf, sqrt, cos, sin, tan, cot, quad

mp.dps = 40
S2, S3 = sqrt(2), sqrt(3)


def params(beta):
    al, ga, mu = (beta - 1) / 2, S3 * (beta - 1) / 2, (2 - beta) / S2
    D = S3 * cos(al) * cos(ga) + sin(al) * sin(ga)
    a = (S3 * cos(mu) * cos(ga) - S2 * sin(mu) * sin(ga)) / D
    b = (cos(mu) * sin(al) + S2 * sin(mu) * cos(al)) / D
    return al, ga, mu, a, b


def closed(beta):
    al, ga, mu, a, b = params(beta)
    return (10 - beta) / 6 - (4 * a * cos(al) - cos(mu)) / (3 * (4 * a * sin(al) + S2 * sin(mu)))


def profile(beta):
    al, ga, mu, a, b = params(beta)
    th = beta - 1

    def outer(x):
        return a * cos(x - al) + b * sin(S3 * (x - al))

    def phi(x):
        if x < 0 or x > beta:
            return mpf(0)
        if x <= th:
            return outer(x)
        if x < 1:
            return cos(S2 * (x - beta / 2))
        return outer(beta - x)
    return phi, th


def Aphi(phi, beta, th, x):
    brk = sorted({mpf(0), th, mpf(1), beta} | {t for t in (x - 1, x, x + 1) if 0 < t < beta})
    I = quad(phi, brk)
    lo, hi = max(mpf(0), x - 1), min(beta, x + 1)
    b2 = sorted({lo, hi} | {t for t in brk if lo < t < hi})
    conv = quad(lambda y: (1 - abs(x - y)) * phi(y), b2)
    return phi(x) + I - conv, I


ENCLOSURES = [  # beta, kappa, lower, upper (pc_enclosure_1320.log), Johns's printed value
    (mpf(2), "0", "0.9322826239", "0.9322827087", "0.932282"),
    (mpf(9) / 5, "1/4", "0.9125749972", "0.9125751271", "0.912574"),
    (mpf(5) / 3, "1/2", "0.8949856997", "0.8949858311", "0.894985"),
    (mpf(3) / 2, "1", "0.8656742546", "0.8656743866", "0.865673"),
    (mpf(4) / 3, "2", "0.8243560955", "0.8243562263", "0.824355"),
    (mpf(5) / 4, "3", "0.7972141529", "0.7972142823", "0.797213"),
    (mpf(7) / 6, "5", "0.7641500885", "0.7641502158", "0.764149"),
    (mpf(12) / 11, "10", "0.7274851286", "0.7274852531", "0.727484"),
    (mpf(1), "inf", "0.6725007036", "0.6725008236", "0.6725"),
]

ok = True
print("beta       kappa  closed form p(beta)      quadrature - closed  osc(A phi)  min phi   in enclosure  >= printed")
for beta, kappa, lo, up, printed in ENCLOSURES:
    phi, th = profile(beta)
    xs = [beta * k / 12 for k in range(13)]
    vals = [Aphi(phi, beta, th, x) for x in xs]
    m = [v[0] for v in vals]
    I = vals[0][1]
    pq = 2 - m[0] / I
    pc = closed(beta)
    osc = max(m) - min(m)
    mn = min(phi(min(beta * k / 400, beta)) for k in range(401))  # clamp: beta*400/400 may round above beta
    inside = mpf(lo) <= pc <= mpf(up)
    above = pc >= mpf(printed)
    ok = ok and inside and above and abs(pq - pc) < mpf(10) ** -30 and osc < mpf(10) ** -30 and mn > 0
    print(f"{mp.nstr(beta, 8):10s} {kappa:5s}  {mp.nstr(pc, 16):22s}  {mp.nstr(pq - pc, 3):19s}  {mp.nstr(osc, 3):10s}  "
          f"{mp.nstr(mn, 5):8s}  {str(inside):12s}  {above}")

mt = mpf(3) / 2 - cot(1 / S2) / S2
p2 = mpf(4) / 3 - cot(mpf(1) / 2) / 4 + tan(S3 / 2) / (12 * S3)
s1, c1, s3, c3 = sin(1), cos(1), sin(S3), cos(S3)
sono_c1 = 1 / (c1 - (1 - c1) * (2 + c3) * s3 / (3 * S3 * s1 * (1 + c3))
               - (1 - c1) * (4 * S3 - 3 * S3 * s1 - s3) / (3 * S3 * s1))
sono_M = 1 - s1 / (4 * sono_c1 * (1 - c1))
print()
print("beta = 1: closed form - Montgomery-Taylor constant =", mp.nstr(closed(mpf(1)) - mt, 3))
print("beta = 2: closed form - (4/3 - cot(1/2)/4 + tan(sqrt3/2)/(12 sqrt3)) =", mp.nstr(closed(mpf(2)) - p2, 3))
print("beta = 2: Sono's c_1 =", mp.nstr(sono_c1, 10), " (printed 6.757821...)")
print("beta = 2: closed form - Sono's M =", mp.nstr(closed(mpf(2)) - sono_M, 3), "  M =", mp.nstr(sono_M, 25))
ok = ok and abs(closed(mpf(1)) - mt) < mpf(10) ** -35 and abs(closed(mpf(2)) - p2) < mpf(10) ** -35 \
    and abs(closed(mpf(2)) - sono_M) < mpf(10) ** -35
# monotonicity on a grid (Johns, Lemma 9.21: p is nondecreasing in beta)
grid = [closed(1 + mpf(k) / 1000) for k in range(1001)]
mono = all(grid[k + 1] > grid[k] for k in range(1000))
print("closed form increasing on the grid beta = 1 + k/1000:", mono)
print("ALL CHECKS PASSED" if ok and mono else "A CHECK FAILED")
