#!/usr/bin/env python3
"""FLOATING POINT, exploratory, NOT a proof and NOT a statement about what
Alpoge-Furman did: which (majorant, constant, bandwidth, window) reproduces
the announced 0.811 / 0.905 of arXiv:2608.13637v2, Remark 7.2?

    p = 2 - inf_f { int f^2 + iint f(x) f(y) F(|x-y|) },  supp f in [-beta/2, beta/2]

Majorants F on [0, beta]:
  plateau(C): a on [0,1], C on (1,beta]      (Johns: flattening + time localisation)
  ramp(C):    a on [0,1], C*a on (1,beta]    (time localisation, no flattening)
  allramp(C): C*a on [0,beta]                (neither)
Windows: "opt" = discretised optimum over even f >= 0; "flat" = constant f.
Constants: R = 16 pi^2/125 (additive Farey constant of (1-u)^2),
  C_G R = 96/(125 E), 3/(4E), pi^4/48, (pi^2/6) R.

Usage: /usr/bin/python3 af_reconstruction_float.py [cells=300]
"""
import math
import sys
import warnings

import numpy as np

from explore_float import G, solve

warnings.filterwarnings("ignore")
np.seterr(all="ignore")

E = 0.4791453444


def flat_value(n, beta, kind, C):
    h = beta / n
    row = np.array([(G((d + 1) * h, kind, C) - 2 * G(d * h, kind, C) + G((d - 1) * h, kind, C)) / h ** 2
                    for d in range(n)])
    idx = np.abs(np.subtract.outer(np.arange(n), np.arange(n)))
    A = row[idx] + np.eye(n) / h
    c = np.ones(n) / n
    return 2 - float(c @ A @ c)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    pi = math.pi
    consts = [
        ("R = 16pi^2/125", 16 * pi ** 2 / 125),
        ("3/(4E)", 0.75 / E),
        ("C_G R = 96/(125E)", 0.768 / E),
        ("pi^4/48", pi ** 4 / 48),
        ("(pi^2/6) R", pi ** 2 / 6 * 16 * pi ** 2 / 125),
    ]
    print(f"cells = {n}; FLOATING POINT; target 0.811 (simple), 0.905 (distinct, (1+p)/2)")
    print(f"{'constant':18s} {'C':>7s} {'beta':>5s} | {'plateau opt':>11s} {'flat':>7s} | {'ramp opt':>9s} {'flat':>7s} | {'allramp opt':>11s}")
    for name, C in consts:
        for beta in (1.5, 1.75, 2.0):
            a = solve(n, beta, "plateau", C, 4000)
            b = solve(n, beta, "ramp", C, 4000)
            c = solve(n, beta, "allramp", C, 4000)
            fa = flat_value(n, beta, "plateau", C)
            fb = flat_value(n, beta, "ramp", C)
            mark = "   <-- 0.811 / (1+p)/2 = %.4f" % ((1 + b) / 2) if 0.8105 <= b < 0.8125 else ""
            mark += "   <-- plateau 0.811" if 0.8105 <= a < 0.8125 else ""
            print(f"{name:18s} {C:7.4f} {beta:5.2f} | {a:11.4f} {fa:7.4f} | {b:9.4f} {fb:7.4f} | {c:11.4f}{mark}")


if __name__ == "__main__":
    main()
