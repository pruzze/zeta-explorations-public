#!/usr/bin/env python3
"""Certified lower bounds for p(beta; F_C) at the constants relevant to
Alpoge-Furman Remark 7.2, using this project's own checker
johns-assessment/scripts/pc_check.py (floating-point search for a step
function, then EXACT rational evaluation of the quadratic form).

    p(beta; F_C) = 2 - inf { int f^2 + iint f(x) f(y) F_C(|x-y|) :
                             f >= 0 even, supp f in [-beta/2, beta/2], int f = 1 },
    F_C(a) = a on [0,1], C on (1,2].

Every "exact" value printed is a proved lower bound for p(beta; F_C) at the
stated rational C; p is nonincreasing in C (Johns, Lemma 7.1), so it is also
a lower bound at every smaller C.  Whether a given C is a valid large-sieve
constant for a given family is a separate question (see the scouting note).

Usage: /usr/bin/python3 pcert.py [cells=400]
"""
import importlib.util
import os
import sys
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
PC = os.path.join(HERE, "..", "johns-assessment", "scripts", "pc_check.py")
spec = importlib.util.spec_from_file_location("pc_check", PC)
pc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pc)

np.seterr(all="ignore")

CASES = [
    # (label, beta, C)
    ("anchor  Johns Table 5 row (1-u)^2: C = 1.603", Fr(2), Fr(1603, 1000)),
    ("MAIN    C = 1.6029 >= C_G R_w, eta <= 1/500", Fr(2), Fr(16029, 10000)),
    ("MAIN    C = 1.60286 >= 96/(125 E) (eta -> 0)", Fr(2), Fr(160286, 100000)),
    ("        same C, bandwidth 3/2", Fr(3, 2), Fr(160286, 100000)),
    ("        same C, bandwidth 5/3", Fr(5, 3), Fr(160286, 100000)),
    ("        same C, bandwidth 9/5", Fr(9, 5), Fr(160286, 100000)),
    ("cmp     C = 1.2634 >= R_w alone, bandwidth 3/2", Fr(3, 2), Fr(12634, 10000)),
    ("cmp     C = 1.2634 >= R_w alone, bandwidth 2", Fr(2), Fr(12634, 10000)),
    ("cmp     C = 1.5653 >= 3/(4E) (C_T; not proved)", Fr(2), Fr(15653, 10000)),
    ("A == 1  C = 2.0781 >= 16 pi^4/750, bandwidth 2", Fr(2), Fr(20781, 10000)),
    ("A == 1  C = 2.0781, bandwidth 3/2", Fr(3, 2), Fr(20781, 10000)),
    ("A == 1  C = 2.0294 >= pi^4/48 (not proved)", Fr(2), Fr(20294, 10000)),
]


def floor6(fr):
    return (fr * 10 ** 6).numerator // (fr * 10 ** 6).denominator / 10 ** 6


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    print(f"cells = {n}")
    flat = pc.exact_value([1.0] * n, n, Fr(2), Fr(1))
    assert flat == Fr(11, 12)
    print("anchor: flat profile, beta = 2, C = 1 gives 11/12: OK")
    main_v = None
    for label, beta, C in CASES:
        c = pc.optimise(n, beta, C)
        v = pc.exact_value(c, n, beta, C)
        d = (1 + v) / 2
        if (beta, C) == (Fr(2), Fr(160286, 100000)):
            main_v = v
        print(f"{label:50s} beta = {str(beta):4s} C = {float(C):.5f}:  p >= {floor6(v):.6f}   (1+p)/2 >= {floor6(d):.6f}")

    # Literal weights (1 - q/Q)^2 (no q/phi(q)), by the positivity comparison of the
    # scouting note (Proposition P):  proportion >= 1 - kappa (1 - p),
    # kappa = lim H/H' = E zeta(2)^2 = E pi^4/36, with certified upper bounds
    # E <= 0.479145344681 (rw_certify.log) and pi <= 3.14159265358979324.
    E_hi = Fr(479145344681, 10 ** 12)
    pi_hi = Fr(314159265358979324, 10 ** 17)
    kappa = E_hi * pi_hi ** 4 / 36
    simple = 1 - kappa * (1 - main_v)
    distinct = 1 - kappa * (1 - (1 + main_v) / 2)
    print(f"kappa = E pi^4/36 <= {float(kappa):.9f}")
    print(f"literal weights (1-q/Q)^2, positivity comparison:  simple on line >= {floor6(simple):.6f}   distinct >= {floor6(distinct):.6f}")


if __name__ == "__main__":
    main()
