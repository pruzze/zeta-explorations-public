#!/usr/bin/env python3
"""Version 2.4.7 (6 Sep 2026): the buffer charge of the explicit error
budget is 6 D0/T (4 D0/T through the term 2 N_chi(I') of Lemma 3.2 and
2 D0/T through the return from the buffered window I' to (T, 2T]).
Recomputes, with the constants of common.py: the largest roots of
condition A8 with the buffer coefficient 4 (versions through 2.4.6)
and 6 (2.4.7), under the flat and the Montgomery--Taylor budgets; the
crossover moduli where the off-diagonal term 8 pi^2 lambda (lambda l + 2)/T
equals the buffer term; the crossover with (2/3)/log log q; and the
eps0 = 0 arithmetic. Run from audit-242/scripts with the venv.
"""
import numpy as np, common as c
L10 = np.log(10.0)

def Hstar(la):
    th = la / np.sqrt(2.0)
    return 2.0 - (1.0 / np.tan(th) + th) / np.sqrt(2.0)

def offd(lq, e):
    la, l, T = c.lam(lq), c.ell(lq, e), c.T_of(lq, e)
    return 8 * np.pi**2 * la * (la * l + 2) / T

def buf(lq, e, k):
    return k * c.D0(lq, e) / c.T_of(lq, e)

def A8gap(lq, e, k, Hf=c.H):
    la, l, T = c.lam(lq), c.ell(lq, e), c.T_of(lq, e)
    return offd(lq, e) + buf(lq, e, k) + 4 * l / T + 4 * np.exp(-lq / 2) - Hf(la)

def root(f):
    r = c.largest_root(f, 1.5, 400)
    return "none" if r is None else f"10^{r:.2f}"

print("Table 2 / A8 roots and the crossover moduli (log10 q)")
print("printed 2.4.7: A8 roots 10^16.33, 10^7.65, 10^4.69; off-diag = buffer 10^29.43, 10^22.76, 10^13.98;")
print("               off-diag = (2/3)/loglog q 10^19.53, 10^6.18, none; buffer below (2/3)/loglog q throughout")
for e in (0.5, 1.0, 2.0):
    print(f"eps0 = {e}:")
    print("  A8 root, buffer x4 (2.4.6):", root(lambda x: A8gap(x * L10, e, 4)),
          "  x6 (2.4.7):", root(lambda x: A8gap(x * L10, e, 6)),
          "  x6 under the MT budget:", root(lambda x: A8gap(x * L10, e, 6, Hstar)))
    print("  off-diag = buffer, x4:", root(lambda x: offd(x * L10, e) - buf(x * L10, e, 4)),
          "  x6:", root(lambda x: offd(x * L10, e) - buf(x * L10, e, 6)))
    print("  off-diag = (2/3)/loglog q:", root(lambda x: offd(x * L10, e) - (2 / 3) / np.log(x * L10)))
    print("  buffer x6 = (2/3)/loglog q:", root(lambda x: buf(x * L10, e, 6) - (2 / 3) / np.log(x * L10)))
print("eps0 = 0 limit: D0/T -> (3/8)^2 =", 9 / 64, "; 6 D0/T -> 27/32 =", 27 / 32,
      "; 2 - 27/32 - 4/3 =", 2 - 27 / 32 - 4 / 3, "; vacuous once D0/T >= (2/3)/6 = 1/9")
