#!/usr/bin/env python3
"""FLOATING POINT exploration only (nothing here is a proof).

Solves the discretised extremal problem
    p(beta; F) = 2 - inf { int f^2 + iint f(x) f(y) F(|x-y|) : f >= 0 even,
                           supp f in [-beta/2, beta/2], int f = 1 }
for several majorants F, to see which reading of Alpoge-Furman Remark 7.2
reproduces their 0.811 / 0.905.

Majorants:
  plateau(C):  F(a) = a on [0,1], C on (1,beta]         (Johns, flattened)
  ramp(C):     F(a) = a on [0,1], C*a on (1,beta]       (no flattening)
  allramp(C):  F(a) = C*a on [0,beta]                   (no flattening, no localisation)
Usage: /usr/bin/python3 explore_float.py
"""
import math
import numpy as np


def G(t, kind, C):
    """even second antiderivative of F(|t|), G(0)=G'(0)=0 (float)."""
    t = abs(t)
    if kind == "allramp":
        return C * t ** 3 / 6
    if t <= 1:
        return t ** 3 / 6
    u = t - 1
    if kind == "plateau":
        return 1 / 6 + u / 2 + C * u * u / 2
    if kind == "ramp":
        return 1 / 6 + u / 2 + C * ((t ** 3 - 1) / 6 - u / 2)
    raise ValueError


def solve(n, beta, kind, C, iters=6000):
    h = beta / n
    row = np.array([(G((d + 1) * h, kind, C) - 2 * G(d * h, kind, C) + G((d - 1) * h, kind, C)) / h ** 2
                    for d in range(n)])
    idx = np.abs(np.subtract.outer(np.arange(n), np.arange(n)))
    A = row[idx] + np.eye(n) / h
    step = 1.0 / np.linalg.eigvalsh(A)[-1]
    xs = (np.arange(n) + 0.5) / n * beta - beta / 2
    best = np.inf
    starts = [np.ones(n) / n]
    for width in (0.5, 0.7, 0.9):
        m = (np.abs(xs) <= width * beta / 2).astype(float)
        starts.append(m / m.sum())
    for c in starts:
        for _ in range(iters):
            v = c - step * (A @ c)
            u = np.sort(v)[::-1]
            css = np.cumsum(u) - 1
            k = np.nonzero(u - css / (np.arange(n) + 1) > 0)[0][-1]
            c = np.clip(v - css[k] / (k + 1), 0, None)
            c = (c + c[::-1]) / 2
        best = min(best, float(c @ A @ c))
    return 2 - best


if __name__ == "__main__":
    R = 16 * math.pi ** 2 / 125
    n = 300
    print(f"R_w = 16 pi^2/125 = {R:.6f}; cells = {n}; FLOATING POINT")
    for beta in (1.0, 1.25, 1.4, 1.5, 1.6, 1.75, 2.0):
        a = solve(n, beta, "plateau", R)
        b = solve(n, beta, "ramp", R)
        c = solve(n, beta, "allramp", R)
        print(f"beta={beta:5.2f}  plateau(R)={a:.5f}  ramp(R)={b:.5f} [(1+p)/2={(1+b)/2:.5f}]  allramp(R)={c:.5f}")
