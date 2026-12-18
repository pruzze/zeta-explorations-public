#!/usr/bin/env python3
"""FLOATING POINT exploration (no proof): Johns's Toeplitz densities
(Definition 6.18) for w(u) = (1-u)^2 1_[eta,1], weights w(q/Q) q/phi(q).

    R_S(t)  = (1/(E I_w)) sum_n (f_S(n)/n) wt(n t),      wt(u) = u^2 w(u),
    R^m(t)  = (1/(E I_w)) sum_k (phi(k)/k^2) mt(k t),
    mt(u)   = ( sum_{mu(r)=-1} wt(u r)/(r^2 phi(r)) - wt(u) )_+ ,
    C_T  = sup_S ess sup_t R_S,   C_T^+ = sup_S ess sup_t (R_S + R^m).

S runs over the 64 subsets of {2,3,5,7,11,13} (Johns, Proposition 6.23,
reduces all S to these up to a slack 0.5 * delta_P0 * M_w < 5e-5).
Purpose: see whether the positive majorant R^m raises the supremum above
the signed value 3/(4E) = 1.5653 attained at t = 1/2.

Usage: /usr/bin/python3 toeplitz_float.py [eta=0.01]
"""
import itertools
import sys

import numpy as np

E = 0.4791453444
P0 = [2, 3, 5, 7, 11, 13]


def tables(N):
    phi = np.arange(N + 1, dtype=np.int64)
    mu = np.ones(N + 1, dtype=np.int64)
    isp = np.ones(N + 1, dtype=bool)
    for p in range(2, N + 1):
        if isp[p]:
            isp[2 * p::p] = False
            phi[p::p] -= phi[p::p] // p
            mu[p::p] *= -1
            mu[p * p::p * p] = 0
    return phi, mu, isp


def f_S_table(N, S, isp):
    f = np.ones(N + 1)
    for p in range(2, N + 1):
        if not isp[p]:
            continue
        pk, a = p, 1
        while pk <= N:
            if p in S:
                val = (p - 2) / (p - 1) if a == 1 else (p - 1) / p
            else:
                val = 1 - 1 / p - 1 / p ** 2
            # multiply entries with exact p-adic valuation a
            idx = np.arange(pk, N + 1, pk)
            idx = idx[(idx // pk) % p != 0]
            f[idx] *= val
            pk *= p
            a += 1
    return f


def main():
    eta = float(sys.argv[1]) if len(sys.argv) > 1 else 0.01
    tmin = eta / 40
    N = int(1 / tmin) + 2
    phi, mu, isp = tables(N)
    Iw = 1 / 12 - (eta ** 2 / 2 - 2 * eta ** 3 / 3 + eta ** 4 / 4)

    def wt(u):
        return np.where((u >= eta) & (u <= 1), u * u * (1 - u) ** 2, 0.0)

    rneg = [r for r in range(2, N + 1) if mu[r] == -1]

    def mt(u):
        s = np.zeros_like(u)
        for r in rneg:
            sel = u * r <= 1
            if not sel.any():
                break
            s[sel] += wt(u[sel] * r) / (r * r * phi[r])
        return np.clip(s - wt(u), 0, None)

    ts = np.exp(np.linspace(np.log(tmin), 0, 6001))
    ts = np.unique(np.concatenate([ts, np.linspace(0.3, 0.7, 801)]))
    Rm = np.zeros(len(ts))
    for i, t in enumerate(ts):
        K = int(0.5 / t)
        if K >= 1:
            k = np.arange(1, K + 1)
            Rm[i] = np.sum(phi[1:K + 1] / k.astype(float) ** 2 * mt(k * t)) / (E * Iw)
    print(f"eta = {eta}, I_w = {Iw:.8f}, t in [{tmin:.2e}, 1], FLOATING POINT")
    print(f"sup R^m = {Rm.max():.5f} at t = {ts[Rm.argmax()]:.5f};  R^m = 0 for t >= {ts[np.nonzero(Rm > 1e-12)[0].max() + 1]:.4f}")
    best = (-1, None, None)
    bests = (-1, None, None)
    for r in range(len(P0) + 1):
        for S in itertools.combinations(P0, r):
            f = f_S_table(N, set(S), isp)
            RS = np.zeros(len(ts))
            for i, t in enumerate(ts):
                n = np.arange(1, int(1 / t) + 1)
                RS[i] = np.sum(f[1:len(n) + 1] / n * wt(n * t)) / (E * Iw)
            j = (RS + Rm).argmax()
            if RS[j] + Rm[j] > best[0]:
                best = (RS[j] + Rm[j], S, ts[j])
            if RS.max() > bests[0]:
                bests = (RS.max(), S, ts[RS.argmax()])
            if S in ((), tuple(P0)):
                small = ts < 0.2
                print(f"S = {S}: sup R_S = {RS.max():.5f} at t = {ts[RS.argmax()]:.4f}; "
                      f"sup_(t<0.2) (R_S + R^m) = {(RS + Rm)[small].max():.5f} at t = {ts[small][(RS + Rm)[small].argmax()]:.5f}")
    print(f"max over the 64 sets: sup R_S = {bests[0]:.5f} (S = {bests[1]}, t = {bests[2]:.4f})")
    print(f"max over the 64 sets: sup (R_S + R^m) = {best[0]:.5f} (S = {best[1]}, t = {best[2]:.4f})")
    print(f"3/(4 E (1 - 12 J(eta))) = {0.75 / (E * 12 * Iw):.5f}")


if __name__ == "__main__":
    main()
