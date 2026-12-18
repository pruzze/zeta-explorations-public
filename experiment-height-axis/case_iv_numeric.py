"""Empirical size of the endgame congruence off-diagonal (case iv).

For prime q and X = floor(q/2)-1 (extreme endgame), every m <= X has at
most one partner n0 = (+-mbar mod q) <= X per sign class. We measure

  W(q) = sum_{pp m <= X} sum_{sign} [n0 pp, (m,n0) != (1,1)]
           Lambda(m) Lambda(n0) / sqrt(m n0) * (L / log(m n0)),  L = log X,

the lemma's same-sign object with its 2/log(mn) weight (2 pi b dropped),
and compare growth against (log q)^p, p in {2, 5/2, 3}.
"""
import math, sys

def sieve_lambda(N):
    lam = [0.0]*(N+1)
    is_comp = bytearray(N+1)
    primes = []
    for i in range(2, N+1):
        if not is_comp[i]:
            primes.append(i)
            pk = i
            while pk <= N:
                lam[pk] = math.log(i)
                pk *= i
            for j in range(i*i, N+1, i):
                is_comp[j] = 1
    return lam

def W(q, lam):
    X = q//2 - 1
    L = math.log(X)
    tot = 0.0
    npairs = 0
    for m in range(2, X+1):
        if lam[m] == 0.0:
            continue
        mb = pow(m, -1, q)
        for n0 in (mb, q - mb):
            if n0 <= X and lam[n0] > 0.0:
                mn = m*n0
                tot += lam[m]*lam[n0]/math.sqrt(mn) * (L/math.log(mn))
                npairs += 1
    return tot, npairs

qs = [1009, 3001, 10007, 30011, 100003, 300007, 1000003, 3000017]
lam = sieve_lambda(qs[-1]//2)
print(f"{'q':>9} {'X':>9} {'pairs':>6} {'W(q)':>10} {'W/lg^2':>8} {'W/lg^2.5':>9} {'W/lg^3':>8}")
for q in qs:
    w, np_ = W(q, lam)
    lg = math.log(q)
    print(f"{q:>9} {q//2-1:>9} {np_:>6} {w:>10.4f} {w/lg**2:>8.5f} {w/lg**2.5:>9.6f} {w/lg**3:>8.6f}")
