#!/usr/bin/env python3
"""Finite-q verification of the counting claims of Lemma 'congruence off-diagonal'
(Lemma 4.4 in the reader's numbering) and of Lemma F.

For every prime 5 <= q <= 2000 and X = floor((q-1)/2) (plus smaller X), checks
  (a) the classes m = +-n (mod q), m != n, are empty on the Lambda-support of [1,X]^2;
  (b) mn >= q-1 on mn = +-1 (mod q) for (m,n) != (1,1);
  (c) the same-sign diagonal m^2 = +-1 (mod q) has at most one Lambda-weighted
      representative in [1,X], and it satisfies m^2 >= q-1;
  (d) sum_{m<=X} 1/r_sigma(m) <= (X/q + 1)(2 + log q) for each sign sigma;
  (e) the same-sign class total S_q against the two normalisations of the lemma.

Then Lemma F(i)-(ii) are verified as exact identities by brute-force character
enumeration at q = 101, 211.
"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np

NQ = 2000

def sieve_lambda(n):
    lam = [0.0]*(n+1)
    isc = bytearray([1])*(n+1); isc[0:2] = b'\x00\x00'
    for p in range(2, int(n**0.5)+1):
        if isc[p]:
            for j in range(p*p, n+1, p): isc[j] = 0
    primes = [p for p in range(2, n+1) if isc[p]]
    for p in primes:
        q = p
        while q <= n:
            lam[q] = math.log(p); q *= p
    return lam, primes

LAM, PRIMES = sieve_lambda(NQ+10)

def primes_upto(n):
    return [p for p in PRIMES if p <= n]

fails = {k: [] for k in 'abcde'}
worst_d = (0.0, None)
ratios1, ratios2 = [], []
Sq_rows = []

for q in primes_upto(NQ):
    if q < 5: continue
    for X in {(q-1)//2, max(2, (q-1)//4), max(2, int(q**0.5))}:
        if X < 2: continue
        supp = [m for m in range(1, X+1) if LAM[m] != 0.0]
        # (a) m = +- n (mod q), m != n
        bad_a = [(m, n) for m in supp for n in supp
                 if m != n and ((m-n) % q == 0 or (m+n) % q == 0)]
        if bad_a: fails['a'].append((q, X, bad_a[:3]))
        # (b) mn = +-1 (mod q), (m,n) != (1,1)  ->  mn >= q-1
        bad_b = []
        for m in range(1, X+1):
            for sgn in (1, q-1):
                n = (sgn * pow(m, q-2, q)) % q
                if n == 0: continue
                while n <= X:
                    if (m, n) != (1, 1) and m*n < q-1:
                        bad_b.append((m, n, m*n))
                    n += q
        if bad_b: fails['b'].append((q, X, bad_b[:3]))
        # (c) same-sign diagonal
        diag = [m for m in range(1, X+1) if (m*m) % q in (1, q-1)]
        diagL = [m for m in diag if LAM[m] != 0.0]
        if len(diagL) > 1: fails['c'].append((q, X, diagL))
        for m in diagL:
            if m*m < q-1: fails['c'].append((q, X, ('m^2 < q-1', m)))
        # (d)
        rhs = (X/q + 1)*(2 + math.log(q))
        for sgn in (1, q-1):
            s = 0.0
            for m in range(1, X+1):
                r = (sgn*pow(m, q-2, q)) % q
                s += 1.0/r
            if s > rhs + 1e-12: fails['d'].append((q, X, sgn, s, rhs))
            if s/rhs > worst_d[0]: worst_d = (s/rhs, (q, X, sgn, s, rhs))
    # (e) at the theorem's X only
    X = (q-1)//2
    S = 0.0
    for m in range(1, X+1):
        if LAM[m] == 0.0: continue
        am = LAM[m]/math.sqrt(m)
        for sgn in (1, q-1):
            n = (sgn*pow(m, q-2, q)) % q
            if n == 0: continue
            while n <= X:
                if LAM[n] != 0.0 and m*n > 1:
                    S += am*(LAM[n]/math.sqrt(n))*2.0/math.log(m*n)
                n += q
    lqX = math.log(q*X); lX = math.log(X); lq = math.log(q)
    r1 = S/lqX**3
    r2 = S/(lX**2*math.sqrt(lq))
    ratios1.append((r1, q)); ratios2.append((r2, q))
    Sq_rows.append((q, X, S, r1, r2))

print("=" * 96)
print("Lemma 4.4 (congruence off-diagonal) — finite-q verification, 5 <= q <= 2000")
print("=" * 96)
labels = {'a': "(a) classes m = +-n (mod q), m != n, empty on the Lambda-support of [1,X]^2",
          'b': "(b) mn >= q-1 on mn = +-1 (mod q) for (m,n) != (1,1)",
          'c': "(c) at most one Lambda-weighted m in [1,X] with m^2 = +-1, and m^2 >= q-1",
          'd': "(d) sum_{m<=X} 1/r_sigma(m) <= (X/q + 1)(2 + log q), both signs"}
for k in 'abcd':
    n = len(fails[k])
    print(f"  {labels[k]}\n      -> {'HOLDS for every (q, X) tested' if n == 0 else f'{n} FAILURES: ' + str(fails[k][:3])}")
print(f"      (d) tightest case: ratio LHS/RHS = {worst_d[0]:.5f} at "
      f"q={worst_d[1][0]}, X={worst_d[1][1]}, sigma={'+1' if worst_d[1][2]==1 else '-1'}, "
      f"LHS={worst_d[1][3]:.4f}, RHS={worst_d[1][4]:.4f}")
print(f"  X values tested per q: floor((q-1)/2), floor((q-1)/4), floor(sqrt q)")

print()
print("  (e) the same-sign class total S_q = sum a_m a_n * 2/log(mn) (diagonal included),")
print("      at X = floor((q-1)/2):")
ratios1.sort(reverse=True); ratios2.sort(reverse=True)
print(f"      max_q S_q/(log qX)^3            = {ratios1[0][0]:.6e}  at q = {ratios1[0][1]}")
print(f"      max_q S_q/((log X)^2 (log q)^{{1/2}}) = {ratios2[0][0]:.6e}  at q = {ratios2[0][1]}")
print(f"      runners-up (ratio, q): {[(f'{r:.3e}', qq) for r, qq in ratios1[1:4]]}")
print("      largest S_q values:")
for row in sorted(Sq_rows, key=lambda r: -r[2])[:6]:
    print(f"        q={row[0]:5d} X={row[1]:4d}  S_q={row[2]:.6f}  "
          f"S_q/(log qX)^3={row[3]:.4e}  S_q/((logX)^2 sqrt(log q))={row[4]:.4e}")
print(f"      S_q = 0 for {sum(1 for r in Sq_rows if r[2]==0)} of {len(Sq_rows)} primes")

print()
print("=" * 96)
print("Lemma F(i)-(ii) — exact identity by brute-force character enumeration")
print("=" * 96)
def prim_root(q):
    fac = set(); n = q-1; d = 2
    while d*d <= n:
        while n % d == 0: fac.add(d); n //= d
        d += 1
    if n > 1: fac.add(n)
    for g in range(2, q):
        if all(pow(g, (q-1)//f, q) != 1 for f in fac): return g
    raise RuntimeError

for q in (101, 211):
    g = prim_root(q)
    ind = {}
    x = 1
    for k in range(q-1):
        ind[x] = k; x = x*g % q
    for X in ((q-1)//2, (q-1)//4):
        supp = [n for n in range(1, X+1) if LAM[n] != 0.0]
        for tau in (0.0, 3.7):
            a = np.array([LAM[n]*n**(-0.5-1j*tau) for n in supp])
            idx = np.array([ind[n % q] for n in supp])
            tot_all = tot_ev = tot_od = 0.0
            n_ev = n_od = 0
            for j in range(1, q-1):                 # j = 0 is the principal character
                chi = np.exp(2j*np.pi*j*idx/(q-1))
                v = abs((a*chi).sum())**2
                tot_all += v
                if j % 2 == 0: tot_ev += v; n_ev += 1
                else:          tot_od += v; n_od += 1
            avg_all = tot_all/(q-2)
            diag = sum(LAM[n]**2/n for n in supp)
            full = abs(sum(LAM[n]*n**(-0.5-1j*tau) for n in supp))**2
            rhs_i  = (q-1)/(q-2)*diag - full/(q-2)
            rhs_od = diag
            rhs_ev = (q-1)/(q-3)*diag - 2*full/(q-3)
            print(f"  q={q:4d} X={X:3d} tau={tau:4.1f}: "
                  f"(i)  LHS={avg_all:.12f}  RHS={rhs_i:.12f}  diff={avg_all-rhs_i:.2e}")
            print(f"                        (ii) odd  LHS={tot_od/n_od:.12f}  RHS={rhs_od:.12f}  "
                  f"diff={tot_od/n_od - rhs_od:.2e}   (n_odd={n_od}, should be (q-1)/2={(q-1)//2})")
            print(f"                        (ii) even LHS={tot_ev/n_ev:.12f}  RHS={rhs_ev:.12f}  "
                  f"diff={tot_ev/n_ev - rhs_ev:.2e}   (n_even={n_ev}, should be (q-3)/2={(q-3)//2})")
            L = math.log(X)
            print(f"                        (iii) diag={diag:.6f} <= L(L+2)={L*(L+2):.6f} : "
                  f"{'OK' if diag <= L*(L+2) else 'FAILS'} ;  L^2/2 = {L*L/2:.6f}")
