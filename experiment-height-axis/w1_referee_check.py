"""Independent hostile-referee numerics for Proposition W1 (WALL1-EXPLORATION.md).

Everything recomputed from scratch:
  1. Constraint A: min m*r_eps(m) over integers and over prime powers, both signs.
  2. S(q,X) = sum_{pp m<=X} Lambda(m) m^{-1/2} [r_+^{-1/2} + r_-^{-1/2}]
     at X = 0.45q (memo's table), X = floor(q/2)-1 (extreme), X ~ sqrt(q) (small).
  3. Lens census at W = log^3 q: #pairs with m*r <= qW vs sum_{k<=W} d(kq+1)+d(kq-1).
  4. Dyadic block check: integer count N_int(M,R) (both signs) vs the PROOF's bound
     2MR/q + 4 sqrt(q) (2+log q)^2, and vs the memo's check-bound 2(MR/q+3 sqrt(q) log^2 q).
  5. Weil spot check: max |S(a,b;q)| / (2 sqrt(q)) over a grid, moderate prime.
"""
import math, cmath, sys

def sieve_lambda(N):
    lam = [0.0]*(N+1)
    sieve = bytearray(N+1)
    for i in range(2, N+1):
        if not sieve[i]:
            li = math.log(i)
            pk = i
            while pk <= N:
                lam[pk] = li
                pk *= i
            for j in range(i*i, N+1, i):
                sieve[j] = 1
    return lam

def all_inverses(X, q):
    """inv[i] = i^{-1} mod q for 1<=i<=X (X<q), via the standard recurrence."""
    inv = [0]*(X+1)
    inv[1] = 1
    for i in range(2, X+1):
        inv[i] = (-(q//i) * inv[q % i]) % q
    return inv

def divisors_count(n, small_primes):
    d = 1
    for p in small_primes:
        if p*p > n: break
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p; e += 1
            d *= (e+1)
    if n > 1: d *= 2
    return d

def sieve_primes(N):
    s = bytearray(N+1); ps = []
    for i in range(2, N+1):
        if not s[i]:
            ps.append(i)
            for j in range(i*i, N+1, i): s[j] = 1
    return ps

def analyze(q, X, lam, inv, do_lens=True, small_primes=None):
    lg = math.log(q)
    # --- pass over integers: constraint A + dyadic integer counts
    minA_int = None
    blocks = {}   # (jM, jR) -> integer count, both signs
    for m in range(2, X+1):
        ip = inv[m]; im = q - ip
        for r in (ip, im):
            P = m*r
            if minA_int is None or P < minA_int: minA_int = P
            key = (m.bit_length()-1, r.bit_length()-1)
            blocks[key] = blocks.get(key, 0) + 1
    # --- pass over prime powers: S, constraint A, lens census
    S = 0.0; minA_pp_plus = None; minA_pp_minus = None
    W_lens = lg**3
    lens_pairs = 0
    for m in range(2, X+1):
        if lam[m] == 0.0: continue
        ip = inv[m]; im = q - ip
        S += lam[m]/math.sqrt(m) * (1/math.sqrt(ip) + 1/math.sqrt(im))
        if minA_pp_plus is None or m*ip < minA_pp_plus: minA_pp_plus = m*ip
        if minA_pp_minus is None or m*im < minA_pp_minus: minA_pp_minus = m*im
        if m*ip <= q*W_lens: lens_pairs += 1
        if m*im <= q*W_lens: lens_pairs += 1
    # --- lens divisor budget
    dsum = None
    if do_lens and small_primes is not None:
        dsum = 0
        for k in range(1, int(W_lens)+1):
            dsum += divisors_count(k*q+1, small_primes)
            dsum += divisors_count(k*q-1, small_primes)
    # --- block ratios (integer counts vs proof bound)
    proof_max = 0.0; memo_max = 0.0
    for (jM, jR), cnt in blocks.items():
        M = 2.0**jM; R = 2.0**jR
        proof_bound = 2*M*R/q + 4*math.sqrt(q)*(2+lg)**2
        memo_bound  = 2*(M*R/q + 3*math.sqrt(q)*lg**2)
        proof_max = max(proof_max, cnt/proof_bound)
        memo_max  = max(memo_max,  cnt/memo_bound)
    bound = 17*math.log(2*X)
    return dict(q=q, X=X, S=S, bound=bound, ratio=S/bound,
                minA_int=minA_int, minA_pp_plus=minA_pp_plus, minA_pp_minus=minA_pp_minus,
                lens=lens_pairs, dsum=dsum, proof_max=proof_max, memo_max=memo_max)

def kloosterman_check(q, na=40, nb=40):
    """max |S(a,b;q)|/(2 sqrt q) over a grid of nonzero a,b."""
    inv = all_inverses(q-1, q)
    tp = 2*math.pi/q
    worst = 0.0
    for a in range(1, na+1):
        for b in range(1, nb+1):
            s = 0.0
            for x in range(1, q):
                s += math.cos(tp*(a*x + b*inv[x]))
            # imaginary part vanishes by x -> -x symmetry pairing? not exactly; do full
            si = 0.0
            for x in range(1, q):
                si += math.sin(tp*(a*x + b*inv[x]))
            worst = max(worst, math.hypot(s, si)/(2*math.sqrt(q)))
    return worst

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "main"
    if mode == "weil":
        q = 10007
        print("Weil ratio max over 40x40 grid, q=10007:", kloosterman_check(q))
        sys.exit(0)
    qs = [(10007, None), (100003, None), (1000003, None)]
    if mode == "big":
        qs = [(10000019, None)]
    sp = sieve_primes(300000)
    for q, _ in qs:
        Xmain = int(0.45*q)
        lam = sieve_lambda(max(Xmain, q//2))
        inv = all_inverses(q//2, q)   # covers all X < q/2
        for X, tag, lens in ((Xmain, "0.45q", True),
                             (q//2 - 1, "q/2-1", False),
                             (max(2, int(q**0.5)), "sqrt q", False),
                             (max(2, int(q**0.75)), "q^{3/4}", False)):
            r = analyze(q, X, lam, inv, do_lens=lens, small_primes=sp)
            print(f"q={q} X={X} ({tag}): S={r['S']:.4f}  17log2X={r['bound']:.1f} "
                  f"S/bound={r['ratio']:.4f}  minA(int)={r['minA_int']}  "
                  f"minA(pp,+)={r['minA_pp_plus']}  minA(pp,-)={r['minA_pp_minus']}  "
                  f"lens={r['lens']}  dsum={r['dsum']}  "
                  f"blockmax(proof)={r['proof_max']:.4f}  blockmax(memo)={r['memo_max']:.4f}",
                  flush=True)
