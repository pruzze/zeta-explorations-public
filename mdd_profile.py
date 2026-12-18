"""
C19: THE PROFILE V*(E) = sum_{d ~ E} M*(d)/phi(d) -- see the large
sieve's crossover point in the data.

Thanks to the family_mean_square identity (c13) NO character matrices
are needed: M_all(d) = phi(d)*sum_x |a_x|^2 - |sum_x a_x|^2 on the
class weights a_x = sum_{p<=X, p=x (d), p coprime d} log p/sqrt p.
The primitive version via Mobius along the divisor lattice:
M*(d) ~ sum_{f|d} mu(d/f) M_all(f) (p|d edge terms dropped, ~log^2 d/d).

Expectation (with the §4g bookkeeping done right, c19):
  - sieve bound per block:  V*(E) <= (4E + X/E) * sum_p w_p^2
  - truth (GRH/random):     V*(E) ~ kappa * E * sum_p w_p^2 (linear in E)
  - crossover E0 = sqrt(X): below it the sieve allowance X/E >> E,
    but the truth should stay linear -- the gap X/E^2 is unproved.
"""
import numpy as np
import time

def primes_up_to(n):
    sieve = np.ones(n, dtype=bool); sieve[:2] = False
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]: sieve[i*i::i] = False
    return np.nonzero(sieve)[0]

def phi_mu_up_to(n):
    phi = np.arange(n + 1)
    mu = np.ones(n + 1, dtype=np.int64)
    isp = np.ones(n + 1, dtype=bool); isp[:2] = False
    for p in range(2, n + 1):
        if isp[p]:
            isp[2*p::p] = False
            phi[p::p] -= phi[p::p] // p
            mu[p::p] *= -1
            mu[p*p::p*p] = 0
    return phi, mu

def main(X=10**6, KMAX=13):
    t0 = time.time()
    ps = primes_up_to(X)
    w = np.log(ps) / np.sqrt(ps)
    sumw2 = float(np.sum(w**2))
    Dmax = 2**KMAX
    phi, mu = phi_mu_up_to(Dmax)
    # Output strings kept in Swedish verbatim: the archived run log
    # (mdd_profile.log) is tracked evidence.
    print(f"X={X}  pi(X)={len(ps)}  sum w^2 = {sumw2:.3f}  Dmax={Dmax}"
          f"  sqrt(X)={X**0.5:.0f}")

    M_all = np.zeros(Dmax + 1)
    for d in range(2, Dmax + 1):
        r = ps % d
        ok = np.gcd(r, d) == 1
        a = np.bincount(r[ok], weights=w[ok], minlength=d)
        M_all[d] = phi[d] * np.sum(a**2) - np.sum(a)**2

    # Mobius along divisors: M*(d) = sum_{f|d} mu(d/f) M_all(f)
    M_star = np.zeros(Dmax + 1)
    for d in range(2, Dmax + 1):
        s = 0.0
        f = 1
        while f * f <= d:
            if d % f == 0:
                g = d // f
                if mu[g]: s += mu[g] * M_all[f]
                if f != g and mu[f]: s += mu[f] * M_all[g]
            f += 1
        M_star[d] = s

    print(f"\n{'E':>6} {'V*(E)':>12} {'V*/E/sumw2':>11} "
          f"{'sallbound':>12} {'bound/V*':>9}   ({time.time()-t0:.0f}s)")
    for k in range(1, KMAX):
        E = 2**k
        ds = np.arange(E, min(2*E, Dmax + 1))
        V = float(np.sum(M_star[ds] / phi[ds]))
        bound = (4*E + X/E) * sumw2
        print(f"{E:>6} {V:>12.1f} {V/(E*sumw2):>11.4f} "
              f"{bound:>12.0f} {bound/max(V,1e-12):>9.1f}")

if __name__ == "__main__":
    main()
