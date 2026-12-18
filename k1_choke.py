"""
H7 GO/NO-GO (day 2, c12): measure the size of the k=1 layer (the zeta
term) against the budget.

The object: S(tau) = sum_p Lambda(p) w(p) p^{-1/2 - i tau}, w = a
Gevrey flat top on dyadic support (X, 2X) (same ramp as Part I). This
is the k=1 content of the aggregated dispersion object: no family
cancellation, just the zeta zeros' own chaos.

Budget proxy: X = Q^lambda => Q = X^{1/lambda}; the k=1 weight ~ log Q
(crude §4o estimate); GO if |S|^2 * log Q << Q^{1-delta}, i.e.
|S| << sqrt(Q / log Q).

RH is numerically true here, so the measurement settles the
NORMALISATION QUESTION: is the RH-size (expected ~ polylog) within
budget? If yes: GO — the programme's remaining task is to REPLACE the
RH-size unconditionally (scenario (a): the term belongs to the main
terms). If no even at RH-size: NO-GO, the programme died at H7.
"""
import numpy as np

def primes_up_to(n):
    sieve = np.ones(n, dtype=bool); sieve[:2] = False
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]: sieve[i*i::i] = False
    return np.nonzero(sieve)[0]

def ramp(x):
    # the integral-of-bump ramp (Part I): h(t) = exp(-1/t)
    x = np.clip(x, 1e-12, 1.0)
    def h(t):
        out = np.zeros_like(t)
        m = t > 1e-9
        out[m] = np.exp(-1.0/t[m])
        return out
    # numerical integral of h(t)h(1-t) up to x, normalised
    tt = np.linspace(0, 1, 2001)
    hh = h(tt)*h(1-tt)
    I = np.cumsum(hh)*(tt[1]-tt[0])
    I /= I[-1]
    return np.interp(x, tt, I)

def gevrey_window(m, X, eta=0.2):
    # flat top on (X, 2X) with Gevrey ramps of width eta*X
    u = m/X
    w = np.zeros_like(u)
    core = (u >= 1+eta) & (u <= 2-eta)
    w[core] = 1.0
    up = (u > 1) & (u < 1+eta)
    w[up] = ramp((u[up]-1)/eta)
    dn = (u > 2-eta) & (u < 2)
    w[dn] = ramp((2-u[dn])/eta)
    return w

def S_tau(X, taus):
    ps = primes_up_to(int(2*X)+1)
    ps = ps[(ps > X) & (ps < 2*X)]
    w = gevrey_window(ps.astype(float), X)
    amp = np.log(ps)*w/np.sqrt(ps)
    logp = np.log(ps)
    out = np.empty(len(taus), dtype=complex)
    for i, t in enumerate(taus):
        out[i] = np.sum(amp*np.exp(-1j*t*logp))
    return out

if __name__ == "__main__":
    taus = np.linspace(18, 47, 300)
    # Output strings kept in Swedish verbatim: the archived run log
    # (k1_choke.log) is tracked evidence.
    print(f"{'X':>9} {'lam':>4} {'Q':>8} {'budget':>8} {'|S|med':>8} "
          f"{'|S|max':>8} {'max/bud':>8} {'logX':>6}")
    for X, lam in [(10**5, 1.5), (10**6, 1.5), (10**7, 1.5),
                   (10**6, 1.2), (10**6, 1.8)]:
        Q = X**(1.0/lam)
        budget = np.sqrt(Q/np.log(Q))
        S = np.abs(S_tau(X, taus))
        print(f"{X:>9} {lam:>4.1f} {Q:>8.0f} {budget:>8.1f} "
              f"{np.median(S):>8.2f} {S.max():>8.2f} "
              f"{S.max()/budget:>8.3f} {np.log(X):>6.1f}")
