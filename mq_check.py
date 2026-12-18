"""
C17: numerical check of the M(q) identity (Lean: family_mean_square):

    sum_{chi != chi0} |sum_x a_x chi(x)|^2 = phi(q) sum_x |a_x|^2 - |sum_x a_x|^2

with a_x = residue-class-summed prime weights sum_{p<=X, p=x (q)} log p/sqrt p.
Characters built from a primitive root (cyclic unit group) or CRT (q=45).
Result 2026-08-12: rel.diff 0 / 0 / 3.2e-12 for (q,X) = (101,1e4),
(45,5e3), (13,1e5). The ratio M/(phi*diag) = 0.041 / 0.010 / 0.0001 --
M(q) is the variance of the class weights (PNT in AP), so the diagonal
BOUND family_mean_square_le is generous, just as the theory wants.
"""
import numpy as np

def primes_up_to(n):
    sieve = np.ones(n, dtype=bool); sieve[:2] = False
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]: sieve[i*i::i] = False
    return np.nonzero(sieve)[0]

def characters(q):
    units = [x for x in range(1, q) if np.gcd(x, q) == 1]
    phi = len(units); idx = {x: i for i, x in enumerate(units)}
    def order(x):
        k, y = 1, x
        while y != 1: y = y * x % q; k += 1
        return k
    ords = {x: order(x) for x in units}
    g = max(units, key=lambda x: ords[x]); og = ords[g]
    if og == phi:
        pow_idx = {}; y = 1
        for k in range(og): pow_idx[y] = k; y = y * g % q
        M = np.zeros((phi, phi), dtype=complex)
        for j in range(phi):
            for x in units:
                M[j, idx[x]] = np.exp(2j*np.pi*j*pow_idx[x]/og)
        return M, units
    assert q == 45, "non-cyclic unit group: only q=45 implemented"
    M9, u9 = characters(9); M5, u5 = characters(5)
    i9 = {x: i for i, x in enumerate(u9)}; i5 = {x: i for i, x in enumerate(u5)}
    M = np.zeros((phi, phi), dtype=complex); row = 0
    for j9 in range(len(u9)):
        for j5 in range(len(u5)):
            for x in units:
                M[row, idx[x]] = M9[j9, i9[x % 9]] * M5[j5, i5[x % 5]]
            row += 1
    return M, units

if __name__ == "__main__":
    for q, X in [(101, 10**4), (45, 5*10**3), (13, 10**5)]:
        ps = primes_up_to(X)
        a = np.zeros(q, dtype=complex)
        for p in ps:
            if p % q: a[p % q] += np.log(p)/np.sqrt(p)
        M, units = characters(q); phi = len(units)
        av = np.array([a[x] for x in units])
        S = M @ av
        i0 = int(np.argmin([np.abs(M[j]-1).sum() for j in range(phi)]))
        lhs = np.sum(np.abs(S)**2) - np.abs(S[i0])**2
        rhs = phi*np.sum(np.abs(av)**2) - np.abs(av.sum())**2
        print(f"q={q:4d} X={X:6d}  M(q)={lhs:.6f}  rel.diff={abs(lhs-rhs)/rhs:.2e}  "
              f"M/(phi*diag)={lhs/(phi*np.sum(np.abs(av)**2)):.4f}")
