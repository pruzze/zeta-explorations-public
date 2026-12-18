"""
Parity-resolved orthogonality at q = 43 (support for R1/R6 in
gevrey-family.md):
sum_{chi even} chi(n) = (phi/2)(1_{n=1 mod q} + 1_{n=-1 mod q}) + O(1),
and 128 = 2^7 = -1 (mod 43) is a prime power below X = 222.
Prediction for the rms of the parity-averaged prime density:
sqrt((a173^2 + a128^2)/2).
"""
import numpy as np
q = 43
def prim_root(q):
    fac = []; m = q - 1; d = 2
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0: m //= d
        d += 1
    if m > 1: fac.append(m)
    return next(g for g in range(2, q) if all(pow(g, (q-1)//p, q) != 1 for p in fac))
g = prim_root(q); ind = {}; x = 1
for k in range(q - 1): ind[x] = k; x = (x * g) % q
X = 222
sieve = np.ones(X + 1, bool); sieve[:2] = False
for i in range(2, 15):
    if sieve[i]: sieve[i*i::i] = False
pp = []
for p in np.nonzero(sieve)[0]:
    pk = int(p)
    while pk <= X: pp.append((pk, np.log(p))); pk *= int(p)
t = np.arange(5, 60, 0.01)
def chi(j, n):
    n %= q
    return 0 if n == 0 else np.exp(2j*np.pi*j*ind[n]/(q-1))
for name, js in [("even", [j for j in range(1, q-1) if j % 2 == 0]),
                 ("odd", [j for j in range(1, q-1) if j % 2 == 1])]:
    P = np.zeros_like(t)
    for j in js:
        for n, ln in pp:
            c = chi(j, n)
            if c == 0: continue
            P += ln/np.sqrt(n)*(c*np.exp(-1j*t*np.log(n))).real/np.pi
    print(f"{name}: rms = {np.sqrt(np.mean((P/len(js))**2)):.5f}")
a173 = np.log(173)/np.sqrt(173)/np.pi
a128 = np.log(2)/np.sqrt(128)/np.pi
print(f"prediction: {np.sqrt((a173**2 + a128**2)/2):.5f} (without 128: {a173/np.sqrt(2):.5f})")
