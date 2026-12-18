"""
Appendix B check: int_T^2T mu_kappa = (T/2pi) l1 + O(1/T) and
int mu^2 = (T/4pi^2) l1^2 (1+O(1/l^2)), uniformly in q and parity.
"""
import numpy as np

def digamma_re(k, t):
    zz = (0.5 + k + 1j * t) / 2
    corr = np.zeros_like(t)
    for _ in range(12):
        mask = np.abs(zz) < 12
        corr = corr + np.where(mask, (1 / zz).real, 0)
        zz = np.where(mask, zz + 1, zz)
    s = np.log(zz) - 1 / (2 * zz) - 1 / (12 * zz**2) + 1 / (120 * zz**4)
    return s.real - corr

for q in [19, 163, 10**6 + 3]:
    for kap in [0, 1]:
        T = 30.0
        t = np.arange(T, 2 * T, 1e-4)
        mu = (np.log(q / np.pi) + digamma_re(kap, t)) / (2 * np.pi)
        I1 = np.sum(mu) * 1e-4
        I2 = np.sum(mu**2) * 1e-4
        l = np.log(q * T / (2 * np.pi)); l1 = l + 2 * np.log(2) - 1
        P1 = T * l1 / (2 * np.pi); P2 = T * l1**2 / (4 * np.pi**2)
        print(f"q={q:>8} kap={kap}: int mu {I1:9.4f} vs {P1:9.4f} "
              f"(diff {I1-P1:+.4f})  int mu^2 rel.err {abs(I2-P2)/P2:.2e} "
              f"(1/l^2 = {1/l**2:.2e})")
