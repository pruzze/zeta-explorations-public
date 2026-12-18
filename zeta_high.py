"""
The interior certificate with w = 1 FIXED (eta = 2/L, so the taper cost
-> 0), flat vs Montgomery-Taylor, from T=600 up to height 10^22.
Target (T->oo): flat 2/3 = 0.66667, MT 0.67250.
"""
import numpy as np

def load_offsets(path):
    vals, base = [], 0
    for line in open(path):
        t = line.strip()
        if not t:
            continue
        if any(c.isalpha() for c in t):
            for wtok in t.replace(",", "").split():
                if wtok.replace("-", "").isdigit() and len(wtok) > 6:
                    base = int(wtok)
            continue
        vals.append(float(t))
    return np.array(vals), base

def ramp(x):
    x = np.clip(x, 0.0, 1.0)
    return x - np.sin(2 * np.pi * x) / (2 * np.pi)

S = np.linspace(0, 0.5, 4001)
DS = S[1] - S[0]

def vprofiles(L):
    eta = 2.0 / L                          # w = 1 fixed
    t = ramp((0.5 - np.abs(S)) / (eta / 2))
    return {"flat": t**2, "MT": np.cos(np.sqrt(2) * S) * t**2}

def Phi_interp(v_s, L, rmax=60.0, dr=1e-3):
    wsimp = np.ones_like(S); wsimp[1:-1:2] = 4; wsimp[2:-1:2] = 2
    wsimp = wsimp * (DS / 3) * v_s
    rg = np.arange(0.0, rmax + dr / 2, dr)
    out = np.empty_like(rg)
    for i0 in range(0, len(rg), 4000):
        i1 = min(i0 + 4000, len(rg))
        out[i0:i1] = 2 * L * (np.cos(np.outer(rg[i0:i1] * L, S)) @ wsimp)
    return rg, out

XCUT = 50.0

def cert(z, L):
    n = len(z)
    res = {}
    for name, v in vprofiles(L).items():
        rg, Phi = Phi_interp(v, L)
        Phi0 = Phi[0]
        hi = np.searchsorted(z, z + XCUT)
        frosum = n * Phi0**2
        for i in range(n):
            if hi[i] > i + 1:
                dx = z[i + 1:hi[i]] - z[i]
                frosum += 2 * np.sum(np.interp(dx, rg, Phi)**2)
        res[name] = 2.0 - frosum / Phi0**2 / n
    return n, res

rows = []
z1 = np.loadtxt("data/zeros1.txt")
for T in [600.0, 2500.0, 10000.0, 25000.0]:
    L = np.log(T / (2 * np.pi))
    D0 = np.sqrt(T)
    z = z1[(z1 > T - D0) & (z1 <= 2 * T + D0)]
    n, r = cert(z, L)
    rows.append((f"[{T:.0f}, {2*T:.0f}]", L, n, r))

for path, label in [("data/zeros3.txt", "height 2.68e11 (no. 10^12)"),
                    ("data/zeros4.txt", "height 1.44e20 (no. 10^21)"),
                    ("data/zeros5.txt", "height 1.37e21 (no. 10^22)")]:
    off, base = load_offsets(path)
    L = np.log(base / (2 * np.pi))
    z = np.sort(off[(off > off.min() + 30) & (off < off.max() - 30)])
    n, r = cert(z, L)
    rows.append((label, L, n, r))

print(f"{'window':>26} {'L':>6} {'N':>6} | {'cert/N flat':>11} {'cert/N MT':>10} {'MT-flat':>8}")
for label, L, n, r in rows:
    print(f"{label:>26} {L:6.2f} {n:6d} | {r['flat']:11.4f} {r['MT']:10.4f} "
          f"{r['MT'] - r['flat']:+8.4f}")
print()
print("target (T->oo):                       |      0.6667     0.6725  +0.0058")
