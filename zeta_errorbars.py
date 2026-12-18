"""
Block-jackknife error bars for (1) the interior certificates flat/MT and
the difference MT-flat, (2) the moments R_3, R_4 (sub-window scatter).
"""
import numpy as np

def load_offsets(path):
    vals, base = [], 0
    for line in open(path):
        t = line.strip()
        if not t:
            continue
        if any(c.isalpha() for c in t):
            for tok in t.replace(",", "").split():
                if tok.replace("-", "").isdigit() and len(tok) > 6:
                    base = int(tok)
            continue
        vals.append(float(t))
    return np.array(vals), base

def ramp(x):
    x = np.clip(x, 0.0, 1.0)
    return x - np.sin(2 * np.pi * x) / (2 * np.pi)

S = np.linspace(0, 0.5, 3001)
DS = S[1] - S[0]

def Phi_interp(v_s, L, rmax=60.0, dr=1e-3):
    wq = np.ones_like(S); wq[1:-1:2] = 4; wq[2:-1:2] = 2
    wq = wq * (DS / 3) * v_s
    rg = np.arange(0.0, rmax + dr / 2, dr)
    out = np.empty_like(rg)
    for i0 in range(0, len(rg), 3000):
        i1 = min(i0 + 3000, len(rg))
        out[i0:i1] = 2 * L * (np.cos(np.outer(rg[i0:i1] * L, S)) @ wq)
    return rg, out

def vprofiles(L):
    eta = 2.0 / L
    t = ramp((0.5 - np.abs(S)) / (eta / 2))
    return {"flat": t**2, "MT": np.cos(np.sqrt(2) * S) * t**2}

XCUT = 50.0
NBLK = 10

def jack_cert(z, L):
    """Returns {name: (cert/N, s.e.)} plus (diff, s.e.) via block-jackknife."""
    n = len(z)
    edges = np.linspace(z[0] - 1e-9, z[-1] + 1e-9, NBLK + 1)
    blk = np.digitize(z, edges) - 1
    nb = np.bincount(blk, minlength=NBLK).astype(float)
    hi = np.searchsorted(z, z + XCUT)
    per = {}
    for name, v in vprofiles(L).items():
        rg, Phi = Phi_interp(v, L)
        Phi0 = Phi[0]
        Fb = np.zeros(NBLK)
        for i in range(n):
            if hi[i] > i + 1:
                dx = z[i + 1:hi[i]] - z[i]
                Fb[blk[i]] += 2 * np.sum(np.interp(dx, rg, Phi)**2)
        Fb /= Phi0**2
        Fb += nb                        # the diagonal: one per zero
        per[name] = Fb
    out = {}
    reps = {}
    for name, Fb in per.items():
        Ftot, ntot = Fb.sum(), nb.sum()
        theta = 2 - Ftot / ntot
        th_b = 2 - (Ftot - Fb) / (ntot - nb)
        se = np.sqrt((NBLK - 1) / NBLK * np.sum((th_b - th_b.mean())**2))
        out[name] = (theta, se)
        reps[name] = th_b
    dth = reps["MT"] - reps["flat"]
    dfull = out["MT"][0] - out["flat"][0]
    dse = np.sqrt((NBLK - 1) / NBLK * np.sum((dth - dth.mean())**2))
    return out, (dfull, dse)

print("certificates with jackknife (10 blocks):")
z1 = np.loadtxt("data/zeros1.txt")
sets = []
T = 25000.0
zz = z1[(z1 > T - np.sqrt(T)) & (z1 <= 2 * T + np.sqrt(T))]
sets.append(("[25000, 50000]", zz, np.log(T / (2 * np.pi))))
for path, label in [("data/zeros3.txt", "height 2.7e11"),
                    ("data/zeros4.txt", "height 1.4e20"),
                    ("data/zeros5.txt", "height 1.4e21")]:
    off, base = load_offsets(path)
    z = np.sort(off)[30:-30]
    sets.append((label, z, np.log(base / (2 * np.pi))))
for label, z, L in sets:
    out, (d, dse) = jack_cert(z, L)
    print(f"  {label:>16}: flat = {out['flat'][0]:.4f} +- {out['flat'][1]:.4f}   "
          f"MT = {out['MT'][0]:.4f} +- {out['MT'][1]:.4f}   "
          f"MT-flat = {d:+.4f} +- {dse:.4f}")

# ---- moments: sub-window scatter ---------------------------------------
def phihat_interp(L, eta, rmax=60.0, dr=2e-3):
    phi = ramp((0.5 - np.abs(S)) / (eta / 2))
    wq = np.ones_like(S); wq[1:-1:2] = 4; wq[2:-1:2] = 2
    wq = wq * (DS / 3) * phi
    rg = np.arange(0.0, rmax + dr / 2, dr)
    out = np.empty_like(rg)
    for i0 in range(0, len(rg), 3000):
        i1 = min(i0 + 3000, len(rg))
        out[i0:i1] = 2 * L * (np.cos(np.outer(rg[i0:i1] * L, S)) @ wq)
    return rg, out

def moments_sub(z, L, nsub=6):
    eta = 2.0 / L
    rg, ph = phihat_interp(L, eta)
    edges = np.linspace(z.min() + 25, z.max() - 25, nsub + 1)
    h = 2 * np.pi / L
    res = []
    for b in range(nsub):
        lo, hi_ = edges[b], edges[b + 1]
        d = int(np.floor((hi_ - lo) / h))
        tau = lo + h * np.arange(d)
        B = np.interp(np.abs(z[None, :] - tau[:, None]), rg, ph,
                      right=0.0).astype(np.float32)
        G = (B @ B.T) / np.float32(L)
        G2 = G @ G
        R3 = float(np.einsum("ij,ij->", G2, G)) / (d * L**3)
        R4 = float(np.sum(G2.astype(np.float64)**2)) / (d * L**4)
        res.append((R3, R4))
    res = np.array(res)
    m = res.mean(0); se = res.std(0, ddof=1) / np.sqrt(nsub)
    return m, se

print()
print("moments (6 sub-windows, mean +- s.e.; note: larger 1/d bias in sub-windows):")
for path, label in [("data/zeros4.txt", "height 1.4e20"),
                    ("data/zeros5.txt", "height 1.4e21")]:
    off, base = load_offsets(path)
    L = np.log(base / (2 * np.pi))
    m, se = moments_sub(np.sort(off), L)
    print(f"  {label}: R3 = {m[0]:.3f} +- {se[0]:.3f}   R4 = {m[1]:.3f} +- {se[1]:.3f}")
