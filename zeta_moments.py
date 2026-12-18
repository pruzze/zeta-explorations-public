"""
Track B: the HL* probe at genuine height. Normalised moments
    R_k = tr(Gtilde^k) / (d * l^k),   Gtilde = G/L,  short windows (lambda=1)
against the sine kernel's m_k(1) = 1, 4/3, 2, 13/4. R_3, R_4 are
unconditionally out of reach (they need Hardy-Littlewood strength); here they
are measured empirically at heights 4000, 2.7e11 (#10^12), 1.4e20 (#10^21),
1.4e21 (#10^22).
Window: flat-top with FIXED ramp width w=1 (eta = 2/L). float32 matrices.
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

def phihat_interp(L, eta, rmax=60.0, dr=2e-3):
    phi = ramp((0.5 - np.abs(S)) / (eta / 2))
    wq = np.ones_like(S); wq[1:-1:2] = 4; wq[2:-1:2] = 2
    wq = wq * (DS / 3) * phi
    rg = np.arange(0.0, rmax + dr / 2, dr)
    out = np.empty_like(rg)
    for i0 in range(0, len(rg), 3000):
        i1 = min(i0 + 3000, len(rg))
        out[i0:i1] = 2 * L * (np.cos(np.outer(rg[i0:i1] * L, S)) @ wq)
    a = 2 * np.trapezoid(phi**2, S)
    return rg, out, a

def moments(z, L, label):
    eta = 2.0 / L
    rg, ph, a = phihat_interp(L, eta)
    lo, hi = z.min() + 25, z.max() - 25
    h = 2 * np.pi / L
    d = int(np.floor((hi - lo) / h))
    tau = lo + h * np.arange(d)
    B = np.interp(np.abs(z[None, :] - tau[:, None]), rg, ph,
                  right=0.0).astype(np.float32)
    G = (B @ B.T) / np.float32(L)
    del B
    G2 = G @ G
    l1 = L                                  # short window: l1 = l
    R1 = np.trace(G.astype(np.float64)) / (d * l1)
    R2 = float(np.sum(G.astype(np.float64)**2)) / (d * l1**2)
    R3 = float(np.einsum("ij,ij->", G2.astype(np.float64), G.astype(np.float64))) / (d * l1**3)
    R4 = float(np.sum(G2.astype(np.float64)**2)) / (d * l1**4)
    # taper calibration for k=1,2 (asymptotic theorems):
    b = 1 - 0.688 * eta
    J = 1 / 3 - (0.60 - 0.35 * eta) * eta
    print(f"{label:>24} L={L:6.2f} d={d:5d} | "
          f"R1={R1:.4f} (theory {a:.4f})  R2={R2:.4f} (theory~{b+J:.4f})  "
          f"R3={R3:.4f}  R4={R4:.4f}")
    return R1, R2, R3, R4, L

print("sine kernel m_k(1):   1.0000   4/3=1.3333   2.0000   13/4=3.2500")
print("(R3, R4 are unconditionally unknown; theory columns cover only k=1,2)")
print()
rows = []

z1 = np.loadtxt("data/zeros1.txt")
T = 4000.0
L = np.log(T / (2 * np.pi))
z = z1[(z1 > T - 60) & (z1 <= 2 * T + 60)]
rows.append(moments(z, L, "[4000, 8000]"))

for path, label in [("data/zeros3.txt", "height 2.7e11 (#10^12)"),
                    ("data/zeros4.txt", "height 1.4e20 (#10^21)"),
                    ("data/zeros5.txt", "height 1.4e21 (#10^22)")]:
    off, base = load_offsets(path)
    L = np.log(base / (2 * np.pi))
    rows.append(moments(np.sort(off), L, label))

# extrapolation in 1/L towards m_k
print()
print("linear extrapolation in 1/L (least squares over the four heights):")
invL = np.array([1 / r[4] for r in rows])
for k in range(4):
    y = np.array([r[k] for r in rows])
    A = np.vstack([np.ones_like(invL), invL]).T
    coef, *_ = np.linalg.lstsq(A, y, rcond=None)
    print(f"  R{k+1}(1/L -> 0) = {coef[0]:.4f}   "
          f"(m_{k+1}(1) = {[1.0, 4/3, 2.0, 13/4][k]:.4f})")
