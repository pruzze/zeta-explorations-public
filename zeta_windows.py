"""
Three experiments on top of the verified Gram machinery:

1. COLLAPSE: a stacked 2-window system (flat + MT) has the same
   (tr, ||.||_F) as ONE window with v_eff = phi_flat^2 + phi_MT^2  =>
   multi-window buys nothing for the two-trace reading.
2. THEOREM D LIVE: the interior certificate  cert = 2 N(I') - ||Ghat||_F^2
   for the flat and the Montgomery-Taylor window on actual zeros,
   T = 600 ... 25000. Asymptotic targets: 2/3 = 0.6667 and 0.67250.
3. HL* PROBE: normalised moments R_k = tr(Gtilde^k)/(d l1^k), k=1..4,
   against the sine kernel's m_k(1) = 1, 4/3, 2, 13/4  (k=3,4 are
   UNCONDITIONALLY out of reach -- here we measure them on real data).
"""
import numpy as np

zeros_all = np.loadtxt("data/zeros1.txt")     # 100k zeros, gamma < 74921

# ---------- window profiles on s in [-1/2, 1/2] ---------------------------
def ramp(x):                              # C3 profile, 0->1 on [0,1]
    x = np.clip(x, 0.0, 1.0)
    return x - np.sin(2 * np.pi * x) / (2 * np.pi)

def taper(s, eta):                        # flat-top window in s-space
    return ramp((0.5 - np.abs(s)) / (eta / 2))

S = np.linspace(0, 0.5, 4001)             # even functions: half the axis does
DS = S[1] - S[0]

def profiles(eta):
    t = taper(S, eta)
    phi_flat = t
    phi_mt = np.sqrt(np.maximum(np.cos(np.sqrt(2) * S), 0.0)) * t
    phi_eff = np.sqrt(phi_flat**2 + phi_mt**2)
    return {"flat": phi_flat, "MT": phi_mt, "eff(flat+MT)": phi_eff}

# ---------- phi-hat and Phi=(phi^2)^ as interpolators ---------------------
def hat_interp(f_s, L, rmax=80.0, dr=1e-3):
    """fhat(r) = 2L * int_0^{1/2} f(s) cos(r L s) ds, on an r-grid, Simpson."""
    wsimp = np.ones_like(S); wsimp[1:-1:2] = 4; wsimp[2:-1:2] = 2
    wsimp = wsimp * (DS / 3) * f_s
    rg = np.arange(0.0, rmax + dr / 2, dr)
    out = np.empty_like(rg)
    chunk = 4000
    for i0 in range(0, len(rg), chunk):
        i1 = min(i0 + chunk, len(rg))
        out[i0:i1] = 2 * L * (np.cos(np.outer(rg[i0:i1] * L, S)) @ wsimp)
    return rg, out

def make_eval(rg, vals):
    rmax = rg[-1]
    def ev(r):
        r = np.abs(r)
        return np.where(r <= rmax, np.interp(r, rg, vals), 0.0)
    return ev

# =========================================================================
# 1. THE COLLAPSE: explicit stack matrix vs one-window matrix, T = 600
# =========================================================================
T = 600.0
L = np.log(T / (2 * np.pi))
d = int(np.floor(L * T / (2 * np.pi)))
tau = T + (2 * np.pi / L) * np.arange(d)
gam = zeros_all[zeros_all < 2600.0]
D0 = np.sqrt(T)
Np = int(np.sum((gam > T - D0) & (gam <= 2 * T + D0)))

pr = profiles(0.2)
ev = {}
for name, f in pr.items():
    rg, vals = hat_interp(f, L)
    ev[name] = make_eval(rg, vals)
a_of = {name: 2 * np.trapezoid(f**2, S) for name, f in pr.items()}

def gram(name):
    B = ev[name](gam[None, :] - tau[:, None])
    return B @ B.T

G1, G2, Geff = gram("flat"), gram("MT"), gram("eff(flat+MT)")
u_stack = (a_of["flat"] + a_of["MT"]) * L**2
u_eff = a_of["eff(flat+MT)"] * L**2         # = u_stack (same v_eff mass)

tr_stack = (np.trace(G1) + np.trace(G2)) / u_stack
fro_stack = (np.sum(G1 * G1) + 2 * np.sum((ev["flat"](gam[None, :] - tau[:, None])
             @ ev["MT"](gam[None, :] - tau[:, None]).T)**2 * 0)  # cross-blocks below
             + np.sum(G2 * G2)) / u_stack**2
# the cross-blocks G12 = B1 B2^T enter the big matrix's Frobenius norm:
B1 = ev["flat"](gam[None, :] - tau[:, None])
B2 = ev["MT"](gam[None, :] - tau[:, None])
G12 = B1 @ B2.T
fro_stack = (np.sum(G1 * G1) + 2 * np.sum(G12 * G12) + np.sum(G2 * G2)) / u_stack**2

tr_eff = np.trace(Geff) / u_eff
fro_eff = np.sum(Geff * Geff) / u_eff**2

print("=" * 72)
print("1. COLLAPSE TEST (T=600): stack(flat,MT), dim 2d=870  vs  eff window, dim d=435")
print(f"   tr Ghat:      stack = {tr_stack:.6f}   eff = {tr_eff:.6f}   "
      f"rel.diff = {abs(tr_stack-tr_eff)/tr_eff:.2e}")
print(f"   ||Ghat||_F^2: stack = {fro_stack:.6f}   eff = {fro_eff:.6f}   "
      f"rel.diff = {abs(fro_stack-fro_eff)/fro_eff:.2e}")
print(f"   cert = 4tr - 2N' - fro:  stack = {4*tr_stack-2*Np-fro_stack:8.2f}   "
      f"eff = {4*tr_eff-2*Np-fro_eff:8.2f}")

# =========================================================================
# 2. THEOREM D LIVE: interior certificate via pair sums, increasing T
# =========================================================================
print()
print("=" * 72)
print("2. INTERIOR CERTIFICATE  cert/N' = 2 - Sum_pairs Phi(dg)^2/(L Phi(0))^2 / N'")
print("   targets (T->oo):  flat 2/3 = 0.66667,  MT 0.67250  (Theorem D)")
print()
XCUT = 50.0

def cert_kernel(v_s, T):
    """v_s = phi^2 on the S-grid; interior reading over the zeros in I'."""
    L = np.log(T / (2 * np.pi))
    rg, Phi = hat_interp(v_s, L)          # Phi(x) = L int v e^{ixLs}, real even
    Phi0 = Phi[0]
    D0 = np.sqrt(T)
    z = zeros_all[(zeros_all > T - D0) & (zeros_all <= 2 * T + D0)]
    n = len(z)
    # pair sum |gi-gj| <= XCUT via two pointers
    hi = np.searchsorted(z, z + XCUT)
    frosum = n * Phi0**2                   # the diagonal
    for i in range(n):
        j1 = hi[i]
        if j1 > i + 1:
            dx = z[i + 1:j1] - z[i]
            frosum += 2 * np.sum(np.interp(dx, rg, Phi)**2)
    fro = frosum / (Phi0)**2               # unit: (L*a*L)^2 = Phi0^2*L^2... note
    # Phi0 = L*a  =>  unit aL^2 = L*Phi0/L... : ||Ghat||^2 = frosum/(L a L^2)^2*L^2
    # correct: ||Ghat||_F^2 = Sum Phi^2 * L^2 / (aL^2)^2 = Sum Phi^2 / Phi0^2
    cert = 2 * n - fro
    return n, fro / n, cert / n

pr02 = profiles(0.2)
v_flat = pr02["flat"]**2
v_mt = pr02["MT"]**2
print(f"{'T':>7} {'N(I_prim)':>9} | {'fro/N flat':>10} {'cert/N flat':>11} | "
      f"{'fro/N MT':>10} {'cert/N MT':>11}")
for T_ in [600.0, 1500.0, 4000.0, 10000.0, 25000.0]:
    n1, f1, c1 = cert_kernel(v_flat, T_)
    n2, f2, c2 = cert_kernel(v_mt, T_)
    print(f"{T_:7.0f} {n1:9d} | {f1:10.4f} {c1:11.4f} | {f2:10.4f} {c2:11.4f}")

# =========================================================================
# 3. HL* PROBE: moments R_k against the sine kernel's m_k(1) = 1, 4/3, 2, 13/4
# =========================================================================
print()
print("=" * 72)
print("3. MOMENTS R_k = tr(Gtilde^k)/(d l1^k)  (Gtilde = G/L, sharp window eta=0.05)")
print("   sine kernel prediction m_k(1): 1.0000, 1.3333, 2.0000, 3.2500")
print("   (k=3,4 need Hardy-Littlewood strength -- unconditionally unknown!)")
print()
phi_sharp = taper(S, 0.05)
for T_ in [2000.0, 4000.0]:
    L = np.log(T_ / (2 * np.pi))
    l1 = L + 2 * np.log(2) - 1
    d_ = int(np.floor(L * T_ / (2 * np.pi)))
    tau_ = T_ + (2 * np.pi / L) * np.arange(d_)
    rg, vals = hat_interp(phi_sharp, L)
    evs = make_eval(rg, vals)
    zmax = 2 * T_ + 400
    g = zeros_all[zeros_all < zmax]
    B = evs(g[None, :] - tau_[:, None])
    Gt = (B @ B.T) / L
    Gt2 = Gt @ Gt
    R = [np.trace(Gt) / (d_ * l1),
         np.sum(Gt * Gt) / (d_ * l1**2),
         np.sum(Gt2 * Gt) / (d_ * l1**3),
         np.sum(Gt2 * Gt2) / (d_ * l1**4)]
    print(f"   T={T_:6.0f} (d={d_:5d}):  R_1={R[0]:.4f}  R_2={R[1]:.4f}  "
          f"R_3={R[2]:.4f}  R_4={R[3]:.4f}")
