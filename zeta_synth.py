"""
Synthetic configurations a la §8(5)-(6): test the inertia certificates
  n_+(Ghat) <= s1 + s2 + p          (Prop 4.1 / Sylvester)
  s1 >= 4 tr Ghat - 2 N(I') - ||Ghat||_F^2   (rank-trace, Prop 4.4(ii))
  s1 >= 2C - N(I')                  (the Cauchy-Schwarz variant)
on (a) genuine zeros, (b) off-the-line paired variants.

A pair {1/2+delta+i*gamma, 1/2-delta+i*gamma} contributes 2 Re[v v^T],
v_k = phihat(gamma - i*delta - tau_k)  -- a signature-(1,1) block.
"""
import numpy as np

src = open("zeta_gram.py").read()
# the marker below is parsed text, not display text: it must match the
# section header in zeta_gram.py verbatim, so the two are translated together.
exec(src.split("# ---------------- the zero side")[0])   # parameters + phihat

zeros = np.loadtxt("data/zeros1.txt")
gam = zeros[zeros < 2600.0]
D0 = np.sqrt(T)
inI = (gam > T - D0) & (gam <= 2 * T + D0)      # I' = [T-sqrt(T), 2T+sqrt(T)]
unit = a_const * L**2                            # eigenvalue 1 = isolated simple zero

def build(single_idx, pair_idx, delta):
    """G for a configuration: singles on the line + pairs at depth delta."""
    G = np.zeros((d, d))
    if len(single_idx):
        B = phihat(gam[None, single_idx] - tau[:, None])
        G += B @ B.T
    if len(pair_idx):
        V = phihat(gam[None, pair_idx] - 1j * delta - tau[:, None])
        G += 2 * np.real(V @ V.T)
    return G / unit

def report(name, single_idx, pair_idx, delta):
    Gh = build(single_idx, pair_idx, delta)
    eig = np.linalg.eigvalsh(Gh)
    theta = 0.01
    npos = int(np.sum(eig > theta))
    s1 = int(np.sum(inI[single_idx]))            # simple, on the line, in I'
    p = int(np.sum(inI[pair_idx]))               # pairs in I'
    NIp = s1 + 2 * p                             # N(I') with multiplicity
    tr = np.trace(Gh); fro2 = np.sum(Gh * Gh)
    C = tr**2 / fro2
    cert_rt = 4 * tr - 2 * NIp - fro2            # rank-trace: <= s1 (+ tail error)
    cert_cs = 2 * C - NIp                        # Cauchy-Schwarz: <= s1
    ok1 = npos <= s1 + p + 5                     # +tail margin
    print(f"{name:36s} s1={s1:4d} p={p:4d} N(I')={NIp:5d} | "
          f"n_+({theta})={npos:4d} {'<=' if ok1 else '>!'} s1+p={s1+p:4d} | "
          f"rt-cert={cert_rt:8.1f} cs-cert={cert_cs:8.1f}  (both <= s1)")
    return npos, cert_rt, cert_cs

n = len(gam)
alla = np.arange(n)
tom = np.array([], dtype=int)

print(f"I' = ({T-D0:.1f}, {2*T+D0:.1f}],  d = {d},  theta = 0.01\n")
report("true zeros (all simple)", alla, tom, 0.0)
for dep in [1e-4, 0.2, 0.45]:
    report(f"all paired, depth {dep}", tom, alla, dep)
report("every other paired, depth 0.05", alla[::2], alla[1::2], 0.05)
report("50% simple + 25% paired, depth 0.1", alla[::2], alla[1::4], 0.1)
