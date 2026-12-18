"""Exact certificate of Lemma 6.3 of xu-family.tex.

Standard library only (fractions); run as  python3 -I certificate.py > certificate.log

Inputs, from the definitions of Xu (arXiv:2611.34546v2):
  g_8(z) = 1 - (12/125) Leg_2(2z) + (17/1000) Leg_4(2z) on [-1/2, 1/2]  (his (3.2)),
  k = g_8 * g_8 (autocorrelation, supported on [-1, 1]),
  b_j(v) = int_{1/2}^v Leg_j(4z - 1) dz, j = 0, ..., 11  (his (2.2)),
and the formulas of Section 6.1 of xu-family.tex for a pair (theta, psi):
  f_j(u) = b_j(u/(2 theta)) on [0, theta], 0 beyond;  k_psi(u) = k(u/psi)/psi on [0, psi];
  A_P  = f(0)/2 + int_0^theta f,
  V_PR = (f_P(0) f_R(0) + int_0^theta f_P' f_R')/12,
  mu   = -int_0^psi u k_psi(u) du,  V_J = int_0^psi u k_psi(u)^2 du - mu^2,
  C_P  = int_0^psi k_psi(u) c_f(u) du,
         c_f(u) = (f(0) - f(u))/2 + int_0^u f - (f(0)/2)(u + u^2),
  a    = 1 - k_psi(0)/2,
  m = (A_{P_0}, ..., A_{P_11}, mu + a),  Sigma = [[V, C], [C^T, V_J]],  G = Sigma + m m^T.
"""

from fractions import Fraction as Fr

# ---------- polynomials: lists of Fractions, index = degree ----------

def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def padd(p, r):
    n = max(len(p), len(r))
    return trim([(p[i] if i < len(p) else 0) + (r[i] if i < len(r) else 0) for i in range(n)])

def pscale(p, c):
    return trim([c * x for x in p])

def pmul(p, r):
    out = [Fr(0)] * (len(p) + len(r) - 1)
    for i, x in enumerate(p):
        if x:
            for j, z in enumerate(r):
                out[i + j] += x * z
    return trim(out)

def ppow(p, n):
    out = [Fr(1)]
    for _ in range(n):
        out = pmul(out, p)
    return out

def pcomp(p, r):
    """p(r(x))"""
    out = [Fr(0)]
    for c in reversed(p):
        out = padd(pmul(out, r), [c])
    return out

def peval(p, x):
    s = Fr(0)
    for c in reversed(p):
        s = s * x + c
    return s

def pint(p):
    """antiderivative vanishing at 0"""
    return trim([Fr(0)] + [c / (i + 1) for i, c in enumerate(p)])

def pder(p):
    return trim([i * c for i, c in enumerate(p)][1:] or [Fr(0)])

def defint(p, a, b):
    P = pint(p)
    return peval(P, b) - peval(P, a)

X = [Fr(0), Fr(1)]

def legendre(n):
    P0, P1 = [Fr(1)], X[:]
    if n == 0:
        return P0
    for k in range(1, n):
        P0, P1 = P1, padd(pscale(pmul(X, P1), Fr(2 * k + 1, k + 1)), pscale(P0, Fr(-k, k + 1)))
    return P1

# ---------- Xu's kernel g_8 and k = g_8 * g_8 ----------

def g8():
    two_z = [Fr(0), Fr(2)]
    return padd(padd([Fr(1)], pscale(pcomp(legendre(2), two_z), Fr(-12, 125))),
                pscale(pcomp(legendre(4), two_z), Fr(17, 1000)))

def autocorrelation(g):
    """k(u) = int_{u-1/2}^{1/2} g(z) g(u - z) dz for 0 <= u <= 1, as a polynomial in u.
    Bivariate polynomials: dict (i, j) -> coefficient of z^i u^j."""
    # g(u - z) = sum_n g_n (u - z)^n
    B = {}
    for n, gn in enumerate(g):
        if gn == 0:
            continue
        # (u - z)^n = sum_i C(n,i) (-z)^i u^(n-i)
        c = Fr(1)
        for i in range(n + 1):
            if i > 0:
                c = c * (n - i + 1) / i
            key = (i, n - i)
            B[key] = B.get(key, Fr(0)) + gn * c * (-1) ** i
    # multiply by g(z)
    Bg = {}
    for (i, j), v in B.items():
        for m, gm in enumerate(g):
            if gm:
                key = (i + m, j)
                Bg[key] = Bg.get(key, Fr(0)) + v * gm
    # integrate in z from u - 1/2 to 1/2
    k = [Fr(0)]
    lower = [Fr(-1, 2), Fr(1)]          # u - 1/2
    for (i, j), v in Bg.items():
        # int z^i dz = z^(i+1)/(i+1)
        upper_val = Fr(1, 2) ** (i + 1) / (i + 1)
        low = pscale(ppow(lower, i + 1), Fr(1, i + 1))
        term = padd([upper_val], pscale(low, Fr(-1)))       # polynomial in u
        term = pmul(term, [Fr(0)] * j + [Fr(1)])            # times u^j
        k = padd(k, pscale(term, v))
    return k

# ---------- Xu's tapers b_j ----------

def taper(j):
    leg = pcomp(legendre(j), [Fr(-1), Fr(4)])   # Leg_j(4z - 1)
    I = pint(leg)
    return padd(I, [-peval(I, Fr(1, 2))])          # int_{1/2}^v

# ---------- exact linear algebra ----------

def solve(M, b):
    n = len(M)
    A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [x - f * z for x, z in zip(A[r], A[c])]
    return [A[i][n] / A[i][i] for i in range(n)]

def ldl_pivots(M):
    n = len(M)
    A = [row[:] for row in M]
    piv = []
    for c in range(n):
        p = A[c][c]
        piv.append(p)
        if p == 0:
            return piv
        for r in range(c + 1, n):
            f = A[r][c] / p
            A[r] = [x - f * z for x, z in zip(A[r], A[c])]
    return piv

def dot(u, v):
    return sum(x * z for x, z in zip(u, v))

def matvec(M, v):
    return [dot(row, v) for row in M]

# ---------- the inputs at (theta, psi) ----------

G8 = g8()
K8 = autocorrelation(G8)
TAPERS = [taper(j) for j in range(12)]

def inputs(theta, psi):
    assert 0 < theta <= Fr(1, 2) and theta <= psi <= 1
    fs = [pcomp(b, [Fr(0), 1 / (2 * theta)]) for b in TAPERS]          # f_j on [0, theta]
    kpsi = pscale(pcomp(K8, [Fr(0), 1 / psi]), 1 / psi)                # k_psi on [0, psi]
    A = [peval(f, 0) / 2 + defint(f, 0, theta) for f in fs]
    V = [[(peval(f, 0) * peval(h, 0) + defint(pmul(pder(f), pder(h)), 0, theta)) / 12
          for h in fs] for f in fs]
    mu = -defint(pmul(X, kpsi), 0, psi)
    EJ2 = defint(pmul(X, pmul(kpsi, kpsi)), 0, psi)
    VJ = EJ2 - mu * mu
    a = 1 - peval(kpsi, 0) / 2
    C = []
    for f in fs:
        f0, If = peval(f, 0), defint(f, 0, theta)
        quad = [Fr(0), f0 / 2, f0 / 2]                                  # (f(0)/2)(u + u^2)
        c_in = padd(padd(pscale(padd([f0], pscale(f, -1)), Fr(1, 2)), pint(f)), pscale(quad, -1))
        c_out = padd([f0 / 2 + If], pscale(quad, -1))
        C.append(defint(pmul(kpsi, c_in), 0, theta) + defint(pmul(kpsi, c_out), theta, psi))
    n = 13
    m = A + [mu + a]
    Sigma = [[V[i][j] if i < 12 and j < 12 else None for j in range(n)] for i in range(n)]
    for i in range(12):
        Sigma[i][12] = Sigma[12][i] = C[i]
    Sigma[12][12] = VJ
    G = [[Sigma[i][j] + m[i] * m[j] for j in range(n)] for i in range(n)]
    return dict(A=A, V=V, C=C, mu=mu, EJ2=EJ2, VJ=VJ, a=a, m=m, Sigma=Sigma, G=G, kpsi0=peval(kpsi, 0))

def kappa(inp, beta):
    m, G = inp["m"], inp["G"]
    return 2 * dot(beta, m) - dot(beta, matvec(G, beta))

def show(name, x):
    print(f"{name} = {x}" + (f"  (= {float(x):.15g})" if isinstance(x, Fr) else ""))

def main():
    print("certificate.py: exact rationals (fractions), standard library only")
    print("g_8 coefficients (z^0..):", [str(c) for c in G8])
    print("k = g_8 * g_8 coefficients on [0,1] (u^0..):", [str(c) for c in K8])
    show("int g_8 over [-1/2,1/2]", defint(G8, Fr(-1, 2), Fr(1, 2)))
    show("k(0) = int g_8^2", peval(K8, 0))
    show("check int g_8^2 directly", defint(pmul(G8, G8), Fr(-1, 2), Fr(1, 2)))
    show("k(1)", peval(K8, 1))
    print("P_j(1) = b_j(0), j = 0..11:", [str(peval(b, 0)) for b in TAPERS])

    th, ps = Fr(1, 2), Fr(1)
    I = inputs(th, ps)
    print("\n== (theta, psi) = (1/2, 1) ==")
    print("A =", [str(x) for x in I["A"]])
    V = I["V"]
    offdiag = [(i, j) for i in range(12) for j in range(12) if i != j and V[i][j] != 0]
    print("V diagonal =", [str(V[i][i]) for i in range(12)], " nonzero off-diagonal entries:", offdiag)
    print("V_jj == 1/(24(2j+1)) + delta_j0/48:",
          all(V[j][j] == Fr(1, 24 * (2 * j + 1)) + (Fr(1, 48) if j == 0 else 0) for j in range(12)))
    print("C =", [str(x) for x in I["C"]])
    show("mu", I["mu"]); show("E|J|^2 limit int u k^2", I["EJ2"]); show("V_J", I["VJ"]); show("a", I["a"])
    piv = ldl_pivots(I["Sigma"])
    print("LDL pivots of Sigma:", [str(p) for p in piv])
    print("all pivots positive (Sigma positive definite):", all(p > 0 for p in piv))
    print("all pivots of G positive:", all(p > 0 for p in ldl_pivots(I["G"])))

    Vm = [row[:] for row in V]
    A, C = I["A"], I["C"]
    VinvA, VinvC = solve(Vm, A), solve(Vm, C)
    K0 = dot(A, VinvA)
    show("A^T V^-1 A", K0)
    show("detectors alone K0/(1+K0)", K0 / (1 + K0))
    gap = I["mu"] + I["a"] - dot(A, VinvC)
    DJ = I["VJ"] - dot(C, VinvC)
    show("gap", gap); show("D_J", DJ)
    print("D_J equals the last LDL pivot:", DJ == piv[-1])
    Kc = K0 + gap * gap / DJ
    show("K", Kc)
    c2 = Kc / (1 + Kc)
    show("c_2 = K/(1+K)", c2)
    beta = solve(I["G"], I["m"])
    show("m^T G^-1 m", dot(beta, I["m"]))
    print("m^T Sigma^-1 m == A^T V^-1 A + gap^2/D_J:", dot(I["m"], solve(I["Sigma"], I["m"])) == Kc)
    print("kappa(1/2,1;beta*) == K/(1+K):", kappa(I, beta) == c2)
    tau = gap / (DJ * (1 + Kc))
    show("tau = gap/(D_J(1+K))", tau)
    print("last entry of beta* == tau:", beta[-1] == tau)
    show("optimal taper f(0) = sum_j beta*_j b_j(0)", sum(beta[j] * peval(TAPERS[j], 0) for j in range(12)))
    target = Fr(42877250366431111605585433888831, 60615489899628230622489900636273)
    print("c_2 == 42877250366431111605585433888831/60615489899628230622489900636273:", c2 == target)
    show("c_2 - 19/27", c2 - Fr(19, 27))
    show("c_2 - 0.6799036 (Kim)", c2 - Fr(6799036, 10**7))

    print("\n== fixed exponents, endpoint vector beta* ==")
    for th2, ps2 in [(Fr(4999, 10000), Fr(9999, 10000)), (Fr(499, 1000), Fr(999, 1000)),
                     (Fr(49, 100), Fr(99, 100)), (Fr(9, 20), Fr(19, 20)), (Fr(2, 5), Fr(9, 10))]:
        J = inputs(th2, ps2)
        k = kappa(J, beta)
        pd = all(p > 0 for p in ldl_pivots(J["Sigma"]))
        own = dot(solve(J["G"], J["m"]), J["m"])
        print(f"(theta, psi) = ({th2}, {ps2}): kappa(beta*) = {float(k):.12f}, "
              f"Sigma positive definite: {pd}, own optimum - kappa(beta*) = {float(own - k):.2e}")

if __name__ == "__main__":
    main()
