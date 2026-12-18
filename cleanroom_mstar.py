"""
THE CLEANROOM COMPUTATION (§4g:1e): M*(d) EXACTLY, per primitive
character, for general modulus d — settles the slope-1.38 question.

Character construction: d = 2^a * prod p^k; (Z/p^k)* cyclic (odd p),
(Z/2)* trivial, (Z/4)* = C2, (Z/2^a)* = C2 x C_{2^{a-2}} (a >= 3).
Characters = products over the cyclic parts of the CRT factors.
Primitivity: chi is primitive <=> for every prime p | d, chi is
non-trivial on the kernel {u = 1 mod d/p}.

Compare: (i) M*_exact vs the Mobius reconstruction (mdd_profile),
(ii) M*_exact/(phi*(d) sum' b^2) against the MS law (log d + B)/L.
"""
import numpy as np
from k1_choke import primes_up_to

def factorize(d):
    out = []
    for p in range(2, int(d**0.5)+1):
        if d % p == 0:
            k = 0
            while d % p == 0: d //= p; k += 1
            out.append((p, k))
    if d > 1: out.append((d, 1))
    return out

def primitive_root_mod_pk(p, k):
    pk = p**k
    phi = pk - pk//p
    # prime factors of phi
    fs = [f for f, _ in factorize(phi)]
    for g in range(2, pk):
        if g % p == 0: continue
        if all(pow(g, phi//f, pk) != 1 for f in fs):
            return g
    raise RuntimeError

def unit_group_structure(d):
    """Returns (units, dlog matrix, orders): unit u ->
    exponent tuple; characters = all exponent combinations."""
    facs = factorize(d)
    gens = []   # (modulus_pk, generator, order) per cyclic part
    for p, k in facs:
        pk = p**k
        if p == 2:
            if k == 1: continue
            elif k == 2: gens.append((4, 3, 2))
            else:
                gens.append((pk, pk-1, 2))          # -1
                gens.append((pk, 3, pk//4))          # 3, order 2^{k-2}
        else:
            g = primitive_root_mod_pk(p, k)
            gens.append((pk, g, pk - pk//p))
    units = np.array([u for u in range(1, d) if np.gcd(u, d) == 1])
    idx = {int(u): i for i, u in enumerate(units)}
    nG = len(gens)
    dlog = np.zeros((len(units), nG), dtype=np.int64)
    for j, (pk, g, order) in enumerate(gens):
        # dlog in this factor: enumerate g^t mod pk (and for 2^k>=8:
        # the two generators are handled separately via +-3^t)
        pass
    # build the dlogs per CRT factor properly (special case 2^k >= 8)
    col = 0
    for p, k in facs:
        pk = p**k
        if p == 2 and k >= 3:
            # u mod 2^k = (-1)^e0 * 3^e1
            table = {}
            v = 1
            for t in range(pk//4):
                table[v] = (0, t); table[pk - v] = (1, t)
                v = v*3 % pk
            for i, u in enumerate(units):
                e0, e1 = table[int(u) % pk]
                dlog[i, col] = e0; dlog[i, col+1] = e1
            col += 2
        elif p == 2 and k == 2:
            for i, u in enumerate(units):
                dlog[i, col] = 0 if int(u) % 4 == 1 else 1
            col += 1
        elif p == 2 and k == 1:
            continue
        else:
            g = primitive_root_mod_pk(p, k)
            order = pk - pk//p
            table = {}
            v = 1
            for t in range(order):
                table[v] = t; v = v*g % pk
            for i, u in enumerate(units):
                dlog[i, col] = table[int(u) % pk]
            col += 1
    orders = []
    for p, k in facs:
        pk = p**k
        if p == 2 and k >= 3: orders += [2, pk//4]
        elif p == 2 and k == 2: orders += [2]
        elif p == 2 and k == 1: pass
        else: orders += [pk - pk//p]
    return units, dlog[:, :len(orders)], orders

def all_characters(d):
    """Character matrix M[chi, unit index] + primitivity mask."""
    units, dlog, orders = unit_group_structure(d)
    nU = len(units)
    # exponent combinations
    grids = np.meshgrid(*[np.arange(o) for o in orders], indexing="ij")
    exps = np.stack([g.ravel() for g in grids], axis=1)  # (nChi, nG)
    phase = (exps[:, None, :] * dlog[None, :, :] / np.array(orders)[None, None, :])
    M = np.exp(2j*np.pi*np.sum(phase, axis=2))            # (nChi, nU)
    # primitivity: for each p | d, non-trivial on {u = 1 mod d/p}
    prim = np.ones(M.shape[0], dtype=bool)
    for p, _ in factorize(d):
        dp = d // p
        ker = np.array([i for i, u in enumerate(units) if u % dp == 1 % dp])
        trivial_on_ker = np.all(np.abs(M[:, ker] - 1.0) < 1e-9, axis=1)
        prim &= ~trivial_on_ker
    return units, M, prim

def mstar_exact(d, ps, b):
    units, M, prim = all_characters(d)
    ok = (ps % d != 0) if d > 1 else np.ones(len(ps), bool)
    # class weights on the units
    r = ps[ok] % d
    bv = b[ok]
    idx = -np.ones(d, dtype=int)
    idx[units] = np.arange(len(units))
    keep = idx[r] >= 0
    A = np.zeros(len(units), dtype=complex)
    np.add.at(A, idx[r[keep]], bv[keep])
    S = M[prim] @ A
    return float(np.sum(np.abs(S)**2)), int(prim.sum()), float(np.sum(np.abs(bv)**2))

if __name__ == "__main__":
    import time
    X = 10**6
    ps = primes_up_to(2*X)
    ps = ps[(ps > X) & (ps < 2*X)].astype(np.int64)
    b = np.log(ps)/np.sqrt(ps)
    t0 = time.time()
    # Output strings kept in Swedish verbatim: the archived run log
    # (cleanroom_mstar.log) is tracked evidence; keep them in sync.
    print(f"{'block':>6} {'kvot=M*/(phi* sum b2)':>21} {'MS-pred (logd-4.2)/L':>21}")
    Lbar = float(np.sum(b**2*np.log(ps))/np.sum(b**2))
    for E in [32, 64, 128, 256]:
        num = den = 0.0
        for d in range(E, 2*E):
            m, nprim, sb2 = mstar_exact(d, ps, b)
            if nprim == 0: continue
            num += m
            den += nprim*sb2
        logd = np.log(1.5*E)
        print(f"{E:>6} {num/den:>21.4f} {(logd-4.2)/Lbar:>21.4f}   ({time.time()-t0:.0f}s)")
