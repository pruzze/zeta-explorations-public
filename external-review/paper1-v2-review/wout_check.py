import math
exec(open("weight_checks.py").read().split("for k in (2, 3):")[0])  # reuse gl_nodes, integrate, G, w
def Psi(d, k, s):
    return integrate(lambda v: G(s, v)*(1+2*v+4*v*v)**k, d, d+10*s)
k = 2; Ck = 32.0; Ckp = 124.0
for s in (1.0, 0.3, 0.1):
    worst_psi = max(Psi(d, k, s)/(Ck*math.exp(-d*d/(2*s*s))) for d in [i*0.05*s for i in range(0, 200)])
    print(f"sigma={s}: max Psi_2(d)/(32 e^(-d^2/2sigma^2)) = {worst_psi:.4f}")
for T in (1.0, 3.0):
    for s in (0.3, 0.1):
        def Wout(t):
            f = lambda u: G(2*s, t-u)
            return Ckp*(integrate(f, T, T+s) + integrate(f, -T-s, -T))
        ratio = max(w(t, k, s, T)/Wout(t) for t in [T + 1e-9 + i*0.02*s for i in range(0, 400)])
        psi_ratio = max(Psi(t-T, k, s)/Wout(t) for t in [T + 1e-9 + i*0.02*s for i in range(0, 400)])
        print(f"T={T} sigma={s}: max_{{t>T}} w/W_out = {ratio:.4f}, max Psi_2(|t|-T)/W_out = {psi_ratio:.4f}  (C'_2 = 124)")
