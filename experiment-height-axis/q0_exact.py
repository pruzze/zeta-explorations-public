"""Exact q0 for the INTEGRATED theorem (post W1 + window swap) — the
computation VERDICT-W1 item 4 demanded before any admissibility-table
entry. Models the A8-analogue at window T = (log q)^{1+eps}:

  ERR(q) := offdiag + 4*D0/T + 4*l/T + 4/sqrt(q) + lens + bulkerr
  condition: ERR(q) < H(lambda(q)),  H(lam) = 2 - 1/lam - lam/3

with the corrected constants of VERDICT-W1:
  offdiag = 2*pi * c_pair*4*pi*b*16.485 * (log q)^2 / (T*l),
    c_pair in {1,2} (pair-count convention, pinned at integration), b = 1
  lens    = 2*W*D(2qW)*log(2X)/sqrt(q-1),  W = (2+log q)^9,
    D(y) = exp(1.0660*log y/ max(loglog y, 1))   [Nicolas-Robin]
  bulkerr = 39.41*(2+log q)^4 / sqrt(W)
  D0: Ingham (honest slope c_I = 0.3897, in-repo verified):
        root of 2*c_I*D0/log^2(2+D0) = (lam*l/2)*(1+eps0/4)
      K-box: D0 = e*ceil((lam*l/4)*(1+eps0/4))
  A7-analogue (separate condition, v2.1 constants):
      C_dbl*C_E^2*(C_col + sqrt(C_col)*(C4+C5))*L*log(qT)
        *exp(-lam*eps0*l/8) <= 1
    Ingham: C_dbl=4, C_E=1, C_col=10, C4+C5=327  (+2*C5 far-block absorb -> use 378 conservative)
    K-box:  C_dbl=3.1, C_E=1, C_col=1, C4+C5 = 4*sqrt(K)*(log(5K)-1)+8*sqrt(K)  (honest sqrt-K scaling, conservative)
Every constant traces to VERDICT-W1/VERDICT-TAIL/v2_pending_check.
"""
import math

def H(lam): return 2 - 1/lam - lam/3

def D0_ingham(l, lam, eps0, cI=0.3897):
    target=(lam*l/2)*(1+eps0/4)
    lo,hi=10.0,1e12
    for _ in range(200):
        mid=math.sqrt(lo*hi)
        if 2*cI*mid/math.log(2+mid)**2 < target: lo=mid
        else: hi=mid
    return hi

def err_total(lgq, eps_win, eps0, c_pair, window):
    lq=lgq*math.log(10)
    LL=math.log(lq)
    lam=1-1/LL
    T=lq**(1+eps_win)
    l=lq+math.log(T)-math.log(2*math.pi)
    L=lam*l  # never form X = e^L; only log(2X) = log 2 + L is needed
    if window=='ingham': D0=D0_ingham(l,lam,eps0)
    else:
        K=math.ceil((lam*l/4)*(1+eps0/4)); D0=math.e*K
    offdiag=2*math.pi*c_pair*4*math.pi*16.485*lq**2/(T*l)
    W=(2+lq)**9
    lgy=lq+math.log(2*W)          # log(2qW)
    log2X=math.log(2)+L           # log(2X)
    lg_lens=math.log(2*W)+1.0660*lgy/max(math.log(lgy),1.0)+math.log(log2X)-0.5*lq
    lens=math.exp(lg_lens) if lg_lens<700 else float('inf')
    bulk=39.41*(2+lq)**4/math.sqrt(W)
    return offdiag+4*D0/T+4*l/T+4*math.exp(-0.5*lq)+lens+bulk, lam, D0, T, l, L

def A7ok(lgq, eps_win, eps0, window):
    lq=lgq*math.log(10); LL=math.log(lq); lam=1-1/LL
    T=lq**(1+eps_win); l=lq+math.log(T)-math.log(2*math.pi); L=lam*l
    if window=='ingham': C=4*1*(10+math.sqrt(10)*378)
    else:
        K=math.ceil((lam*l/4)*(1+eps0/4))
        C=3.1*(1+4*math.sqrt(K)*(max(math.log(5*K)-1,1))+8*math.sqrt(K))
    val=math.log(C)+math.log(L)+math.log(math.log(math.exp(min(lq,700))*T) if lq<700 else lq+math.log(T))-lam*eps0*l/8
    return val<=0

def root(eps_win, eps0, c_pair, window):
    lo,hi=2.0,2.0e7
    for _ in range(300):
        mid=0.5*(lo+hi)
        e,_lam,_d0,_t,_l,_L=err_total(mid,eps_win,eps0,c_pair,window)
        ok = e < H(1-1/math.log(mid*math.log(10))) and A7ok(mid,eps_win,eps0,window)
        if ok: hi=mid
        else: lo=mid
    return hi

print(f"{'window':>7} {'eps_win':>7} {'eps0':>4} {'c_pair':>6} {'log10 q0':>10}")
for window in ('ingham','kbox'):
    for eps_win in (0.5,1.0,1.5,2.0):
        for c_pair in (1,2):
            eps0=2
            r=root(eps_win,eps0,c_pair,window)
            print(f"{window:>7} {eps_win:>7} {eps0:>4} {c_pair:>6} {r:>10.1f}")
# reference: the published theorem's A7-binding q0 at eps0=2 was 10^77.14
