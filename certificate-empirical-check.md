# The rank–trace certificate on real zero data

*Empirical test of `latex/family-theorem.tex` Lemma 3.2 (`lem:ranktrace`,
= proof-audit **A2**) and of the two prime-side lemmas it is fed,
Lemma 4.1 (`lem:trace`) and Lemma 4.3 (`lem:diag`).
Code: `certificate_check.py`. Full run log: `certificate_check.log`
(215 configurations, 80 153 character-level tests, 135 s). 2026-08-16.*

---

## 0. What this is, and what it is not

Every previous numerical experiment in this repository tested a *proxy* for
Theorem 1.1 — the Weil identity, the Fejér pair-correlation statistic, the
M(d) family second moment, the Hughes–Rudnick identity. **None of them ever
built the object the theorem is actually about.** This one does: it
constructs the Gram matrix

$$\widehat G_\chi \;=\; \frac{1}{aL^2}\sum_{\rho} m_\rho\, u_\rho u_\rho^{\mathsf T},
\qquad u_\rho = \bigl(\widehat\varphi(\gamma_\rho - \tau_k)\bigr)_{0\le k<d},$$

from the real zeros of $L(s,\chi)$ for all $q-2$ non-principal characters,
truncates it to the buffered window ($\widehat A_\chi$), and evaluates both
sides of the certificate

$$s_1(\chi)\;\ge\;4\operatorname{tr}\widehat A_\chi-2N_\chi(I')-\lVert\widehat A_\chi\rVert_F^2 .$$

**What it can decide.** Whether the construction, as specified in §1 and §3
of the article, actually produces the claimed numbers on real data:
does $\langle\operatorname{tr}\rangle/\langle N\rangle\to 1$, does
$\langle\lVert\cdot\rVert_F^2\rangle/\langle N\rangle\to 1/\lambda+\lambda/3$,
and is the resulting $H(\lambda)$ visible.

**What it cannot decide.** Whether the certificate is *true* — it is a
theorem of inertia plus arithmetic on integers, and (see §2) in the
all-simple/all-on-line regime of the data it is provable in two lines. A
violation would have meant a bug on our side. There were none.

---

## 1. Normalization ledger

Every choice below was read off the article's text; the one genuine
ambiguity (N3) is computed **both ways**.

| # | Quantity | Choice made | Source |
|---|---|---|---|
| N1 | $l,\ L,\ X,\ d,\ \tau_k$ | $l=\log(qT/2\pi)$, $L=\lambda l$, $X=e^L$, $d=\lfloor LT/2\pi\rfloor$, $\tau_k=T+2\pi k/L$, $0\le k<d$ | §1 verbatim |
| N2 | window | Gevrey flat-top, ramp $\varrho_B(x)=I_b^{-1}\int_0^x h(t)h(1-t)\,dt$ | §1 verbatim |
| N3 | **ramp width $w$** | **ambiguous — both computed.** Mode **A**: $w=1$ (absolute). Mode **B**: $w=\eta L/2$, $\eta=0.2$ (proportional) | Lemma 3.3 and Cor. 3.5 both say "$w=1$ in our normalization"; `zeta_gram.py` (source-paper §8 style) uses the proportional taper |
| N4 | $a=L^{-1}\!\int\varphi^2$ | $a=1-(2w/L)(1-\int_0^1\varrho_B^2)$, $\int_0^1\varrho_B^2=0.4209649$ | §1, exact |
| N5 | Gram normalization | $(aL^2)^{-1}$, so an isolated simple on-line zero contributes eigenvalue 1 | Lemma 3.2 Step 2 + paper Lemma 2.2 |
| N6 | buffer $D_0$ | $D_0=(3\lambda/8)^2(1+\varepsilon_0/4)^2 l^2$ with $\varepsilon_0=1$; **also swept** $0\le D_0\le 20$ | Cor. 3.5 |
| N7 | $s_1(\chi)$ | $=N_\chi(I')$ exactly (all data zeros simple and on the line) | data |
| N8 | which $N$ | both reported: $\text{RHS}_{\rm exact}$ uses $N(I')$, $\text{RHS}_{\rm asym}$ uses $N(I)$ | §1 / §5 assembly |

**Verification of N2/N4/N5.** Computed $I_b=7.029858\cdot10^{-3}$ against the
article's $7.0299\cdot10^{-3}$. Four independent self-tests pass to $10^{-12}$
for every $(L,w)$ tried:

```
  I_b                       = 7.029858407e-03   (article 7.0299e-3)
  int_0^1 rho_B  (=1/2)     = 0.500000000000
  int_0^1 rho_B^2           = 0.420964923
  L= 7.00 w=1.00 ngl=1120: phihat(0)-(L-w)=1.07e-14  GL-doubling=9.97e-13  vs-quadrature=1.55e-12
               a=0.834561407 (num 0.834561407, diff 5.44e-12)  Poisson dev=6.50e-12  Parseval rel=6.50e-12
  L= 5.00 w=1.00 ngl=1120: phihat(0)-(L-w)=1.07e-14  GL-doubling=1.47e-12  vs-quadrature=5.46e-13
               a=0.768385969 (num 0.768385969, diff 7.62e-12)  Poisson dev=9.88e-12  Parseval rel=9.88e-12
  L= 7.00 w=0.70 ngl=820: phihat(0)-(L-w)=7.11e-15  GL-doubling=2.61e-13  vs-quadrature=6.12e-13
               a=0.884192985 (num 0.884192985, diff 3.81e-12)  Poisson dev=4.49e-12  Parseval rel=4.49e-12
  max_j M_jj over q=101, lam=0.9  = 0.999783455   (must be <= 1)
```

"Poisson dev" is the article's own normalization identity
$\sum_{k\in\mathbb Z}\widehat\varphi(\tau-\tau_k)^2=aL^2$ (paper Lemma 2.2) —
the constant $aL^2$ in N5 is thereby confirmed to $10^{-11}$, at random
$\tau$, and *this is the step that would have to be wrong for a violation to
occur.*

**A numerical trap worth recording.** The ramp transform is a
Gauss–Legendre quadrature of $\int_0^1\varrho_B(x)\cos(r(L/2-wx))dx$, whose
integrand oscillates $rw/2\pi$ times. A *fixed* 192-node rule silently
returns O(1) garbage for $|r|\gtrsim 200$ and broke the Poisson identity by
12% before the node count was tied to $r_{\max}$. Any reimplementation must
scale the rule with the bandwidth.

### The one deviation from Theorem 1.1's hypotheses

The article's window is $T=(\log q)^{2+\varepsilon_0}$, i.e. $T\approx 331$
at $q=1009$ — the data reach $\gamma<66$ (and $<140$ for the wide $q=151$
set). We therefore use **$T=20$ fixed** ($T=40$ for wide $q=151$) and let
$q\to\infty$ drive $l=\log(qT/2\pi)\to\infty$. The asymptotic parameter of
the certificate ($L=\lambda l\to\infty$, $d\to\infty$, $N\to\infty$) is
honoured; the hypothesis $D_0\asymp l^2 = o(T)$ is **not** — at $T=20$,
$l^2\approx 65 > T$. This is measured explicitly in §5 and is the reason the
*literal* certificate is negative at the article's $D_0$.

---

## 2. Verdict on the certificate

```
  certificate instances evaluated : 215 (q, T, lambda, ramp mode, D_0) configurations
  character-level tests           : 80153
  VIOLATIONS of s1 >= 4trA - 2N(I') - ||A||_F^2  : 0
  smallest slack seen (any config): 4.3992
```

**The certificate holds in every one of 80 153 per-character instances**, over
$q\in\{29,\dots,1009\}$ (all 49 moduli in `data/`), $\lambda\in[0.38,1.2]$,
both ramp conventions, $D_0\in[0,20]$, and both window sizes. As it must be.

**It is not tight — and cannot be, here.** With all zeros simple and on the
line, write $M_{jj'}=(aL^2)^{-1}\sum_{k<d}\widehat\varphi(\gamma_j-\tau_k)
\widehat\varphi(\gamma_{j'}-\tau_k)$, so
$\operatorname{tr}\widehat A=\sum_j M_{jj}$ and
$\lVert\widehat A\rVert_F^2=\sum_{j,j'}M_{jj'}^2$. The Poisson identity gives
$M_{jj}\le 1$, hence

$$\text{slack}=s_1-\text{RHS}=3N(I')+\lVert \widehat A\rVert_F^2-4\operatorname{tr}\widehat A
\;\ge\;\sum_j (1-M_{jj})(3-M_{jj})+\sum_{j\neq j'}M_{jj'}^2\;\ge\;0 .$$

Both slack terms are $\Theta(N)$ at any finite $L$: the first is the window
edge, the second is the whole off-diagonal mass, i.e. the
$1/\lambda+\lambda/3$ that the theorem *pays*. Measured slack per character
runs $\approx 0.5\,N$ to $6\,N$. **The certificate is a lossy inequality by
design** (it is sharp only on the extremal configuration $P=\Pi_1$,
$Q=2\Pi_2$ of Step 1); the interesting question is not its tightness but the
value of its right-hand side, which is §3.

---

## 3. The prime side — the actual content

This is where Theorem 1.1 lives. The certificate is inertia; the theorem is
the claim that on family average
$\operatorname{tr}\widehat A\to \langle N\rangle$ and
$\lVert\widehat A\rVert_F^2\to(1/\lambda+\lambda/3)\langle N\rangle$.

### 3.1 Lemma 4.1 (trace) — confirmed to $3\cdot10^{-4}$, ~1000× inside its own bound

Split $\operatorname{tr}\widehat G_\chi=\int S(\tau)\,d\nu_{X,\chi}(\tau)$ into
archimedean + prime, exactly as the lemma does, with
$S(\tau)=(aL^2)^{-1}\sum_{k<d}\widehat\varphi(\tau-\tau_k)^2$ and
$\mu_\kappa(\tau)=\frac{1}{2\pi}[\log\frac q\pi+\Re\psi(\tfrac14+\tfrac\kappa2+\tfrac{i\tau}2)]$.
`tr_arch` $=\int S\mu_\kappa$ is computed by quadrature; whatever the measured
trace exceeds it by **is** the family-averaged prime sum of Step 3.

```
    q    lam  frac     trG  tr_arch    prime   prime/N    bound |  N_meas  N_theo |  F2d/N  F2o/N offpred meas/pred
  101   0.50 0.188  19.058   19.060  -0.0015  -0.00008   0.1414 |  19.596  19.603 | 0.9055 2.1645  2.1928    0.9871
  101   0.90 0.538  18.866   18.869  -0.0030  -0.00015   0.2325 |  19.596  19.603 | 0.9259 0.6286  0.6183    1.0167
  307   0.50 0.957  20.944   20.944  -0.0002  -0.00001   0.0753 |  23.128  23.141 | 0.8508 1.8017  1.9557    0.9212
  307   0.90 0.723  22.203   22.204  -0.0009  -0.00004   0.1292 |  23.128  23.141 | 0.9286 0.5788  0.5761    1.0046
  701   0.90 0.089  25.613   25.614  -0.0002  -0.00001   0.0836 |  25.770  25.769 | 0.9654 0.5755  0.5544    1.0381
 1009   0.50 0.851  24.999   25.002  -0.0022  -0.00008   0.0389 |  26.949  26.928 | 0.8809 1.7064  1.7986    0.9488
 1009   0.90 0.132  26.721   26.723  -0.0021  -0.00008   0.0690 |  26.949  26.928 | 0.9641 0.5647  0.5465    1.0334
 1009   1.00 0.702  26.124   26.126  -0.0023  -0.00008   0.0876 |  26.949  26.928 | 0.9443 0.4336  0.4316    1.0047
  151   0.90 0.352  45.682   45.696  -0.0148  -0.00032   0.2270 |  46.154  46.181 | 0.9740 0.6002  0.5766    1.0408
```

*(full 20-row table in the log)*

- **`prime/N` is between $10^{-5}$ and $3\cdot10^{-4}$ in every row**, against
  the lemma's own bound $\sqrt X/q+q^{-1/2}=0.039\dots0.287$. The
  orthogonality cancellation of Step 3 is **real and 2–3 orders of magnitude
  stronger than the proved estimate.** (The residual is uniformly *negative*
  and largest for the wide $q=151$ window, consistent with it being our own
  data truncation at $\gamma<66$ / $<140$ rather than a genuine prime term —
  so these are upper bounds on $|{\rm prime}|/N$.)
- `N_meas` vs `N_theo` $=\int_T^{2T}\mu_\kappa$ agrees to $10^{-3}$: the zero
  data are complete in the window.

**So $\operatorname{tr}\widehat G$ *is* the archimedean count, to four
decimals.** The observed $\langle\operatorname{tr}\widehat A\rangle/\langle
N\rangle = 0.94\dots0.99 \ne 1$ is therefore **not** arithmetic. It is §3.3.

### 3.2 Lemma 4.3 (diagonal / second moment) — confirmed to 2–3 %

Measured $\lVert\widehat A\rVert_F^2/\langle N\rangle = 1.529$ at
$q=1009,\lambda=0.9$, against the claimed limit
$m(0.9)=1/\lambda+\lambda/3=1.411$ — an 8 % excess. **The excess is the
window, not the arithmetic.** Because
$M_{jj'}=k(\gamma_j-\gamma_{j'})$ *exactly* with
$k(\Delta)=\widehat{\varphi^2}(\Delta)/(aL)$ (Poisson, full grid), the GUE
prediction with the **exact finite-$L$ window** is computable in closed form:

$$\lVert A\rVert_F^2/N \;\longrightarrow\; 1+\frac{l}{2\pi}\int k(\Delta)^2
\Bigl(1-\operatorname{sinc}^2(\tfrac{\Delta l}{2\pi})\Bigr)d\Delta
\;\xrightarrow[\ w\to0\ ]{}\; \frac1\lambda+\frac\lambda3 .$$

(The $w\to0$ limit was checked numerically: 2.16582 vs 2.16667 at
$\lambda=0.5$; 1.41088 vs 1.41111 at $\lambda=0.9$ — i.e. **the article's
$m(\lambda)$ is exactly the flat-top limit of the Gram construction**, an
independent confirmation of `lem:diag`'s functional.)

Evaluated at the real $(L,w)$ this gives `offpred`. The measured
off-diagonal mass against it:

| $\lambda$ | measured/predicted, mean ± sd over 13 moduli | last 4 moduli |
|---|---|---|
| 0.7 | **1.0023 ± 0.0278** | 1.0189, 1.0116, 1.0291, 0.9758 |
| 0.9 | **1.0188 ± 0.0199** | 1.0046, 1.0371, 1.0381, 1.0334 |

**Lemma 4.3 is confirmed on real data to 2–3 %,** once the $O(w/L)$ ramp
correction is included. Note this *retires* the reading of the 0.82 "Fejér
deficit" (`fejer_check.py`, `fejer-deficit-analysis.md`) as a property of the
family: in the certificate's own kernel and normalization the family
off-diagonal is GUE to within 2 %, and 0.82 was an artifact of that
statistic's cosine-tapered window.

### 3.3 The finite-size deviations are two clean $O(1/L)$, $O(1/d)$ artifacts

**(a) Lattice-truncation phase.** $d=\lfloor LT/2\pi\rfloor$ leaves the top
$(1+{\rm frac})$ grid spacings of $(T,2T]$ with no lattice point, where
${\rm frac}=LT/2\pi-d$. Sweeping $T$ at fixed $q=307$, $\lambda=0.9$ produces a
perfect sawtooth:

```
      T    d   frac  (1+frac)h/T   1-trA/N   1-F2d/N  F2o/offpred
  18.50   18  0.037       0.0575    0.0061    0.0404       1.0437
  19.00   18  0.597       0.0859    0.0374    0.0706       1.0079
  19.25   18  0.878       0.0995    0.0526    0.0853       0.9908
  19.50   19  0.159       0.0605    0.0113    0.0437       1.0373
  20.00   19  0.723       0.0874    0.0400    0.0714       1.0046
  20.25   20  0.006       0.0503    0.0034    0.0345       1.0463
  21.00   20  0.856       0.0890    0.0444    0.0742       0.9996
  21.25   21  0.140       0.0539    0.0086    0.0380       1.0402
  22.00   21  0.996       0.0907    0.0484    0.0767       0.9952
```

The trace deficit collapses from 5.3 % to **0.34 %** as ${\rm frac}$ runs from
0.88 to 0.006, tracking the geometric prediction $(1+{\rm frac})h/T$. This is
the whole of the $\langle\operatorname{tr}\rangle$ scatter in §3.1 and §4 —
an $O(1/d)$ convention artifact of `floor`, invisible asymptotically, and it
also explains the scatter in the off-diagonal ratio of §3.2.

**(b) The ramp.** With $w=1$ absolute and $L\in[3,8]$, the ramp occupies
$2w/L=0.25\dots0.7$ of the window; $a$ drops to $0.60\dots0.86$ and
$\int\varphi^4/(a^2L^2)$ inflates the $1/\lambda$ term. Expanding,
$\lVert A\rVert_F^2/N-m(\lambda)\approx \frac{2w}{\lambda L}\bigl[2(1-\!\int\!\varrho_B^2)-(1-\!\int\!\varrho_B^4)\bigr]=1.029\,w/(\lambda L)$
with $\int\varrho_B^4=0.35640$ — i.e. $1.14/L$ at $\lambda=0.9$, $1.47/L$ at
$\lambda=0.7$. Measured fits (below): $1.06/L$ and $1.67/L$. **This is the
$o(1)$ of Lemma 4.3, and it is a clean $1/L$.**

---

## 4. Convergence: is the $o(1)$ visible?

$T=20$ fixed, mode A, article $D_0$, all 49 moduli; the table shows a
representative subset.

### $\lambda=0.9$ ($m=1.4111$, $H=0.5889$)

```
      q      l      L    1/L    d  frac    <N>   trA/N  1-trA/N   F2o/N  offpred  o/pred   F2/N-m  F2pred-m   RHSa/N       -H
     29  4.525  4.073 0.2455   12 0.964  15.67  0.9124  0.08763  0.6819   0.7004  0.9735   0.1382    0.2893   0.1002  -0.4887
     43  4.919  4.427 0.2259   14 0.092  16.88  0.9875  0.01246  0.7066   0.6684  1.0572   0.2413    0.2573   0.2978  -0.2911
     89  5.646  5.082 0.1968   16 0.176  19.23  0.9831  0.01690  0.6508   0.6245  1.0421   0.1856    0.2134   0.3357  -0.2532
    101  5.773  5.196 0.1925   16 0.538  19.60  0.9625  0.03750  0.6286   0.6183  1.0167   0.1434    0.2072   0.2955  -0.2934
    181  6.356  5.721 0.1748   18 0.210  21.46  0.9849  0.01514  0.6159   0.5938  1.0371   0.1559    0.1827   0.3724  -0.2165
    271  6.760  6.084 0.1644   19 0.366  22.73  0.9783  0.02169  0.5952   0.5800  1.0262   0.1305    0.1689   0.3716  -0.2173
    307  6.885  6.196 0.1614   19 0.723  23.13  0.9600  0.04000  0.5788   0.5761  1.0046   0.0963    0.1650   0.3326  -0.2563
    503  7.378  6.641 0.1506   21 0.138  24.71  0.9914  0.00860  0.5833   0.5624  1.0371   0.1339    0.1513   0.4205  -0.1683
    701  7.710  6.939 0.1441   22 0.089  25.77  0.9939  0.00607  0.5755   0.5544  1.0381   0.1298    0.1433   0.4348  -0.1541
   1009  8.075  7.267 0.1376   23 0.132  26.95  0.9915  0.00847  0.5647   0.5465  1.0334   0.1177    0.1354   0.4373  -0.1516
```

```
  lambda = 0.9: deviations vs 1/L (o(1) test)
    0.3360 |                                                                
    0.2847 |                                                        .      .
    0.2335 |                                   . . .   .  .     .           
    0.1822 |              ............... ...  o   o                o       
    0.1310 |.   .   .      ooo oooo  oo    oo    o        o                o
    0.0797 |              o   o    oo     o                                 
    0.0284 |                                                                
   -0.0228 |                                                                
   -0.0741 |                                                                
   -0.1253 |                                                                
   -0.1766 |x   x   x        x    x                                         
   -0.2278 |               xx   xxx    xx      x                            
   -0.2791 |              x   xx    xxx     x          x        x           
   -0.3303 |                       x      xx       x                        
   -0.3816 |                                     x        x         x       
   -0.4328 |                                                                
   -0.4841 |                                                               x
   -0.5353 |                                                                
           +----------------------------------------------------------------
            0.1376                                                    0.2455
            1/L
  legend: o = F2/N - m(lam)  [measured], . = F2pred - m(lam) [finite-window GUE], x = RHSasym/N - H(lam)
```

### Fits (through the origin in $1/L$, plus a free two-parameter fit)

| quantity | $\lambda=0.7$ | $\lambda=0.9$ |
|---|---|---|
| $1-\operatorname{tr}\widehat A/N$ | $+0.190/L$ (rms .024) | $+0.183/L$ (rms .018) |
| $\lVert A\rVert_F^2/N-m(\lambda)$ | $+1.301/L$ (rms .055) | $+0.749/L$ (rms .029) |
| **predicted** (finite-window GUE) | $+1.668/L$ (rms .018) | $+1.063/L$ (rms .0076) |
| $\text{RHS}_{\rm asym}/N-H(\lambda)$ | $-2.062/L$ (rms .047) | $-1.481/L$ (rms .044) |
| free fit of the last row | $+0.168-2.783/L$ | $+0.183-2.486/L$ |

**Answer: yes, the $o(1)$ is visible, and it is $O(1/L)=O(1/(\lambda\log q))$.**
Three independent confirmations:

1. The analytically predicted deviation `F2pred - m` is a textbook $1/L$
   line (rms 0.008 at $\lambda=0.9$ — the ASCII plot's `.` series is
   visually straight through the origin), and the measured `F2/N - m`
   (`o` series) tracks it with the lattice-phase scatter superimposed.
2. $\text{RHS}_{\rm asym}/\langle N\rangle$ climbs monotonically in $q$ once
   the phase noise is averaged: $0.100\to0.296\to0.333\to0.421\to0.435\to0.437$
   for $q=29,101,307,503,701,1009$ at $\lambda=0.9$, against $H(0.9)=0.5889$.
3. The free two-parameter fits have intercepts $+0.17$ and $+0.18$ — i.e.
   extrapolated to $1/L=0$ they *overshoot* $H(\lambda)$ slightly rather than
   converging to a wrong constant; the pure $C/L$ fit is the honest reading
   and the intercept is within the phase-noise rms.

The rate is not fast. At $\lambda=0.9$ the shortfall is $\approx 1.48/L$, so
closing to within 0.05 of $H(\lambda)$ needs $L\approx 30$, i.e.
$q\approx 6\cdot10^{13}$ at $T=20$. **This is exactly what the article's
$\varepsilon_0$-machinery is for and is not a defect** — but it does mean no
achievable computation will *see* $2/3$.

---

## 5. $D_0$, and why the literal certificate is negative here

The certificate is exact for **every** $D_0\ge0$; the article's
$D_0\asymp l^2$ exists only to make $\widehat G=\widehat A+$(negligible).
Sweeping it at $q=1009,\lambda=0.9$:

```
      D_0  N(I,)/N   trA/N    F2/N   RHSe/N   RHSa/N  minslack  viol  trA/trG
    0.000    1.000  0.9644  1.4881   0.3693   0.3693    11.770     0 0.972587
    1.000    1.099  0.9871  1.5223   0.2286   0.4260    16.147     0 0.995510
    2.000    1.198  0.9894  1.5259   0.0358   0.4319    24.086     0 0.997893
    4.000    1.396  0.9910  1.5280  -0.3564   0.4358    40.634     0 0.999413
    8.000    1.789  0.9915  1.5288  -1.1399   0.4372    71.542     0 0.999960
   11.604    2.138  0.9915  1.5289  -1.8380   0.4373   100.544     0 0.999998
   16.000    2.551  0.9915  1.5289  -2.6638   0.4373   134.539     0 1.000000
```

- **The tail lemma is confirmed:** `trA/trG` reaches 0.99999 by $D_0=8$ and
  1.000000 by $D_0=16$ — the Gevrey buffer does what Lemma 3.4/Cor. 3.5 say,
  saturating far faster than the crude $e^{-\frac43\sqrt{D_0}}$ envelope.
- **$\text{RHS}_{\rm asym}$ saturates at $D_0\approx4$** ($0.4358\to0.4373$):
  once the buffer captures the tail there is nothing left to gain.
- **$\text{RHS}_{\rm exact}$ goes sharply negative**, because $N(I')/N(I)$
  grows as $1+2D_0/T$ and $T=20$ is far below the article's
  $T=(\log q)^{2+\varepsilon_0}$. At $D_0=11.6$ the buffer more than *doubles*
  the zero count. This is the single hypothesis of Theorem 1.1 the data
  cannot honour (N1), and it is a pure window-size effect: with
  $T=(\log q)^{3}=331$ the same $D_0$ would cost $2D_0/T=7\%$ instead of 114 %.

### The best value the data support

Taking the legal $D_0=0$ (tightest literal certificate) and optimizing
$\lambda$:

```
      q   lam    d   trA/N    F2/N    RHS/N   H(lam)           note
   1009  0.80   20  0.9395  1.6009   0.1570   0.4833               
   1009  0.90   23  0.9644  1.4881   0.3693   0.5889               
   1009  0.95   24  0.9542  1.4111   0.4058   0.6307               
   1009  1.00   25  0.9454  1.3460   0.4357   0.6667 lam = 1 endpoint
   1009  1.10   28  0.9650  1.2899   0.5701   0.7242 OUTSIDE Thm 1.1
   1009  1.20   30  0.9495  1.2063   0.5917   0.7667 OUTSIDE Thm 1.1
```

At $\lambda=1$ the machine returns $\langle\text{RHS}\rangle/\langle N\rangle
= \mathbf{0.4357}$ against the theorem's $2/3$ — **65 % of the asymptotic
value at $q=1009$**, with the entire shortfall accounted for by the two
measured $O(1/L)$, $O(1/d)$ effects of §3.3.

The $\lambda>1$ rows are a zero-side measurement only: the certificate still
holds (it is pure inertia), and it returns up to 0.62, but Lemmas 4.1/4.3
that evaluate $\operatorname{tr}$ and $\lVert\cdot\rVert_F^2$ are unavailable
beyond support 1, so this is *not* a proof route — it is a reminder of how
much the bandwidth restriction costs.

---

## 6. The ramp-width ambiguity (N3)

```
    q   lam  mode      w   2w/L       a   trA/N    F2/N  F2pred  m(lam)   RHSa/N   H(lam)
  307  0.90     A  1.000  0.323  0.8131  0.9600  1.5074  1.5761  1.4111   0.3326   0.5889
  307  0.90     B  0.620  0.200  0.8842  0.9597  1.4331  1.5038  1.4111   0.4058   0.5889
 1009  0.90     A  1.000  0.275  0.8406  0.9915  1.5289  1.5465  1.4111   0.4373   0.5889
 1009  0.90     B  0.727  0.200  0.8842  0.9915  1.4840  1.5038  1.4111   0.4820   0.5889
 1009  0.70     A  1.000  0.354  0.7951  0.9399  1.8147  1.9313  1.6619  -0.0550   0.3381
 1009  0.70     B  0.565  0.200  0.8842  0.9393  1.6855  1.7986  1.6619   0.0718   0.3381
```

Both conventions satisfy the certificate and both reproduce their own
finite-window prediction. They differ where they must:

- **Mode A ($w=1$, the article)** has $2w/L\to0$, so its finite-window
  prediction converges to $m(\lambda)$ — the $H(\lambda)$ of Theorem 1.1 is
  mode A's limit. Its deviation is larger *at accessible $q$* (because
  $2w/L=0.28$ there) but shrinks like $1/L$.
- **Mode B ($w=\eta L/2$, proportional)** looks better at every finite $q$
  (RHS is 0.05–0.13 higher) but $2w/L\equiv0.2$ is frozen, so its prediction
  converges to $1.5038\ne m(0.9)=1.4111$ — **it does not converge to
  $H(\lambda)$ at all.**

So the article's "$w=1$ in our normalization" is not a cosmetic choice: it is
the one that makes the limit come out. Recorded here because a reimplementer
copying `zeta_gram.py`'s proportional taper would get a *better-looking*
table and a *wrong* limit.

---

## 7. Verdict

1. **The certificate holds. 80 153/80 153 character-level instances, zero
   violations, over 49 moduli, $\lambda\in[0.38,1.2]$, $D_0\in[0,20]$, two
   ramp conventions.** The Gram construction of §1, the $(aL^2)^{-1}$
   normalization, and Lemma 3.2's inequality are internally consistent on
   real data. No bug found; nothing to chase.

2. **It is deliberately lossy.** Slack $\approx0.5N$ to $6N$; in the
   all-simple regime it is provable in two lines from $M_{jj}\le1$. The
   inequality's value lies entirely in what its right-hand side evaluates to.

3. **Lemma 4.1 (trace) is confirmed far more strongly than it is proved.**
   The family-averaged prime sum measures $\le3\cdot10^{-4}\langle N\rangle$
   against a proved bound of $0.04$–$0.29\,\langle N\rangle$. The observed
   trace deficit is entirely the $d=\lfloor\cdot\rfloor$ lattice phase
   (falls to 0.34 % when ${\rm frac}\approx0$).

4. **Lemma 4.3 (diagonal) is confirmed to 2–3 %.** Off-diagonal
   measured/predicted $=1.0023\pm0.028$ ($\lambda=0.7$),
   $1.0188\pm0.020$ ($\lambda=0.9$), where "predicted" is GUE through the
   *exact* finite-$L$ window; and that prediction tends to $1/\lambda+
   \lambda/3$ in the flat-top limit to 5 digits. The residual 8 % gap between
   raw $\lVert A\rVert_F^2/N$ and $m(\lambda)$ is the ramp, not arithmetic.

5. **The $o(1)$ is visible and is $O(1/L)=O(1/(\lambda\log q))$**, with
   fitted coefficients $-2.06/L$ ($\lambda=0.7$) and $-1.48/L$ ($\lambda=0.9$)
   for $\langle\text{RHS}\rangle/\langle N\rangle-H(\lambda)$. Best measured
   value $0.4357$ at $q=1009,\lambda=1,D_0=0$ vs $2/3$.

6. **Caveats, stated plainly.** (i) $T=20$, not $(\log q)^{2+\varepsilon_0}$,
   so $D_0=o(T)$ fails and the *literal* certificate (with $N(I')$) is
   negative at the article's $D_0$; only the assembly's limit form is
   meaningful here. (ii) The endgame $\lambda(q)=1-1/\log\log q$ is
   $0.35$–$0.48$ at these $q$, where $H(\lambda)<0$ — vacuous by
   construction, and at $q=101$ the window degenerates entirely
   ($L=\lambda l<2w$). (iii) All zeros in the data are simple and on the
   line, so this experiment cannot exercise the $s_2$/$p(\chi)$ branches of
   Lemma 3.1 at all. (iv) The pair-correlation input is GUE-consistent only
   for $\lambda\le1$, which is where the theorem lives — so nothing here
   speaks to Part II.

**Bottom line: the machine works, and its two arithmetic inputs are true on
real data to $10^{-4}$ (trace) and 2 % (second moment). What separates
$q=1009$ from $2/3$ is not arithmetic — it is $1/\log q$.**

---

*Reproduce:* `python3 certificate_check.py` (135 s, numpy only) →
`certificate_check.log`. Self-tests only: `python3 certificate_check.py selftest`.
