# Chain audit A: the family proportion of simple critical zeros

Manuscript: latex/family-theorem.tex, Version 2.4.7-draft, build 8cf25ff
(line numbers refer to that file). Quantity followed:
avg N^s_0(T,2T) / avg N, Theorem 1.1. Written incrementally; sections
are appended in reading order, findings numbered as met (F1, F2, ...),
the one-page derivation and the summary are at the end.

## 0. Reading log (appended as the chain is read)

### 0.1 Section 1 definitions (lines 175-241)

Recorded for the derivation:

- q prime, T = (log q)^{2+e0}, l = log(qT/2pi), lambda(q) = 1 - 1/loglog q,
  L = lambda l, X = e^L. The window I = (T,2T]; margins D0 (l.189 says
  "D0 asymp l^2 (Corollary 3.5)" -- to be checked against Cor 3.5).
- Lattice tau_k = T + 2pi k/L, 0 <= k < d = floor(LT/2pi). So d ~ LT/2pi
  = lambda * (Tl/2pi) ~ lambda * N (per character). NOTE: the lattice
  covers [T, T + 2pi d/L) = [T, T + (LT/2pi)(2pi/L)) = [T, 2T) -- the
  lattice sits in the window I, which is what makes tr Ghat ~ d-ish
  counts of zeros in I; zeros in the buffers are seen by the tails of
  phihat only.
- Ghat_chi = G_chi/(aL^2), a = L^{-1} int phi^2, a -> 1 (w fixed).
- Counts (l.223-235): N_chi(I), N^s_{0,chi}(I) in I = (T,2T]. In I' =
  (T-D0, 2T+D0]: s1, s2 (simple / multiple on-line zeros, each once),
  N_on,chi (on-line with multiplicity), p(chi) (off-line pairs with
  gamma in I'). N_{d,chi}(I) distinct zeros with gamma in I.
- avg_chi F := (q-2)^{-1} sum_{chi != chi_0} F_chi; avg N := avg N_chi(T,2T).
- Ahat_chi = near-window truncation of Ghat (zeros with gamma in I'),
  Ghat = Ahat + Ehat.

Section 1's explicit error display (l.331-334) and its commentary
(l.320-356) are quoted and checked in 0.8 below once the inputs are read.

### 0.2 Lemma 3.1, Lemma 3.2 (lines 517-703) -- re-derived

Step 1 (c = 2): ||P+Q||_F^2 >= 2 tr P - r + 4 tr Q - 4b. Re-derived from
von Neumann + (x-1)^2 >= 0 + x^2 >= 4x - 4 on Q_+: MATCH.
Step 2: P_1 = (aL^2)^{-1} sum_{S_1} u u^T, rank <= s1, tr P_1 <= s1 by the
full-grid identity sum_{k in Z} phihat(tau - tau_k)^2 = aL^2. I checked the
identity by Poisson: sum_k F(x - 2pi k/L) = (L/2pi) sum_n Fhat(nL) e^{inLx}
with F = phihat^2, Fhat(eta) = 2pi (phi*phi)(-eta), and (phi*phi)(+-L) = 0,
so only n = 0 survives: (L/2pi) 2pi int phi^2 = aL^2. MATCH.
Step 3: with r = s1, b = s2 + p, tr Q' = tr Ahat - tr P_1 and tr P_1 <= s1:
||Ahat||^2 >= 4 tr Ahat - 3 s1 - 4 s2 - 4p; N(I') >= s1 + 2 s2 + 2p gives
3 s1 + 4 s2 + 4p <= s1 + 2 N(I'); hence
   s1(chi) >= 4 tr Ahat_chi - 2 N_chi(I') - ||Ahat_chi||_F^2.   (RT)
MATCH (the coefficient 2 on N(I') is forced by 4 s2 + 4p = 2(s1+2s2+2p) - 2 s1).
Step 4: Ahat = Ghat - Ehat, |tr Ehat| <= ||Ehat||_1 <= theta_0, and
| ||Ahat||^2 - ||Ghat||^2 | <= 2 theta_0 ||Ghat||_F + theta_0^2. MATCH.
Inserting into (RT): s1 >= 4 tr Ghat - 4 theta_0 - 2 N(I') - ||Ghat||^2
- 2 theta_0 ||Ghat||_F - theta_0^2. (The trace side costs 4 theta_0, not
theta_0 -- immaterial, theta_0 = O((log q)^{-K}); see F-T1.)

### 0.3 Lemma 3.4 / Corollary 3.5 (lines 744-970)

D0 = (3 lambda/8)^2 (1 + e0/4)^2 l^2. Exponent arithmetic: 2 c_rho sqrt(D0)
= (4/3)(3 lambda/8)(1+e0/4) l = (lambda/2)(1+e0/4) l; times X^{1/2} = e^{lambda l/2}
gives e^{-lambda e0 l/8} = (qT/2pi)^{-lambda e0/8}. MATCH. Prefactor
C_rho^2 L D0 log(qT) << l^4. theta_0 = O((log q)^{-K}): MATCH. Section 1's
"D0 asymp l^2" (l.189): MATCH.

### 0.4 Lemma 4.1 (lines 974-1127)

avg tr Ghat = avg N (1 + O(T_q)), T_q << l/T + q^{-1/2+o(1)}. Step 2 gives
per character int S mu_kappa = int_T^{2T} mu_kappa + O(l) = N_chi(T,2T)(1+O(l/T)),
the O(l) being the Riemann-von Mangoldt remainder O(log qT) (and the lattice
edge O(1)*mu); the implied constant is that of the RvM formula, NOT 1. Step 3
(prime part, averaged): << T log X (sqrt X/q + q^{-1/2}); relative to avg N
asymp Tl/2pi this is << 2 pi lambda (sqrt X/q + q^{-1/2}) with
sqrt X/q <= q^{-1/2} T^{1/2}. MATCH as an O-statement; the A8 model
"4l/T + 4 q^{-1/2}" sets both implied constants to 1 and drops T^{1/2}
(see F5).

### 0.5 Lemma 4.3 with (R3), and the scale of the second moment
(lines 1151-1229, 1534-1638, B.6 l.2529-2581, B.7 l.2751-2756)

Scales, as the manuscript itself fixes them:
  (S0) (aL^2)^2 tr Ghat_chi^2 = iint K^2 nu nu'      [the "(5.6) scale"]
  (S1) K_infty = L Phi(tau - tau'), so (S0) = L^2 * Mbar + end effects,
       Mbar := iint_{I x I} Phi(tau-tau')^2 nu nu'  [the "(5.6)/L^2 scale",
       B.7 l.2751-2756: "the iint-scale of (5.6) divided by L^2"]
  (S2) tr Ghat^2 = Mbar/(a^2 L^2) + ...             [the avg-N scale]
On (S1): archimedean part (b/2pi) L T l^2 (B.6 l.2570-2571; I re-derived:
(l/2pi)^2 * T * int Phi^2 = (l^2/4pi^2) T 2pi bL), diagonal
D = (T/pi) sum Lambda(n)^2/n g(log n) ~ T L^3/(6 pi) (Lemma 4.3's display;
re-derived from (1/2pi^2) sum a_n^2 int Phi^2 cos(x y_n)(T-|x|) dx and
int Phi^2 e^{ixy} = 2 pi g(y)). Ratio diag/arch = lambda^2/(3b): consistent
with m = 1/lambda + lambda/3. Passing to (S2) and dividing by
avg N = Tl/2pi (1+O(1/l)): arch -> (b/a^2)(1/lambda_1), diag ->
(1/a^2)(lambda_1/3)(1+O(w/L)), lambda_1 = L/l_1, l_1 = l + 2 log 2 - 1;
m(lambda_1) - m(lambda) = ((2 log 2 - 1)/L)(1 - lambda lambda_1/3) > 0
(re-derived: 1/lambda_1 - 1/lambda = (2log2-1)/L, lambda_1 - lambda =
-lambda lambda_1 (2log2-1)/L). MATCH with Lemma 4.3 and Prop 5.1(h). H is
overstated by that amount; sign correctly treated as a loss inside O(1/log q).

### 0.6 Lemma 4.4 and its rate display (lines 1254-1338) -- SCALE CHECK

The per-pair weight (bL/pi)(1+O(1/q)) * (inner integral) of Prop G2
(l.1708-1740) is derived on scale (S1): it is (1/2pi^2) * int Phi^2 *
(inner) with int Phi^2 = 2 pi b L, the very expansion of B.7 l.2611-2634.
Lemma 4.4's 2 pi bL is its upper bound ON THE SAME SCALE, hence the class
total 4 pi b L (L+2) is an (S1)-scale quantity. The main term on (S1) is
Mbar ~ (b/2pi) L T l^2 (1 + lambda^2/(3b)). Therefore
   class / main  <=  4 pi b L (L+2) / ((b/2pi) L T l^2)  =  8 pi^2 (L+2)/(T l^2),
and relative to avg N on (S2):
   class / avg N  =  4 pi b L(L+2) L^2/(aL^2)^2 / (Tl/2pi)
                  =  8 pi^2 b (L+2) / (a^2 L T l)  asymp  8 pi^2/(T l)
                  asymp (log q)^{-3-e0}.
The manuscript instead divides the (S1)-scale 4 pi b L(L+2) by the
(S2)-scale avg N asymp Tl/2pi (l.1286-1292): 8 pi^2 lambda (lambda l+2)/T
asymp (log q)^{-1-e0}. The two differ by the factor a^2 L^2 / b * (lambda...)
= a^2 lambda^2 l^2 / b ~ L^2. Direction: SAFE (a^2 L^2 >= 4 by A3), so the
display and A8 remain valid upper bounds, but lossy by ~ (log q)^2, and
every sentence describing the off-diagonal term's SIZE or its crossovers
describes the inflated number. Recorded as F1 (SERIOUS: normalisation
mismatched at the seam Lemma 4.4 -> Section 5 -> Section 1 -> A8).

### 0.7 Section 5 assembly and Prop 5.1 (lines 1370-1522)

Buffer, re-derived from RvM per character: N_chi(I' \ I) =
(1/2pi)[int_{T-D0}^T + int_{2T}^{2T+D0}] log(q tau/2pi) d tau + O(log qT)
= (D0 l/pi)(1 + O(1/l)); avg N = (T l_1/2pi) + O(l) = (Tl/2pi)(1+O(1/l));
ratio (2 D0/T)(1+O(1/l)). Prop 5.1(d): MATCH. Then
  -2 avg N(I')/avg N = -2 - 4 D0/T (1+O(1/l))        [4 D0/T: MATCH]
  N^s_0(I) >= s1 - N(I'\I): return costs 2 D0/T (1+O(1/l))  [MATCH]
  total 6 D0/T; the O(1/l) corrections are O(D0/(Tl)) = O((log q)^{-1-e0}),
  inside O(1/log q).
Chain display l.1398-1399: 4 - 2 - m(lambda) - o(1): MATCH.
2/3 - H(1-delta) = delta/(1-delta) - delta/3 = (2/3) delta + delta^2 +
delta^3 + ...: l.324-325 and Prop 5.1(g): MATCH.
Prop 5.1's conclusion o(1) = O((log q)^{-e0}) + O(1/log q): MATCH
(the (log q)^{-e0} is (d); everything else is O(1/log q) or smaller).
Items not in Prop 5.1 but consumed by the chain: the (R1) sums O_1, O_2
(B.7, super-polylog small, uniform at lambda(q) by l.2767-2775), the (R6)
cross terms, the tail passage's 4 theta_0 and 2 theta_0 sqrt(m avg N).
All are bounded elsewhere with the right uniformity; see F6 (MINOR).

### 0.8 Numerics (venv, audit-242/scripts/common.py; my script
scratchpad/chainA.py; the repository's a8_buffer_247.py re-run)

Reproduced exactly as printed: A8 roots 10^16.33, 10^7.65, 10^4.69;
off-diag = buffer 10^29.43, 10^22.76, 10^13.98; off-diag = (2/3)/loglog q
10^19.53, 10^6.18, none; buffer below (2/3)/loglog q throughout; eps0 = 0:
9/64, 27/32, 2 - 27/32 - 4/3 = -0.177, vacuous iff D0/T >= 1/9;
2/3 - H(1-d) = (2/3)d + d^2 + d^3 + ... (checked at d = 0.1, 0.05);
m(lambda_1) - m(lambda) = 3.58e-3 (e0 = 0.5), 3.51e-3 (e0 = 1) at log q = 100
(paper: "< 3.7e-3", "3.5e-3 at e0 = 1"). MATCH throughout.
Quantification of F1 at log q = 100: printed off-diagonal term 5.4e-2,
5.5e-3, 5.8e-5 (e0 = 0.5, 1, 2); correctly scaled (a = b = 1) 7.4e-6,
7.2e-7, 6.9e-9; ratio = L^2 = 7372, 7685, 8330. With the correct scale the
off-diagonal term is below (2/3)/loglog q and below the buffer for every
q > 10^2.6 at each e0 (all six crossovers disappear), and the A8 roots
become 10^7.82, 10^5.31, 10^4.40. Adding the reconciliation term to A8
(F2) moves the printed roots to 10^16.62, 10^7.89, 10^4.90. Restoring the
factor 2 pi lambda T^{1/2} that Lemma 4.1 Step 4 attaches to q^{-1/2} (F3)
moves the roots at e0 = 1, 2 to 10^8.61, 10^8.83.

## 1. The chain, re-derived (one page)

Notation as in Section 1. Windows I = (T,2T], I' = (T-D0, 2T+D0],
D0 = (3 lambda/8)^2 (1+e0/4)^2 l^2 (Cor 3.5). avg N = avg_chi N_chi(I).

(1) Rank-trace, per character (Lemma 3.2, Steps 1-3; Lemma 3.1 for the
    block structure, Sylvester, von Neumann):
      s1(chi) >= 4 tr Ahat_chi - 2 N_chi(I') - ||Ahat_chi||_F^2.
    Units: Ghat = G/(aL^2), a = L^{-1} int phi^2, so that each on-line zero
    has full-grid trace exactly 1 (Poisson identity sum_k phihat(.-tau_k)^2 = aL^2).
(2) Tail passage Ahat -> Ghat (Lemma 3.2 Step 4; Cor 3.5: ||Ehat_chi||_1
    <= theta_0 for every chi, theta_0 << l^4 (qT/2pi)^{-lambda e0/8}):
      s1 >= 4 tr Ghat - 2 N(I') - ||Ghat||_F^2 - [4 theta_0 + 2 theta_0 ||Ghat||_F + theta_0^2].
(3) Average over the q-2 characters (linear in tr, ||.||_F^2; Cauchy-Schwarz
    on the bracket):
      avg s1 >= 4 avg tr Ghat - 2 avg N(I') - avg ||Ghat||^2
               - [4 theta_0 + 2 theta_0 (avg ||Ghat||^2)^{1/2} + theta_0^2].
(4) Inputs:
    (4a) Lemma 4.1: avg tr Ghat = avg N (1 + O(T_q)), T_q << l/T + q^{-1/2+o(1)}
         [l/T: the RvM remainder O(log qT) per character; q-part:
         << 2 pi lambda (sqrt X/q + q^{-1/2}), sqrt X/q <= q^{-1/2} T^{1/2}].
    (4b) Prop 5.1(d) (RvM on the two buffers): avg N(I') = (1 + 2 D0/T)(1+O(1/l)) avg N.
    (4c) (R1)-(R6) with Lemma 4.3, Lemma 4.4, Prop G1-G3, B.6, B.7:
         avg ||Ghat||^2 = M_fin avg N (1 + eps_R2 + eps_off + eps_Xq + O(1/T)),
         M_fin = (b/a^2)/lambda_1 + (1/a^2)(lambda_1/3)(1+O(w/L))
               = m(lambda) + [m(lambda_1) - m(lambda)] + O(1/L),
         m(lambda_1) - m(lambda) = ((2log2-1)/L)(1 - lambda lambda_1/3),
         eps_R2 asymp (2+e0)(loglog q)^2 (log q)^{-(2+e0)}  (B.6),
         eps_off <= 4 pi b L(L+2) / (a^2 L^2 avg N) = 8 pi^2 b (L+2)/(a^2 L T l)
                 [manuscript: 8 pi^2 lambda (lambda l + 2)/T -- see F1],
         eps_Xq << L^2 X/(q T l) etc. = exp(-(1+o(1)) log q/loglog q) (B.7).
(5) Divide (3) by avg N:
      avg s1/avg N >= 4 - 4 O(T_q) - 2 - 4 D0/T (1+O(1/l)) - m(lambda)
                      - [m(lambda_1) - m(lambda)] - O(1/L) - m eps_R2 - m eps_off
                      - eps_Xq - O(theta_0 sqrt(Tl)/avg N)
                   = H(lambda) - 4 D0/T - eps_off' - O(1/log q),
    H(lambda) = 2 - 1/lambda - lambda/3.
(6) Return I' -> I: N^s_{0,chi}(I) >= s1(chi) - N_chi(I' \ I); averaged,
    Prop 5.1(d): costs 2 D0/T (1+O(1/l)). Total buffer 6 D0/T.
(7) Specialise lambda = lambda(q) = 1 - 1/loglog q (Prop 5.1 (a)-(h)):
      2/3 - avg N^s_0(I)/avg N <= [2/3 - H(lambda(q))] + eps_off' + 6 D0/T + O(1/log q),
    2/3 - H(lambda(q)) = (2/3)/loglog q + (loglog q)^{-2} + O((loglog q)^{-3}),
    6 D0/T = (27/32) lambda^2 (1+e0/4)^2 (l/log q)^2 (log q)^{-e0},
    O(1/log q) = {4 T_q, a, b, m(lambda_1)-m(lambda), eps_R2, O(D0/(Tl)),
                  theta_0-terms, X/q-terms}.
    Hence avg N^s_0/avg N >= 2/3 - O(1/loglog q): Theorem 1.1. Corollary 1.2
    aggregates A_q >= (2/3 - eps_q) B_q with A_q, B_q >= 0 (checked, incl. the
    sqrt Q split: discarded mass Q^{1+o(1)} against Q^{2-o(1)}, and
    loglog sqrt Q = loglog Q - log 2).
Every window, the factor 2 on N(I'), the normalisations aL^2 and Tl/2pi, the
constants 6, 27/32, 4/T-coefficients and the H-expansion match the
manuscript. The single mismatch is the scale of eps_off (F1).

## 2. Findings

F1. SERIOUS (normalisation mismatched at a seam; direction safe).
 Lines 1286-1292 (also 1267-1269, 1438-1441, 1473-1475, 333, 336-337,
 346-351, 3467, 3506-3508, 3581-3583).
 Quoted (l.1286-1292): "Normalized by the average zero count avg N asymp
 Tl/2pi (Lemma 4.1, Step 4) and with b <= 1, the bound gives the rate
 2pi . 4pi b L(L+2)/(Tl) <= 8 pi^2 lambda(lambda l + 2)/T".
 Wrong: 4 pi b L(L+2) is a quantity on the "(5.6)/L^2" scale (Prop G2's
 weight (bL/pi) = (1/2pi^2) int Phi^2 is derived there; B.7 l.2751-2756
 places the same expansion's O_1, O_2 on that scale and correctly compares
 them with Mbar asymp (b/2pi) L T l^2). avg N asymp Tl/2pi lives on the
 trace scale, tr Ghat^2 = Mbar/(a^2 L^2). Dividing one by the other loses
 the factor a^2 L^2 (anchor check: Lemma 4.3's diagonal T L^3/(6 pi) on the
 first scale is (lambda/3) avg N = T L/(6 pi) on the second). The correctly
 normalised rate is 8 pi^2 b (L+2)/(a^2 L T l) asymp (log q)^{-3-e0}; the
 printed one is larger by a^2 L^2/b (7.4e3 to 8.3e3 at log q = 100).
 Consequences: the display (l.333), Prop 5.1(c) and A8 stay TRUE as upper
 bounds (a^2 L^2 >= 4 by A3), but "asymp (log q)^{-1-e0}, the same order as
 the trace error 4l/T" (l.1440-1441), "the off-diagonal term is 8 pi^2
 lambda^2 (1+o(1))(log q)^{-1-e0}" (l.336-337), Lemma 4.4's "o(Tl) as soon
 as T/log q -> infinity" (l.1269) and all six crossover moduli
 (l.346-351) describe the inflated number, not what Lemma 4.4 gives; with
 the right scale the off-diagonal term is below both comparators for all
 q > 10^2.6 and the A8 roots are 10^7.82, 10^5.31, 10^4.40.
 Replacement: (i) l.1286-1292: "Normalised by the main term on the same
 scale, Mbar asymp (b/2pi) L T l^2 (Appendix B.6), equivalently by
 a^2 L^2 avg N on the trace scale, the bound gives the rate
 4 pi b L(L+2)/((b/2pi) L T l^2) = 8 pi^2 (L+2)/(T l^2) <=
 8 pi^2 (lambda l + 2)/(T l^2) asymp (log q)^{-3-e0}; relative to avg N it
 is 8 pi^2 b (L+2)/(a^2 L T l)." (ii) Replace the second term of the display
 (l.333), of Prop 5.1(c) and of A8 by 8 pi^2 (lambda l + 2)(1+o(1))/(lambda l^2 T)
 (or keep the lossy term and say in each place that it is lossy by
 a^2 L^2). (iii) Replace l.346-351 by "The off-diagonal term lies below the
 buffer term and below (2/3)/loglog q for every q >= 10^3 at each e0; the
 buffer is the larger of the two explicit terms throughout." (iv) l.1440-
 1441: "at the rate 8 pi^2 (lambda l+2)/(T l^2) asymp (log q)^{-3-e0}, two
 powers of log q below the trace error 4l/T". (v) Recompute A8's roots.

F2. MINOR (A8's left side is not what its accounting sentence says).
 Lines 3467-3470, 3508-3516 (and 1444-1446, 345-346).
 Quoted: "A8 & 8 pi^2 lambda(lambda l+2)/T + 6D_0/T + 4l/T + 4q^{-1/2} <
 H(lambda(q)) & the assembled error stays below the certificate's budget".
 Wrong: the left side is the display's two explicit terms plus ONE member
 of its O(1/log q) (the trace error) and omits the O(1/L) taper and
 reconciliation terms, which the manuscript itself says decay more slowly
 than the buffer for e0 > 1 (l.345-346, 1444-1446) and which are larger
 than 4l/T at every accessible q: m(lambda_1)-m(lambda) = 3.5e-3 at
 log q = 100 against 4l/T = 4.5e-4 (e0 = 1) and against the buffer 1.6e-4
 (e0 = 2). A8 binds nowhere, so no threshold moves; with the reconciliation
 added the roots are 10^16.62, 10^7.89, 10^4.90.
 Replacement: add "+ (2 log 2 - 1)(1 - lambda lambda_1/3)/L" to A8 (the
 a, b factors being measured in the repository, l.258-261), or state in the
 A8 row and at l.3508 that A8 carries the two explicit terms and the trace
 error only, and that the O(1/L) taper terms are outside it.

F3. MINOR (constants of the trace term are model constants, not Lemma 4.1's).
 Lines 3467, 3510-3511, 3515-3516, 342.
 Quoted (l.3515-3516): "Both terms are numerically negligible at the roots."
 Wrong: Lemma 4.1 gives T_q << l/T + 2 pi lambda (sqrt X/q + q^{-1/2}) with
 sqrt X/q <= q^{-1/2} T^{1/2}; "4l/T + 4q^{-1/2}" sets the RvM implied
 constant to 1 and drops the factor 2 pi lambda T^{1/2} = 2 pi lambda
 (log q)^{1+e0/2}. Restoring only that factor moves the A8 roots at
 e0 = 1, 2 from 10^7.65, 10^4.69 to 10^8.61, 10^8.83 (still far below A7's).
 Replacement: write the q-term as 8 pi lambda T^{1/2} q^{-1/2}, name the
 RvM constant in 4l/T (or say at l.3467 and l.342 that both implied
 constants of Lemma 4.1 are set to 1 in the budget), and drop "numerically
 negligible at the roots" or restrict it to e0 = 0.5.

F4. MINOR (wrong reason for a right conclusion).
 Lines 1432-1437. Quoted: "they would be carried only by terms of the shape
 X/q from the classes m == +-n (mod q). Those classes are empty at this
 choice (Lemma 4.4, condition A5), so they do not produce the o(1)."
 Wrong: X/q-shaped terms are present and non-empty: O_1 << L^2 X/(q-2),
 O_2 << XL/(q-2) (B.7), the prime part of the trace sqrt X/q (Lemma 4.1
 Step 3), the (R6) cross terms l sqrt X/(q-2) (B.7(1)). They do not produce
 the o(1) because they are exp(-(1+o(1)) log q/loglog q) (B.7 l.2767-2775).
 Replacement: "they are carried by the terms of the shape X/q: the (R1)
 sums O_1, O_2 of Appendix B.7, the prime part of the trace and the (R6)
 cross terms (the classes m == +-n being empty). All are
 exp(-(1+o(1)) log q/loglog q), so they do not produce the o(1)."

F5. MINOR (Prop 5.1 lists less than the chain consumes).
 Lines 1463-1496. Quoted (l.1494-1495): "Consequently the inequality chain
 above holds with o(1) = O((log q)^{-e0}) + O(1/log q), uniformly in q."
 Missing from (a)-(h): the (R1) sums O_1, O_2 and the (R6) cross terms
 (uniformity at lambda(q) proved in B.7 l.2767-2775 and Lemma 4.1 Step 4,
 not cited here), and the tail passage's cost 4 theta_0 + 2 theta_0
 (m avg N)^{1/2} + theta_0^2 (Section 5 l.1379-1383). Nothing is unproved;
 the proposition's "consequently" rests on items it does not list.
 Replacement: add "(i) the (R1) sums, the (R6) cross terms and the prime
 part of the trace are exp(-(1+o(1)) log q/loglog q) (B.7, Lemma 4.1 Step 4),
 and the passage Ahat -> Ghat costs O(theta_0 sqrt(Tl)) = o(1)".

F6. MINOR (the enumeration of the O(1/log q) is presented as exhaustive).
 Lines 339-345. Quoted: "The last term carries the taper terms of order
 1/L, namely the normalisation factors a, b = 1 - O(1/L) and the
 reconciliation ..., together with the trace error 4l/T ... and the (R2)
 end-effect error". Missing: the O(1/l) relative corrections of the two
 explicit terms (6 D0/T . O(1/l) = O(D0/(Tl)) asymp (log q)^{-1-e0}, Prop
 5.1(d); the (1+o(1)) of Prop 5.1(c)), the tail terms and the X/q terms.
 Replacement: append "the O(1/l) relative corrections of the two explicit
 terms (Proposition 5.1(c), (d)), and terms decaying faster than every
 power of log q (the tail theta_0, the X/q sums of Appendix B.7)".

F7. TASTE. l.1379-1380 "The trace side costs avg |tr Ehat| <= theta_0":
 the trace enters (RT) with coefficient 4, so the cost is 4 theta_0;
 l.3509-3511 "through 4 tr Ahat/avg N = 4(1 + O(T_q))": Lemma 4.1 is about
 tr Ghat, tr Ahat = tr Ghat - tr Ehat. Immaterial (theta_0 = O((log q)^{-K})).

F8. TASTE. l.3512-3515 "four through 2N_chi(I')/avg N = 2(1 + 2D_0/T), and
 two through the return N_chi(I'\I)/avg N = 2D_0/T": per-character counts
 equated to family averages without the (1+O(1/l)) of Prop 5.1(d). Write
 "2 avg_chi N_chi(I')/avg N = 2(1+2D_0/T)(1+O(1/l))" etc.

F9. TASTE. l.337-338 "6D_0/T = (27/32)(1+e0/4)^2 (1+o(1))(log q)^{-e0}":
 the (1+o(1)) is lambda(q)^2 (l/log q)^2, equal to 0.74-0.83 at log q =
 100. Write it: "(27/32) lambda^2 (1+e0/4)^2 (l/log q)^2 (log q)^{-e0}".

MATCH (no finding): I / I' bookkeeping in Lemma 3.2 and Section 5; the
factor 2 on N(I'); units aL^2 and the unit trace per on-line zero; avg N
against Tl/2pi (with the (2log2-1)/l shift absorbed by Prop 5.1(c)'s
(1+o(1))); 4 D0/T + 2 D0/T = 6 D0/T and its (1+O(1/l)); Cor 3.5's exponent
and (27/32)(1+e0/4)^2; the eps0 = 0 aside (9/64, 27/32, 1/9); the H-
expansion and Prop 5.1(g); the (R2) rate; the reconciliation identity and
its sign; Theorem 1.1's statement; Corollary 1.2's aggregation and both
thresholds; the printed A8 roots, crossovers and D0/T <= 0.035.

## 3. Summary

Counts: FATAL 0, SERIOUS 1 (F1), MINOR 5 (F2-F6), TASTE 3 (F7-F9).
The chain gives what Theorem 1.1 claims; the explicit display is a valid
upper bound throughout.
Worst three:
 1. F1 -- the off-diagonal term 8 pi^2 lambda(lambda l+2)/T divides the
    (5.6)/L^2-scale bound 4 pi b L(L+2) of Lemma 4.4 by the trace-scale
    avg N; it is lossy by a^2 L^2 (7e3 at log q = 100), its true order is
    (log q)^{-3-e0}, and every sentence on its size and all six crossover
    moduli describe the inflated number (safe direction; theorem unaffected).
 2. F2 -- A8 omits the O(1/L) taper/reconciliation terms (3.5e-3 at
    log q = 100) while carrying the smaller trace term 4l/T, contradicting
    its own "assembled error" sentence; roots move to 10^16.62, 10^7.89,
    10^4.90 with the reconciliation included (A8 still binds nowhere).
 3. F3 -- "4l/T + 4q^{-1/2}" sets Lemma 4.1's implied constants to 1 and
    drops 2 pi lambda T^{1/2}; with that factor the A8 roots at e0 = 1, 2
    are 10^8.61, 10^8.83, so "numerically negligible at the roots" holds
    only for the model constants.
