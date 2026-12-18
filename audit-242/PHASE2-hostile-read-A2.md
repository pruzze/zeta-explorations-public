# Phase 2 hostile read, referee A2 (prime side)

Date: Saturday 5 September 2026, 00:27 CEST.
Target: latex/family-theorem.tex, Version 2.4.4-draft (3815 lines).
Scope: Sections 2, 4, 5, 6, 7 and Appendix B. Zero-side results (Lemmas 3.1-3.5)
are assumed as stated where consumed. Sections 1, 3 and Appendices A, C belong
to the other referee.

Method. The tex is read in blocks of at most 150 lines with sed. Every claim
that can be derived is derived independently (orthogonality identities, parity
counts, Stirling constants, the psi-supremum with mpmath, the fiber-count sum,
the Cauchy-Schwarz displays). Source checks are made against pdftotext dumps of
alpoge-furman-2608.13637 (v1 and v2) and hua-yang-2608.16034 (v1 and v2), kept
in the scratchpad and grepped, never against secondary summaries. No repository
file other than the tex, those four PDFs and (only for a formalization footnote)
lean/ZetaGap/ZetaGap/ is opened. Findings are appended after each numbered
statement, each with line numbers, a short verbatim quote, the defect, a
severity (FATAL / SERIOUS / MINOR / TASTE) and a fix. TASTE items are collected
at the end (at most eight).

Severity scale. FATAL: a false assertion or a gap that breaks the theorem.
SERIOUS: a gap a referee would require filled before acceptance. MINOR: an
imprecision with a local fix. TASTE: register only.

## 1. Section 4 (lines 1170-1595)

### Lemma 4.1 (averaged trace), lines 1172-1315

Independently checked and found correct: the full-grid identity
sum_k phihat(tau - tau_k)^2 = aL^2 (Poisson summation at spacing 2pi/L, dual
lattice LZ, autocorrelation of phi vanishing at |xi| >= L), hence 0 <= S <= 1
and int S = 2pi d/L = T + O(1/L); the per-entry expansion
int phihat(tau-tau_k)^2 mu_kappa = 2pi aL mu_kappa(tau_k) + O(log L/T) (the
near range needs only |phihat(r)| <= min(L, 2/|r|) and ||phi''||_1 << 1; the
Gevrey envelope is not needed there, and for the far range r^{-4} suffices, as
the text says); the Riemann-sum error O(h mu(2T)) = O(l/L); ell_1 = l + 2log2 - 1
(recomputed from int_T^{2T} log(q tau/2pi)); the coefficient c_n =
(phi(q) 1_{n = 1 (q)} - 1)/(q-2), exactly 1 on class (i) for prime q; the class
(i) count and the partial summation log X (2 sqrt X/q + (q+1)^{-1/2});
the trivial class (ii) bound sqrt X log X/q; sqrt X/q <= q^{-1/2} T^{1/2} for
lambda <= 1; and the uniformity in lambda = lambda(q).

Findings.

(4.1-1) MINOR. Lines 1228, 1236, 1249, 1301-1302: "(repository draft,
Appendix B.2)", "(repository draft, Appendix B.3 --- the Binet remainder with
explicit constants --- and B.4)". Every archimedean input of Step 2 (the
conductor-uniform variation bound |mu_kappa(tau_k + r) - mu_kappa(tau_k)| << |r|/T,
monotonicity of mu_kappa, the kappa-dependence O(1/(1+tau^2)), int_T^{2T} mu_kappa
= T ell_1/2pi + O(1/T), and N_chi(T,2T) = T ell_1/2pi + O(log qT) uniformly in q)
is cited to "repository draft, Appendix B.x". This article's own Appendix B.2,
B.3, B.4 are Lemma F's statement, Lemma F's proof and the X < q/2 threshold
(lines 2481, 2561, 2671), so the citations point outside the article. The
facts are standard (Stirling for psi; the Riemann-von Mangoldt formula for
L(s,chi) uniform in q, [MV07, Thm 14.5] / [IK04, Thm 5.8]) and I verified
the variation bound directly (mu_kappa'(tau) = -(1/4pi) Im psi'(1/4 + kappa/2 +
i tau/2) = 1/(2pi tau) + O(tau^{-2})), so nothing is false; but a referee cannot
follow the citations. Fix: cite the standard references in place of the
repository draft, and state the two facts used (variation bound and
Riemann-von Mangoldt) as a numbered lemma with a two-line proof.

(4.1-2) MINOR. Line 1287: "the archimedean Riemann-sum error dominating".
The l/T in T_q is not produced by the Riemann sum, which contributes O(l/L)
absolutely, i.e. O(1/(TL)) relative to avg N. The absolute O(l) of Step 2 is
the zero-counting remainder O(log qT) of N_chi(T,2T); relative to avg N it is
O(1/T), and the printed O(l/T) is a valid but lossy conversion (O(l) divided
by Tl/2pi is O(1/T), not O(l/T)). Fix: "the archimedean error --- the
O(log qT) remainder of the zero-counting formula --- dominating", and either
keep O(l/T) as an upper bound or sharpen T_q << 1/T + q^{-1/2+o(1)}.

(4.1-3) MINOR. Lines 1306-1310: "over primitive characters mod a composite q
the corresponding coefficient is 1 + O(1/q) and not exactly 1". False as
stated: for n = 1 (mod q) every character mod q, primitive or not, takes the
value 1, so the average of chi(n) over primitive characters (or over all
non-principal characters, normalised by their number) is exactly 1 for every
modulus. What is prime-specific is the identification {non-principal} =
{primitive}, the normalisation q - 2 = phi(q) - 1, and the two-class form of
c_n (for composite q the average over primitive characters is a Ramanujan-type
sum with more classes). Fix: replace the sentence by that statement.

### Lemma 4.2 (character sums), lines 1317-1337

Derived from orthogonality: sum_{all chi} chi(a) = phi(q) 1_{a = 1}; with
a = m nbar and a = mn and chi_0 removed the two displays are exact for
(mn, q) = 1. Parity: sum_{chi even} chi(n) = (phi(q)/2)(1_{n=1} + 1_{n=-1}),
sum_{chi odd} chi(n) = (phi(q)/2)(1_{n=1} - 1_{n=-1}), both exact over the
full parity class; removing chi_0 (even) subtracts exactly 2/phi(q) from the
even form and nothing from the odd one.

(4.2-1) MINOR. Line 1326: "(2/phi(q)) sum_{chi(-1) = +-1} chi(n) = 1_{n=1} +-
1_{n=-1} + O(1/q)". The proof says the O(1/q) is the cost of removing chi_0,
so the sums are over non-principal chi, but the display's index does not
exclude chi_0, and the error is exactly -(1 +- 1)/(q-1). Fix: index the sums
by chi != chi_0 and write the exact form "- (1 +- 1)/(q - 1)" (0 for the odd
class).

### Lemma 4.3 (diagonal), lines 1339-1416

Checked: the m(lambda_1) - m(lambda) identity. With m(x) = 1/x + x/3,
lambda = L/l, lambda_1 = L/ell_1: m(lambda_1) - m(lambda) = (lambda - lambda_1)
(1/(lambda lambda_1) - 1/3) and (lambda - lambda_1)/(lambda lambda_1) =
(ell_1 - l)/L = (2 log 2 - 1)/L; identity verified. Numerically at log q = 100:
3.5095e-3 at eps_0 = 1, 3.583e-3 at 0.5, 3.660e-3 at 0 (all below 3.7e-3);
margin 1/log log q = 0.2171, ratio 59-64 ("about 60"). H'(1) = 2/3 verified.
Against AF v1 (pdftotext): (5.12) is the D + O_1 + O_2 decomposition with
inner integrals int (n/m)^{i tau'} and int (nm)^{i tau'}, and the D paragraph
gives D = (T/pi) sum a_n^2 g(y_n) + O(L^2 log L), g = phi^2 star phi^2; the
Theorem 5.7 normalisation (M/(a^2 L^2) + O(N log L/L^2) from Prop 5.2) gives
D/(a^2 L^2 N) -> L/(3 ell_1) = lambda_1/3 and the archimedean part
b ell_1/(a^2 L) = 1/lambda_1 up to a, b -> 1, so m is naturally read at
lambda_1 = L/ell_1 as the article says. AF v1 fixes w := 1 in section 5.1 and
uses "1 <= w <= L/8" only inside the proof of Prop 5.4; the article's claims
about the source preprint's (2.11) and "the reader loses nothing by taking
w = 1" concern [paper], which is outside the sources available to me and are
not checked.

(4.3-1) MINOR. Lines 1346-1349: the display "(T/pi) sum ... g(log n) +
O((log q)^2/q)". The additive error is not the size of what is dropped from
the displayed (un-normalised) quantity: the prime-power terms n = q^j
contribute (T/pi) sum_j Lambda(q^j)^2 q^{-j} g(j log q) << T L (log q)^2/q, not
(log q)^2/q (line 1358 bounds the bare sum, forgetting the factor (T/pi) g),
and they are absent altogether when X < q, i.e. at the parameter choice of
Theorem 1.1; and the source's own evaluation of D carries O(L^2 log L), which
the display omits. Both are negligible against T L^3/6pi, so nothing breaks.
Fix: "(T/pi) sum ... g(log n) + O(L^2 log L) + O(T L (log q)^2/q)", with the
remark that the second term is void for X < q; or state the relative form
(1 + O(L^{-1} log L)).

### Lemma 4.4 (congruence off-diagonal) and Remark 4.5, lines 1445-1594

Checked and correct: emptiness of m = +-n (mod q) for 1 <= m, n <= X < q/2;
mn >= q - 1 on the same-sign classes off (1,1); L < log(q-1); the weight
4pi b L/log(q-1) <= 4pi b; n = r(m) is the least positive residue so
a_n <= (log X) r(m)^{-1/2}; the injectivity m -> v = r_sigma(m) on [1, X]
(m = sigma vbar mod q with X < q), hence sum_m 1/r(m) <= H_{q-1} <= 1 + log q
per sign; the Cauchy-Schwarz display; the residue enumeration of (a)
(r^2 = 1 iff r = +-1; r^2 = -1 iff q = 1 (4), roots r_0, q - r_0, exactly one
below q/2); the X < q/2 sufficient condition log q > (2+eps_0)(log log q)^2
(I rederived it: it reduces to (2 + eps_0 + log pi) log log q > log 2pi).
Remark 4.5(iii): r_+(m) + r_-(m) = q, so at most one partner across both signs;
the partner relation is symmetric, hence an involution sigma with the diagonal
as fixed points; a_m a_{sigma(m)} <= (a_m^2 + a_{sigma(m)}^2)/2 and sigma a
bijection give the bound 4pi b sum_{m <= X} Lambda(m)^2/m <= 4pi b L(L+2),
uniformly in T. Verified. The rate paragraph's numerical claim: with b = 1 and
the diagonal term taken as 4pi L^2/sqrt(q-1), the ratio [8pi b L (L(L+2))^{1/2}
(1+log q)^{1/2} + diagonal]/(log qX)^3 is 0.785, 0.812, 0.858 at q = 10^7 for
eps_0 = 0.5, 1, 2, decreasing in q, with maxima 0.79, 0.82, 0.86 over
log q in [16, 10^4]; the claim holds (it holds from q = 10^5 already at
eps_0 <= 1).

(4.4-1) MINOR. Lines 1553-1556: "the same-sign diagonal contributes
<< L log q/sqrt q ~ (log q)^2 q^{-1/2}". With the weight "<< L" used two lines
earlier and Lambda(m)^2/m <= (log m)^2/sqrt(q-1), the product is
L (log q)^2/sqrt q, not L log q/sqrt q; with the absolute weight <= 4pi b of
case (iv) it is <= 4pi (log X)^2/sqrt(q-1). The final (log q)^2 q^{-1/2} is
right under the absolute weight only. Fix: use the weight <= 4pi b and write
"<= 4pi b (log X)^2/sqrt(q-1) <= 4pi (log q)^2 q^{-1/2}".

(4.4-2) PENDING (resolved in section 5 of this report). Lemma 4.2's identities
give every pair outside the four congruence classes the coefficient -1/(q-2)
(the family average does not annihilate them). Lemma 4.1 handles the trace
analogue as its class (ii); Lemma 4.4's display and proof cover only the
coefficient-1 classes. Whether the -1/(q-2)-weighted complement of the second
moment is bounded elsewhere (Section 7 or B.7) is checked below.

(4.4-3) MINOR. Line 1495: "checked numerically at eps_0 in {0.5, 1, 2}" for
q >= 10^7. At eps_0 = 2 the hypothesis X < q/2 of the lemma itself fails at
q = 10^7 (X/q ~ 1.5 there) and first holds near q = 10^12 (see the numeric
note below); the check at eps_0 = 2 is therefore of the arithmetic inequality
outside the lemma's hypothesis. Harmless, since the thresholds of Section 1
are said to lie far above, but the sentence should say so.

Numeric note for (4.4-3) and B.4: the sharp criterion lambda l < log q - log 2
fails, at eps_0 = 2, exactly on the band log q in [7.06, 32.18] (my grid:
[7.1, 32.1]), i.e. q from about 10^3.1 to 10^13.9, and never on log q >= 3
at eps_0 in {0.5, 1}; B.4's band endpoints and its root eps_0* = 1.509810
(largest eps_0 for which the criterion holds on all of log q >= 3) are
reproduced to six figures. Line 1495's "every q >= 10^7" at eps_0 = 2 is
therefore inside the failure band of the lemma's own hypothesis.

## 2. Section 5 (lines 1596-1716)

Checked and correct: the passage Ahat -> Ghat (with ||Ahat||^2 - ||Ghat||^2 =
-2<Ghat, Ehat> + ||Ehat||^2, hence |.| <= 2 theta_0 ||Ghat|| + theta_0^2 and, after
averaging and Cauchy-Schwarz, 2 theta_0 (avg ||Ghat||^2)^{1/2} + theta_0^2, given
||Ehat_chi||_F <= theta_0 from the zero side); the chain 4 tr/N - 2 - m = 2 - m
(from 3 s_1 + 4(s_2 + p) >= 4 tr - ||.||^2 and s_1 + 2 s_2 + 2p <= N, as in AF
v1's proof of Theorem A); (3 - 4/3)/2 = 5/6; H(1) = 2/3, H'(1) = 2/3; AF v1
Remark 6.1 confirms the fixed-lambda form H(lambda) = 2 - 1/lambda - lambda/3
with the log log T dropped; the rate 16 pi (log q)^{-eps_0} from
2 pi . 8 (log q)^3/(T l).

(5-1) MINOR. Line 1621: "Lemma 4.3 (diagonal -> (1/lambda + lambda/3) avg N)",
and the statement of Lemma 4.3 (lines 1346-1351: the displayed prime diagonal
"which after normalization is the moment functional m(lambda) = 1/lambda +
lambda/3") and its proof (line 1372: "yielding m(lambda) avg N (1+o(1))"). The
prime diagonal D alone normalises to (lambda_1/3) avg N (D/(a^2 L^2) =
T L^3/(6 pi a^2) + O(T L) against N = T ell_1/2pi); the 1/lambda_1 is the
archimedean square M[mu_kappa, mu_kappa]/(a^2 L^2) = b T ell_1^2/(2 pi a^2 L),
step (R3). As printed, Lemma 4.3 attributes the whole of m(lambda) to the
diagonal, which is false; the assembly in Section 6 is right. Fix: in Lemma 4.3
write "which after normalization is the prime part lambda/3 of the moment
functional m(lambda) = 1/lambda + lambda/3, the 1/lambda being the archimedean
square of step (R3)", and in Section 5 "(prime diagonal -> (lambda/3) avg N,
archimedean square (R3) -> (1/lambda) avg N)".

(5-2) MINOR. Lines 1650-1656: "the bound (log qX)^3 of the mn = +-1 class ...
is the slowest-decaying error in the assembly". The o(1) of the chain also
contains the taper and normalisation terms of relative size O(1/L) = O(1/log q):
a, b = 1 - O(1/L) (line 1420), the -6wL^2 of (L - 2w)^3 in the source's
evaluation of D (AF v1, end of the proof of Prop 5.4), m(lambda_1) - m(lambda)
= O(1/L) (Lemma 4.3), and D's own O(L^2 log L)/(T L^3) = O(log L/L). For
eps_0 > 1 these decay more slowly than (log q)^{-eps_0}; at eps_0 = 1 they are
of the same order. The sentence is true only for eps_0 < 1. Fix: "the slowest
of the error terms not of order 1/L" or restrict to eps_0 <= 1, and list the
O(1/L) family explicitly (Section 1's Table 1 may already do so; that table
belongs to the other referee).

(5-3) MINOR. Lines 1667-1669: "The choice lambda(q) = 1 - 1/log log q is of
that form and never touches the endpoint" (the form being "take lambda < 1
fixed and let lambda -> 1"). lambda(q) is not fixed, and a statement proved for
each fixed lambda with lambda-dependent constants does not by itself apply at
lambda(q); the paragraph that follows ("every error term must be uniform in q")
and Table 3 carry the actual burden, and they do discharge it (each row's cited
step has lambda-free constants, checked: Lemma 4.1 Step 4 uses only lambda <= 1;
Lemma 4.4's bound is explicit with L <= l; B.6's constants are absolute). Fix:
replace "is of that form" by "is not a fixed lambda; the fixed-lambda imports
are used only through the uniform bounds listed in Table 3".

(5-4) MINOR (same as 4.1-2). Table 3, row 1: "(the archimedean Riemann-sum
error dominates)".

Table 3 otherwise: rows 2, 3, 5, 6 deliver the claimed uniformity (row 5 rests
on B.6/Lemma F, checked in section 5 below); row 4 is zero-side. Missing rows,
each harmless: the -1/(q-2) remainders O_1, O_2 (B.7 gives the rate
exp(-(1+o(1)) log q/log log q)); the cross-term remainder l sqrt X/(q-2); the
O(1/L) family of (5-2). A one-line row for each would complete the audit.

## 3. Section 6 (lines 1717-1837)

(R1): the claim is proved in B.7 (checked in section 5 below); the coefficient
ledger there is exact and consistent (ratio diagonal 1 = (q-1)/(q-2) - 1/(q-2)
to Lemma 4.3; the (q-1)/(q-2) 1_class parts to Lemma 4.4; the -1/(q-2) parts to
O_1, O_2), which resolves PENDING (4.4-2): the complement is carried, with
explicit constants. No finding.

(R2): the Cauchy-Schwarz step avg_chi[nu(tau) nu(tau')] <= Bbar(tau) Bbar(tau')
is valid; the substituted bounds match B.6 and AF v1's proof of Prop 5.2 with
B -> Bbar_I (checked below); the majorant is Lemma F. Declared import: the
source's Prop 5.2 at proof level. No finding beyond (7-2) below.

(R3): AF v1 Prop 5.3 per parity; the parity difference mu_0 - mu_1 =
(1/2pi) Re[psi(1/4 + i tau/2) - psi(3/4 + i tau/2)] = O(tau^{-2}), so the two
parity main terms differ by O(l/T) absolutely, O(1/(T^2 l)) relatively, inside
the claimed O(1/T). No finding.

(R4): Lemma 4.3; see (4.3-1) for the O((log q)^2/q) bookkeeping. (R4) repeats
"prime powers of q cost (log q)^2/q" (line 1783) with the same missing factor.

(R5): weights derived in (G2), checked below. The 2 pi b L versus
(b L/pi)(1 + O(1/q)) statement is consistent with B.7's ledger.

(R6): the class parts n = +-1 (mod q) are empty for 1 < n <= X < q/2 and the
-(1 +- 1)/(q-1) remainder is a single prime sum, bounded in B.7 closing point
(1) by the source's M[mu, P_X] << l sqrt X. (6-1) MINOR: (R6) says only
"bounded as in Lemma 4.1" and does not say that the classes are empty and that
what survives is the remainder; add "the classes are empty under A5 and the
-(1 +- 1)/(q-1) remainder is B.7(1)".

Acyclicity: Lemma F's inputs (Lemma 4.2, Chebyshev-Mertens, X < q/2) are
upstream of Lemma 4.4, and Lemma 4.4's only input from Section 6 is the weight
of (R5)/(G2), which uses Plancherel and the 2/|theta| bound alone. The graph as
written is acyclic. (R2)'s substituted bound is established in B.6 with the
claimed powers: E_1 << L^3 Bbar_I^2 Psi_0, E_2 << L^3 Bbar_I^2 Psi_0 log T, both
traced to AF v1's proof (E_1 <= 2 L^2 B^2 sum_k (int_I theta)^2 <= 2 L^2 B^2
(10 Theta_0^2 + 6 C Theta_0/h); E_2 <= L^2 . 3 Theta_0 B . [2B(Theta_0 +
C L log T) + O(C L B)]). No finding.

## 4. Section 7 (lines 1838-2064)

(G1). The transcription fact is CONFIRMED against AF v1 (pdftotext, proof of
Prop 5.2): the display "<= 2B(Theta_0 + C_chi L log T)" for the range
Delta <= 2T precedes "Hence int_{tau not in I} |nu_X| sigma << B L l and
|E_2| << L^3 B^2 l log L"; the l of the printed statement is log T of the proof,
and log T = l + log 2pi for zeta. In the family l = log(qT/2pi) while the
geometric factor is log T = (2 + eps_0) log log q; the article's transcription
is the correct one and is favourable. The three conditions (i)-(iii) are
correctly stated; for (i) I recomputed Theta_0 = 2 + 2 log(C L/4) + 2 =
4 + 2 log(C L/4w) from the source's envelope min(L, 2/|r|, C/(w r^2)).

(7-1) MINOR. Line 1865: "Psi_0 = 4 + 2 log(c_rho L/4w) ~ log L the envelope
mass of the source's (2.18)". That closed form is the mass of the source's
envelope min(L, 2/|r|, C/(w r^2)). B.6 (line 2752) defines the article's own
envelope psi as the minimum of ||phi||_1 and the Gevrey bound
C_rho (1 + w|r|) |r|^{-1} exp(-(2/3) sqrt(w|r|)), and sets Psi_0 := int_0^infty
psi, whose mass is C_rho (1 + log(L/C_rho)) + O(C_rho) -- also ~ log L but with
a different constant. Fix: write "Psi_0 := int_0^infty psi ~ log L (B.6)" in
(G1), and reserve the closed form for the source's envelope.

(G2). Both inner bounds follow from |int_a^b e^{i theta tau} d tau| <=
min(b - a, 2/|theta|) with b - a = T - |x|; the outer factor (1/2pi^2) int Phi^2
= (1/2pi^2)(2 pi b L) = bL/pi, verified against AF v1's (5.12) and its O_2
paragraph; the parity-resolved class coefficient (q-1)/(q-3) for the even
non-principal block is verified (sum over even chi of chi(m) chibar(n) =
((q-1)/2)(1_{m=n} + 1_{m=-n}), minus 1 for chi_0, over (q-3)/2 members). The
three qualifications are sound; the second is a correct observation that the
two constants share their inputs. No finding.

(G3). (a) verified (n = q^j > X). (b) verified independently: with a
Bernoulli-series digamma (checked against psi(1/4) = -gamma - pi/2 - 3 log 2 =
-4.22745), sup_{|tau| >= 1} tau^2 |Re psi(1/4 + kappa/2 + i tau/2) -
log(|tau|/2)|/(2pi) = 0.029805 at tau = 1, kappa = 0 (0.013329 for kappa = 1),
decreasing to the common asymptote -1/(48 pi) = -0.006631 tau^{-2}, which I
also derived from psi(z) = log z - 1/(2z) - 1/(12 z^2) + ...: both parities give
[(1/2 + kappa)^2/2 - (1/2 + kappa) + 1/3] = -1/24. The printed 0.02981 tau^{-2}
and the asymptote are correct. (c) verified (Lemma 4.3). The first restriction:
I recomputed int_T^{2T} mu_chi^2 = (T/4pi^2)[ell_1^2 + 1 - 2 log^2 2] +
O(l/T), so the cross term is O(1/(T^2 l)) relative and T^2 >> ell_1 is exactly
what folds it into O(ell_1^{-2}); correct. The second restriction is correct
and not needed. No finding.

## 5. Appendix B (lines 2453-3081)

### Lemma F, B.1-B.3

Derived independently. (i): expanding |S_chi|^2 and averaging with
Lemma 4.2's first identity gives ((q-1)/(q-2)) sum_{m = n (q)} a_m abar_n -
(1/(q-2)) |sum a_n|^2; X < q collapses m = n (q) to m = n; the oscillating
factors cancel. (ii): sum over odd chi of chi(m) chibar(n) = ((q-1)/2)(1_{m=n} -
1_{m=-n}), with (q-1)/2 odd characters and no principal one, so the odd average
is exactly sum Lambda(n)^2/n once m = -n is empty (X < q/2); the even
non-principal block has (q-1)/2 - 1 = (q-3)/2 members and coefficient
((q-1)/2)(1_{m=n} + 1_{m=-n}) - 1, giving ((q-1)/(q-3)) sum Lambda^2/n -
(2/(q-3)) |sum a_n|^2. Both parity counts are right. (iii): the subtracted
terms are negative multiples of a modulus squared; Lambda(n) <= log n <= L and
sum_{n <= x} Lambda(n)/n <= log x + 2 give L(L+2) (the Rosser-Schoenfeld input
is the explicit Mertens bound for sum_{p <= x} log p/p plus the prime-power
tail 0.7554; the inequality is true with room, its theorem number in [RS62] is
not checked here since that paper is outside my sources). (iv): Minkowski in
L^2 of the family, |Re S| <= |S|, M(tau) <= (1/2pi)(log(q(2+|tau|)/2pi) + 5)
(checked at the worst small case q = 3, tau = 0: |mu_0(0)| = 0.68 against
0.79), psi(1/4) = -4.22745 > -4.23, Re psi increasing in |tau| (from
-Im psi'(sigma + it) > 0), the tau^{-2} bound from (G3)(b); constants
1/2pi = 0.15916, 1/pi = 0.31831; 3/2pi = 0.47746 <= 0.478, 0.478^2 = 0.2285;
sharp form 0.15916 + 1/(pi sqrt 2) = 0.3843 <= 0.385, 0.385^2 = 0.148.
Step 0 (n = q^j >= q > 2X) correct. Step 5's expansion (Re S)^2 = (S^2 +
2|S|^2 + Sbar^2)/4 correct, and the reason the mn = +-1 classes are avoided is
sound.

(B-1) MINOR. Lines 2540-2544: "on |tau| <= 2T one gets Bbar(tau) <=
(3/2pi + o(1)) l <= 0.478 l, i.e. Bbar(tau)^2 <= 0.229 l^2", presented as an
explicit constant and consumed as such in (R2), (G1) and B.6. From the
displayed bounds, Bbar(tau) <= (1/2pi)(l + log 4 + 5) + (1/pi)(1 +
1/(q-2))^{1/2} (L + 1) <= 0.4775 l + 1.34 on |tau| <= 2T, and 0.4775 l + 1.34
<= 0.478 l requires l >= 2500 (log q of that order). Nothing downstream needs
the constant (any absolute constant serves in the ratio of B.6), but "0.229 l^2"
is not an explicit bound in the stated range. Fix: state "Bbar_I <= 0.4775 l +
1.34, hence Bbar_I^2 <= 0.25 l^2 for l >= 60 and <= 0.229 l^2 for l >= 2500",
or keep (3/2pi + o(1)) l without the decimal.

(B-2) MINOR. Lines 2611-2613: "(For orientation only: the term is
O(X log^2 X/q) = o(1) under X < q/2, so (i) is asymptotically an equality with
the diagonal.)" Under X < q/2 alone the term is O(L^2), not o(1) (X L^2/q can be
of order L^2/2); it is o(1) at the parameter choice, where X/q =
(2pi)^{-lambda} (qT)^{lambda - 1} decays faster than every power of log q. Fix:
replace "under X < q/2" by "at the parameter choice of Theorem 1.1".

### B.4, B.5

B.4: the equivalence X < q/2 iff l/log log q > (2+eps_0) log log q - log pi is
correct (lambda l = l - l/LL < log q - log 2 iff l/LL > (2+eps_0) LL - log 2pi
+ log 2); the sufficient condition and its use of l > log q are right; the
band [7.06, 32.18] at eps_0 = 2 and the root eps_0* = 1.509810 are reproduced.
B.5's scope statements (Lemma F bounds the diagonal avg nu(tau)^2 only, which
suffices because (R2) applies Cauchy-Schwarz over the family first; the
convergence of the envelope integrals is (G1)/B.6's business) are consistent
with what B.6 then does. No finding.

### B.6

Derived from the article's envelope psi = min{||phi||_1, C_rho (1 + w|r|)
|r|^{-1} exp(-(2/3) sqrt(w|r|))} at w = 1: the constant branch is active on
|r| <~ C_rho/L and contributes O(C_rho) mass; int psi = 2 C_rho log(L/C_rho) +
O(C_rho) << log L; int psi |r| <= 2 C_rho (4.5 + 60.75) = O(1); int psi^2 <=
2 C_rho L + O(C_rho^2) << L; and the tail bound int_Delta^infty psi <=
min(Psi_0, c/Delta) with an absolute c (2 C_rho log(1/Delta) <= 2 C_rho/Delta
below 1, the stretched exponential above), which is the input the lattice-tail
sum actually needs. With it, AF v1's computation sum_{k not in [0,d)}
(int_I theta(tau - alpha_k))^2 <= 10 Theta_0^2 + 6 C Theta_0/h transcribes
verbatim (h = 2pi/L gives (3/pi) c Psi_0 L), so E_1 << L^2 Bbar_I^2 (10 Psi_0^2
+ (3/pi) c_rho Psi_0 L) << c_rho L^3 Bbar_I^2 Psi_0 since Psi_0 = o(L). E_2:
the second factor 3 Psi_0 Bbar_I (|tau'| <= 4T) and the first-factor sum
2 Bbar_I (Psi_0 + c L (log T + log(2 Psi_0/c))) on Delta <= 2T plus O(c L Bbar_I)
on Delta > 2T reproduce L^3 Bbar_I^2 Psi_0 (log T + log Psi_0 + O(1)). Main
term: M[mu, mu] = 2 pi b L int_T^{2T} mu^2 = b L T ell_1^2/(2pi), times L^2 gives
(b/2pi) L^3 T l^2 (1 + o(1)). Ratio: 0.229 l^2 Psi_0 log T . 2pi/(b T l^2) ~
log L log T/T = (2 + eps_0)(log log q)^2 (log q)^{-(2 + eps_0)}. All as printed.

(B-3) MINOR. Lines 2765-2770: "int psi << log L, int psi(r)|r| dr << log L,
int psi^2 << L ... exactly the three envelope moments the source's (2.18)
supplies and its Lemma 5.4 consumes." The source's second moment (AF v1 (5.4))
is int theta(r)^2 |r| dr = 8 + 8 log(C L/4w) -- I recomputed it as
2 + 4 log(CL/4) + 2 per half-line -- not int theta |r|, which diverges for the
source's envelope (theta ~ C/r^2); for the article's psi the printed moment is
O(1), true but not the source's. And the source's Prop 5.2 (the preprint's
Lemma 5.4) consumes Theta_0, the tail bound int_Delta^infty theta <=
min(Theta_0, C/(w Delta)) and theta <= C/r^2; the |x|-moment of Phi^2 is
consumed by Props 5.3-5.4. Fix: replace the middle moment by the tail bound
"int_Delta^infty psi <= min(Psi_0, c/Delta) for all Delta > 0, c absolute",
which is what the lattice-tail display two paragraphs later uses, and drop
"exactly the three ... supplies".

### B.7

Verified line by line. The pairing identity Re S Re S' = (1/2)[Re(S S') +
Re(S Sbar')] gives (1/2pi^2) Re sum a_n a_m [c^prod n^{i tau} m^{i tau'} +
c^rat n^{i tau} m^{-i tau'}] up to conjugation inside Re. The ledger is exact:
(q-1)/(q-2) 1_class - 1/(q-2) per coefficient; ratio diagonal 1 to Lemma 4.3;
class parts to Lemma 4.4; the -1/(q-2) parts to O_1 (n != m) and O_2 (all
pairs), no double count. O_2: 2/log(nm) <= 1/log 2 (nm >= 4); sum Lambda(n)
n^{-1/2} <= 1.03883 (2 sqrt X - 1) < 2.08 sqrt X by partial summation from
psi(x) < 1.03883 x; (2.08)^2 b/(pi log 2) = 1.987 b < 2. O_1: the x-integration
by sign of x gives (n/m)^{2iT}(alpha_m^+ + alpha_n^-) - (n/m)^{iT}(alpha_n^+ +
alpha_m^-) over i theta (recomputed); |alpha^{+-}_n| <= pi b L; four bilinear
sums, each <= (3pi/2) (pi b L) sum a_n^2/delta_n with delta_n^{-1} <= 2n
(log(1 + 1/n) >= 1/(n+1) >= 1/(2n), and the lower gap log(n/(n-1)) >= 1/n);
(1/(q-2)) (4/2pi^2)(3pi/2)(pi b L)(2 sum Lambda^2) = 6 b L sum Lambda^2/(q-2)
<= 6 . 1.03883 b L^2 X/(q-2) = 6.23 b L^2 X/(q-2) < 6.3 L^2 X/(q-2). Scale
comparison and the (qT)^{lambda - 1} = exp(-(1 + o(1)) log q/log log q) rate
correct. Parity blocks: coefficients (q-1)/(q-3) and -2/(q-3) for the even
non-principal average, none for the odd block, recombination
[(q-3)/2 . (-2/(q-3))]/(q-2) = -1/(q-2), and 2/(q-3) <= 3/(q-2) iff q >= 5.
Closing points (1)-(3) consistent with the rest of the article; (1) correctly
notes that AF v1's proof of Prop 5.5 displays M[mu, P_X] << l sqrt X
separately. No finding.

## 6. Section 2, the dated claims (lines 657-704), and the bibliography dates

Against hua-yang-2608.16034v2.pdf (pdftotext): stamp "arXiv:2608.16034v2
[math.NT] 24 Aug 2026"; title "Simple and distinct zeros in a prime-modulus
Dirichlet family from near-microscopic to polylogarithmic heights" (v1, stamped
17 Aug 2026: "... at mesoscopic shrinking height") -- both as in the
bibliography. Range: abstract and section 2.1 read "(log Q)^{1+eta}/Q <= T <=
Q^{A_0}, Q = log q", and the introduction restates it as (log log q)^{1+eta}/
log q <= T <= (log q)^{A_0}; the article's transcription is exact, and the
window T = (log q)^{2+eps_0} lies inside it for A_0 >= 2 + eps_0. Introduction
(p. 2): "Fredrik Pruzelius drew our attention to [17] and communicated a
contemporaneous manuscript on the polylogarithmic-height regime, archived at
https://doi.org/10.5281/zenodo.21980224. That communication prompted us to
re-examine the height dependence of our argument." Acknowledgements: "His
questions about the height range prompted the authors to re-examine the
uniformity of their argument." The article's two sentences (lines 665-669)
paraphrase both accurately. "Whose statement therefore now follows from their
theorem": their constants C_MT = 0.6725 and C_d = 0.8363 exceed 2/3 and 5/6,
so for q large the o_{eta, A_0}(1) form implies Theorem 1.1 including its
O(1/log log q) rate. Correct.

Against alpoge-furman-2608.13637v2.pdf: stamp "arXiv:2608.13637v2 [math.NT]
19 Aug 2026", title page "Date: August 21, 2026"; v1: stamp "13 Aug 2026",
title page "Date: August 17, 2026" -- all four dates as printed in the
bibliography (line 3762-3765) and in the note (line 681-682). Numbering
spot-checked unchanged between v1 and v2 for every label this article imports
((2.2)-(2.4), Lemma 2.1, Lemma 2.2, Prop 4.2, Prop 5.2, 5.3, 5.4, 5.5, Thm B,
Remark 6.1). Remark 7.2 (pp. 14-15) read verbatim: "Summing the chain (1.2)
over primitive chi mod q, q <= Q, with smooth modulus weights (1 - q/Q)^2, the
Montgomery-Vaughan diagonal bound of Proposition 5.4 may be replaced by a
weighted large-sieve inequality whose constant, for this weight, is 1.263...
times the number of harmonics (in place of Q^2), valid for X <= Q^{2-eps} ...
raise the admissible bandwidth ... to 3/2, and with a Gevrey taper in section
2.2 in place of the C^2 ramp (so that the analogue of Proposition 4.3 holds for
T a power of log Q), the resulting family-average proportions are >= 0.811
simple and on the line and >= 0.905 distinct, unconditionally. ... We record
only the outcomes; the details ... are omitted. This has been checked by
independent derivations but is not included in the Lean formalisation". The
article's summary (lines 686-697) is faithful item by item. No finding.

Remark, not a finding: the bibliography dates the source preprint [paper]
"August 10, 2026 -- v1", while Hua-Yang's reference list calls it an "Anthropic
manuscript dated 11 August 2026" and the blog post "10 August 2026". [paper]
is outside the sources available to me; the author should confirm which date
the "v1" carries.

## 7. Late additions

(B-1, corroboration.) The repository's own formalization agrees with the
finding. lean/ZetaGap/ZetaGap/BbarBound.lean, header: "`avg_chi nu_chi(tau)^2
<= (0.478 l)^2 <= 0.229 l^2` for `q >= 5000`, `l >= 4000`. The article's
`o(1)` in `Bbar <= (3/(2pi) + o(1)) l <= 0.478 l` is made an explicit
hypothesis threshold ... against an additive `O(1)` of ~ 1.88, so *any*
faithful explicit version of the article's constant needs `l >~ 3.6 . 10^3`."
Lemma F's footnote (line 2553) mentions the Stirling hypothesis `hstirling`
but not this threshold; the text of F(iv) should carry it. Footnote check
otherwise: the names the footnotes of Lemma 4.1, Section 5, (R2) and Lemma F
point to exist (Lemma42.lean: sum_nonprincipal_characters, sum_even/odd_
characters; Lemma44.lean: same_sign_pairs_sum_le, far_pairs_sum_le,
cycle_inv_sum_le, harmonic_Icc_le; InnerIntegralWeight.lean: opp_sign_weight_le,
same_sign_weight_le; DecouplingLemma / ParityDecoupling / BbarBound for F(i)-(iv);
FamilyTheorem.lean: Hfun_le, Hfun_endgame), and the only `sorry` outside
Upstream/ is the declared specification family_averaged_two_thirds
(FamilyTheorem.lean:372). Proof contents were not audited.

(6-2) MINOR. Line 1726: "L^2 tr Gtilde_chi^2 = iint_{R^2} K(tau,tau')^2 nu nu'".
The symbol Gtilde_chi occurs nowhere else in the article and is not defined;
the setup defines Ghat_chi = G_chi/(aL^2) over all zeros, and the source's
identity (AF v1, opening of section 5.2) reads (aL^2)^2 ||Gtilde + Etilde||^2_HS
= iint K^2 nu nu'. Fix: write "(aL^2)^2 tr Ghat_chi^2 = iint ..." or define
Gtilde_chi := aL Ghat_chi.

## 8. TASTE (register only)

T1. Line 1207: "its (2.4), the pole of zeta at s = 1 rewritten as a density".
AF's (2.4) is the bound on Pi_X; the density is introduced just above (2.2).
T2. Line 1479: "X >= q forces T >= 2pi q^{(1-lambda)/lambda}, a power of q" --
at lambda(q) the exponent is 1/(log log q - 1); say "a power of q for fixed
lambda, exp(log q/(log log q - 1)) at lambda(q)".
T3. Line 2807: Bbar_I := sup over |tau| <= 2T, while the E_2 argument (as in
the source) bounds |tau'| <= 4T; the difference is additive O(1) in Bbar.
T4. Lines 1856-1858, 1934-1940, 2026-2027: process narration ("two derivations
... blind protocol", repository file names, "independently re-verified")
inside the mathematics; it belongs in Section 8.
T5. Line 1830: (R6)'s "bounded as in Lemma 4.1" should point to B.7(1).
T6. Line 1783: (R4) repeats Lemma 4.3's "(log q)^2/q" without the T L factor
(see 4.3-1).

## Verdict (referee A2, prime side)

No FATAL and no SERIOUS finding in Sections 2, 4-7 and Appendix B. Every
identity, count and constant I could recompute is right (Lemma 4.2, Lemma F
(i)-(iv) with its parity counts, the m(lambda_1) - m(lambda) identity and its
3.5e-3, the fiber count and Cauchy-Schwarz of Lemma 4.4, Remark 4.5(iii),
B.4's band and root, the 0.02981 tau^{-2} of (G3)(b), B.7's constants 2 and
6.3), and the one source-transcription claim that carries weight ((G1)'s
log T versus l) is confirmed against AF v1's proof of Prop 5.2. The -1/(q-2)
remainder that Lemma 4.4 omits is carried with explicit constants in B.7. What
a referee will demand is presentational: sixteen MINOR items, chiefly the
citations of Lemma 4.1 to a "repository draft", Lemma 4.3's attribution of the
whole of m(lambda) to the prime diagonal, the O(1/L) terms missing from the
rate discussion, and the "0.229 l^2" that is explicit only for l >~ 3600 (as
the repository's own Lean file records).
