# Cold read of family-theorem.tex, Version 2.6-draft

Read: latex/family-theorem.tex (4184 lines), end to end, 21 November 2026.
Line numbers are those of the tex file. "Source v1" is the Anthropic
preprint (claude-2026-more-than-two-thirds.pdf, cited as `paper`); "AF26"
is arXiv:2608.13637 (v1 and v2 read). The change record
audit-25/CHANGES-251.md was opened only after the first pass.

## Verdict

I did not break Theorem 1.1. Followed as a chain (setup, Lemmas 3.1-3.4,
Corollary 3.5, Lemmas 4.1-4.4, the (R1)-(R6) reduction with Appendix B,
Propositions 7.1-7.3, the assembly and Proposition 5.1), every link
checks: the rank-trace inequality and its off-line blocks are proved
correctly; orthogonality over the q-2 characters, including the
-1/(q-2) sums O_1, O_2 and the class nm = 1 mod q, is handled correctly;
the second moment is (b/a^2)(1/lambda_1) + lambda_1 J_T/a^2 times avg N
with every error uniform for lambda in [1/2, 1); the constraint
C >= 2 + eps0 is exactly what X < q/2 needs (recomputed: log(q/2X) =
(C-2-eps0) loglog q + log pi + C loglog q((2+eps0) loglog q - log 2pi)/log q);
and the rate 2/3 - H(lambda(q)) + 6D_0/T + O(1/log q) follows from the
assembly and agrees with the abstract, the introduction, Corollary 1.2
and the Montgomery-Taylor theorem. No site still shows the old rate or
the old bandwidth except two sentences that name it as history. Every
number of Table 2 and of conditions A1-A8 that I recomputed (all of
them, plus about forty other printed constants) reproduces to the
printed digits. What I found is local: three false or overstated
sentences outside the proof of Theorem 1.1 (one in the "Uniformity in T"
observation of Appendix E, where the tight margin q/(2X) -> pi at
C = 2 + eps0 is forgotten; one in Remark 3.6; one in the Part II
section), four citation or proof-status gaps, nine inconsistencies and
thirteen minor points. The imports from the source were checked against
the source text at statement level and, for Lemma 5.4, Props 5.5-5.7,
Prop 4.1, 4.2, 4.4 and section 7.3, at proof level; the source's own
proofs were not re-derived from scratch, the cited textbook theorem
numbers were not checked, and the Lean build was not run.

## Findings

### FATAL

None.

### ERROR

E1. Lines 3979-3980 and 4017-4021 (Appendix E, "Uniformity in T").
Printed: "In particular the constant-factor class T ~ (log q)^{2+eps0}
is covered", and "replacing T by cT enters A7 only through l -> l + log
c, and divides the three T-terms of A8 by c up to the same shift of l."
Wrong: every threshold of the appendix is computed at C = 2 + eps0
(line 3804), and there the margin of A5 is q/(2X) -> pi (line 2721).
With T replaced by cT one gets log(q/2X) = log(pi) - lambda log c +
C loglog q((2+eps0) loglog q - log 2pi)/log q, which tends to
log(pi/c). For c > pi condition A5 (X < q/2) fails for all large q, so
Lemma 4.4, Lemma F and (R6) are not available. Recomputed
(scripts/a5_cT.py): at eps0 = 0.5, c = 10, X >= q/2 from q = 10^58.5 on,
below the A7 threshold 10^313.01; at c = 100 from 10^11 (eps0 = 0.5),
10^21.5 (eps0 = 1), 10^53.5 (eps0 = 2). The paragraph's own hypothesis
"take C >= A" saves the first sentence only if A > 2 + eps0, i.e.
C > 2 + eps0, which is not the convention of the table. Smallest
correction: say that A5 also moves with c, that at C = 2 + eps0 it holds
for all large q only when c < pi (c = pi included at finite q), and that
the constant-factor class needs C > 2 + eps0. Theorem 1.1 (T exactly
(log q)^{2+eps0}) is not affected; line 222 ("The lower bound on C is
what makes X < q/2") should carry "at this T".

E2. Lines 1152-1154 (Remark 3.6). Printed: "the formal computation of
the trace in [Section VI] is independent of delta and does not give its
value [Section VIII]." Connes, Section VIII, first sentence: the formal
computation "is independent of delta, and thus cannot give in general
the expected value of the trace of theorem 1". The remark drops "in
general". As printed the sentence asserts that the formal computation
fails for this chi, which would follow only if L(s, chi) had a multiple
on-line zero or an off-line zero. Smallest correction: "and cannot in
general give its value".

E3. Lines 2311-2313 (Section 10, Part II). Printed: "D_0 <= 0.57 l^2 at
lambda = 2 - delta against Part I's 0.14 l^2 ... Both figures are the
coefficient of l^2 in D_0". The coefficient of l^2 in D_0 is
(3 lambda/8)^2 (1+eps0/4)^2 (line 1049), that is 0.178 lambda^2 at
eps0 = 0.5, 0.220 lambda^2 at eps0 = 1 and 0.316 lambda^2 at eps0 = 2;
it exceeds 0.14 for all large q at every eps0 > 0. The figures 0.14 and
0.57 are (3/8)^2 and (3/4)^2 without the slack factor. Smallest
correction: "0.57 (1+eps0/4)^2 l^2 against Part I's
0.14 (1+eps0/4)^2 l^2". Part I does not use this sentence.

### GAP

G1. Lines 1032-1034, 1244-1246, 1730. The conductor-uniform local bound
N_chi(t+1) - N_chi(t) <= A_0 log(q(t+3)) for all t >= 0, and the
one-sided Riemann-von Mangoldt formula N_chi(T,2T) = (T/2pi) l_1 +
O(log qT), are both cited as "Montgomery-Vaughan, Thm. 14.5" (the first
also as "Iwaniec-Kowalski Thm. 5.24"). One theorem number is given for
two different statements; I could not check either number (books not
available here). The statements themselves are standard and true. Not
verified: the citation. Correction: cite the local bound and the
counting formula separately and state that the count is one-sided
(0 < gamma) with the remainder uniform in chi.

G2. Lines 252-253 and 1187-1189. The explicit formula is cited as
[(2.2), (2.10)] of AF26. AF26's (2.2) is stated for zeta and for even F
(its (2.1): "for F in C_c^2 even"), and its P_X is the cosine sum. The
family needs complex chi and the non-even test function f_k * f_k'^sharp,
with P_{X,chi}(tau) = -(1/2pi) sum Lambda(n) n^{-1/2} (chi(n) n^{-i tau}
+ conj chi(n) n^{i tau}). That form is Proposition 2.1 with section
7.3(i) of the source v1, which line 1188 cites as the v1 alternative but
line 253 does not. I rederived the density from the contour form of the
explicit formula with the manuscript's convention hat F(xi) = int F(u)
e^{-iu xi} du; the printed P_{X,chi} is right. Correction: at line 253
cite the v1 statement (or state the formula for chi), and say that
AF26's (2.2) is the even case.

G3. Lines 532-548 (Remark 1.3) and 3963-3984. Remark 1.3 asserts "The
corollary therefore admits a common-window variant" on the strength of
the T-range extension, which Appendix E introduces as "an observation on
the proof, not a theorem of this paper", with completeness of the list
of gates delegated to "the inventory ... in the repository". The variant
is therefore asserted without a proof in the paper, and by E1 the
observation needs care exactly at the margin of A5. Correction: state
the variant as conditional on the observation, with the requirement
C >= A (W-weighted) and C >= A' for some A' > A (unweighted, since
(log Q)^A <= (2 log q)^A there).

G4. Lines 1092-1098, 3849-3857, 3894-3898 (acknowledged at 371-376).
The absolute constant of Lemma 3.4 (it contains A_0, the factor 8 pi of
Step 3, (1+w)^2 = 4 and the constants of the two integrals) is not
computed, so condition A7 as printed is not the inequality theta_0 <= 1
and Table 2 is nominal. The text says so. My own estimate of the hidden
constant is about 600 A_0 / L^2 after the factor L^{-2} that the lemma
gives away, which is below 1 at the roots (L between 158 and 719) for
A_0 up to about 40; so the claim "fits its L^2 slack" is plausible but
remains unproved until A_0 is fixed. Not a gap in Theorem 1.1.

### INCONSISTENCY

I1. Lines 1154-1157 (Remark 3.6, last sentence) against Lemma 3.2
(lines 680-692). See the section on Remark 3.6 below.

I2. Lines 225-230 against the body. Section 1 says Sections 3, 4 and 6
run at arbitrary fixed lambda and the specialisation is made in
Section 5. In fact Corollary 3.5's proof uses lambda -> 1 and the
thresholds at C = 2 + eps0 (1077, 1100-1115); Lemma 4.3's proof
evaluates H(lambda_1(q)) (1401-1407); the Scope of Lemma 4.4 is at
lambda(q) (1468-1475); (R2) uses log T = (2+eps0) loglog q and l >= 63
(1809-1810); (R6) uses condition A5 (1866-1867). In the other
direction, (R1) (lines 1783-1785) gives the reason "since X/q -> 0 at
lambda < 1", which is the fixed-lambda reason and is false at
lambda(q) with C = 2 + eps0, where X/q -> 1/(2 pi) (the manuscript's
own line 3123). The correct reason at lambda(q), X/(qTl) -> 0, is in
B.7 only. Correction: in (R1) write "since X/(qTl) -> 0 (B.7)".

I3. Lines 3830-3832 and 3873 against 1414-1416. Condition A3 is L >= 4.
The imported hypothesis list of the source is its (2.11), 1 <= w <= L/8,
quoted at line 1415, which at w = 1 is L >= 8. With L >= 8 the sentence
"A1-A4 hold for q >= 10^5.5 at each of these eps0" (3873) fails at
eps0 = 1 and 2 (L < 8 up to 10^5.77 and 10^7.04; recomputed). The source
uses L >= 8 only for c_rho L/(4w) >= 1 and for the expansion of (L-2w)^3,
both harmless here, so either A3 should read L >= 8 or the text should
say why 4 suffices. Also lines 362-363 call A1-A8 "the" conditions the
proof uses, while Proposition 7.1 needs l >= 63 (1901) and Lemma 4.1
needs T large in the Riemann-von Mangoldt remainder. No threshold of
Table 2 moves.

I4. Lines 3614-3617 against 3575-3577 and 3769-3771. The
Montgomery-Taylor theorem says its error terms are those of Theorem 1.1
"with one change" (the coefficient (H*)'(1)). D.5 and D.7 list others:
the taper constant 0.704570/L against 0.6429136/L, the factor 1/a^2 of
the congruence term with a -> 0.9187 (factor up to 1.72), the constant
C_rho^MT in the tail, and the second-order term of H*. At the level of
the printed O-term the theorem is right. Correction: "with the changes
listed in D.5 and D.7, of which only the coefficient ... affects the
printed rate".

I5. Lines 2431-2433 against lean/ZetaGap/ZetaGap/FamilyTheorem.lean
(family_averaged_two_thirds). The article calls the one sorry "the main
theorem". The Lean statement is 2/3 - eps for every eps > 0 and q >=
Q_0(eps), for simple zeros only: no rate and no 5/6 clause. Since the
rate is now part of Theorem 1.1, the specification is a weaker
statement. (Declaration counts 163, 27, 1063 and the single sorry were
confirmed by grep; the build was not run.)

I6. Lines 3408-3409 against 2782-2785. D.1(v) quotes the B.6 envelope as
psi = min{L, 2/|r|, C_2/(w r^2)}; B.6 defines it with four branches
(||phi||_1 and the Gevrey branch).

I7. Lines 407-408 against 1290-1291, 1690-1691, 1491-1492 and 1657. The
introduction says the trace error is "O(1/T) by Lemma 4.1"; Lemma 4.1
and Proposition 5.1(a) state l/T of order (log q)^{-1-eps0}, and the
congruence term is twice described as "two powers of log q below the
trace error", which is true for l/T and off by one power for 1/T. Both
bounds are valid; the texts should name the same one.

I8. Lines 2150-2153. "The audit that preceded this version read every
statement against its proof, recomputed every printed constant, and
verified every external citation at its source." For the version
stamped 2.6-draft this cannot include Remark 3.6, added the same day.
A provenance statement; I cannot verify it and the history contradicts
it for the remark.

I9. Lines 1580 and 1703 against 337 and 1111-1113. The tail bound is
written with an implied constant depending on K and eps0; through
lambda(q) >= 1/2 it depends on C as well, as Theorem 1.1's own sentence
on implied constants says.

### MINOR

M1. Lines 4026-4027: the placeholder "@@BUILD@@" is printed in the PDF.
M2. Symbol clashes: C (bandwidth constant; Johns's large-sieve constant,
2233-2255), h (bump at 238, lattice spacing at 951, Connes's test
function at 1122), psi (envelope, Chebyshev function, digamma, window).
M3. Lines 4001-4002: "<= A (loglog q)^2 (log q)^{-(2+eps)}" should be
"<<" (log L is not at most loglog q).
M4. Lines 545-547: "with A + 1 in place of A at the bottom of the
range" is the upper end of the T-range for q at the bottom of the
modulus range; as worded it reads as the lower end.
M5. Lines 536-538: Sono's lower exponent 2 is called "the same lower
exponent as here"; here it is 2 + eps.
M6. Line 2553: "0.4775 l + 1.34" omits the factor (1 + 1/(q-2))^{1/2}
of the display above it; harmless once l >= 60.
M7. Lines 752-757: the pull-back decomposition is attributed to
Lemma 3.1, whose statement does not contain it (it is in the proof of
the source's Proposition 4.1).
M8. Lines 1751-1752: "1 - 2w/L <= b <= a <= 1" is cited to Lemma 3.4,
Step 1 and Section 4; b <= a is stated at neither (it is the source's
(2.14)) and is not needed.
M9. Lines 1462, 1533-1535, 3993-3995: "o(Tl) as soon as T/log q ->
infinity" compares a bound on the reduced-second-moment scale with
avg N without the division by a^2 L^2; on the scale of hat G the class
bound is O(1) for every T >= 1. True but misleading as a "gate".
M10. Lines 118-119: "O(1) to ||hat G_chi||^2" holds in family average,
not per character.
M11. Lines 2415-2418: the fit e^{2.88 - 1.53 sqrt beta} with R^2 =
0.9999 is not reproduced pointwise (the transform oscillates; at
beta = 50 the value is e^{-9.44} against e^{-7.94}); immaterial.
M12. Lines 457-462: the corollary's statement carries "requires
Q > q_0(eps0)" with a q_0 that the text elsewhere calls nominal.
M13. Lines 3692-3693: Table 3 lists Appendix C among the objects
inherited by the Montgomery-Taylor variant; Part I never uses it.

## The chain, link by link

| link | assumed | proved | consumed by | status |
|---|---|---|---|---|
| Setup (211-289) | q prime >= 5, T, l, lambda(q), L, X, I, I', D_0 (defined in Cor 3.5), w = 1, a, G_chi with the bilinear product | G_chi real symmetric; off-line pair gives 2m Re(vv^T) | everything | checked |
| Lemma 3.1 | zero multiset invariant under rho -> 1 - conj rho; phi real even | block structure of the near-window truncation | Lemma 3.2 Step 2 | checked against source v1 Prop 4.1 (proof read) |
| Lemma 3.2 Steps 1-3 | Sylvester, von Neumann | s_1 >= 4 tr A - 2N(I') - ||A||_F^2; s_1+s_2+p >= (1/2)(4 tr A - N(I') - ||A||_F^2) | assembly | proof re-derived line by line; correct, including equality case and off-line blocks |
| Lemma 3.2 Step 4 | ||E||_1 <= theta_0 per chi; avg ||G||_F^2 = O(Tl) | passage A -> G after averaging, cost O(theta_0 sqrt(Tl)) | assembly | correct; depends forward on (R1)-(R6), which do not use it |
| Lemma 3.3, App. A | h = e^{-1/t} | strip bound with C_rho = 2e^{9/2}/I_b, exponent 2/3 | Lemma 3.4, B.6 | A.1-A.2 re-derived; A.3 optimisation checked numerically on [1, 10^9] (max ratio 0.195) |
| Lemma 3.4 | 1 <= D_0 <= T/4, local density uniform in chi | ||E||_1 << C_rho^2 X^{1/2} L D_0 log(qT) e^{-(4/3) sqrt D_0} | Cor 3.5 | every step re-derived; correct; absolute constant not computed (G4) |
| Cor 3.5 | D_0 = (3 lambda/8)^2 (1+eps0/4)^2 l^2 | theta_0 = e^{-lambda eps0 l/8} times l^4 | assembly, A7 | correct; uniform for lambda >= 1/2 |
| Lemma 4.1 | explicit formula per chi; 0 <= S <= 1, int S = T + O(1) | avg tr = avg N (1 + O(1/T + q^{-1/2} T^{1/2})) | assembly | correct; lambda enters only through lambda <= 1 |
| Lemma 4.2 | q prime | three orthogonality identities | 4.1, 4.4, F, B.7 | correct |
| Lemma 4.3 | source v1 Prop 5.6 paragraph D, Remark 5.9, (5.12)-(5.13) | diagonal (T/pi) sum Lambda^2/n g(log n) + O(L^2 log L); J_T = 1/3 + O(1/L); m(lambda_1) - m(lambda) identity | assembly | checked against source; identity and both numbers recomputed |
| Lemma 4.4 | 2 <= X < q/2; weights of Prop 7.2 | classes m = +-n empty; classes mn = +-1 at most 4 pi b L(L+2) | assembly | correct; involution argument is HY26 (7.9)-(7.10), present in both versions |
| (R1), B.7 | Lemma 4.2, MV bilinear inequality, Chebyshev | O_1 <= 6.3 L^2 X/(q-2), O_2 < 2XL/(q-2) | assembly | re-derived; constants 6 and 1.987 recomputed |
| (R2), Lemma F, B.6, Prop 7.1 | X < q/2; envelope psi | bar B(tau) << l + log(2+|tau|/T); E_1, E_2 << L^3 l^2 Psi_0 log T | assembly | re-derived against source v1 Lemma 5.4; the log T (not l) transcription is right |
| (R3), Prop 7.3 | source v1 Prop 5.5; Stirling/Binet | archimedean square 2 pi b L int mu^2 + O(l^2 log L), q-uniform | assembly | checked; Binet bound 2.24 and -tau^{-2}/(48 pi) recomputed |
| (R5), Prop 7.2 | source (5.10) | per-pair weight (bL/pi)(1+O(1/q)) times inner bound | Lemma 4.4 | checked |
| (R6) | parity-resolved sums; source v1 Prop 5.7 | cross terms << l sqrt X/(q-2) | assembly | checked; classes n = +-1 empty under A5 |
| Assembly, Prop 5.1 | all of the above | avg s_1/avg N >= H(lambda(q)) - 6D_0/T - O(1/log q); distinct: half | Theorem 1.1 | rate derived independently and agrees |
| Cor 1.2 | Theorem 1.1 for q >= q_0 | aggregation, weighted and unweighted | - | correct |
| App. D (MT) | D.1-D.5, D.7 | variant with H*(lambda) | Theorem 1.1-MT | D.1(v), D.2, D.3, D.5, D.7 recomputed; correct |
| Part II | - | - | not used by Part I | dependence checked only; one false sentence about Part I's D_0 (E3) |

Uniformity (item 2). The only places where lambda -> 1 at the rate
C loglog q/log q is consumed are: X < q/2 (needs C >= 2 + eps0, equality
allowed, margin q/(2X) -> pi; rederived, and true for every q >= 13 with
lambda > 0); O_1/M and O_2/M, which need X/(qTl) -> 0 and get
(log q)^{-C-1}; the trace prime part and the cross terms, which need
only lambda <= 1; the taper terms O(1/L) with L = lambda l >= l/2; the
tail, with exponent lambda eps0 l/8. No estimate is used with a hidden
lambda-dependence. At C = 2 + eps0 exactly X is of order q, and nothing
in the proof of Theorem 1.1 needs more than X < q/2; the tight margin
is what E1 trips over.

Rate (item 3). 2/3 - H(1 - d) = (2/3) d + d^2 + d^3 + ... with
d = C loglog q/log q; buffer 4D_0/T from 2N(I') and 2D_0/T from the
return, 6D_0/T = (27/32) lambda^2 (1+eps0/4)^2 (l/log q)^2 (log
q)^{-eps0}; taper (b/a^2 - 1, J_T - 1/3, m(lambda_1) - m(lambda)) of
order 1/log q; trace 1/T; classes (log q)^{-3-eps0}; (R2)
(loglog q)^2 (log q)^{-2-eps0}; O_1, O_2 (log q)^{-C-1}; tail
super-polylogarithmic. This is the printed display (lines 388-399) and
agrees with lines 63-66, 97-99, 332-333, 447-448, 3608 and with
Proposition 5.1. For the distinct clause the total is half (3D_0/T).

## What was verified, recomputed, not reached

| item | how | result |
|---|---|---|
| I_b, C_rho, C_rho^2, rho' max, C_2, Psi_0(86) | mpmath quadrature | 7.02985840661e-3, 25609.94, 6.55869e8, 2.605407, 31.265, 17.02: agree |
| Table 2, A7 roots | scan + bisection | 313.0109, 147.5038, 70.5131 (with 6.56e8): agree |
| A7 roots, MT constant | same | 313.75, 147.88, 70.70: agree |
| A8 roots, both forms | same | 8.976, 9.198, 13.213; 9.156, 9.404, 13.241: agree |
| A2, A3, A4, A5 (X >= 2), MT L >= 6 roots | same | all agree with the round-up convention |
| lambda >= 8/9, lambda >= 1/2 thresholds | same | 45.44/57.24/81.92; 5.52/7.38/11.33: agree |
| H at the roots, 6D_0/T at the roots | direct | 0.65092, 0.62955, 0.56509; 0.03954, 0.00382, 6.8e-5: agree |
| H >= 0.5, 0.6044, 2/3 - 0.01 | same | all nine agree |
| buffer/leading crossover | same | 36.325 at eps0 = 0.5; none above 10^0.5 at eps0 = 1, 2: agree |
| congruence term below buffer and below 2/3 - H for q >= 10^5.5 | scan to 10^400 | true |
| max D_0/T | scan | 0.02567: agree |
| squares of thresholds | arithmetic | 626.02, 295.01, 141.03: agree |
| X < q/2 identity (B.4) | algebra + numeric | agree; holds from q = 13 |
| m(lambda_1) - m(lambda) at log q = 100; factor 31 | direct | 2.945e-3, 3.015e-3; 31.15: agree |
| proportional taper 1.5038 at eta = 0.2, lambda = 0.9 | discretised functional | 1.503804: agree |
| flat taper coefficient 0.6429136 | closed form (4/3)(2.5 c_a - 1.5 c_b) | 0.64291355: agree |
| MT: m*(1), H*(1), (H*)'(1), a and b limits, M_0, kappa_ramp, Xi_1, kappa_MT, crossing 0.32252, a(L=6), a(L=2.3745), 0.704570, 0.847935 | closed forms and quadrature | all agree |
| Lemma F(iv) constants, Binet bound, psi(1/4), 0.385, 0.148 | direct | agree |
| B.7 constants 2.08, 1.987 < 2, 6.3 | direct | agree |
| Gevrey optimisation inequality (A.3) | numeric on [1, 1e9] | holds, max ratio 0.195 |
| Lean declaration counts | grep | 163, 27 (HeightAxis), 1063 vendored, one sorry: agree |
| source v1: Prop 2.1, (2.8)-(2.18), Lemma 2.2, Props 4.1, 4.2, 4.4, Lemmas 5.1, 5.2, 5.4, Props 5.5-5.7, Thm 5.8, Remark 5.9, 6.1, sections 7.1, 7.3, Remark 7.2(iii) | read | imported statements say what is claimed; hypotheses met per character (see I3 for L >= 8) |
| AF26 v1/v2 renumbering table (lines 4078-4090), Remark 7.2 of v2 | read | agrees |
| HY26 v1 and v2: (7.9)-(7.10), quoted sentence, (4.8), (4.17), (5.12), (5.13), Selberg range; HY26b Lemmas 6.1-6.3 exist | read | agree |
| Connes, Sections III, VI, VIII, Appendix I | read | see below |
| repository checker scripts/check_consistency.py | run read-only | PASS, 0 failures |

Not verified: the proofs inside the source beyond the statements listed
(taken as read where the manuscript imports them verbatim); the theorem
numbers in Montgomery-Vaughan, Iwaniec-Kowalski and Rosser-Schoenfeld;
the Arb certificates; the Lean build; the repository experiments quoted
in the footnote of Section 1 (1.41088, 8e4 instances) and in A.1, A.3
(margin 16, the fit); every statement about the literature in the
Introduction and Section 2 other than those listed; Johns's paper;
Sections 9-10 and Appendix C (Part II), beyond their non-use by Part I.

Scripts (all in this directory, run with /usr/bin/python3; they read no
third-party file): scripts/thresholds.py, scripts/misc_checks.py,
scripts/more_checks.py, scripts/ramp_decay.py, scripts/a5_cT.py.
Third-party PDFs were converted with pdftotext into data-af, data-paper,
data-hy, data-connes and read as text; nothing from them was executed.
Nothing in the repository was modified.

## The change record (read after the first pass)

Every one of the 36 sites of the J1 section is consistent in the text as
it stands, and the numbers at sites 6, 7, 12, 13, 27, 30-34 reproduce.
Sites the record does not list and that still carry a property of the
old choice or of fixed lambda:

- line 1784, (R1): "since X/q -> 0 at lambda < 1" (see I2); the record's
  site 24 corrected B.7 but not the sentence of Section 6 that B.7
  quotes.
- lines 3979-3980 and 4017-4021: the constant-factor class and the
  statement of what moves with cT (E1). Site 35 rewrote gate (c) for
  T <= (log q)^A with C >= A but left the two sentences that are only
  true away from the margin C = 2 + eps0.
- lines 2311-2313 (E3) are older and were touched by fix F1 only for the
  figure 0.026.

No other leftover of the bandwidth 1 - 1/loglog q or of the rate
O(1/loglog q) exists in the file; the two remaining mentions (lines 313
and 1566) are labelled as history.

## Remark 3.6 (lines 1118-1158) against Connes, arXiv:math/9811068v1

| assertion | Connes | status |
|---|---|---|
| W acts on a quotient of a weighted L^2_delta, delta > 1 | III: H = L^2_delta(C_k)/Im(E), W induced by the regular representation V | correct |
| W(h) trace class for every Bruhat-Schwartz h | III Cor 2: "for any Schwartz function h in S(C_k)"; Appendix I defines S(G) as the Bruhat-Schwartz space | correct |
| trace = sum of hat h(chi~, rho), hat h = int h(g) chi~(g) |g|^rho d*g, over zeros 1/2 + rho, rho in iR | Cor 2 and (38) of Appendix I, verbatim | correct |
| each zero counted min{m_rho, n_delta}, n_delta the largest integer < (1+delta)/2 | Theorem 1: "the largest integer n < (1+delta)/2, n <= multiplicity" | correct |
| 1 < delta <= 3 gives n_delta = 1 | arithmetic (at delta = 3 the bound is strict) | correct |
| over Q the group is hat Z^x times R_{>0} | standard | correct |
| chi~ "the character of hat Z^x, extended trivially to R_{>0}, whose L-function is L(s, chi)" | Theorem 1: chi~ is the extension of chi in hat K equal to 1 on N | well defined, because chi is primitive, but only once a convention for L(chi~, s) is fixed; Section III does not define L. With the local factor (1 - omega(pi_p) p^{-s})^{-1} the restriction to hat Z^x is the character induced by conj chi, not chi. The remark's implicit wording avoids the trap; a parenthesis would remove it |
| h_F(kappa t) = conj(chi~(kappa)) F(-log t) is admissible | S(C_k) contains locally constant times C_c^infty | correct; f_k * f_k'^sharp is C_c^infty because the Gevrey flat-top is |
| Tr W(h_F) = sum of hat F(gamma) over distinct real gamma | hat h_F(chi', i gamma) = [int_K conj chi~ chi' d kappa] int F(-log t) t^{i gamma} dt/t = delta_{chi' = chi~} hat F(gamma), using vol(K) = 1 from Connes's normalisation (14) and t = e^{-u} | correct, signs included, with hat F(xi) = int F(u) e^{-iu xi} du |
| zeros of the completed and the finite L-function agree on the line | Gamma factor has no zero or pole on Re s = 1/2 | correct |
| hat(f_k * f_k'^sharp)(gamma) = hat phi(gamma - tau_k) hat phi(gamma - tau_k') for real gamma | hat phi real on R | correct |
| matrix of traces = sum u_gamma u_gamma^T, the on-line part of G_chi with m_rho replaced by 1 | follows | correct |
| differs from the explicit formula's zero side by (m_rho - 1) hat F and the off-line terms | arithmetic | correct |
| "the formal computation ... is independent of delta and does not give its value" | VIII: "cannot give in general" | overstated (E2) |
| "Lemma 3.2 uses no evaluation of it" | - | correct |
| "the number of distinct on-line zeros is bounded below through tr and ||.||_F^2 of the full form, both of which the explicit formula evaluates on the prime side" | Lemma 3.2 | inaccurate in four ways (I1): the lemma bounds the simple on-line zeros s_1 (distinct on-line zeros only a fortiori, line 800) and s_1 + s_2 + p; it is stated for the near-window truncation, not the full form; its right side contains N_chi(I'), which the explicit formula does not evaluate; and the trace and second moment are evaluated only in family average, the second as an upper bound. Smallest correction: "the number of simple on-line zeros in I' is bounded below through tr and ||.||_F^2 of the near-window truncation and the count N_chi(I'); after the tail passage of Section 5 these are quantities of the full form, which the explicit formula expresses on the prime side and Sections 4 and 6 evaluate in family average" |

Is anything stated that is not needed? The remark is not used anywhere:
no lemma, proposition or estimate refers to it, and deleting it changes
no proof. Within the remark, the general statement for all delta > 1
with n_delta is needed only to justify the restriction to delta <= 3,
and the sentence on Sections VI and VIII is independent of the
comparison with Lemma 3.2.
