# Assessment of the external review of Version 2.6-draft (7 December 2026)

Review: external-review/openai-report-v26.md (ChatGPT 6 Pro, retrieved
from the browser on 6 December 2026; md5
97c66f4da8f195a7a88148cc37987495). Memo:
external-review/openai-review-prompt-v26.md. Text reviewed:
external-review/v26-review/family-theorem-v2.6-draft.pdf (md5 5b025c31,
identical to latex/family-theorem.pdf), the text of
latex/family-theorem.tex at 8929af3; the diff given to the reviewer is
external-review/v26-review/family-theorem-2.5.1-to-2.6.diff.txt.

The review is AI-written. Every finding below was checked against the
text (line numbers of latex/family-theorem.tex, PDF page), every number
was recomputed (mpmath, 25-30 digits; scripts in the session
scratchpad, not kept), and every claim about another paper was checked
against that paper: Alpoge-Furman arXiv:2608.13637v2 (local copy),
Hua-Yang arXiv:2609.27808v1 (local copy), Connes arXiv:math/9811068 and
Xu arXiv:2611.34546v2 (downloaded, read with pdftotext, no code run),
Liu through external-review/liu-2611.00509-note-check.md, D'Souza
through dsouza-assessment/README.md and REVIEW-2.md, the author's two
later papers through their tex sources, and Sutherland's page
https://math.mit.edu/~drew/grh/ (fetched 7 December, stamped last
updated 27 November 2026). The repository modules named for Part II
(strip-theorem.md, part2-inertia-port.md, lean/ZetaGap/ZetaGap/PartII.lean)
were read, not built.

Verdict of the review: major revision of claims and presentation; the
bandwidth change, the rate and the admissibility conditions survive;
C >= 2 + eps_0 is the right endpoint condition for this setup; Remark 3.6
is substantially correct. The review's Section A recomputations (A7
roots 313.0109, 147.5038, 70.5131; MT roots 313.7545, 147.8773,
70.6995; A8 roots) agree with the recomputation made here; none of them
is repeated below.

Reading of the verdicts: ACCEPT means the change as proposed, adapted
to the article's notation; ACCEPT, OTHER FIX means the finding is right
and a different repair is given; REJECT gives the reason; FOR FREDRIK is
a decision of content or scope, with the options and no choice. No
proposed change touches the mirrored environments thmE, corbridge,
lemRT, lemOD or any theorem or lemma statement, except where flagged
(Finding 1, the statement of Corollary 1.2 is discussed and left
unchanged).

| No. | Class (review) | Verdict | Change |
|---|---|---|---|
| 1 | Imprecision: "exact roots"; q_0^2 vs 10^627 | ACCEPT, OTHER FIX | "largest roots, to two decimals" (3980); the squared-threshold sentence names the unrounded roots and says what the square of the rounded threshold would read (4007-4011); Corollary 1.2 unchanged |
| 2 | Error: A/9 <= 0.0327364 is rounded down | ACCEPT | A/9 = 5 sqrt 2/216 < 0.03273643 (3541); downstream 1.041536 and 1.048722 remain upper bounds (recomputed 1.0415355, 1.0487213) |
| 3 | Imprecision: rounded decimals as exact O(L^-2) coefficients | ACCEPT, OTHER FIX | coefficients written with ellipses as values of a function K(lambda), the remainder stated as the uniform O(1/L) the argument proves; closed form of K in Section 3 below |
| 4 | Imprecision: Haar measure, tail errors (Remark 3.6) | ACCEPT | one clause for d*g (1168); "up to the tail errors of Lemma 3.2, Step 4" (1201-1202) |
| 5 | Error: 0.6819 ceiling for "all bandwidth-one certificates" | ACCEPT, OTHER FIX | the class, the window condition abs(r'(1)) + int abs(r'') < 8.2 and the interval-arithmetic status of AF26 Section 7.2 named (3713-3719) |
| 6 | Error: "higher moments are unavailable unconditionally" | ACCEPT, OTHER FIX | restricted to the diagonal method of AF26 Section 5 and the range X^k <= T^(2-eps) (3717-3719); the Xu sentence not inserted here |
| 7 | Error: full principal-character correction "has no sign" | ACCEPT | the full correction is nonpositive (Phi^2 is the transform of g = phi^2 * phi^2 >= 0); the residual O_1 + O_2 has no sign (3082-3085) |
| 8 | Gap: B.6 and B.7 cite each other for the main-term lower bound | ACCEPT, OTHER FIX | B.6 states the lower bound from the nonnegative diagonal and the absolute bounds on the remaining pieces; B.7 compares with the archimedean part only (2996-2997, 3175-3177) |
| 9 | Error: eps_0 missing in the 3.0e-3 comparison | ACCEPT | eps_0 = 0.5, C = 2.5 named; values recomputed 2.945e-3, 3.015e-3, 3.164e-3 (1450-1452) |
| 10 | Error in explanatory prose: "excluding that is the theorem's conclusion" | ACCEPT, OTHER FIX | the sentence states what is not bounded (entries up to e^(L/4)) and that nothing excludes it per character (860-864) |
| 11 | Imprecision: "unique global minimiser over L^2"; b "simply replaced" | ACCEPT | minimiser unique on the slice, up to scaling off it (3708-3710); b = b_*(lambda) + O(1/L), 0 < b <= b_* <= 1, b >= 0.51 for L >= 6 (3819-3820) |
| 12 | Gap: Hua-Yang rate "after a check of uniformity" | ACCEPT, OTHER FIX | the sentence no longer asserts what the unmade check would give (619-623); confirmed against HY26b Lemma 2.5 and Section 9 |
| 13 | Gap: Theorem S stated under ZFS, text says it assumes P(lambda)-under-ZFS | FOR FREDRIK | three options in Section 13; the inconsistency between 2345-2358 and 2408-2412 is real |
| 14 | Error: "not all k <= Q" fails for delta >= 2 - lambda | ACCEPT | "below 1 for delta < 2 - lambda" (2361-2362) |
| 15 | Error: "adds on the line to CLLR's GRH-conditional simple" | ACCEPT, OTHER FIX | under GRH the zeros are on the line by hypothesis; the sentence says what differs (2363-2364) |
| 16 | Currency: ZFS now follows from the Lean proof of GRH | FOR FREDRIK | facts verified (Sutherland's theorem 3 gives ZFS for every lambda, delta, B); the author's two later papers already treat GRH as a theorem; options in Section 16 |
| 17 | Imprecision: Liu's GRH status | FOR FREDRIK | tied to 16; the paragraph is a dated report and is correct as such |
| 18 | Imprecision: the author's two later papers missing | FOR FREDRIK | constants and ranges verified against the tex sources; 19/27 is not transferred to the dyadic theorem |
| 19 | Imprecision: D'Souza missing | FOR FREDRIK | facts verified (dsouza-assessment); already an open box in PLAN.md and dsouza-assessment/README.md Section 8 |
| 20 | Imprecision: Xu missing | FOR FREDRIK | facts verified (Xu Theorems 1-2, Proposition 3) |
| -- | Statements that should remain | ACCEPT (no change) | agreed on all five |

## Findings 1-6

### 1. "Exact roots" and the squared threshold (p. 50; lines 3971-3980, 4002-4011; also 365-371, p. 6, and Corollary 1.2, line 465)

Recomputed with C_rho^2 = 6.56e8, D_0 = (3 lambda/8)^2 (1 + eps_0/4)^2 l^2
and A7 as printed in Table 1: the largest roots are log10 q =
313.01091, 147.50382, 70.51313, and their doubles 626.0218, 295.0076,
141.0263. So 10^313.01 lies below the root (the two-decimal value is
rounded down), and the text's parenthetical values are approximations,
not "exact largest roots" (line 3980). The squared thresholds 10^627,
10^296, 10^142 are the unrounded roots squared and rounded up, as the
text itself says (4009-4011); the square of the printed q_0(0.5) = 10^314
is 10^628. The review is right that the two sentences "requires
Q > q_0(eps_0)^2" (Corollary 1.2, line 465) and "Q > 10^627" (4008) are
not literally the same number. There is no logical fault: q_0 is defined
(3876) as a threshold beyond which every condition holds, so any
sufficient value may be used, and both 10^627 (from the unrounded root)
and 10^628 (from the rounded one) are sufficient. The repair is in the
prose of Appendix "Admissibility conditions and thresholds"; the
corollary's statement stays as it is.

Old (3980): "The exact largest roots are given in parentheses; the
quoted thresholds round them \emph{up}."

New: "The largest roots are given in parentheses to two decimals; the
quoted thresholds round them \emph{up}."

Old (4007-4011): "The unweighted raw-count form splits at $\sqrt Q$ and
therefore needs the square, $Q > q_0(\varepsilon_0)^2$: $Q > 10^{627}$,
$10^{296}$, $10^{142}$. These are the squares of the exact roots
$10^{626.02}$, $10^{295.01}$, $10^{141.03}$, again rounded up, which is
why the first is not twice the rounded exponent above."

New: "The unweighted raw-count form splits at $\sqrt Q$ and therefore
needs the square of a threshold. With the unrounded roots of Table~2
this is $Q > 10^{627}$, $10^{296}$, $10^{142}$ (the squares
$10^{626.02}$, $10^{295.01}$, $10^{141.03}$, rounded up); the square of
the rounded $10^{314}$ would read $10^{628}$."

The review's first proposed text ("Let r_0 denote the unrounded nominal
root ...") introduces a symbol used once; not taken.

### 2. A/9 <= 0.0327364 (p. 44; line 3541)

At lambda = 1, L = 6 (the maximum of A = 5 sqrt 2 lambda/(4L) under D.3's
hypotheses), A/9 = 5 sqrt 2/216 = 0.032736425054..., so the printed bound
is rounded down by 2.5e-8. The review is right. Recomputed with the
exact value and both endpoints of the I_b enclosure: kappa_ramp =
1.0415354560 (printed bound 1.041536 holds), Xi_1 = 6.8993e-3 (printed
6.90e-3 holds), kappa_MT = 1.0487213024 (printed 1.048722 and 1.05
hold). Nothing downstream moves.

Old (3541): "Summing the geometric series at $A/9 \le 0.0327364$,"

New: "Summing the geometric series at $A/9 \le 5\sqrt2/216 <
0.03273643$ ($\lambda = 1$, $L = 6$),"

The weaker "A/9 <= 0.0328" of D.2 (line 3513) is correct and stays.

### 3. The 1/L coefficients of D.5 (pp. 45-46; lines 3646-3667)

The text writes m_lambda(phi_MT^2 rescaled) = m*(lambda) + 0.704570/L +
O(L^-2) at lambda = 1, "+0.847935/L" at lambda = 0.9 and "4/3 +
0.6429136/L" for the flat profile, and then argues (3657-3664) that
"these expansions hold uniformly for lambda in [1/2, 1]" from the fact
that the ramp changes v on two intervals of length 1/L. Two points of
the review are right. (i) A truncated decimal is not the coefficient of
an equality with an O(L^-2) remainder; the article's own convention
elsewhere is an ellipsis (1.1564752..., 0.6725007037...). (ii) The
support-size argument gives a uniform O(1/L), not a uniform O(L^-2)
remainder with a continuous coefficient; the theorem needs only the
O(1/L).

The coefficient has a closed form, derived here and not in the review's
words. Write v_L = psi* rho_B(L(1/2 - abs s))^2 = psi* + delta with psi*
= cos(sqrt 2 lambda s), and N(v) = int v^2 + lambda^2 iint abs(s-s') v v,
D(v) = lambda (int v)^2. Because G = v + lambda^2 int abs(s-s') v is
constant at psi* (D.5), the first variation of N/D at psi* vanishes:
dN = 2 G(0) int delta and dD = 2 lambda int psi* int delta cancel in
N/D. Hence m_lambda(v_L) - m*(lambda) = int delta^2 / D(psi*) +
O(L^-2) = lambda cot^2(lambda/sqrt 2) J / L + O(L^-2), with J = int_0^1
(1 - rho_B(y)^2)^2 dy, since delta^2 = psi*^2 (rho_B^2 - 1)^2 and psi*
= cos theta + O(1/L) on the ramps, D(psi*) = 2 sin^2 theta / lambda. This is
the review's K_MT(lambda). Recomputed (mpmath, 20 digits): J =
0.5144684672, K_MT(1) = 0.7045697984, K_MT(0.9) = 0.8479355284, in
agreement with the text's 0.704570 and 0.847935 (the latter a
truncation; rounded it is 0.847936) and with the review's values. For
the flat profile v = 1 is not stationary, so its coefficient has a
first-order part and no such closed form is offered; its printed
0.6429136 was not recomputed here.

Proposed replacement (3646-3650), keeping the display frozen and
changing the prose only:

Old: "The ramp costs $O(1/L)$ here exactly as it does for the flat
profile: $m_\lambda(\varphi_{\mathrm{MT}}^2$ rescaled$) = m^*(\lambda) +
0.704570/L + O(L^{-2})$ at $\lambda = 1$, and $+0.847935/L$ at
$\lambda = 0.9$, against $4/3 + 0.6429136/L$ for the flat
profile."

New: "The ramp costs $O(1/L)$ here exactly as it does for the flat
profile: $m_\lambda(\varphi_{\mathrm{MT}}^2$ rescaled$) = m^*(\lambda) +
K(\lambda)/L + O(L^{-2})$ for each fixed $\lambda$, with
$K(\lambda) = \lambda\cot^2(\lambda/\sqrt2)\int_0^1(1-\varrho_B(y)^2)^2\,dy$,
$K(1) = 0.704570\ldots$ and $K(0.9) = 0.847935\ldots$, against
$4/3 + 0.6429136\ldots/L$ for the flat profile."

And (3657-3658):

Old: "These expansions hold uniformly for $\lambda \in [1/2, 1]$, with a
coefficient of $1/L$ continuous in $\lambda$: the functional"

New: "The $O(1/L)$ holds uniformly for $\lambda \in [1/2, 1]$: the
functional"

If the closed form is not wanted, the first replacement without the
clause "with $K(\lambda) = \ldots$" is enough; the ellipses alone
repair (i). The footnote (3650-3656) about mt_window_constants.py stays.

### 4. Remark 3.6, the measure and the tail errors (p. 16; lines 1162-1206)

Checked against Connes, Section III: Theorem 1 (p. 13 of the arXiv
text) gives the spectrum of D_chi as the imaginary parts of the
critical zeros of L(chi-tilde, s), each with multiplicity "the largest
integer n < (1+delta)/2, n <= multiplicity"; Corollary 2 gives Trace
W(h) = sum of h-hat(chi-tilde, rho) with h-hat(chi-tilde, rho) = int
h(u) chi-tilde(u) abs(u)^rho d*u, over Schwartz h on C_k. Section VIII
(p. 57) says the formal trace computation of Section VI is independent
of delta and "cannot give in general the expected value of the trace of
theorem 1". The remark's hypotheses (delta > 1; 1 < delta <= 3 giving
n_delta = 1; the conjugate of chi-tilde in eta_F, which isolates one
L-function by orthogonality over Z-hat^times; distinct real gamma) are
as in the source. Connes normalizes d*g on C_k by int_{abs g in [1,
Lambda]} d*g ~ log Lambda (his (10), p. 60), which over Q is d kappa
dt/t with int_{Z-hat^times} d kappa = 1; the display Tr W(eta_F) = sum
F-hat(gamma) holds with that normalization and with no other, so the
review's clause is a necessary precision. The second point is also
right: tr and the Frobenius norm of the near-window truncation differ
from those of the full form by the tail errors of Lemma 3.2, Step 4,
O(theta_0 sqrt(Tl) + theta_0^2); "are those of the full form" overstates.

Old (1168): "$\widehat\eta(\tilde\chi,\rho) =
\int\eta(g)\tilde\chi(g)|g|^{\rho}\,d^*g$"

New: "$\widehat\eta(\tilde\chi,\rho) =
\int\eta(g)\tilde\chi(g)|g|^{\rho}\,d^*g$, with $d^*g$ the Haar measure
normalized as in \cite{Connes99}, over $\mathbb Q$ the measure $d\kappa\,dt/t$
with $\int_{\hat{\mathbb Z}^\times}d\kappa = 1$,"

Old (1200-1202): "bounded below through $N_\chi(I')$ and through $\tr$
and $\Frob{\cdot}^2$ of the near-window truncation, which after the
tail passage of Section~\ref{sec:assembly} are those of the full form."

New: "bounded below through $N_\chi(I')$ and through $\tr$ and
$\Frob{\cdot}^2$ of the near-window truncation, which differ from those
of the full form by the tail errors of Step~4 of its proof."

### 5. The 0.6819 ceiling (p. 46; lines 3713-3719)

AF26 Section 7.2 ("The bandwidth-one ceiling", pp. 13-14 of v2) defines
a bandwidth-one certificate as a function p of a configuration that
depends on it only through the first two trace moments against test
functions of Fourier support in [-1, 1] and the on-line/off-line
partition, and satisfies p <= N_0^s/N configuration by configuration.
For such p and a window r the Lean theorem ceiling_law256 gives c_0 +
int_0^1 r(x) x dx <= p + 0.824 abs(r(1)) + 2.55e-6 (abs(r'(1)) +
int_0^1 abs(r'')) under hvalid and EnclOK; p_0 <= 0.6818287; the
resulting bound is below 0.6819 "for both windows (2.6) and for any
window with abs(r'(1)) + int abs(r'') < 8.2"; and at tag v1.0 "the
enclosures EnclOK are certified by interval arithmetic and are not
checked by the Lean kernel". AF26's own introduction (p. 2) says "the
ceiling over the broader class of all bandwidth-one certificates is
approximately 0.682; see Section 7.2", so the article's sentence
paraphrases the source's informal statement. The review is right that
the proved statement carries a window condition and a numerical
hypothesis, and the repository rule (AF26 at proof level) asks for
them. Whether the article's own windows satisfy abs(r'(1)) + int
abs(r'') < 8.2 is not checked in the text; the sentence below does not
need it. The arithmetic 0.6819 - 2/3 = 0.0152, 0.6725 - 2/3 = 0.0058,
0.6819 - 0.6725 = 0.0094 is right.

Old (3713-3717): "The ceiling over the wider class of all bandwidth-one
certificates is $\le 0.6819$ \cite[\S7.2]{AF26}, so the variant closes
$0.0058$ of the $0.0152$ that separates Theorem~1.1's $2/3$ from that
ceiling. The remaining $0.0094$ is not a window question but a moment
question, and"

New: "For certificates of the bandwidth-one class of
\cite[\S7.2]{AF26}, with windows $r$ satisfying its condition
$|r'(1)| + \int_0^1|r''| < 8.2$, that source gives the ceiling $0.6819$,
resting on form-factor enclosures certified by interval arithmetic and
not by the Lean kernel; the variant closes $0.0058$ of the $0.0152$
between Theorem~1.1's $2/3$ and that ceiling. Within that class the
remaining $0.0094$ is not a window question but a moment question, and"

(The sentence continues into Finding 6.) The review's warning that the
enclosure hypothesis "must not be silently replaced by the manuscript's
unrelated Arb certificates" describes nothing the text does; no change.

### 6. "The higher moments are unavailable unconditionally in this range" (p. 46; lines 3717-3719)

AF26 Section 7.2(e): the diagonal evaluation of tr G^k "is available
exactly in the Rudnick-Sarnak range X^k <= T^(2-eps); at X ~ T this
allows only k = 1. Thus, unconditionally, higher moments add nothing."
The source's conclusion is itself a statement about its diagonal
method; the article's sentence drops the method and keeps the
universal form. The review is right about the scope. Its appeal to Xu
is not a counterexample in this range: Xu's moments (mixed moments of
zeta'(rho) M(rho) J(1-rho) and fourth moments of short polynomials, for
zeta as T -> infinity, under RH) are not trace moments of the Gram
matrix at bandwidth near one; the Xu sentence belongs to Finding 20,
not here.

Old (3717-3719): "and by \cite[\S7.2(e)]{AF26} the higher moments are
unavailable unconditionally in this range."

New: "and the diagonal method of \cite[\S5]{AF26} evaluates the $k$-th
trace moment only for $X^k \le T^{2-\varepsilon}$, which at bandwidth
near one leaves $k \le 2$ \cite[\S7.2(e)]{AF26}."

## Findings 7-12

### 7. The sign of the principal-character correction (p. 39; lines 3075-3085)

B.7 defines the full-sum correction as -(q-2)^{-1} times the bilinear
moment of P_0(tau) = -(1/pi) sum_{n <= X, (n,q)=1} a_n cos(tau y_n) and
says (3082-3085): "On the slice tau = tau' the correction is
-(q-2)^{-1} P_0(tau)^2 <= 0 ... Against Phi(tau - tau')^2 over I x I it
has no sign, and must be estimated." Here Phi is the transform of
phi^2 (line 2135 bounds it by norm((phi^2)')_1/abs x; int Phi^2 = 2 pi b L
with b = L^{-1} int phi^4 is Plancherel for that transform), phi is
real and even, and g = phi^2 star phi^2 >= 0 is the autocorrelation of
Lemma 4.3. Hence Phi(tau - tau')^2 = g-hat(tau - tau') is a
positive-definite kernel, iint_{I x I} P_0(tau) P_0(tau') Phi(tau -
tau')^2 = (2 pi)^{-1} int g(u) abs(int_I P_0(tau) e^{-i tau u} d tau)^2
du >= 0, and the full correction is nonpositive. The review is right.
What has no sign is the residual O_1 + O_2 after the diagonal D has
been merged into Lemma 4.3's exact coefficient 1 (3079-3082), and that
is what the absolute bounds that follow estimate. The estimates are
unchanged.

Old (3082-3085): "On the slice $\tau = \tau'$ the correction is
$-(q-2)^{-1}P_0(\tau)^2 \le 0$ and may simply be dropped for upper
bounds (Lemma~F, Step~4). Against $\Phi(\tau-\tau')^2$ over
$I \times I$ it has no sign, and must be estimated."

New: "On the slice $\tau = \tau'$ the correction is
$-(q-2)^{-1}P_0(\tau)^2 \le 0$ and may simply be dropped for upper
bounds (Lemma~F, Step~4); against $\Phi(\tau-\tau')^2$ over
$I \times I$ it is nonpositive as well, since $\Phi^2 = \widehat g$
with $g = \varphi^2 \star \varphi^2 \ge 0$. The residual
$\mathcal O_1 + \mathcal O_2$ that remains once $D$ is merged into
Lemma~\ref{lem:diag}'s coefficient has no sign, and is estimated in
absolute value."

### 8. The main-term comparison (pp. 38, 40; lines 2996-2997 and 3172-3177)

B.6 (2996-2997): "The main-term lower bound, which asserts no
prime-part cancellation in M-bar, is the main-term comparison of B.7."
B.7 (3175-3177): "On that scale the main term is M-bar ~ (b/2 pi) L T
l^2 (B.6: L^2 M-bar ~ (b/2 pi) L^3 T l^2)." Each points to the other
for the lower bound; the review is right that neither proves it. The
ingredients are all in the text: B.6 computes the archimedean part of
L^2 M-bar as (b/2 pi) L^3 T l^2 (1 + o(1)) (2991-2992); the prime part
of M-bar is the diagonal of Lemma 4.3, (T/pi) sum Lambda(n)^2 n^{-1}
g(log n) >= 0 since g >= 0; the congruence classes of Lemma 4.4 are
O(L^2) and the sums O_1, O_2 of B.7 are O(L^2 X/(q-2)), both
o(L T l^2); and the averaged archimedean-prime cross term is the
family trace's prime part, O(l sqrt X/(q-2)) by Lemma 4.1, Step 3.
Hence L^2 M-bar >= (b/2 pi) L^3 T l^2 (1 - o(1)), and B.7 need only
compare with the archimedean part. The repair below should be read by
whoever applies it against Lemma 4.1, Step 3 for the cross term; the
diagonal sign and the two absolute bounds need no further check.

Old (2996-2997): "The main-term \emph{lower} bound, which asserts no
prime-part cancellation in $\bar M$, is the main-term comparison of
B.7."

New: "The main term is at least its archimedean part up to $1 - o(1)$:
the prime part of $\bar M$ is the diagonal of Lemma~\ref{lem:diag},
which is nonnegative since $g \ge 0$, together with the congruence
classes of Lemma~\ref{lem:offdiag}, the sums $\mathcal O_1$,
$\mathcal O_2$ of B.7 and the archimedean--prime cross term of
Lemma~\ref{lem:trace}, Step~3, all $o(LTl^2)$ in absolute value."

Old (3175-3177): "On that scale the main term is $\bar M \asymp
(b/2\pi)LTl^2$ (B.6: $L^2\bar M \asymp (b/2\pi)L^3Tl^2$)."

New: "On that scale the archimedean part of the main term is
$(b/2\pi)LTl^2(1+o(1))$, and $\bar M$ is at least this up to
$1 - o(1)$ (B.6)."

Lines 1536 and 1804 state M-bar ~ (b/2 pi) L T l^2 with the citation of
AF26 Prop. 5.5 and paragraph D of Prop. 5.6; they are consistent with
the repaired B.6 and need no change.

### 9. The 3.0e-3 comparison (p. 19; lines 1450-1452)

With lambda_1 = L/(l + 2 log 2 - 1), the identity of 1445-1449 and
log q = 100, C = 2 + eps_0: m(lambda_1) - m(lambda) = 2.94519e-3 at
eps_0 = 0.5, 3.01510e-3 at eps_0 = 1, 3.16360e-3 at eps_0 = 2 (the
identity and the direct difference agree to 25 digits). The printed
"less than 3.0e-3 at log q = 100" holds only at eps_0 = 0.5, which the
sentence does not say; Proposition 7.3(c) (2118-2119) does say eps_0 =
0.5, C = 2.5, and its "factor ~ 31" is recomputed as 31.15. The review
is right.

Old (1450-1452): "so writing $m(\lambda)$ overstates $H = 2 - m$ by
less than $3.0\cdot10^{-3}$ at $\log q = 100$ ($3.1\cdot10^{-3}$ at
$\varepsilon_0 = 1$), at $C = 2 + \varepsilon_0$."

New: "so writing $m(\lambda)$ overstates $H = 2 - m$ by less than
$3.0\cdot10^{-3}$ at $\log q = 100$, $\varepsilon_0 = 0.5$ and
$C = 2.5$, and by less than $3.1\cdot10^{-3}$ at $\varepsilon_0 = 1$,
$C = 3$ ($3.2\cdot10^{-3}$ at $\varepsilon_0 = 2$, $C = 4$)."

### 10. "Excluding that is the theorem's conclusion" (p. 12; lines 860-864)

Theorem 1.1 bounds a family proportion; it excludes no individual
off-line zero, so the sentence is false as written. The quantitative
half is an upper bound: for gamma = x + iy with abs y <= 1/2 and the
window of Section 1, abs(phi-hat(gamma - tau_k)) <= int phi e^{abs y
L/2} <= L e^{L/4}, and e^{L/4} = X^{1/4} = (qT/2 pi)^{lambda/4}, a power
of q. That an off-line zero does make the norm large is not shown
(cancellation among zeros is not excluded), so "would make" is also
too strong; the review's second remark is right. The argument that
follows (Cauchy-Schwarz after averaging) does not use the sentence.

Old (860-864): "No per-character bound on $\Frob{\Ghat_\chi}$ beyond
this is available. A single character with an off-line zero high in
the strip inside $I'$ would make $\Frob{\Ghat_\chi}$ a power of $q$,
and excluding that is the theorem's conclusion, not its hypothesis. The
factor is therefore controlled in family average only."

New: "No per-character bound on $\Frob{\Ghat_\chi}$ beyond this is
available: an off-line zero with height in $I'$ and real part near $1$
contributes entries of size up to $\e^{L/4}$, a power of $q$, and
nothing here excludes it for an individual character. The factor is
therefore controlled in family average only."

### 11. Two MT normalization statements (pp. 46, 48; lines 3701-3710 and 3812-3820)

(i) The remark says the quadratic part of m_lambda is positive
definite "on the slice int psi = 1" and concludes that psi* = cos(sqrt 2
lambda s) is "the unique global minimiser over L^2". The functional is
homogeneous of degree zero, so no minimiser over L^2 is unique; on the
slice the minimiser is psi*/int psi*, and int psi* = sqrt 2 sin(theta)/lambda
is not 1 (0.9187 at lambda = 1). The review is right.

(ii) D.7 says b -> (1/2)(1 + sin(sqrt 2 lambda)/(sqrt 2 lambda)) "so the
interval [1 - 2w/L, 1] of b is simply replaced by this value". At
finite L, b = L^{-1} int phi_MT^4 = int c^2 rho^4 < int (psi*)^2, the ramp
lowering phi^4 on two intervals of length 1/L; so b is below its limit
by at most 2/L. Recomputed limits b_*(1) = 0.84922800, b_*(0.9) =
0.87552257, b_*(0.5) = 0.95936268, increasing as lambda decreases; for
L >= 6 and lambda <= 1 therefore b >= b_*(1) - 1/3 = 0.5159 > 0.51. The
review is right; its bounds 0 < b <= b_*(lambda) <= 1 check.

Old (3707-3710): "The functional is therefore coercive and strictly
convex, so $\psi^*_\lambda = \cos(\sqrt2\,\lambda s)$ is the
\emph{unique global} minimiser over $L^2$, every admissibility
constraint being inactive there."

New: "The functional is therefore coercive and strictly convex on the
slice, so $\psi^*_\lambda/\int\psi^*_\lambda$ is its unique minimiser
there and $\psi^*_\lambda = \cos(\sqrt2\,\lambda s)$ minimises
$m_\lambda$ over $L^2$ uniquely up to a nonzero scalar, every
admissibility constraint being inactive there."

Old (3819-3820): "so the interval $[1-2w/L, 1]$ of $b$ is simply
replaced by this value. The limit is independent of $L$, $q$ and $\chi$,
and"

New: "so $b = b_*(\lambda) + O(1/L)$ with $b_*(\lambda) :=
\frac12\bigl(1 + \sin(\sqrt2\lambda)/(\sqrt2\lambda)\bigr)$, and
$0 < b \le b_*(\lambda) \le 1$, since the ramp only lowers
$\varphi_{\mathrm{MT}}^4$, on two intervals of length $1/L$; for
$L \ge 6$ and $\lambda \le 1$, $b \ge b_*(1) - 1/3 > 0.51$. The limit
is independent of $L$, $q$ and $\chi$, and"

### 12. The Hua-Yang rate (pp. 9-10; lines 619-623)

HY26b (arXiv:2609.27808v1) proves Theorem 2.2 by fixing s and
0 < lambda < lambda_bw, letting q -> infinity, "and only then" letting
lambda increase to lambda_bw; "For each prescribed tail exponent B, the
buffer constant K = K(B, lambda, s) is fixed before q -> infinity. No
finite-q argument takes the limiting bandwidth" (after Lemma 2.5, p.
5), and Section 9 (p. 29): "no estimate proved for fixed lambda < 1 is
used at the endpoint ... Continuity of (2) proves Theorem 2.2." The
article's sentence says the check is not made and then asserts what
the estimates give once it is made; that is a claim about unperformed
mathematics, and the review is right to call it a gap. The surrounding
facts (no rate displayed in either paper; every other error term
quantified) are as in the source.

Old (619-623): "Neither paper displays a rate at the
Montgomery--Taylor constant; \cite{HY26b} quantifies every error term
except the passage to the limiting bandwidth, and after a check of
uniformity in $\lambda$, which it does not make, its estimates give
$0.6725\ldots - O(\log\log q/\log q)$ at $T = (\log q)^{2+\varepsilon}$."

New: "Neither paper displays a rate at the Montgomery--Taylor constant.
\cite{HY26b} quantifies every error term for fixed $\lambda < 1$ and
lets $\lambda \to 1$ only after $q \to \infty$ (its Lemma~2.5 and
Section~9); whether its estimates give $0.6725\ldots - O(\log\log
q/\log q)$ at $T = (\log q)^{2+\varepsilon}$ depends on their uniformity
in $\lambda$, which is not examined there."

The review's proposed sentence ("that rate is not stated there") says
less; the version above keeps the information that the one missing step
is the uniformity.

## Findings 13-16: Part II and the Lean proof of GRH (FOR FREDRIK)

### What the text says (pp. 27-31)

- Theorem S (lines 2345-2358, p. 30) is stated with the hypothesis
  "Assume ZFS(lambda, delta, B), and let the dyadic prime weight be the
  Gevrey-2 ramp" and concludes avg N_0^s >= (H_2(lambda) - o(1)) avg N
  in the CLLR family; its label is "Theorem S; modular".
- The paragraph "Imports from Part I" (2369-2412, p. 31) says that the
  (R1)-(R6) reduction is not imported, that "what plays their role at
  lambda in (1, 2) is instead the named prime-side hypothesis
  P(lambda)", that "it is P(lambda) that ZFS is invoked to discharge",
  and (2409-2412) "Theorem S therefore assumes P(lambda)-under-ZFS at
  bandwidth lambda".
- "Proof architecture" (2414-2444) sketches the discharge: trace and
  Delta-pieces unconditional (CIS), hybrid-large-sieve blocks for
  k >= Q^(lambda-1+delta) unconditional, ZFS entering the small blocks
  through abs(A - pole) << X^(1/lambda - 1/2) polylog, the k = 1 pole
  pair by CLLR's residue identity with CLLR's Lemma 5 replaced by ZFS at
  conductor 1. The footnote names strip-theorem.md for "the full
  module-by-module account".
- Section 7 (2162-2169, p. 27): "Part II is separately conditional ...
  Theorem S assumes ZFS, and its prime side is the named hypothesis
  P(lambda) ... The prime-side hypothesis P(lambda) of Section 9 remains
  open".
- Section 9 (2256-2274, p. 29): the conditional statement "proved in the
  repository note part2-inertia-port.md assumes a single named
  prime-side hypothesis P(lambda)"; "The strip-conditional theorem
  (Section 10) is the sharpest formulation obtained by the present
  argument."
- Introduction (186-189, p. 2): "A zero-free strip beta > 1/lambda for
  conductors up to Q^(lambda-1+delta) at polylogarithmic height yields
  the proportion H_2(lambda)", unqualified; abstract (82-85): "A
  conditional counterpart ... is stated under a zero-free-strip
  hypothesis".

The review's Finding 13 is right that these are not aligned: the
theorem's hypothesis is ZFS, the text says the theorem "assumes
P(lambda)-under-ZFS", and the article contains no proof of ZFS =>
P(lambda), only a sketch and a pointer. The phrase "assumes
P(lambda)-under-ZFS" can be read as "assumes P(lambda), which ZFS
discharges" (then the theorem is under ZFS and the discharge is
elsewhere) or as "assumes the implication" (then the theorem is under
ZFS and P(lambda) both). A reader cannot tell which.

### What the repository modules contain (read, not built)

- strip-theorem.md (Version 0.5, 14 August 2026): Theorem S as in the
  article; Section 2 the module-by-module architecture with a status
  per module; Section 3 the "honest three-valued ledger" (zero side
  PROVED/WRITTEN; (P-tr), Delta_0, Delta_2, H5 rows PROVED; exponent
  count and ZFS-pointwise chain VERIFIED-IN-OUTLINE; SS_1 assembly and
  pole matching WRITTEN, round-5 confirmed), followed by "Theorem S
  stands as a modular conditional theorem AT ARCHITECTURE LEVEL; before
  circulation the two non-written rows must become written proofs";
  Section 4 Lemma P (pole content under ZFS at k = 1, with (P2'), the
  Lemma 5' repair, "its evaluation is ZFS-conditional"); Section 5 the
  block assembly with constants; Sections 6-7a five AI referee rounds
  of 14 August, ending "ZERO open rows remain in the module ledger".
  Its remark (i) on the hypothesis contains the same "not all k <= Q"
  and the same "CLLR obtain 11/12 simple from full GRH; Theorem S
  obtains 11/12 simple and on-line" sentences as the article (Findings
  14 and 15).
- part2-inertia-port.md (Version 0.2, 13 August 2026): the zero side
  under the named hypothesis P(lambda) = (P-tr) + (P-mom); its Remark
  (i): "P(lambda) is a theorem of CLLR on GRH for the low-lying window
  (their Theorem 2 + Lemma 2); the height-T version is the same
  Section 3 computation with the extra p^(-i tau)-twist carried
  through"; its status ledger: (P-tr) unconditional in skeleton,
  (P-mom) saturation main term ZFS-conditional via Lemma 5'/(P2'),
  blocks d >= sqrt X unconditional.
- lean/ZetaGap/ZetaGap/PartII.lean, lines 260-263: certificate_one and
  certificate_two are the two norm_num facts 1 - 1/3 = 2/3 and
  1 - 1/12 = 11/12, as the article's footnote says ("the endpoint
  values of H_2 are Lean-checked"). Nothing of the prime side is
  formalized.

So: the implication ZFS => P(lambda) exists as an August write-up at
"architecture level", checked by AI referee rounds, by no human, and
not reproduced in the article. The review says it did not establish
that the modules fail; neither did this reading, which did not audit
them.

### What the Lean proof supplies (Finding 16)

Sutherland's page (fetched 7 December; "last updated 2026-11-27 17:27
UTC"; announced at alpo.ge/remark.pdf on 20 November 2026) lists five
theorems of the submission's Main.lean, among them
LFunction_ne_zero_of_half_lt_re: for every N, every Dirichlet character
chi mod N and every s with 1/2 < Re s, (chi != 1 or s != 1) implies
LFunction chi s != 0, and LFunction_eq_zero_re (zeros in the strip have
real part 1/2, all characters, all moduli); checkers listed: lake
comparator, leanchecker and leanchecker-paranoid, nanoda, con-leche and
con-ron (master builds), lean4lean; axioms the three standard ones. The
theorem covers conductor 1 (zeta, through chi = 1 mod 1). Hence for
every lambda in (1, 2), every delta > 0 and every B, ZFS(lambda, delta,
B) is a consequence: beta > 1/lambda > 1/2 is excluded for every
conductor and every height. The review's factual claim is confirmed.
The repository's own record (external-review/rh-grh-two-claims-status-
2026-11-21.md) and the author's later papers agree: the short paper
(after-grh/paper/grh-family-simple-zeros.tex, lines 133-143) states
that GRH(q) "holds for every q by a theorem of a Lean 4 development
released on 20 November 2026 [LeanRelease], whose proof has been
accepted by several independent proof checkers [Sutherland]", and
paper 1 (after-grh/paper1/cgg-family.tex, Corollary 1.2) states "The
conclusion of Theorem 1.1 holds without hypothesis" by the same
citation. The 2.6-draft, dated 21 November, does not mention the Lean
proof anywhere (grep for Sutherland, Lean release, 20 November: no
hit). Whatever is decided, the three papers of the same author should
describe the status of GRH in the same words.

### Consequence for Part II once ZFS is granted

With ZFS supplied, Theorem S reads: in the CLLR family at height
(log Q)^(2+eps_0), at least 11/12 - o(1) of the zeros are simple and on
the line. "On the line" is then no addition (Finding 15). The constant
11/12 is CLLR's Theorem 1 under GRH for their low-lying weights (paper 1
cites it so at line 242); the polylogarithmic-height version is, by
part2-inertia-port.md Remark (i), "the same Section 3 computation with
the extra twist", that is the repository's P(lambda), not a statement
printed in CLLR. Xu's Proposition 3 (under GRH, CLLR setting) gives
0.93508798998, and Johns 0.9322 without hypothesis in his weighted
family. So after GRH the content of Part II is a route (inertia instead
of positivity; a thin strip instead of GRH) to a constant that GRH plus
the CLLR computation reaches directly, in a family where larger
constants are known. PLAN.md already carries the box "Cut Part II out
into its own note".

### The options (no choice made here)

(A) Keep Part II, align the words. Theorem S stays under ZFS; the
    text says in one place that the implication ZFS => P(lambda) is the
    repository's August write-up (strip-theorem.md Sections 2, 4, 5),
    verified in outline by AI referee rounds and by no human, and not
    reproduced in the article; "assumes P(lambda)-under-ZFS" (2410),
    "remains open" (2168) and "separately conditional" (2162) are
    rewritten accordingly; a dated note records that ZFS now follows
    from the Lean theorem LFunction_ne_zero_of_half_lt_re, with the
    same citations as the short paper. The review's table of twelve
    passages (its Finding 16) is a usable checklist for this option;
    its proposed wordings are serviceable but each needs the math-prose
    pass (they narrate status). Cost: the unconditional 11/12 claim then
    rests on an unaudited repository module, which the text must say.

(B) Restate Theorem S under P(lambda) (the hypothesis the article's
    zero side actually consumes), move the ZFS => P(lambda) route to a
    remark that cites strip-theorem.md, and add that P(lambda) is
    CLLR's computation under GRH, now a theorem, at the article's height
    after the twist that part2-inertia-port.md Remark (i) describes
    (which the article then owes, or cites as unverified). This changes
    a theorem statement; thmE/corbridge/lemRT/lemOD are not involved
    (Theorem S has no mirror in review-package.tex, to be confirmed by
    the checker).

(C) Cut Part II to a remark (the PLAN.md box): one paragraph in Section
    9 stating the closed form H_2, the modular theorem's existence in
    the repository, and that its hypothesis is now a theorem, and
    deleting Section 10; the abstract's "conditional counterpart"
    sentence and the Introduction's paragraph (181-192) go with it.
    Cheapest, and consistent with the review's remark that "the correct
    update is not simply to replace every occurrence of conditional by
    unconditional".

Under every option the Introduction's unqualified "yields the proportion
H_2(lambda)" (186-189) and the abstract's sentence need the same status
words as Section 10.

### 17. Liu (p. 10; lines 660-694) FOR FREDRIK, tied to 16

The paragraph is a dated note ("Note added 23 November 2026") reporting
Liu's paper. Its two sentences in question, "the ordinates gamma being
complex in general" and "Its statements on simple zeros assume the
generalized Riemann hypothesis", describe Liu's definitions and
hypotheses and are confirmed by external-review/liu-2611.00509-note-check.md
(rows 6, 13, 14, 15: K defined without GRH, ordinates may be complex;
Corollary 2 "Assume GRH"; Corollary 5 GRH plus a smooth
Hardy-Littlewood conjecture). As a historical report they are correct
and need no change. If option (A) or (B) of Finding 16 is taken, one
clause "(now a theorem, see ...)" after "generalized Riemann
hypothesis" keeps the paragraph current; the Hardy-Littlewood
assumption of Corollary 5 stays, as the review says. The review's
rewording of the complex-ordinates sentence is not needed: the
sentence describes Liu's formalism, not the zeros.

## Findings 14-15 (ACCEPT) and 18-20 (FOR FREDRIK)

### 14. "Not all k <= Q" (p. 30; lines 2360-2363)

Definition 10.1 assumes only delta > 0; for delta >= 2 - lambda the
conductor range Q^(lambda-1+delta) reaches or exceeds Q. The review is
right. The strip-theorem.md remark (i) has the same wording (repository
file, not changed here).

Old (2361-2362): "conductor range (exponent $\lambda - 1 + \delta$, not
all $k \le Q$), and height"

New: "conductor range (exponent $\lambda - 1 + \delta$, below $1$ for
$\delta < 2 - \lambda$), and height"

### 15. "Adds on the line to CLLR's GRH-conditional simple" (p. 30; lines 2363-2364)

CLLR's Theorem 1 assumes GRH for the family (paper 1, line 242, cites it
so; the CLLR paper itself was not reread here), under which every
nontrivial zero lies on the line; a simple zero under GRH is on the
line, so the sentence claims an addition that is none. The review is
right. What differs is the hypothesis: Theorem S admits off-line zeros
with 1/2 < beta <= 1/lambda and still concludes "on the line". The same
sentence is in strip-theorem.md remark (iv).

Old (2363-2364): "The conclusion adds \emph{on the line} to CLLR's
GRH-conditional \emph{simple}."

New: "Under GRH the zeros lie on the line by hypothesis; here \emph{on
the line} is part of the conclusion, under a hypothesis that admits
off-line zeros with $\beta \le 1/\lambda$."

(After Finding 16 the sentence may go altogether under option (C).)

### 18. The author's two later papers (pp. 1-2, 9-10) FOR FREDRIK

Facts checked against the tex sources. Short paper v3
(after-grh/paper/grh-family-simple-zeros.tex, abstract and Section 1):
prime q >= 3, the q - 2 nonprincipal characters, zeros with ordinate in
[-T, T] or in (T, 2T], T >= 2; sum m_rho^2 <= (c_0 + O(E)) sum m_rho with
c_0 = 1.3207644..., E = L log T/T + 1/L, L = log(qT); simple zeros at
least 0.679235 - O(E), distinct at least 0.839617 - O(E); covers
T = (log q)^A for every fixed A > 1 with no upper limit on T; implied
constants absolute and not computed; uses GRH(q), stated to hold by the
Lean release. At T = (log q)^(2+eps_0), E = O(1/log q), as the review
says. Paper 1 (after-grh/paper1/cgg-family.tex, Theorem 1.1 and
Corollaries 1.2-1.3): under GRH for Dirichlet L-functions,
sum N_s(T, chi) >= (19/27 - o(1)) sum N(T, chi) for the zeros with
abs gamma <= T, uniformly for (log q)^(1/2+eps_0) <= T <= (log q)^A;
Corollary 1.2 removes the hypothesis by the Lean theorem
LFunction_eq_zero_re; a distinct-zero corollary follows. The review's
descriptions are accurate, including that paper 1 states no dyadic
conclusion and that 19/27 is not to be transferred to the dyadic
theorem here.

Whether and where the 2.6 text mentions them is a scope decision. If
yes: one sentence each in the Introduction's prime-modulus paragraph
(144-176) and Section 2, with the family, the interval, the hypothesis
status and the date, in the register of the Johns paragraph (640-658).
The abstract's Hua-Yang sentence (74-81) is historical and stays. The
review's proposed sentences are usable as data; "Its proof uses
Dirichlet GRH, now established" would need the same citation form as
the short paper.

### 19. D'Souza (pp. 1-2, 8-10, 29-30) FOR FREDRIK

Facts checked against dsouza-assessment/README.md (17 November, second
reading REVIEW-2.md): github.com/Oliverds321/simple-zeros tag v1.0,
commit c8fee8e; unweighted family of all primitive characters of
modulus 1 < q <= Q; T = (log Q)^(r_0 + eps), r_0 >= 3; Theorem 1.1:
0.7235 - c log log Q/log Q with no hypothesis; Theorem 1.2: assuming the
two published zero-density estimates (J) and (M), 0.9059137927 -
c (log Q)^(-theta) for 0 < theta < 503/1994, the Lean statement carrying
(J), (M) as hypotheses; the constants recomputed there in exact
arithmetic. The review's sentence matches this record. The README's
Section 8 already lists the places in family-theorem.tex where a
mention belongs, and PLAN.md has the box "Prior work: Hua-Yang (both
papers), Johns, D'Souza (both texts, with dates ...)". The review's
caveats (no implication for one prime modulus; not the whole eps_0 > 0
range; the older 56%-60.44% stay as dated benchmarks) are right. Not
rechecked here: D'Souza's proofs.

### 20. Xu (p. 46; Section 2) FOR FREDRIK

Xu, arXiv:2611.34546v2 (26 November 2026), read: Theorem 1 "Assume RH.
Then liminf N_s(T)/N(T) >= 0.7127406684"; Theorem 2 "Assume RH ...
N_d(T)/N(T) >= 0.8536823046"; Proposition 3 "Assume GRH. In the setting
of [CLLR14] ... simple zeros at least 0.93508798998, distinct at least
0.96754399499"; Section 1.2: "Alpoge has announced a proof of the
Riemann Hypothesis [Alp26]. We state all results assuming RH". The
review's figures are right. The two proposed sentences belong, if
anywhere, to Section 2 (zeta under RH; the CLLR-setting proposition
beside CLLR and Johns) and not to the D.5 remark, where Finding 6
already removes the universal sentence. The review's caution that Xu's
weighted setting is not the present dyadic window is right.

## Statements that should remain

Agreed on all five: "no form of GRH enters" (69, 111, 2250, 2264) are
statements about this proof's dependencies and stay true; the title
and "on the critical line"; the optimum of D.5's functional (Finding
11 corrects only its uniqueness clause); the dated descriptions of
earlier results; "0.6044, the value of Sono's" (4026) is Sono's
constant (abstract and Remark 1.3 give 56%-60.44% for CIS2 and Sono).
No "best known" wording was found that the new results falsify.

## Own findings (not in the review)

- Table 2 (3972-3974): the eps_0 = 1 row says "A7 (the Gevrey tail,
  with C_rho^2 <= 6.56e8 restored)" while the other rows say "A7 (the
  Gevrey tail)" and "A7"; all three use the same constant. The
  parenthesis is process history (math-prose, audit-log rule); the
  three rows should read alike.
- The Introduction (186-189) asserts the deduction ZFS => H_2(lambda)
  without the qualification Section 10 gives it (recorded under 13).
- D.7 (3796-3798) cites a certified enclosure of a at L = 6, lambda = 1;
  D.1(v) (3466-3469) one of I_b^(-1) e^(-4); both are in the "Code, data
  and provenance" list (4126-4129). Consistent; nothing to change.
- Finding 3's closed form shows the D.5 footnote's "rate constant
  0.704570 is checked by an independent cotangent-identity evaluation"
  refers to exactly K_MT(1) = cot^2(1/sqrt 2) J; the footnote could name
  the formula, but need not.

## Not taken from the review

- Finding 1's symbol r_0 and its sentence about "nominal conditions"
  (the text already says the thresholds are nominal, 376-379).
- Finding 6's reference to Xu as evidence against the sentence: Xu's
  moments are not Gram-matrix trace moments at bandwidth near one.
- Finding 12's wording "that rate is not stated there": kept the
  information that uniformity in lambda is the one missing step.
- Finding 16's twelve replacement sentences as written: they are status
  narration and would fail the math-prose pass; they serve as a
  checklist under option (A).
- Finding 17's rewording of the complex-ordinates sentence.
- The review's Section A and B tables (no adverse findings) were not
  re-audited beyond the recomputations listed in the header.

## What the review did not check, and what remains unchecked here

The review lists: the Arb certificates and the global abs(tau) >= 1
enclosure; a rebuild of the Lean project or of the GRH development; a
proof-level audit of the Part II repository modules; the proofs of
D'Souza, the two Zenodo papers and Xu; the frozen v1 of [paper]; book
theorem numbers; Version 2.5.1 beyond the diff. Added here: CLLR's
paper itself was not reread (its GRH hypothesis is taken from paper 1's
citation and from part2-inertia-port.md); the flat-profile coefficient
0.6429136 was not recomputed; the window condition abs(r'(1)) + int
abs(r'') < 8.2 of AF26 Section 7.2 was not evaluated for the article's
two windows; Sutherland's page was read, the Lean archive was not
rebuilt; the Part II modules were read for what they claim, not
audited.

## Decisions on the FOR FREDRIK items (2026-12-07 00:16, Claude; Fredrik delegated them on 7 December, before the night: "some decisions can be taken by you")

Principle: the text must say exactly what is proved, what is assumed and
what has changed since 23 November; no new mathematics, no claim of an
unconditional result that the article does not prove. All decisions are
reversible and listed for Fredrik's morning review.

- 13 + 16: option (A). Theorem S keeps its statement under ZFS (no
  statement change). One place in Section 10 says that the implication
  ZFS => P(lambda) used in the proof is written in the repository
  (strip-theorem.md, at the level of an architecture, read by AI
  referees only) and not in this article. A dated note says that ZFS
  now holds by the Lean theorem (same citations as the short paper and
  paper 1), and that the article does not claim the resulting bound
  unconditionally because of that implication. "Assumes
  P(lambda)-under-ZFS", "remains open" and "separately conditional"
  are rewritten accordingly; Introduction 186-189 is qualified the same
  way. Option (C), cutting Part II to a remark, is left to the arXiv
  decision (PLAN section 2), where it is recommended.
- 17: one clause after "generalized Riemann hypothesis" in the Liu
  paragraph: now a theorem (Section 10's note); the Hardy-Littlewood
  hypothesis of Liu's Corollary 5 stays.
- 18: one dated sentence each in the Introduction and in Section 2 for
  doi:10.5281/zenodo.24903044 (0.679235 simple, 0.839617 distinct,
  same family, dyadic and symmetric intervals, uses GRH, now a theorem)
  and doi:10.5281/zenodo.24908201 (19/27 - o(1) in [-T, T] at
  polylogarithmic height). Theorem 1.1 keeps 2/3.
- 19: one sentence in the prior-work paragraph on D'Souza, from
  dsouza-assessment/README.md Section 8 (this settles the open PLAN
  question whether 2.6 mentions D'Souza: yes).
- 20: one sentence in Section 2 on Xu (zeta under RH, now a theorem,
  0.7127406684; Proposition 3 in the CLLR weighting beside Johns).
- Own findings of the verifier: Table 2 row eps_0 = 1 loses its
  process history; the D.5 footnote names K_MT(1).

## Hostile check of the applied changes

audit-25/V26-CHANGES-CHECK.md (Fable, a reader that wrote none of the
changes): HOLDS WITH MINOR POINTS; no error. The closed form K_MT was
rederived independently. Applied (2026-12-07 00:50): (1) the K_MT constants and the
flat-profile constant written as truncations (0.7045697..., 0.8479355...,
0.6429135...); (2) the AF26 ceiling stated as there: p_0 <= 0.6818287
for the averaged proportion over the 256-periodic law, and the window
bound p_0 + 2.55e-6(...) < 0.6819 under the 8.2 condition (checked by
Claude against AF26 v2 pp. 13-14); (3) "Theorem S is stated under ZFS"
instead of "is conditional"; (4) one sentence in Section 8 on this AI
review round (OpenAI's ChatGPT 6 Pro) and the reading of its changes;
(5) "the roots in parentheses in Table 2"; (6) two URLs in \url.
Checker PASS; 54 pp.; prose lint no blocklist hit.
