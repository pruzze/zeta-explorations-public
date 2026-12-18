# Chain B: avg N_d / avg N (the distinct-zero clause of Theorem 1.1)

Manuscript: latex/family-theorem.tex, Version 2.4.7-draft, build 8cf25ff
(HEAD c5b2431). Line numbers refer to that file. Sources checked at
source: external-review/alpoge-furman-2608.13637v2.pdf (AF26 v2, section
6), claude-2026-more-than-two-thirds.pdf (the circulated version cited
as `paper`, Prop. 4.4), lean/ZetaGap/ZetaGap/RankTraceCertificate.lean,
audit-242/scripts/common.py (constants). Recomputations: mpmath, 30
digits; the A8-type roots with the repository's own common.py.

## 1. The chain, rewritten as one derivation

Notation (Section 1, ll. 210-239). rho = 1/2 + i gamma_rho, gamma_rho in
C; the height of a zero is Im rho = Re gamma_rho (the manuscript never
says so; see B1). I = (T,2T], I' = (T-D_0, 2T+D_0], D_0 =
(3 lambda/8)^2 (1+eps_0/4)^2 l^2, l = log(qT/2pi), T = (log q)^{2+eps_0}.
Per chi != chi_0, counted in I': s_1 simple on-line zeros, s_2 multiple
on-line points (each once), p off-line pairs {rho, 1 - bar rho}. For
rho = beta + i gamma with beta != 1/2 the partner is 1 - beta + i gamma:
the same height, a different point, the same multiplicity (multiset
invariance, Lemma 3.0/lem:blocks). Hence, exactly,

  (0a) N_chi(I')     >= s_1 + 2 s_2 + 2 p           (with multiplicity),
  (0b) N_{d,chi}(I')  = s_1 + s_2 + 2 p              (distinct points),
  (0c) N_{d,chi}(I)  >= N_{d,chi}(I') - N_chi(I' \ I).

Ghat_chi = G_chi/(a L^2) = Ahat_chi + Ehat_chi, ||Ehat_chi||_1 <= theta_0
= O((log q)^{-K}) for every K (Cor. cor:tail, l. 907).

Step A (Lemma 3.2, proof Steps 1-3, ll. 555-663). Ahat = P_1 + Q' with
P_1 >= 0, rank P_1 <= s_1, tr P_1 <= s_1 (full-grid Poisson identity,
AF26 Lemma 2.1), n_+(Q') <= s_2 + p (Sylvester and the pull-back bound).
The c = 2 matrix inequality (AF26 (3.1)) with tr Q' = tr Ahat - tr P_1
and -2 tr P_1 >= -2 s_1:

  (1) ||Ahat||_F^2 >= 4 tr Ahat - 3 s_1 - 4 s_2 - 4 p.

Regroup 3 s_1 + 4 s_2 + 4 p = 2(s_1+s_2+p) + (s_1+2s_2+2p) and use (0a):

  (2) s_1 + s_2 + p >= (1/2)(4 tr Ahat - N_chi(I') - ||Ahat||_F^2).

Checked at source: AF26 v2 section 6, proof of Theorem A(ii), is this
regrouping verbatim ("subtracting s_1 + 2s_2 + 2p <= N(I') gives
2(s_1+s_2+p) >= ..., and N_d(I') >= s_1+s_2+2p >= s_1+s_2+p"); the
circulated version's Prop. 4.4(iii) and its proof are the same
inequality verbatim; Lean ranktrace_certificate_distinct is (2) with
hypotheses hrank, htr, hpos, hN. The citation at l. 661-662 is correct
and at proof level.

Slack, not cost: by (0b) the intermediate s_1+s_2+p is N_{d,chi}(I') - p.
The regrouping 3s_1+4s_2+4p = 2(s_1+s_2+2p) + (s_1+2s_2) <= 2 N_{d,chi}(I')
+ N_{on,chi}(I') gives N_{d,chi}(I') >= (1/2)(4 tr Ahat - N_{on,chi}(I')
- ||Ahat||^2) in one step with the same constant; p = 0 is the worst
case, so the discarded p cannot raise 5/6.

Step B (averaging, Ahat -> Ghat; Lemma 3.2 Step 4 and Section 5,
ll. 664-690, 1373-1390). (2) is linear in tr and ||.||_F^2 with chi-free
coefficients 2 and 1/2, so it averages termwise. avg tr Ahat >= avg tr
Ghat - theta_0; avg ||Ahat||^2 <= avg ||Ghat||^2 + 2 theta_0 (avg
||Ghat||^2)^{1/2} + theta_0^2 = avg ||Ghat||^2 + O(theta_0 sqrt(Tl)).

Step C (inputs, identical to the s_1 chain). Lemma lem:trace (l. 974):
avg tr Ghat = avg N (1 + O(T_q)), T_q << l/T + q^{-1/2+o(1)} (Prop.
5.1(a)). Lemma lem:diag with (R1)-(R6) and Lemma lem:offdiag: avg
||Ghat||^2 = m(lambda) avg N (1 + o(1)), m(lambda) = 1/lambda +
lambda/3, the o(1) carrying 8 pi^2 lambda(lambda l+2)/T (relative to
avg N), the taper O(1/L) and the (R2) end effects (Prop. 5.1(b),(c),
(f),(h)). Prop. 5.1(d): avg N_chi(I') = (1 + 2D_0/T)(1 + O(1/l)) avg N
and avg N_chi(I' \ I) = (2D_0/T)(1 + O(1/l)) avg N.

Step D (assembly and window return; Section 5, ll. 1402-1417). With
(0c), (0b) >= s_1+s_2+p, (2) averaged, Steps B-C:

  avg N_d / avg N
   >= (1/2)[4(1+O(T_q)) - (1+2D_0/T)(1+O(1/l)) - m(lambda)(1+o(1))]
      - (2D_0/T)(1+O(1/l)) - O(theta_0 sqrt(Tl))/avg N
    = (1/2)(3 - m(lambda)) - 3 D_0/T - 4 pi^2 lambda(lambda l+2)/T
      - 2 l/T - O(1/log q)
   =: H_dist(lambda) - o(1),   H_dist(lambda) = (1/2)(3 - m(lambda))
                                             = (1/2)(1 + H(lambda)).

The buffer cost of this chain is 3 D_0/T: D_0/T through the term
(1/2) N_chi(I') and 2 D_0/T through the return (0c). Every explicit
term is exactly half of the simple chain's (whose buffer is 4 D_0/T +
2 D_0/T = 6 D_0/T, l. 326-329): in the form of the Section 1 display,

  5/6 - avg N_d/avg N <= (5/6 - H_dist(lambda(q)))
      + 4 pi^2 lambda(lambda l+2)/T + 3 D_0/T + O(1/log q),

the right side being one half of the displayed simple-clause budget
term by term, so the crossover moduli of Section 1 are the same for
both clauses. The text's o(1) (l. 1415) is honest: 3 D_0/T ~
(27/64)(1+eps_0/4)^2 (log q)^{-eps_0} -> 0. None of this is written
down anywhere in the manuscript (B2).

Step E (endpoint). lambda(q) = 1 - delta, delta = 1/log log q:
m(lambda) = 4/3 + (2/3) delta + delta^2 + delta^3 + O(delta^4), so

  5/6 - H_dist(lambda(q)) = (1/2)(2/3 - H(lambda(q)))      [exact identity]
                          = (1/3) delta + (1/2) delta^2 + O(delta^3),

which is Appendix E l. 3550; H_dist(1) = (3 - 4/3)/2 = 5/6 (l. 1417);
Theorem 1.1's 5/6 - O(1/log log q) follows (l. 287, l. 1420). The
identity 5/6 - H_dist = (1/2)(2/3 - H) was verified at lambda = 0.5,
0.9, 0.99 to 30 digits and the expansion coefficients 1/3, 1/2 by
finite differences at delta = 1e-2, 1e-3. Vacuity: H_dist(lambda) <= 0
iff lambda^2 - 9 lambda + 3 >= 0 iff lambda <= (9 - sqrt 69)/2 =
0.346688 (l. 3551, printed 0.3467: correct).

Admissibility: the distinct clause's version of condition A8 is the
same left side halved against H_dist(lambda(q)) = (1/2)(1 +
H(lambda(q))) > (1/2) H(lambda(q)); A8 implies it. Its own largest
roots, recomputed with audit-242/scripts/common.py: 10^6.20, 10^3.55,
10^2.49 at eps_0 = 0.5, 1, 2 (A8's: 10^16.33, 10^7.65, 10^4.69,
reproduced). The ratio (3D_0/T)/((1/3)/log log q) peaks at 0.789 near
10^7.25 for eps_0 = 0.5, the same figure as the simple chain's ratio.

Step F (Montgomery-Taylor variant, Appendix D ll. 3186-3254). m*(lambda)
= (cot theta + theta)/sqrt2, theta = lambda/sqrt2; dm*/dlambda =
-(1/2) cot^2 theta. Recomputed: m*(1) = 1/2 + (1/sqrt2) cot(1/sqrt2) =
1.32749929632...; H*(1) = 2 - m*(1) = 0.67250070368...; H*_dist(1) =
(3 - m*(1))/2 = 5/4 - (1/(2 sqrt2)) cot(1/sqrt2) = 0.83625035184...
(ll. 303, 1427, 3215-3216, 3249-3251: all consistent); (H*_dist)'(1) =
-(1/2) m*'(1) = (1/4) cot^2(1/sqrt2) = 0.34237754... = half of (H*)'(1)
= 0.68475509... (l. 3253 "resp. half of it": correct). AF26 v2 states
(1/2)(3 - c_MT^{-1}) = 0.83625 (its Theorem A, second sentence):
matches l. 303 "These are the AF26 Theorem A constants".

Every step of the chain is valid; the constant 5/6 and the rate are
correct; the theorem's distinct clause follows from what is written.
The findings below are all about what the text does not say.

## 2. Findings

Severity scale: FATAL (the clause fails) / SERIOUS (a referee stops) /
MINOR (a referee asks) / TASTE.

### B1. MINOR. The height of an off-line zero is never defined; "gamma in I" is meaningless in the parametrization the definitions use.
Lines 213-216, 232-235, 238-239; 763-766.
Text: l. 216 "$L(s,\chi)$, $\gamma_\rho \in \mathbb C$, with
multiplicity $m_\rho$." Then ll. 232-235 "$p(\chi)$ the distinct
off-line pairs $\{\rho, 1 - \bar\rho\}$ with $\gamma_\rho \in I'$;
$N_{d,\chi}(I)$ counts the distinct zeros with $\gamma \in I$, wherever
they lie." and ll. 238-239 "(zeros with $\gamma \in I'$)". The tail
proof, ll. 763-766, switches parametrization: "$\rho = \beta +
i\gamma$ runs over the \emph{distinct} zeros of $L(s,\chi)$ with
$\gamma \notin I'$".
Defect: with gamma_rho complex, "gamma_rho in I'" has no meaning for
an off-line zero; the reader must infer height = Im rho = Re gamma_rho
from the tail proof's other convention. The distinct chain rests on
this: (0b) N_{d,chi}(I') = s_1 + s_2 + 2p needs both members of a pair
to be in I' together, which holds because Im rho = Im(1 - bar rho),
and l. 218-219 ("contributes $2m_\rho\Re(vv^{T})$") tacitly uses
gamma_{1 - bar rho} = conj(gamma_rho). "Height" is used (l. 610,
l. 838) but never defined. No mathematical consequence under the only
sensible reading.
Replacement, after l. 216: "The height of $\rho$ is $\Im\rho = \Re
\gamma_\rho$, and `$\gamma \in I$' for an off-line zero means $\Im\rho
\in I$. The members of a pair $\{\rho, 1 - \bar\rho\}$ share their
height and, since $\beta \ne \tfrac12$, are distinct points with the
same multiplicity, so $N_{d,\chi}(I') = s_1 + s_2 + 2p$." Then use
"height in $I'$" at ll. 233, 235, 239, or the single symbol gamma =
Im rho throughout.

### B2. MINOR. The distinct chain's error budget (buffer 3 D_0/T, every explicit term halved) and its admissibility condition are stated nowhere; the printed budget, A8 and the thresholds are verified for the simple clause only.
Lines 1409-1416 (Section 5); 320-345 (Section 1 display); 1494-1495
(Prop. 5.1); 3506-3516 (Appendix E, A8); 3251-3254 (Theorem MT).
Text: ll. 1411-1416 "using $\avg_\chi N_\chi(I') = (1 + 2D_0/T)(1 +
O(1/l))\avg N$ (Proposition~\ref{prop:uniform}(d) below) together with
the buffer return $\avg_\chi N_\chi(I' \setminus I) \ll (D_0/T)\avg N$,
gives $\avg N_d/\avg N \ge \tfrac12(3 - m(\lambda)) - o(1)$". Section 1
l. 322-324: "The $O(1/\log\log q)$ of Theorem~1.1 is the term $2/3 -
H(\lambda(q))$"; the display l. 330-335 bounds the simple proportion
only. Appendix E ll. 3512-3516: "It charges the buffer six times: four
through $2N_\chi(I')/\avg N = 2(1 + 2D_0/T)$, and two through the
return". Prop. 5.1 l. 1494: "Consequently the inequality chain above
holds with". Theorem MT ll. 3251-3254: "The error terms are those of
Theorem~1.1 with one change: the coefficient of the $1/\log\log q$
term is $(H^*)'(1)$ ..., resp.\ half of it".
Defect: the distinct chain's buffer charge is 3 D_0/T (D_0/T through
(1/2) N_chi(I'), 2 D_0/T through the return), its trace charge 2 T_q,
its off-diagonal charge half; the derivation in Section 1 of this
report shows every explicit term is half of the simple display's. The
manuscript's o(1) is honest, but (i) l. 322 presents the simple
clause's term as "the O(1/log log q) of Theorem 1.1", a theorem with
two clauses; (ii) the "$\ll (D_0/T)$" of l. 1413 hides the constant 2
that Prop. 5.1(d) supplies and the reader needs to reconstruct 3 D_0/T;
(iii) the thresholds q_0(eps_0) (ll. 310-313) and the Corollary's
inheritance (ll. 373-380) are claimed for Theorem 1.1 as a whole while
A8 is the simple chain's condition; the distinct condition (the same
left side halved against H_dist = (1+H)/2) is implied by A8, but that
sentence is missing; (iv) Theorem MT's "resp. half of it" refers to a
distinct-clause budget that Theorem 1.1 never displays; (v) "the
inequality chain above" in Prop. 5.1 must cover both chains for the
distinct clause's rate to be proved.
Replacement: (a) Section 5, after l. 1417: "The explicit charges of
this chain are half those of the simple one: $2\mathcal T_q$ from the
trace, half the off-diagonal term, and $3D_0/T$ from the buffer
($D_0/T$ through $\tfrac12 N_\chi(I')$, $2D_0/T$ through the return)."
and at l. 1413 replace "$\ll (D_0/T)\avg N$" by "$= (2D_0/T)(1 +
O(1/l))\avg N$". (b) Section 1, after l. 345: "The display concerns the
simple-zero clause. For the distinct clause every term on the right is
halved, $\tfrac56 - \avg N_d/\avg N \le \tfrac12(\tfrac23 -
H(\lambda(q))) + 4\pi^2\lambda(\lambda l+2)/T + 3D_0/T + O(1/\log q)$,
and the crossover moduli are the same." (c) Appendix E, after l. 3516:
"The distinct clause needs the same left side halved against
$H_{\mathrm{dist}}(\lambda(q)) = \tfrac12(1 + H(\lambda(q)))$, which A8
implies; its own roots are $10^{6.20}$, $10^{3.55}$, $10^{2.49}$."
(d) l. 1494: "the inequality chains above (simple and distinct)".

### B3. MINOR. The distinct variant is consumed by Section 5 as "proved with Lemma 3.2" but is absent from the lemma's statement.
Lines 539-549 (statement), 658-663 (proof), 1402-1406 (use), 2166 (A.5).
Text: l. 1402-1406 "For distinct zeros the input is the variant $s_1(\chi)
+ s_2(\chi) + p(\chi) \ge \tfrac12(\ldots)$ proved with
Lemma~\ref{lem:ranktrace}." The statement ll. 539-549 gives only
$s_1(\chi) \ge 4\tr\widehat A_\chi - 2N_\chi(I') - \Frob{\widehat
A_\chi}^2$; the variant appears in the proof, ll. 658-663, "used in
Section~\ref{sec:assembly}". A.5 l. 2166 "\texttt{RankTraceCertificate}
carries Lemma~\ref{lem:ranktrace}, Step~3" is accurate only because it
names the step; the Lean file states the variant as its own theorem
ranktrace_certificate_distinct.
Defect: a result consumed by the main assembly lives in a proof step,
not a statement; the 2.4.7 repair moved the use to the right place but
left the statement as it was. A referee reading statements only cannot
find the input to the 5/6 clause.
Replacement: extend the statement of Lemma 3.2 with "and $s_1(\chi) +
s_2(\chi) + p(\chi) \ge \tfrac12\bigl(4\tr\widehat A_\chi - N_\chi(I')
- \Frob{\widehat A_\chi}^2\bigr)$, the distinct-zero variant"; at
l. 1405 "the distinct-zero variant of Lemma~\ref{lem:ranktrace}"; in
A.5 name both Lean theorems.

### B4. TASTE. The intermediate s_1 + s_2 + p discards p; N_{d,chi}(I') satisfies the same bound directly.
Lines 658-663, 1406.
Text: l. 1406 "Its left side is at most $N_{d,\chi}(I')$".
Defect: none (a valid lower bound with slack exactly p, by (0b)). The
regrouping $3s_1 + 4s_2 + 4p = 2(s_1+s_2+2p) + (s_1+2s_2) \le 2N_{d,\chi}
(I') + N_{\mathrm{on},\chi}(I')$ gives $N_{d,\chi}(I') \ge \tfrac12(4\tr
\widehat A_\chi - N_{\mathrm{on},\chi}(I') - \Frob{\widehat A_\chi}^2)$
in one step, same constant, slightly stronger. The slack cannot raise
5/6 (p = 0 is the worst case). AF26 and the circulated version use the
same intermediate. Optional; if adopted, cite AF26 for the equivalent
form.

### B5. TASTE. "Twice as fast" is the wrong description; the exact identity behind the line is not stated.
Lines 3548-3551.
Text: "The $5/6$ distinct-zero variant approaches its constant twice as
fast, $5/6 - H_{\mathrm{dist}}(\lambda(q)) = (1/3)/\log\log q +
O((\log\log q)^{-2})$".
Defect: the rate is the same order 1/log log q; the deficit is half at
every q, by $5/6 - H_{\mathrm{dist}}(\lambda) = \tfrac12(2/3 -
H(\lambda))$, equivalently $H_{\mathrm{dist}} = \tfrac12(1 + H)$, exact
for all lambda and stated nowhere. The second-order coefficient is 1/2
(the simple clause's is 1, l. 324).
Replacement: "The $5/6$ distinct-zero variant has half the deficit at
every $q$: $5/6 - H_{\mathrm{dist}}(\lambda) = \tfrac12(2/3 -
H(\lambda))$ exactly, so $5/6 - H_{\mathrm{dist}}(\lambda(q)) =
(1/3)/\log\log q + \tfrac12(\log\log q)^{-2} + O((\log\log q)^{-3})$".
Add the identity to Prop. 5.1(g), which then covers both clauses.

### B6. TASTE. H_dist is defined by ":=" against an expression carrying "- o(1)".
Lines 1415-1416.
Text: "$\avg N_d/\avg N \ge \tfrac12(3 - m(\lambda)) - o(1) =:
H_{\mathrm{dist}}(\lambda) - o(1)$".
Replacement: "$\avg N_d/\avg N \ge H_{\mathrm{dist}}(\lambda) - o(1)$
with $H_{\mathrm{dist}}(\lambda) := \tfrac12(3 - m(\lambda)) =
\tfrac12(1 + H(\lambda))$".

### B7. TASTE. "Only m, and with it H(1) and H'(1), change" omits the distinct constants of the variant.
Lines 1425-1431; 3251-3254.
Text: l. 1427 "giving $0.6725007$ and $0.8362503$ there. Only $m$, and
with it $H(1)$ and $H'(1)$, change".
Defect: H_dist(1) and H_dist'(1) change too, to 0.8362503 and
$\tfrac14\cot^2(1/\sqrt2) = 0.3423775$ (the "half of it" of l. 3253);
neither number is printed anywhere.
Replacement: "Only $m$ changes, and with it $H(1)$, $H'(1)$,
$H_{\mathrm{dist}}(1) = 0.8362503$ and $H_{\mathrm{dist}}'(1) =
\tfrac14\cot^2\tfrac1{\sqrt2} = 0.3423775$".

### B8. TASTE. Theorem 1.1's distinct clause is not bound to the notation Section 1 defines for it.
Line 287.
Text: "and the analogous bound with $5/6$ holds for distinct zeros."
Replacement: "and the same bound holds with $N_{d,\chi}(T,2T)$ in
place of $N^{s}_{0,\chi}(T,2T)$ and $5/6$ in place of $2/3$."

### Verified, no defect (recorded so the next audit need not redo them)
- Citation l. 661-662 "[AF26, §6, proof of Thm. A(ii)] (v1: Prop.
  4.4(iii))": both sources read; both are the regrouping verbatim;
  AF26 v2 section 6 also passes through N_d(I') >= s_1+s_2+2p >=
  s_1+s_2+p. AF26's (ii) proof leaves the I' -> I return to "summing
  over dyadic windows"; the manuscript makes it explicit (an
  improvement).
- (0a) N_chi(I') >= s_1 + 2s_2 + 2p, the regrouping identity, and (2):
  arithmetic checked; matches Lean ranktrace_certificate_distinct.
- Prop. 5.1(d) arithmetic: two buffers of length D_0 against a window
  of length T at density l/(2 pi): 2D_0/T with relative O(1/l) from the
  log 2 shift of the density; the per-chi bound << D_0 l from
  Riemann-von Mangoldt uniform in q. Consistent with l. 1411.
- (3 - 4/3)/2 = 5/6; H_dist(lambda(q)) = 5/6 - (1/3)/log log q + ...;
  vacuity root (9 - sqrt 69)/2 = 0.3467; all recomputed.
- MT constants: m*(1) = 1.3274992963, H*(1) = 0.6725007037,
  H*_dist(1) = 0.8362503518, (H*)'(1) = 0.6847550854, half =
  0.3423775427; ll. 303, 1427, 3206-3217, 3249-3254 mutually
  consistent and equal to AF26 v2's 0.83625.
- Corollary l. 373-374 "aggregates identically": the distinct chain is
  linear in the same averaged quantities; nothing conductor-specific
  enters.
- review-package.tex ll. 278-284 states the same variant, the same
  inputs and the same 5/6; consistent with the article.

## 3. Summary

Counts: FATAL 0, SERIOUS 0, MINOR 3 (B1-B3), TASTE 5 (B4-B8).

The chain is sound end to end: the per-character variant (2) is proved
where the text says and cited correctly at proof level in both AF26
versions; the passage to distinct zeros costs nothing (slack p); the
same averaged inputs apply with every explicit error halved; the
window return is charged correctly; the constant 5/6, its rate
(1/3)/log log q, the identity 5/6 - H_dist = (1/2)(2/3 - H), and the
Montgomery-Taylor constants 0.8362503518 and 0.3423775 all recompute.
Theorem 1.1's distinct clause follows from what is written.

Three worst:
1. B2 (MINOR): the distinct chain's explicit budget (buffer 3 D_0/T;
   every term half of the simple display's) and its admissibility
   condition (A8 halved against H_dist = (1+H)/2, implied by A8, roots
   10^6.20, 10^3.55, 10^2.49) are stated nowhere, while the display,
   A8 and q_0 are presented as Theorem 1.1's; the text's o(1) is honest.
2. B1 (MINOR): with gamma_rho in C (l. 216), "gamma_rho in I'" and
   "gamma in I" (ll. 233-239) are undefined for off-line zeros; the tail
   proof (l. 764) uses the other parametrization; the identity
   N_d(I') = s_1 + s_2 + 2p, on which the clause rests, is never
   written. One sentence fixes it.
3. B3 (MINOR): the variant Section 5 consumes "proved with Lemma 3.2"
   is in the lemma's proof, not its statement; the Lean file already
   states it separately.

Recomputation record: mpmath (30 digits) for every constant and
expansion above; audit-242/scripts/common.py for the A8-type roots and
the buffer ratios (A8's printed roots reproduced first). No file other
than this report was written.
