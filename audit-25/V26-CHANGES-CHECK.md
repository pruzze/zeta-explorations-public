# Hostile check of commit d2fe3d8 (Version 2.6-draft, changes from the ChatGPT 6 Pro review)

Written 7 December 2026, 00:45 CET (output of `date`: Mon Dec 7 00:45:10
CET 2026), by one Claude subagent (Fable) that did not write the text.
Object: `git diff d2fe3d8~1 d2fe3d8 -- latex/family-theorem.tex`
(identical to external-review/v26-review/applied.diff.txt), read hunk by
hunk against external-review/openai-critique-v26.md (the decisions) and
external-review/v26-changes-applied.md (the writer's record). Line
numbers below are those of latex/family-theorem.tex at d2fe3d8. Nothing
under latex/ was edited; nothing is committed.

Verdict: **HOLDS WITH MINOR POINTS** (six points, none mathematical in
the sense of a false assertion; one misplaced scope, two rounding
conventions, two currency wordings, one missing methodology sentence).

## 0. Mechanical checks

- `python3 scripts/check_consistency.py`: RESULT PASS, 0 failures, the 3
  warnings of HEAD (1c-locality paraphrase warnings in review-package.tex).
  Rule 1e: 4 mirrored statements compared token by token, PASS.
- `python3 scripts/math_freeze_check.py <d2fe3d8~1 tex> <d2fe3d8 tex>`:
  119 frozen blocks before and after; exactly one changed, the Table 2
  tabular (the intended change: the three A7 rows now read alike). No
  theorem, lemma, proposition, corollary or display changed. Theorem S
  (lines 2396-2408) is byte-identical to d2fe3d8~1.
- `scripts/prose_lint.py latex/family-theorem.tex`: no blocklist hit;
  REPEAT x6 "at the parameter choice of theorem", x4 "as in the source's
  own proof", x3 "the family trace and second moment", x3 "formalized in
  lean see appendix a". All four are in HEAD before the commit; none is
  introduced or worsened by it. The NEARDUP pair of HEAD (the two
  circular main-term sentences) is gone, as the record says.
- Hunk inventory against the record: date line; abstract; Introduction
  (two hunks); Hua-Yang rate; D'Souza paragraph; Liu clause; note of 7
  December in Section 2; Finding 10; Remark 3.6 (two hunks); the
  3.0e-3 sentence; Prop. G1(iii); Section 7 last paragraph; Theorem S
  remarks (14, 15); Imports; Proof architecture; the 7 December note;
  B.6; B.7 (two hunks); A/9; D.5 (three hunks incl. footnote); D.5
  remark and AF ceiling; D.7 b; D.8 constant; Table 2; thresholds (two
  hunks); seven bibitems. Every hunk is recorded in
  v26-changes-applied.md and traces to a critique verdict or to one of
  the two "own findings"; the one change not in the critique, the
  pointer repair in the proof of Prop. G1(iii) (line 2047), removes the
  same circularity the critique's Finding 8 names and is correct. No
  change beyond the decisions was found.

## 1. Findings 1-6 (hunk by hunk)

**F1, lines 4079 and 4102-4106.** Recomputed the A7 roots from Table 1's
condition $C_\varrho^2 L D_0 \log(qT)\,\e^{-\lambda\varepsilon_0 l/8} = 1$
with $C_\varrho = 2\e^{9/2}/I_b$ ($C_\varrho^2 = 6.5587\cdot10^8$),
$D_0 = (3\lambda/8)^2(1+\varepsilon_0/4)^2 l^2$, $l = \log(qT/2\pi)$,
$T = (\log q)^{2+\varepsilon_0}$, $\lambda = 1 - (2+\varepsilon_0)\log\log q/\log q$:
largest roots $\log_{10} q = 313.0094$, $147.5031$, $70.5127$ (the
critique has 313.0109, 147.5038, 70.5131; the 0.001 difference is a
convention in $\log(qT)$ and is invisible at two decimals). Table 2's
parentheses $10^{313.01}$, $10^{147.50}$, $10^{70.51}$ and thresholds
$10^{314}$, $10^{148}$, $10^{71}$ hold. Doubles 626.019, 295.006,
141.025 give $10^{626.02}$, $10^{295.01}$, $10^{141.03}$ and the rounded-up
$10^{627}$, $10^{296}$, $10^{142}$; $2\cdot314 = 628$. The new sentences are
true. Corollary 1.2 unchanged (freeze check). MINOR POINT 5 below: the
phrase "the unrounded roots of Table~2" contradicts the table's own
caption sentence, which now says the roots are given "to two decimals".

**F2, line 3626.** $5\sqrt2/216 = 0.0327364250549\ldots < 0.03273643$:
true. $A = 5\sqrt2\lambda/(4L)$ is maximal at $\lambda = 1$, $L = 6$ under
D.3's hypotheses: the parenthesis is right. Downstream constants not
touched (the critique recomputed them; the display is frozen).

**F3, lines 3733-3737, 3742, 3745.** The closed form was rederived
independently. With $v_L = \psi^* + \delta$, $\delta = \psi^*(\varrho_B^2 - 1)$
supported on two intervals of length $1/L$, $N(v) = \int v^2 +
\lambda^2\iint|s-s'|vv'$, $D(v) = \lambda(\int v)^2$: $N(v_L) = N(\psi^*) +
2G(0)\int\delta + \int\delta^2 + O(L^{-2})$ because $G \equiv G(0)$, and
$D(v_L) = D(\psi^*) + 2\lambda\int\psi^*\int\delta + O(L^{-2})$; since
$m^* = G(0)/(\lambda\int\psi^*)$ the first-order terms cancel in the
quotient, leaving $m_\lambda(v_L) - m^* = \int\delta^2/D(\psi^*) +
O(L^{-2})$, and $\int\delta^2 = (2/L)\cos^2\theta\,J + O(L^{-2})$,
$D(\psi^*) = 2\sin^2\theta/\lambda$, so $K_{\mathrm{MT}} = \lambda\cot^2\theta\,J$
with $J = \int_0^1(1-\varrho_B(y)^2)^2dy$. Recomputed (mpmath, 20
digits): $I_b = 7.0298584066\cdot10^{-3}$, $J = 0.51446846721873$,
$K_{\mathrm{MT}}(1) = 0.70456979842333$, $K_{\mathrm{MT}}(0.9) =
0.84793552842628$. Direct evaluation of $m_\lambda(v_L)$ on a grid at
$L = 50, 100, 200, 400$ with Richardson extrapolation gives 0.70456 and
0.84792, converging to the closed form (the $O(L^{-2})$ term is
visible: $L(m - m^*) = 0.7072$ at $L = 400$). The formula is correct and
the two values are correct. The flat-profile coefficient, which the
critique did not recompute, was derived the same way: there $v = 1$ is
not stationary, $G_1(\pm\tfrac12) = 1 + \lambda^2/2$, and at $\lambda = 1$
the coefficient is $-\tfrac23\int_0^1(1-\varrho_B^2)\,dy + 2J =
0.64291355005\ldots$, in agreement with the printed 0.6429136 (rounded).
"The $O(1/L)$ holds uniformly for $\lambda\in[1/2,1]$": the support-size
argument that follows proves exactly this and no more. MINOR POINT 1:
the ellipsis convention. $0.704570\ldots$ and $0.6429136\ldots$ are
rounded values with an ellipsis attached (the expansions are
0.7045697984... and 0.6429135500...). The article's convention is
mixed (b_*(1) = 0.8492279... is a truncation, H*(1) = 0.6725007037... a
rounding), so this has precedent, but Finding 3's whole point was that
a rounded decimal is not the coefficient; see the replacement.

**F4, lines 1212-1215, 1247-1250.** The Haar clause and the tail clause
are the critique's text; "Step~4 of the proof of Lemma~3.2" is the step
headed "from $\widehat A_\chi$ to $\Ghat_\chi$, after averaging" (line
891), which is the tail passage with the $\theta_0$ costs; the pointer is
right and the explicitation of "its" is an improvement. Connes's
normalization was not rechecked here (the critique read the source).

**F5, lines 3801-3807.** Checked against AF26 v2 pp. 13-14 (local copy,
pdftotext). The source defines the bandwidth-one class, proves in Lean
$c_0 + \int_0^1 r(x)x\,dx \le p + 0.824|r(1)| + 2.55\cdot10^{-6}(|r'(1)| +
\int_0^1|r''|)$ under hvalid and EnclOK, records $p_0 = 1 - a_N \le
0.6818287$ with "$E_L[p] \le E_L[N_0^s/N] = 1 - a_N$ on averaging over
$L$ -- this one-line step is carried out here, not in Lean", and says the
window bound "is below 0.6819 for both windows (2.6) and for any window
with $|r'(1)| + \int|r''| < 8.2$"; at tag v1.0 EnclOK is interval
arithmetic, not kernel-checked. So the facts in the new sentence are
all in the source. MINOR POINT 2: the window condition is attached to
the wrong object. In the source the ceiling over ALL bandwidth-one
certificates is $p_0 \le 0.6818287$ (from $E_L[p] \le 1 - a_N$, which
needs only property (b) of the class and the law's enclosures); the
condition $|r'(1)| + \int|r''| < 8.2$ belongs to the Lean inequality for
WINDOW certificates and to the rounding to 0.6819. The new sentence
restricts the ceiling to window certificates with that condition, which
is true but weaker than the source, and makes "Within that class the
remaining 0.0094 is not a window question" near-tautological: the
source's point is that no bandwidth-one certificate, window or not,
exceeds $p_0$. The old sentence's "all bandwidth-one certificates" was
right about the class; what it lacked was the enclosure status and the
number $p_0$. Replacement below restores both.

**F6, lines 3807-3811.** AF26 §7.2(e) (p. 13): "The prime-side
evaluation of $\mathrm{tr}\,\widetilde G^k$ by the diagonal method of
Section 5 ... is available exactly in the Rudnick-Sarnak range [RS96]
$X^k \le T^{2-\varepsilon}$; at $X \asymp T$ this allows only $k = 1$."
The new sentence paraphrases this at proof level and scopes "only" to
the diagonal method; "for $\zeta$ at height $T$" places the inequality in
the source's notation, correctly, since in the article $X \gg T^2$. "At
bandwidth near one leaves $k \le 2$": with $X = T^{\lambda}$, $\lambda < 1$
fixed, $k\lambda \le 2 - \varepsilon$ allows $k = 2$ for $\varepsilon \le
2(1-\lambda)$. True. Cited "released"; the word "published" does not
occur in the diff.

## 2. Findings 7-12, 14, 15

**F7, lines 3164-3171.** $\Phi$ is the transform of $\varphi^2$ (lines
1539, 2190: $\int\Phi^2 = 2\pi bL$, $|\Phi(x)| \le \|(\varphi^2)'\|_1/|x|$),
$\varphi^2$ real and even, so $\Phi$ is real and $\Phi^2 = \widehat{g}$
with $g = \varphi^2\star\varphi^2 \ge 0$, the autocorrelation of Lemma
4.3 (line 1442). Then $\iint_{I\times I}P_0(\tau)P_0(\tau')\Phi(\tau-\tau')^2
= (2\pi)^{-1}\int g(u)\,|\int_I P_0(\tau)\e^{-iu\tau}d\tau|^2du \ge 0$ for
the real density $P_0$, and the full correction $-(q-2)^{-1}$ times it
is nonpositive. The displayed $\mathcal O_1$, $\mathcal O_2$ are the
$\tau = \tau' + x$ form of the same moment with $D$ removed, so "the
residual ... has no sign, and is estimated in absolute value" is the
correct statement. Holds.

**F8, lines 3069-3078, 3260-3263, 2047.** The new B.6 sentence was
checked term by term. (i) Diagonal: Lemma 4.3 gives
$(T/\pi)\sum\Lambda(n)^2n^{-1}g(\log n) + O(L^2\log L) + O(TL(\log q)^2/q)$;
the main term is $\ge 0$ since $g \ge 0$, both remainders are
$o(LTl^2)$. (ii) Lemma 4.4: $4\pi bL(L+2)$, $o(Tl)$. (iii)
$\mathcal O_1 \le 6.3\,L^2X/(q-2)$, $\mathcal O_2 < 2XL/(q-2)$; against
$LTl^2$ the ratios are $\le X/((q-2)Tl)$ and $X/((q-2)Tl^2)$, $o(1)$ by
$X/(qT) \le q^{\lambda-1}$ (B.7). (iv) Cross terms
$\avg_\chi[\mu_{\kappa(\chi)}(\tau)P_{X,\chi}(\tau')]$: $\mu_\kappa$ is
parity-dependent, so the average is taken per parity (B.7 "Parity
blocks", line 3284, and Lemma 4.1(a)); the class part has coefficient
on $n \equiv \pm1 \pmod q$, $n \ge q-1$, at most $X/q + 1$ terms of each
residue, and Lemma 4.1, Step 3(i) bounds the $n \equiv 1$ sum by
$\log X(2\sqrt X/q + (q+1)^{-1/2})$; the same count serves $n \equiv -1$.
With $\mu_\kappa \ll l$ and $\iint_{I\times I}\Phi(\tau-\tau')^2 \le
2\pi bLT$ this is $\ll LTl^2(\sqrt X/q + q^{-1/2}) = o(LTl^2)$, since
$\sqrt X/q \le T^{1/2}q^{-1/2}$ for $\lambda \le 1$. The
$-(q-2)^{-1}$ correction of the cross term is B.7, Scope (1) (line
3298): $\ll l\sqrt X/(q-2)$ on the moment scale, $o(LTl^2)$. So "Apart
from the diagonal main term, all of these are $o(LTl^2)$ in absolute
value" is true, and $\bar M \ge (b/2\pi)LTl^2(1-o(1))$ follows. The B.7
sentence (3260-3263) and the Prop. G1(iii) pointer (2047) now point to
B.6, which proves the bound; the circularity is gone. The writer's
extension of the critique's text (naming the parity-split count and
Scope (1)) is necessary, not excess: the critique's "cross term of
Lemma 4.1, Step 3" alone would not cover the correction part. Holds.

**F9, lines 1498-1502.** Recomputed with $m(\lambda) = 1/\lambda +
\lambda/3$, $\lambda = 1 - C\log\log q/\log q$, $l = \log(qT/2\pi)$,
$T = (\log q)^{2+\varepsilon_0}$, $\lambda_1 = \lambda l/(l + 2\log2 - 1)$
at $\log q = 100$: $m(\lambda_1) - m(\lambda) = 2.94519\cdot10^{-3}$
($\varepsilon_0 = 0.5$, $C = 2.5$), $3.01510\cdot10^{-3}$ ($1$, $3$),
$3.16360\cdot10^{-3}$ ($2$, $4$); the identity $(2\log2-1)L^{-1}(1 -
\lambda\lambda_1/3)$ agrees to 25 digits. The sentence's three bounds
hold. The "factor $\approx 31$" of Prop. 7.3(c) (line 2168) recomputes as
31.146 at $\varepsilon_0 = 0.5$. Holds.

**F10, lines 903-908.** $G_\chi$ (line 259) has entries
$\sum_\rho m_\rho\widehat\varphi(\gamma_\rho-\tau_k)\widehat\varphi(\gamma_\rho-\tau_{k'})$
with $\gamma_\rho \in \mathbb C$, $\Im\gamma_\rho = -(\beta-\tfrac12) \in
(-\tfrac12,\tfrac12)$; $|\widehat\varphi(\gamma-\tau_k)| \le
\int_{-L/2}^{L/2}\varphi(u)\e^{|u||\Im\gamma|}du \le L\e^{L/4}$, with
$\e^{L/4} = X^{1/4} = (qT/2\pi)^{\lambda/4}$, a power of $q$. The
per-factor bound $L\e^{L/4}$ is what the critique's computation bounds;
the writer's correction of the critique's "entries of size up to
$\e^{L/4}$" (an entry is a product of two factors) is right. "Nothing
here excludes it for an individual character": true (Theorem 1.1 is a
family statement). The argument that follows (Cauchy-Schwarz after
averaging) does not use the sentence. Holds.

**F11(i), lines 3794-3798.** On the slice $\int\psi = 1$ the quadratic
part is diagonal in $\cos(n\pi(s+\tfrac12))$, $n \ge 1$, which are
mean-zero on $[-\tfrac12,\tfrac12]$, with coefficients $> 0$ for
$\lambda < \pi/\sqrt2$: strictly convex on the slice, unique minimiser
there; $\psi^*$ is stationary ($G \equiv G(0)$, checked above), so the
minimiser is $\psi^*/\int\psi^*$; $m_\lambda$ is homogeneous of degree
zero, so the minimisers over $L^2$ (where $\int\psi \ne 0$) are exactly
the nonzero multiples. "Uniquely up to a nonzero scalar" is the exact
statement. Holds.

**F11(ii), lines 3911-3916.** $b = L^{-1}\int\varphi_{\mathrm{MT}}^4 =
\int_{-1/2}^{1/2}(\psi^*_\lambda)^2\varrho_B(L(\tfrac12-|s|))^4ds$;
$\varrho_B^4 \le 1$ gives $b \le b_*(\lambda) = \int(\psi^*)^2 =
\tfrac12(1 + \sin(\sqrt2\lambda)/(\sqrt2\lambda))$; $0 \le (\psi^*)^2 \le 1$
on two intervals of length $1/L$ gives $b_* - b \le 2/L$; $b_*$ is
decreasing in $\lambda$ on $(0,1]$ ($\sin x/x$ decreasing on $[0,\pi]$,
$\sqrt2 < \pi$), so for $L \ge 6$, $\lambda \le 1$: $b \ge b_*(1) - 1/3 =
0.84922799 - 0.33333333 = 0.51589 > 0.51$. Recomputed $b_*(1) =
0.8492279993$, $b_*(0.9) = 0.8755225731$, $b_*(0.5) = 0.9593626849$.
$b > 0$ since $\psi^* > 0$ and $\varrho = 1$ on the interior. Holds.

**F12, lines 627-633.** Checked against the local copy of HY26b
(arXiv:2609.27808v1, pdftotext): after Lemma 2.5, "The proof fixes $s$
as above and $0 < \lambda < \lambda_{bw}(T)$, lets $q \to \infty$, and
only then lets $\lambda \uparrow \lambda_{bw}(T)$. For each prescribed
tail exponent $B$, the buffer constant $K = K(B,\lambda,s)$ is fixed
before $q \to \infty$. No finite-$q$ argument takes the limiting
bandwidth."; Section 9: "no estimate proved for fixed $\lambda < 1$ is
used at the endpoint." The new sentence states the source's structure
and leaves the rate as a dependency on an unexamined uniformity. Holds.

**F14, line 2412-2413.** $\lambda - 1 + \delta < 1 \iff \delta < 2 -
\lambda$. Holds. **F15, lines 2414-2417.** Under GRH all zeros are on the
line, so "simple" there includes "on the line"; the hypothesis ZFS admits
$\tfrac12 < \beta \le 1/\lambda$ and the conclusion still says "on the
line". The new sentence says exactly this. Holds.

## 3. Part II, option A

Theorem S (2396-2408): unchanged (freeze check; byte comparison).

Section 10, Proof architecture (2466-2474): "The implication from
$\mathrm{ZFS}(\lambda,\delta,B)$ to $P(\lambda)$ used in the proof of
Theorem S is written, module by module, in the repository file
strip-theorem.md (§§2, 4 and 5) at the level of an architecture; it has
been read by AI referees only and is not part of this article." Checked
against strip-theorem.md (Version 0.5, 14 August 2026): §2 "Proof
architecture (module by module, with status)" lists (Z), (P-tr),
(P-mom), (SS1 assembly), pole matching, with ZFS entering (P-mom)
through Lemma 5'/(P2'); §4 "Lemma P: the pole content"; §5 "The block
assembly, typeset with explicit constants". The file never writes the
symbol $P(\lambda)$; it writes (P-tr) and (P-mom), which
part2-inertia-port.md defines as $P(\lambda)$ (the article's Section 9
says the same, line 2307-2311). So the file does what the sentence
claims of it, under the article's own naming; a reader who opens the
file will find (P-tr)/(P-mom), not "$P(\lambda)$". Acceptable; no change
required. "At the level of an architecture" is the file's own self-
description (§3: "AT ARCHITECTURE LEVEL"). "Read by AI referees only":
the file's §§6-7a record five "referee rounds" of 14 August; WORKLOG
(13-14 August) names them "independent referee agents"; no human reading
is recorded. True.

The 7 December note (2502-2517): the Lean fact is stated as in the
short paper and paper 1 (same words "released on 20 November 2026 ...
accepted by several independent proof checkers", same three bibitems);
the theorem names are in a footnote (audit-log rule); the consequence
"gives ZFS for every $\lambda \in (1,2)$, $\delta > 0$ and $B$" is right
($1/\lambda > 1/2$, every conductor including 1, every height); the
closing sentence refuses the unconditional claim and gives the reason.
"The development was not built for this article": consistent with the
critique and the two later papers.

Abstract (82-86), Introduction (192-199), Section 7 (2211-2220), Imports
(2461-2464): all four say the strip now holds and the implication is not
proved in the article; "outlined" (abstract) matches "Its outline is as
follows" (Section 10). Consistent with each other and with Section 10.

Whole-text scan for stale sentences (grep on conditional, unconditional,
open, ZFS, P(\lambda), zero-free, GRH): Section 9 (2307-2325) speaks of
$P(\lambda)$ as the hypothesis of the repository note and of the
obstruction analysis; "an unconditional proof of that estimate would
need zero-free-strip input of the strength assumed in Section 10"
(2320-2322) is a description of the route and remains true now that the
input exists. "No form of GRH enters" (69, 111, 2250, 2264) are about
Part I's proof. The word "open" of Part II is gone. One sentence is
left behind: line 2379-2380, "Theorem~\ref{thm:strip} is conditional
and concerns the weights $W(q/Q)$" (the Johns paragraph of Section 9).
With the hypothesis now a theorem, "is conditional" without
qualification is the reading the 7 December note was written to
prevent. MINOR POINT 3.

## 4. The currency sentences

- Introduction 180-185 and Section 2 note 719-731 against
  after-grh/paper/grh-family-simple-zeros.tex (abstract, lines 133-143):
  prime $q \ge 3$, $T \ge 2$, nonprincipal characters, ordinate in
  $[-T,T]$ or $(T,2T]$, $0.679235 - O(E)$ simple, $0.839617 - O(E)$
  distinct, proportions of zeros counted with multiplicity, $E =
  \mathcal L\log T/T + 1/\mathcal L$, $\mathcal L = \log(qT)$, implied
  constants absolute and not computed, GRH(q) used and "holds for every
  $q$ by a theorem of a Lean 4 development released on 20 November 2026".
  All match. $E = O(1/\log q)$ at $T = (\log q)^{2+\varepsilon_0}$: yes.
  "In the window of Theorem 1.1": the short paper covers $(T,2T]$ at
  $T = (\log q)^A$, every fixed $A > 1$. Match.
- Against after-grh/paper1/cgg-family.tex (Theorem 1.1, lines 89-99;
  Corollary 1.2, 117-128): under GRH, $\sum N_s(T,\chi) \ge (19/27 -
  o(1))\sum N(T,\chi)$ for $|\gamma| \le T$, uniformly for $(\log
  q)^{1/2+\varepsilon_0} \le T \le (\log q)^A$; Corollary 1.2 removes the
  hypothesis by LFunction_eq_zero_re. The dyadic interval appears in
  paper 1 only in its account of Hua-Yang (lines 189-195). "States no
  bound for $(T,2T]$": true. 19/27 is attached in both places to
  $|\gamma| \le T$ and to [Pru26c], never to the dyadic interval or to
  Theorem 1.1; Theorem 1.1 keeps 2/3.
- D'Souza (670-681) against dsouza-assessment/README.md (header, Section
  1 table, lines 86-100, Section 8): primitive characters of modulus
  $1 < q \le Q$; $T = (\log Q)^{r_0+\varepsilon}$, $r_0 \ge 3$; Thm 1.1
  $0.7235 - c\log\log Q/\log Q$ with no hypothesis; Thm 1.2
  $0.9059137927 - c(\log Q)^{-\theta}$, $0 < \theta < 503/1994$, under (J)
  Jutila 1977 and (M) Montgomery 1969, both published, carried by the
  Lean statement as ZeroDensityInput; unrefereed, AI-produced by its own
  statement; prime moduli a subfamily of density about $1/\log Q$;
  "neither" bears on one prime modulus. All match. The tag/commit/date
  in the bibitem (v1.0, c8fee8e, 3 October 2026) match the README.
  Section 8's recommendation to name the August predecessor is not
  followed; the record says why (one sentence; REVIEW-2's caveat). This
  is a scope choice, not an error.
- Xu (728-731) as quoted in the critique (Theorem 1: 0.7127406684 under
  RH; Proposition 3: 0.93508798998 under GRH in the CLLR setting): match.
  "Which the theorem of Section 10 covers at modulus 1": the note says
  every modulus; $\chi = 1 \bmod 1$ is $\zeta$. Match. Xu's paper itself
  was not reopened here.
- Liu clause (705-707): "(now a theorem; see the note of 7 December 2026
  in Section 10)"; the Hardy-Littlewood hypothesis of Corollary 5 stays.
  As decided.
- Bibitems (4347-4381): Pru26s title matches the short paper's \title;
  doi 24903044 version 3, 6 December 2026 matches WORKLOG 06/12 20:17.
  Pru26c title matches cgg-family.tex \title (line 38); doi 24908201
  version 1, 6 December 2026 matches PLAN.md line 611. Xu identical to
  paper 1's entry. LeanRelease, LeanStatement, Sutherland identical to
  the short paper's (lines 1093-1102, 1131-1133) plus "See Section 10" on
  LeanRelease. DSouza follows paper 1's entry with tag, commit, date
  added. MINOR POINT 6: the new entries use \url while the two existing
  URLs of the bibliography (lines 4289, 4344) use \texttt; the faces
  print alike but the markup is now mixed.

## 5. Scope words, regressions, repetitions, Section 8

Every changed sentence was read for the watchlist (all, only, exactly,
at most, at least, every, unique, uniform, single, some). Deliberate
changes, all verified above: "uniformly" now governs $O(1/L)$ only
(F3); "unique" rescoped to the slice and to scalars (F11); "all
bandwidth-one certificates" narrowed (F5, see point 2: narrowed further
than the source warrants); "only" scoped to the diagonal method (F6);
"only" new in "read by AI referees only" (verified); "every" in the 7
December note ("every Dirichlet character, of every modulus, every $s$
with $\Re s > 1/2$", with the principal-character pole excepted) is the
theorem's scope; "neither ... nor" in the D'Souza sentence (verified
against the README). No other scope word changed; none of the changed
sentences weakens a claim the proof needs.

Nothing was made worse mathematically. Register: the new sentences
narrate no process except the status phrases option (A) requires
("written ... at the level of an architecture", "read by AI referees
only"), which appear twice (Introduction 196-198 and Section 10
2471-2473). The Introduction's copy is a summary and the duplication is
tolerable; if one is to go, it is the Introduction's "at the level of
an architecture" (keep "is not proved in this article").

Section 8 (2222-2278): every earlier batch of changes is recorded there
with who read it ("The text of 21 November 2026 was then read end to end
by one instance that had not seen it ..."). The 7 December changes come
from a review by an AI of another model family, checked finding by
finding, applied by one instance and read by another; Section 8 says
nothing of it, so a reader of Section 8 would take the 7 December text
to have had no reading. The repository rule (an AI review is never
called "external review" without naming the model family) applies.
MINOR POINT 4.

## 6. Points and replacements

**Point 1 (F3, rounding with ellipsis), lines 3736-3737 and 3742.**
Replace
"$K_{\mathrm{MT}}(1) = 0.704570\ldots$ and $K_{\mathrm{MT}}(0.9) = 0.847935\ldots$, against
$4/3 + 0.6429136\ldots/L$ for the flat"
by
"$K_{\mathrm{MT}}(1) = 0.7045697\ldots$ and $K_{\mathrm{MT}}(0.9) = 0.8479355\ldots$, against
$4/3 + 0.6429135\ldots/L$ for the flat"
and in the footnote (3742) "the rate constant $K_{\mathrm{MT}}(1) =
0.704570\ldots$" by "the rate constant $K_{\mathrm{MT}}(1) =
0.7045697\ldots$". (Values: 0.70456979842, 0.84793552843,
0.64291355005; the third was derived and recomputed here, first-order
term $-\tfrac23\int_0^1(1-\varrho_B^2) = -0.386023$ plus $2J = 1.028937$.)

**Point 2 (F5, the ceiling's class), lines 3801-3807.** Replace
"For certificates of the bandwidth-one class of \cite[\S7.2]{AF26}, with
windows $r$ satisfying its condition $|r'(1)| + \int_0^1|r''| < 8.2$,
that source gives the ceiling $0.6819$, resting on form-factor
enclosures certified by interval arithmetic and not by the Lean kernel;
the variant closes $0.0058$ of the $0.0152$ between Theorem~1.1's $2/3$
and that ceiling. Within that class the remaining $0.0094$ is not a
window question but a moment question, and"
by
"The ceiling over all bandwidth-one certificates of \cite[\S7.2]{AF26}
is $p_0 \le 0.6818287$ there, the proportion $N_0^s/N$ averaged over
the explicit $256$-periodic law of that section, whose form-factor
enclosures are certified by interval arithmetic and not by the Lean
kernel; for a window $r$ with $|r'(1)| + \int_0^1|r''| < 8.2$ its Lean
theorem bounds the window certificate by $p_0 +
2.55\cdot10^{-6}\bigl(|r'(1)| + \int_0^1|r''|\bigr) < 0.6819$. The
variant closes $0.0058$ of the $0.0152$ between Theorem~1.1's $2/3$ and
that ceiling. The remaining $0.0094$ is not a window question but a
moment question, and"
(Source: AF26 v2 p. 13-14, "$p_0 := 1 - a_N$ ... rounded up, $p_0 \le
0.6818287$: configuration-wise validity of the certificate gives
$E_L[p] \le E_L[N_0^s/N] = 1 - a_N$".)

**Point 3 (Part II, stale "conditional"), lines 2379-2380.** Replace
"Theorem~\ref{thm:strip} is conditional and concerns the weights
$W(q/Q)$;" by "Theorem~\ref{thm:strip} is stated under $\mathrm{ZFS}$
and concerns the weights $W(q/Q)$;".

**Point 4 (Section 8), after line 2272 ("had not written them.").** Add:
"The text of 21 November was then reviewed by an AI of another model
family (OpenAI's ChatGPT~6 Pro); each of its findings was checked
against the text and the cited sources before it was applied or
rejected, and the changes of 7 December 2026 that resulted were read by
an instance that had not written them."

**Point 5 (F1 wording), lines 4103.** Replace "With the unrounded roots
of Table~2 this is" by "With the roots in parentheses in Table~2 this
is". (The table's caption sentence, line 4079, now says those roots are
given to two decimals; $2\times313.01 = 626.02$ is the computation
actually shown.)

**Point 6 (bibliography markup), lines 4289 and 4344.** Replace
"\texttt{https://www.anthropic.com/research/riemann-zeta}" by
"\url{https://www.anthropic.com/research/riemann-zeta}" and
"\texttt{https://hexagonmath.org/2611.00509v1}" by
"\url{https://hexagonmath.org/2611.00509v1}", so that every URL of the
bibliography is \url (hyperref is loaded; the face is the same).

## 7. Not checked here

Connes's normalization (F4; the critique read the source, this check
did not); Sutherland's page (not refetched; the theorem names are taken
from the critique and the short paper); Xu's and D'Souza's papers
themselves (the sentences were checked against the critique's quotation
and dsouza-assessment/README.md, as instructed); the window condition
$|r'(1)| + \int|r''| < 8.2$ for the article's own windows (the text does
not need it); the Part II repository modules beyond what the sentence
claims of them; the PDF beyond the consistency checker's 15-statement
cross-check (54 pages, builds).
