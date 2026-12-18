# Changes applied to latex/family-theorem.tex from the critique of the ChatGPT report (Version 2.6-draft)

Written 7 December 2026, 00:27 CET (output of `date`), by one Claude
subagent (Opus) applying external-review/openai-critique-v26.md. The
ChatGPT report (external-review/openai-report-v26.md) was not used as a
source; the critique governs. Nothing is committed. The full diff is
external-review/v26-review/applied.diff.txt (`git diff -- latex/`,
which also lists the rebuilt PDF as a binary change).

Line numbers are those of latex/family-theorem.tex after the change.
latex/review-package.tex is not touched: no change reaches thmE,
corbridge, lemRT or lemOD (checker rule 1e: 4 mirrored statements
compared, PASS). No theorem, lemma, proposition or corollary statement
changed; scripts/math_freeze_check.py against HEAD reports exactly one
changed frozen block, Table 2 (own finding 1 below), 119 blocks before
and after.

Checks after the last edit: `python3 scripts/check_consistency.py`
PASS (0 failures, the 3 warnings of HEAD); `tectonic
family-theorem.tex` builds, 54 pages (53 at HEAD), no undefined
reference, three overfull vboxes under 2pt at page breaks (HEAD has one
of 2.7pt); `scripts/prose_lint.py`: no blocklist hit, the four REPEAT
lines of HEAD and nothing new; the NEARDUP pair of HEAD (the two
circular main-term sentences) is gone.

## Findings with verdict ACCEPT / ACCEPT, OTHER FIX

### 1. Roots and squared thresholds (lines 4075, 4103-4107)

Old: "The exact largest roots are given in parentheses; the quoted
thresholds round them \emph{up}."
New: "The largest roots are given in parentheses to two decimals; the
quoted thresholds round them \emph{up}."

Old: "... needs the square, $Q > q_0(\varepsilon_0)^2$: $Q > 10^{627}$,
$10^{296}$, $10^{142}$. These are the squares of the exact roots
$10^{626.02}$, $10^{295.01}$, $10^{141.03}$, again rounded up, which is
why the first is not twice the rounded exponent above."
New (critique's text): "... needs the square of a threshold. With the
unrounded roots of Table~2 this is $Q > 10^{627}$, $10^{296}$,
$10^{142}$ (the squares $10^{626.02}$, $10^{295.01}$, $10^{141.03}$,
rounded up); the square of the rounded $10^{314}$ would read
$10^{628}$."
Corollary 1.2 unchanged.

### 2. A/9 (line 3626)

Old: "Summing the geometric series at $A/9 \le 0.0327364$,"
New: "Summing the geometric series at $A/9 \le 5\sqrt2/216 <
0.03273643$ ($\lambda = 1$, $L = 6$),"

### 3. The 1/L coefficients of D.5 (lines 3733-3745)

Old: "$m_\lambda(\ldots) = m^*(\lambda) + 0.704570/L + O(L^{-2})$ at
$\lambda = 1$, and $+0.847935/L$ at $\lambda = 0.9$, against $4/3 +
0.6429136/L$ for the flat profile."
New: "$m_\lambda(\ldots) = m^*(\lambda) + K_{\mathrm{MT}}(\lambda)/L +
O(L^{-2})$ for each fixed $\lambda$, with $K_{\mathrm{MT}}(\lambda) =
\lambda\cot^2(\lambda/\sqrt2)\int_0^1(1-\varrho_B(y)^2)^2\,dy$,
$K_{\mathrm{MT}}(1) = 0.704570\ldots$ and $K_{\mathrm{MT}}(0.9) =
0.847935\ldots$, against $4/3 + 0.6429136\ldots/L$ for the flat
profile."
Old: "These expansions hold uniformly for $\lambda \in [1/2, 1]$, with a
coefficient of $1/L$ continuous in $\lambda$: the functional"
New: "The $O(1/L)$ holds uniformly for $\lambda \in [1/2, 1]$: the
functional"

Notation: the critique's $K(\lambda)$ is written $K_{\mathrm{MT}}(\lambda)$
because $K$ already names the kernels $K_d$, $K_\infty$ of Appendix B
(and the critique's own findings call it $K_{\mathrm{MT}}$). The closed
form was recomputed here (mpmath, 20 digits): $J = 0.51446846722$,
$K_{\mathrm{MT}}(1) = 0.70456979842$, $K_{\mathrm{MT}}(0.9) =
0.84793552843$, in agreement with the critique and with the
Richardson values 0.7045697 and 0.8479354 of mt_window_constants.py
recorded in window-hunt-verification.md Section 6. The closed form is
the verifier's derivation (first variation of $N/D$ at $\psi^*$); it is
cited here on the caller's instruction and has not had a separate
hostile check beyond that numerical agreement.

### 4. Remark 3.6 (lines 1212-1215, 1247-1250)

Old: "$\widehat\eta(\tilde\chi,\rho) = \int\eta(g)\tilde\chi(g)|g|^{\rho}\,d^*g$
over the zeros"
New: "... $d^*g$, with $d^*g$ the Haar measure normalized as in
\cite{Connes99}, over $\mathbb Q$ the measure $d\kappa\,dt/t$ with
$\int_{\hat{\mathbb Z}^\times}d\kappa = 1$, over the zeros"
Old: "which after the tail passage of Section~\ref{sec:assembly} are those
of the full form."
New: "which differ from those of the full form by the tail errors of
Step~4 of the proof of Lemma~\ref{lem:ranktrace}."
(The critique's "Step~4 of its proof" is made explicit, since "its"
could be read as the full form.)

### 5 and 6. The 0.6819 ceiling and the higher moments (lines 3801-3811)

Old: "The ceiling over the wider class of all bandwidth-one certificates
is $\le 0.6819$ \cite[\S7.2]{AF26}, so the variant closes $0.0058$ of
the $0.0152$ that separates Theorem~1.1's $2/3$ from that ceiling. The
remaining $0.0094$ is not a window question but a moment question, and
by \cite[\S7.2(e)]{AF26} the higher moments are unavailable
unconditionally in this range."
New: "For certificates of the bandwidth-one class of \cite[\S7.2]{AF26},
with windows $r$ satisfying its condition $|r'(1)| + \int_0^1|r''| <
8.2$, that source gives the ceiling $0.6819$, resting on form-factor
enclosures certified by interval arithmetic and not by the Lean kernel;
the variant closes $0.0058$ of the $0.0152$ between Theorem~1.1's $2/3$
and that ceiling. Within that class the remaining $0.0094$ is not a
window question but a moment question, and the diagonal method of
\cite[\S5]{AF26} evaluates the $k$-th trace moment only in the
Rudnick--Sarnak range \cite[\S7.2(e)]{AF26}, $X^k \le
T^{2-\varepsilon}$ for $\zeta$ at height $T$, which at bandwidth near
one leaves $k \le 2$."

Deviation from the critique's Finding 6 text: the critique writes "only
for $X^k \le T^{2-\varepsilon}$". In this article $T$ is the
polylogarithmic height and $X = (qT/2\pi)^\lambda \gg T^2$, so the bare
inequality would read false in the article's notation. AF26 Section
7.2(e) (checked in the local copy alpoge-furman-2608.13637v2.pdf, p. 13)
states the range for $\zeta$ at height $T$ and adds "at $X \asymp T$
this allows only $k = 1$"; "at bandwidth near one leaves $k \le 2$" is
the same range at $X = T^\lambda$, $\lambda < 1$. The words "for
$\zeta$ at height $T$" place the inequality in the source's notation.
The 8.2 condition and the interval-arithmetic status were checked
against the same page.

### 7. Sign of the principal-character correction (lines 3164-3171)

Old: "... (Lemma~F, Step~4). Against $\Phi(\tau-\tau')^2$ over $I \times
I$ it has no sign, and must be estimated."
New (critique's text): "... (Lemma~F, Step~4); against
$\Phi(\tau-\tau')^2$ over $I \times I$ it is nonpositive as well, since
$\Phi^2 = \widehat g$ with $g = \varphi^2 \star \varphi^2 \ge 0$. The
residual $\mathcal O_1 + \mathcal O_2$ that remains once $D$ is merged
into Lemma~\ref{lem:diag}'s coefficient has no sign, and is estimated
in absolute value."
Checked: $\Phi$ is the transform of $\varphi^2$ in the article's
normalization ($|\Phi(x)| \le \|(\varphi^2)'\|_1/|x|$ at line 2190,
$\int\Phi^2 = 2\pi bL$ by Plancherel at line 1539), so $\Phi^2$ is the
transform of $g$.

### 8. The main-term lower bound (lines 3069-3078, 3260-3263, 2045-2047)

Check made first, as instructed (Lemma~4.1, Step~3, and B.7). The
averaged kernel of B.6 is $W = \avg_\chi[\nu_\chi\nu_\chi']$ with
$\nu_\chi = \mu_{\kappa(\chi)} + P_{X,\chi}$, so the cross terms are
$\avg_\chi[\mu_{\kappa(\chi)}(\tau)P_{X,\chi}(\tau')]$ and depend on the
parity. Split by parity (B.7, "Parity blocks"): the class part carries
the residues $n \equiv \pm 1 \pmod q$, at most $X/q + 1$ of each with
$n \ge q-1$, which the count of Lemma~4.1, Step~3(i), bounds by $\ll
\log X(\sqrt X/q + q^{-1/2})$ pointwise; against $\int\Phi^2 = 2\pi bL$
over $I$ and $\mu_\kappa \ll l$ this is $\ll LTl^2(\sqrt X/q +
q^{-1/2}) = o(LTl^2)$ on the scale of $\bar M$, since $\sqrt X/q \le
q^{-1/2}T^{1/2}$ for $\lambda \le 1$. The $-(q-2)^{-1}$ correction part
is B.7, "Scope, cross terms" (1): $\ll l\sqrt X/(q-2)$. So the cross
term is $o(LTl^2)$ as needed, and the sentence was written. The
critique's phrase "the archimedean--prime cross term of
Lemma~\ref{lem:trace}, Step~3" alone would not cover the parity split
or the correction; the written sentence names both sources. The
diagonal's main term $(T/\pi)\sum\Lambda(n)^2n^{-1}g(\log n)$ is
nonnegative since $g \ge 0$.

B.6, old: "The main-term \emph{lower} bound, which asserts no prime-part
cancellation in $\bar M$, is the main-term comparison of B.7."
New: "The main term is at least its archimedean part up to a factor $1
- o(1)$. On the scale of $\bar M$, its prime part is the diagonal of
Lemma~\ref{lem:diag}, whose main term is nonnegative since $g \ge 0$,
together with the congruence classes of Lemma~\ref{lem:offdiag} and the
sums $\mathcal O_1$, $\mathcal O_2$ of B.7; the $\mu_\kappa \times P$
cross terms consist of the terms with $n \equiv \pm1 \pmod q$, counted
as in Lemma~\ref{lem:trace}, Step~3(i), and the correction of B.7,
\emph{Scope}~(1). Apart from the diagonal main term, all of these are
$o(LTl^2)$ in absolute value."

B.7, old: "On that scale the main term is $\bar M \asymp (b/2\pi)LTl^2$
(B.6: $L^2\bar M \asymp (b/2\pi)L^3Tl^2$)."
New: "On that scale the archimedean part of the main term is
$(b/2\pi)LTl^2(1+o(1))$, and $\bar M$ is at least this up to $1 - o(1)$
(B.6)."

Not in the critique, same circularity: the proof of Proposition G1,
condition (iii) (line 2045-2047), old "is the main-term comparison of
Appendix~B.7.", new "is the one stated in Appendix~B.6." Lines 1536,
1804, 1868 and 1964 (now shifted) state $\bar M \asymp (b/2\pi)LTl^2$
with their citations and are unchanged, as the critique says.

### 9. The 3.0e-3 comparison (lines 1498-1502)

Old: "... by less than $3.0\cdot10^{-3}$ at $\log q = 100$
($3.1\cdot10^{-3}$ at $\varepsilon_0 = 1$), at $C = 2 + \varepsilon_0$."
New (critique's text): "... by less than $3.0\cdot10^{-3}$ at $\log q =
100$, $\varepsilon_0 = 0.5$ and $C = 2.5$, and by less than
$3.1\cdot10^{-3}$ at $\varepsilon_0 = 1$, $C = 3$ ($3.2\cdot10^{-3}$
at $\varepsilon_0 = 2$, $C = 4$)."

### 10. Per-character size of the Gram matrix (lines 903-908)

Old: "No per-character bound on $\Frob{\Ghat_\chi}$ beyond this is
available. A single character with an off-line zero high in the strip
inside $I'$ would make $\Frob{\Ghat_\chi}$ a power of $q$, and excluding
that is the theorem's conclusion, not its hypothesis. The factor is
therefore controlled in family average only."
New: "No per-character bound on $\Frob{\Ghat_\chi}$ beyond this is
available: an off-line zero with height in $I'$ and real part near $1$
enters $G_\chi$ through factors $\widehat\varphi(\gamma_\rho - \tau_k)$
of modulus up to $L\e^{L/4}$, a power of $q$, and nothing here excludes
it for an individual character. The factor is therefore controlled in
family average only."

Deviation from the critique's text, which says "contributes entries of
size up to $\e^{L/4}$". The critique's own computation bounds one factor,
$|\widehat\varphi(\gamma - \tau_k)| \le \int\varphi\,\e^{|y|L/2} \le
L\e^{L/4}$. An entry of $G_\chi$ (line 259) is a product of two such
factors, so the natural bound for an entry is $L^2\e^{L/2}$ (and
$2\e^{L/2}$ after the normalization $1/(aL^2)$, $a \ge 1/2$); "entries
of size up to $\e^{L/4}$" would understate it. The sentence now states
the per-factor bound, which is the critique's computation.

### 11. MT normalization statements (lines 3794-3798, 3911-3916)

(i) Old: "The functional is therefore coercive and strictly convex, so
$\psi^*_\lambda = \cos(\sqrt2\,\lambda s)$ is the \emph{unique global}
minimiser over $L^2$, every admissibility constraint being inactive
there."
New (critique's text): "The functional is therefore coercive and
strictly convex on the slice, so $\psi^*_\lambda/\int\psi^*_\lambda$ is
its unique minimiser there and $\psi^*_\lambda = \cos(\sqrt2\,\lambda
s)$ minimises $m_\lambda$ over $L^2$ uniquely up to a nonzero scalar,
every admissibility constraint being inactive there."

(ii) Old: "so the interval $[1-2w/L, 1]$ of $b$ is simply replaced by
this value. The limit is independent of $L$, $q$ and $\chi$, and"
New (critique's text): "so $b = b_*(\lambda) + O(1/L)$ with
$b_*(\lambda) := \frac12\bigl(1 + \sin(\sqrt2\lambda)/(\sqrt2\lambda)
\bigr)$, and $0 < b \le b_*(\lambda) \le 1$, since the ramp only lowers
$\varphi_{\mathrm{MT}}^4$, on two intervals of length $1/L$; for $L \ge
6$ and $\lambda \le 1$, $b \ge b_*(1) - 1/3 > 0.51$. The limit is
independent of $L$, $q$ and $\chi$, and"

### 12. The Hua-Yang rate (lines 627-633)

Old: "Neither paper displays a rate at the Montgomery--Taylor constant;
\cite{HY26b} quantifies every error term except the passage to the
limiting bandwidth, and after a check of uniformity in $\lambda$, which
it does not make, its estimates give $0.6725\ldots - O(\log\log q/\log
q)$ at $T = (\log q)^{2+\varepsilon}$."
New (critique's text): "Neither paper displays a rate at the
Montgomery--Taylor constant. \cite{HY26b} quantifies every error term
for fixed $\lambda < 1$ and lets $\lambda \to 1$ only after $q \to
\infty$ (its Lemma~2.5 and Section~9); whether its estimates give
$0.6725\ldots - O(\log\log q/\log q)$ at $T = (\log q)^{2+\varepsilon}$
depends on their uniformity in $\lambda$, which is not examined there."

### 14. "Not all k <= Q" (line 2412-2413)

Old: "(exponent $\lambda - 1 + \delta$, not all $k \le Q$)"
New: "(exponent $\lambda - 1 + \delta$, below $1$ for $\delta < 2 -
\lambda$)"

### 15. "Adds on the line" (lines 2414-2417)

Old: "The conclusion adds \emph{on the line} to CLLR's GRH-conditional
\emph{simple}."
New (critique's text): "Under GRH the zeros lie on the line by
hypothesis; here \emph{on the line} is part of the conclusion, under a
hypothesis that admits off-line zeros with $\beta \le 1/\lambda$."

## Own findings of the verifier

- Table 2 (lines 4067-4070). Old row $\varepsilon_0 = 1$: "A7 (the
  Gevrey tail, with $C_\varrho^2 \le 6.56\cdot 10^{8}$ restored)"; old
  row $\varepsilon_0 = 2$: "A7". New: all three rows "A7 (the Gevrey
  tail)". The removed parenthesis carried the constant; D.8 (line 3927)
  referred to "the constant $6.56\cdot10^8$ of Table~2", now "the
  constant $C_\varrho^2 \le 6.56\cdot10^8$" (the constant is stated at
  line 1134 and A7 of Table 1 defines $C_\varrho$).
- D.5 footnote (line 3742). Old: "the rate constant $0.704570$"; new:
  "the rate constant $K_{\mathrm{MT}}(1) = 0.704570\ldots$". The footnote
  does not claim that the repository's "cotangent-identity evaluation"
  used the closed form of Finding 3; window-hunt-verification.md Section
  6 records a Richardson value, so only the name is added.

## Decisions on the FOR FREDRIK items

### 13 + 16, option (A)

- Abstract (lines 82-86). Old: "is stated under a zero-free-strip
  hypothesis; Johns ..."; new: "is stated under a zero-free-strip
  hypothesis, which now holds, with a prime-side implication that is
  outlined and not proved here; Johns ...".
- Introduction (lines 192-199). Old: "A zero-free strip $\beta >
  1/\lambda$ for conductors up to $Q^{\lambda - 1 + \delta}$ at
  polylogarithmic height yields the proportion $H_2(\lambda)$ of simple
  on-line zeros for the $W(q/Q)$-averaged family of primitive
  characters, hence $11/12$ as $\lambda \to 2$." New:
  "Theorem~\ref{thm:strip} deduces the proportion $H_2(\lambda)$ of
  simple on-line zeros for the $W(q/Q)$-averaged family of primitive
  characters, hence $11/12$ as $\lambda \to 2$, from a zero-free strip
  $\beta > 1/\lambda$ for conductors up to $Q^{\lambda - 1 + \delta}$
  at polylogarithmic height, through a prime-side implication that is
  written in the repository at the level of an architecture and is not
  proved in this article; the strip itself now holds
  (Section~\ref{sec:stripthm})."
- Section 7, last paragraph (lines 2211-2220). Old: "Part~II is
  \emph{separately} conditional, and its open items are not covered by
  Propositions G1--G3. Theorem S assumes ZFS, and its prime side is the
  named hypothesis $P(\lambda)$ rather than Section 6's reduction
  (Section 10, \emph{Proof architecture}). The prime-side hypothesis
  $P(\lambda)$ of Section 9 remains open; the paragraph of 15 November
  there records a route to unconditional bounds that does not use it."
  New: "Part~II rests on inputs of its own, which Propositions G1--G3 do
  not cover. Theorem S assumes ZFS, and its prime side is the named
  hypothesis $P(\lambda)$ rather than Section 6's reduction. The
  prime-side hypothesis $P(\lambda)$ of Section 9, and the implication
  from ZFS to it, are not proved in this article (Section 10,
  \emph{Proof architecture}); the paragraph of 15 November in Section 9
  records a route to unconditional bounds that does not use
  $P(\lambda)$."
- Section 10, "Imports from Part I", end (lines 2461-2464). Old: "It is
  $P(\lambda)$ that ZFS is invoked to discharge. Theorem S therefore
  assumes $P(\lambda)$-under-ZFS at bandwidth $\lambda$; it does not
  transport Section 6 past its declared scope." New: "It is
  $P(\lambda)$, at bandwidth $\lambda$, that ZFS is invoked to
  discharge, and the proof of Theorem S does not transport Section 6
  past its declared scope."
- Section 10, "Proof architecture" (lines 2466-2474), the one place
  that states the status of the implication. Old footnote: "The full
  module-by-module account is the repository file strip-theorem.md; the
  endpoint values of $H_2$ are Lean-checked (certificate_one,
  certificate_two)." New footnote: "The endpoint values of $H_2$ are
  Lean-checked (certificate_one, certificate_two)." New first sentences
  of the paragraph: "The implication from $\mathrm{ZFS}(\lambda,
  \delta, B)$ to $P(\lambda)$ used in the proof of
  Theorem~\ref{thm:strip} is written, module by module, in the
  repository file \texttt{strip-theorem.md} (\S\S2, 4 and~5) at the
  level of an architecture; it has been read by AI referees only and is
  not part of this article. Its outline is as follows."
- Section 10, end, dated note (lines 2502-2517), new: "\emph{Added 7
  December 2026.} By a theorem of a Lean~4 development released on 20
  November 2026 \cite{LeanRelease}, whose proof has been accepted by
  several independent proof checkers \cite{Sutherland},[footnote: The
  theorems LFunction_ne_zero_of_half_lt_re and LFunction_eq_zero_re of
  \cite{LeanRelease}, as listed in \cite{Sutherland}; see also
  \cite{LeanStatement}. The development was not built for this
  article.] $L(s,\chi) \ne 0$ for every Dirichlet character $\chi$, of
  every modulus, and every $s$ with $\Re s > 1/2$, the pole at $s = 1$
  of the principal characters excepted; this is the generalized Riemann
  hypothesis for Dirichlet $L$-functions, and it gives
  $\mathrm{ZFS}(\lambda, \delta, B)$ for every $\lambda \in (1,2)$,
  $\delta > 0$ and $B$. This article does not claim the bound of
  Theorem~\ref{thm:strip} without hypothesis, because the implication
  from ZFS to $P(\lambda)$ on which its proof rests is not proved
  here." The wording "released ... accepted by several independent
  proof checkers" is the short paper's (grh-family-simple-zeros.tex,
  lines 135-137) and paper 1's (cgg-family.tex, lines 123-125). The
  Lean identifiers are in a footnote (audit-log rule).
- Theorem S's statement is unchanged. The word "unconditional" is
  nowhere used of Part II. Section 9 (part2-inertia-port.md paragraph,
  obstruction analysis) is unchanged; its sentences are about the
  hypothesis $P(\lambda)$ and the route analysed, and stay true.

### 17. Liu (lines 705-707)

Old: "Its statements on simple zeros assume the generalized Riemann
hypothesis: for $f \ge 0$ ..."
New: "Its statements on simple zeros assume the generalized Riemann
hypothesis (now a theorem; see the note of 7 December 2026 in
Section~\ref{sec:stripthm}): for $f \ge 0$ ..." The Hardy-Littlewood
hypothesis of Liu's Corollary 5 stays.

### 18. The author's two later papers (lines 180-185, 719-731)

Introduction, new sentence at the end of the prime-modulus paragraph:
"\emph{Added 7 December 2026.} Two later papers by the author treat
the same family with the generalized Riemann hypothesis, now a theorem,
and give at least $0.679235 - O(1/\log q)$ simple and $0.839617 -
O(1/\log q)$ distinct zeros in the window of Theorem~1.1 \cite{Pru26s},
and $19/27 - o(1)$ simple zeros with $|\gamma| \le T$ \cite{Pru26c}
(Section~\ref{sec:prior})."

Section 2, new paragraph after the Liu note: "\emph{Note added 7
December 2026.} Two later papers by the author treat the family of
Theorem~1.1 with the generalized Riemann hypothesis. For every prime
$q \ge 3$ and $T \ge 2$, \cite{Pru26s} bounds the simple zeros with
ordinate in $[-T,T]$, or in $(T,2T]$, below by $0.679235 - O(E)$ and
the distinct ones by $0.839617 - O(E)$, as proportions of the zeros
counted with multiplicity, with $E = \log(qT)\log T/T + 1/\log(qT)$ and
absolute implied constants that are not computed, so that $E = O(1/\log
q)$ at $T = (\log q)^{2+\varepsilon_0}$; \cite{Pru26c} gives at least
$19/27 - o(1)$ simple zeros among those with $|\gamma| \le T$,
uniformly for $(\log q)^{1/2+\varepsilon_0} \le T \le (\log q)^A$, and
states no bound for $(T,2T]$." (The Xu sentence of item 20 follows in
the same paragraph.) Facts from the abstract and Section 1 of
after-grh/paper/grh-family-simple-zeros.tex (version 3, 6 December
2026) and Theorem 1.1 and Corollary 1.2 of after-grh/paper1/cgg-family.tex
(version 1, 6 December 2026). Theorem 1.1 keeps 2/3; 19/27 is stated
only for $|\gamma| \le T$.

### 19. D'Souza (lines 670-681)

New paragraph after the Johns paragraph: "D'Souza \cite{DSouza} treats
the unweighted family of the primitive characters of modulus $1 < q \le
Q$ at $T = (\log Q)^{r_0+\varepsilon}$, $r_0 \ge 3$, and states at least
$0.7235 - c\log\log Q/\log Q$ simple zeros on the critical line without
hypothesis, and at least $0.9059137927 - c(\log Q)^{-\theta}$, $0 <
\theta < 503/1994$, under two published zero-density estimates, of
Jutila and of Montgomery, which its Lean statement carries as
hypotheses; it is unrefereed and AI-produced by its own statement, its
formalization was not rebuilt here, and its family contains the prime
moduli only as a subfamily of density about $1/\log Q$, so it bears
neither on Theorem~1.1 nor on Corollary~\ref{cor:bridge}." Facts from
dsouza-assessment/README.md (header, Sections 1, 6 and 8). Only the
release v1.0 is named; the predecessor (RH-72, August 2026) that
Section 8 item 1 also recommends naming is not, since the decision asks
for one sentence and REVIEW-2.md correction (3) attaches a caveat to
"earliest written proof". Not dated: the release (3 October 2026)
precedes the 21 November text.

### 20. Xu (lines 728-731)

In the dated note of item 18: "For $\zeta$, Xu \cite{Xu} states under
the Riemann hypothesis, which the theorem of Section~\ref{sec:stripthm}
covers at modulus~$1$, that at least $0.7127406684$ of the zeros are
simple, and under the generalized Riemann hypothesis at least
$0.93508798998$ simple zeros in the low-lying setting of \cite{CLLR}
(its Proposition~3), which is not the window of Theorem~1.1; its proofs
were not checked here."

### Bibliography (lines 4347-4381) and date (line 53)

New bibitems DSouza, Pru26s, Pru26c, Xu, LeanRelease, LeanStatement,
Sutherland, after Liu26. The three Lean items are copied from the short
paper's bibliography (lines 1093-1102, 1131-1133) with "See Section 10"
added to LeanRelease; DSouza and Xu follow paper 1's entries
(cgg-family.tex 2291-2294, 2369-2371) with tag and commit from the
README. New URLs use \url (hyperref is loaded) so that they break and
`~` needs no escape; they print in the same typewriter face as the
existing \texttt URLs. Date line: "Version 2.6-draft, November 21, 2026"
to "Version 2.6-draft, 7 December 2026"; the build-id line (4208) is
untouched.

## Deleted-fact ledger

Every deleted or shortened sentence with mathematical content:

1. "exact largest roots" (F1): (d) corrected, not deleted: the roots are
   two-decimal approximations; the fact "rounded up" is retained.
2. "which is why the first is not twice the rounded exponent above"
   (F1): (a) replaced by the explicit "the square of the rounded
   $10^{314}$ would read $10^{628}$", the same information.
3. "$A/9 \le 0.0327364$" (F2): (d) corrected to $5\sqrt2/216 <
   0.03273643$; downstream constants unchanged (critique recomputed).
4. "$0.704570/L$", "$+0.847935/L$" (F3): (d) retained as
   $K_{\mathrm{MT}}(1) = 0.704570\ldots$, $K_{\mathrm{MT}}(0.9) =
   0.847935\ldots$ with the closed form.
5. "with a coefficient of $1/L$ continuous in $\lambda$" and the
   uniformity of the expansions (F3): removed as an assertion the
   support-size argument does not prove (critique F3 (ii)); the uniform
   $O(1/L)$ the theorem needs is retained; continuity of
   $K_{\mathrm{MT}}$ in $\lambda$ is visible from the closed form.
6. "after the tail passage of Section 5 are those of the full form"
   (F4): (d) corrected to "differ ... by the tail errors of Step 4".
7. "($3.1\cdot10^{-3}$ at $\varepsilon_0 = 1$), at $C = 2 +
   \varepsilon_0$" (F9): (d) retained and completed with the
   $\varepsilon_0$, $C$ pairs.
8. "would make $\Frob{\Ghat_\chi}$ a power of $q$, and excluding that is
   the theorem's conclusion, not its hypothesis" (F10): the first half
   (d) retained as an upper bound ("a power of $q$"); the second half
   removed as false (the theorem excludes no individual zero).
9. "\emph{unique global} minimiser over $L^2$" (F11 (i)): (d)
   corrected (unique on the slice, up to scalars over $L^2$).
10. "the interval $[1-2w/L,1]$ of $b$ is simply replaced by this value"
    (F11 (ii)): (d) replaced by the quantified $b = b_*(\lambda) +
    O(1/L)$ with bounds.
11. "The ceiling over the wider class of all bandwidth-one certificates
    is $\le 0.6819$" (F5): (d) retained with the class, the window
    condition and the certification status.
12. "the higher moments are unavailable unconditionally in this range"
    (F6): (d) replaced by the scoped statement (diagonal method,
    Rudnick-Sarnak range).
13. "Against $\Phi^2$ ... it has no sign" (F7): removed as false; the
    true statement (the residual has no sign) is retained.
14. "The main-term lower bound ... is the main-term comparison of B.7"
    (F8, B.6 and the proof of Prop. G1 (iii)): (d) replaced by the
    argument and the pointer to B.6.
15. "$\bar M \asymp (b/2\pi)LTl^2$ (B.6: $L^2\bar M \asymp
    (b/2\pi)L^3Tl^2$)" (F8, B.7): (a) the archimedean value is retained
    in B.7 and stated in B.6 (line 3065); the $\asymp$ is replaced by
    the lower bound that B.6 now proves.
16. "after a check of uniformity in $\lambda$, which it does not make,
    its estimates give $0.6725\ldots - O(\log\log q/\log q)$" (F12):
    removed as a claim about unperformed mathematics; the open point
    (uniformity in $\lambda$) is retained.
17. "not all $k \le Q$" (F14): (d) corrected.
18. "The conclusion adds \emph{on the line} to CLLR's GRH-conditional
    \emph{simple}" (F15): (d) corrected to what differs (the
    hypothesis).
19. Table 2 "with $C_\varrho^2 \le 6.56\cdot 10^8$ restored": (c)
    process history for "restored"; the constant itself (a) is stated
    at line 1134 and now named explicitly in D.8 (line 3927).
20. "Part II is separately conditional, and its open items are not
    covered by Propositions G1-G3" (13/16): (d) retained as "rests on
    inputs of its own, which Propositions G1-G3 do not cover".
21. "The prime-side hypothesis $P(\lambda)$ ... remains open" (13/16):
    (d) restated as "not proved in this article", together with the
    implication; "open" is not kept because with GRH a theorem the
    unconditional status of $P(\lambda)$ is no longer what the old
    sentence described, and the article proves neither.
22. "Theorem S therefore assumes $P(\lambda)$-under-ZFS at bandwidth
    $\lambda$" (13/16): (d) the bandwidth is retained ("It is
    $P(\lambda)$, at bandwidth $\lambda$, that ZFS is invoked to
    discharge"); the ambiguous "assumes" is replaced by the status
    sentence of Proof architecture.
23. Footnote "The full module-by-module account is the repository file
    strip-theorem.md" (13/16): (a) relocated into the status sentence
    ("written, module by module, in the repository file
    strip-theorem.md").
24. Introduction "A zero-free strip ... yields the proportion
    $H_2(\lambda)$" (13/16): (d) retained with the qualification.

Scope-word watchlist (all, only, exactly, nonempty, empty, uniform,
at most, at least, for every, some, unique, single): changed
deliberately in items 5 ("uniformly" now applies to $O(1/L)$ only), 9
("unique"), 11 ("all bandwidth-one certificates" now "the class of
§7.2 with the window condition"), 12 ("only" now scoped to the
diagonal method). New "only" in "read by AI referees only" (status of
a repository file, as decided). No other scope word changed.

## Not done, and points for Fredrik

- No separate hostile reading of the applied text (the math-prose
  protocol's step 3) was made in this run.
- The closed form $K_{\mathrm{MT}}(\lambda)$ (F3) is the verifier's
  derivation; it is cited on the strength of the numerical agreement
  only.
- The methodology section (Section 8) does not mention the 7 December
  changes or the ChatGPT review; not asked for.
- The window condition $|r'(1)| + \int|r''| < 8.2$ of AF26 Section 7.2
  was not evaluated for the article's windows (as in the critique).
