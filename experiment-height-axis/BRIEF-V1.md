# BRIEF V1 — Is the endgame size of Lemma 4.4's congruence off-diagonal (log q)^{5/2}?

**This document is self-contained.** Everything you need is quoted below,
verbatim from [ARTICLE] = a manuscript on family-averaged zeros of Dirichlet
L-functions. Do not look for, open, or rely on any other file, repository,
paper, or web resource. If a symbol is not defined here, say so explicitly
rather than guessing.

**Your stance: REFUTE.** A candidate claim (stated in §3) was derived quickly
tonight by another instance. Your job is to break it. If you cannot break it,
say exactly what survives and under which conditions. Default to "refuted"
when uncertain.

## 1. Setup (verbatim from [ARTICLE] §1)


Let $q$ be prime, $q \ge 5$, $q \to \infty$; all $q-2$ non-principal characters
$\chi$ mod $q$ are primitive. Fix $\varepsilon_0 > 0$ and put
\[
T := (\log q)^{2+\varepsilon_0}, \quad
l := \log\frac{qT}{2\pi}, \quad
\lambda = \lambda(q) := 1 - \frac{1}{\log\log q}, \quad
L := \lambda l, \quad X := \e^{L}.
\]
The bandwidth $\lambda$ is a \emph{free parameter} of the argument:
Sections~\ref{sec:zero}--\ref{sec:reduction} run at an arbitrary fixed
$\lambda \in (0,1)$, and the endgame specialisation $\lambda =
\lambda(q)$ is made only in Section~\ref{sec:assembly}; ``fix
$\lambda < 1$'' there and below names that free parameter and does
not re-fix $\lambda(q)$.
Window $I := (T, 2T]$ with margins $D_0 \asymp l^2$
(Corollary~\ref{cor:tail}); Gabor lattice $\tau_k = T + 2\pi k/L$,

## 2. Lemma 4.4 (off-diagonal) — statement and proof context (verbatim)

### 2a. Statement tail and scope remark (the display to be sharpened):

\begin{lemma}[congruence off-diagonal]\label{lem:offdiag}
Each opposite-sign pair $(m,n)$, $m \ne n$, $m \equiv n \ (q)$,
enters the reduced second moment with weight at most
$2\pi b L\min(T, 2/|\log(m/n)|)$; each \emph{same-sign} pair
with $mn \equiv \pm 1 \pmod q$, $m \ne n$, enters with weight at
most $2\pi b L \cdot 2/\log(mn)$ (the $\chi\chi$-product
carries frequency $(mn)^{i\tau}$, so the class weight is the
same-sign one). The same-sign class
also has a diagonal, $m = n$ with $m^2 \equiv \pm 1 \pmod q$: the
$\chi\chi$-product carries no diagonal restriction, so these terms
are present in the second moment and are \emph{not} covered by the
off-diagonal restriction $m \ne n$, which belongs to the
$\chi\bar\chi$-product; they are non-empty (e.g.\ $q = 5$, $m = 2$;
$q = 17$, $m = 4$; $q = 41$, $m = 9$), and they are accounted for in
case~(iv)(a) below, where they are shown to contribute
$O\bigl((\log q)^2 q^{-1/2}\bigr)$ in
total, absorbed by the standalone $(\log qX)^3$-term. The four
congruence classes $m \equiv \pm n$, $mn \equiv \pm 1 \pmod q$
together contribute
\[
\ll\; \frac{X(\log X)^3}{q} + \frac{\sqrt X (\log X)^3}{\sqrt q}
+ (\log qX)^3 \;=\; o(T l)
\qquad (T \ge (\log q)^{2+\varepsilon}),
\]
the standalone $(\log qX)^3$-term carried by case (iv) in the
endgame regime $X < q/2$, where it is dominant and where cases
(i)--(iii) are empty, and by cases (iii)--(iv) jointly outside it.
\end{lemma}

\emph{Scope of the uniformity claim.} (An earlier version declared
the $mn \equiv \pm 1$ class with the opposite-sign weight; corrected
after a numerical stress test — repository,
\texttt{case-iv-stress.md}, D1.) The counting bound itself ---
the three-term $\ll$-display --- is proved uniformly in $T \ge 1$ at
fixed $\lambda < 1$: no case uses a lower bound on $T$, each pair
weight being bounded through its $2/|\log(\cdot)|$ branch alone. What
needs the window is the passage from that bound to $o(Tl)$, and it
needs exactly the displayed $T \ge (\log q)^{2+\varepsilon}$. We
state and use the lemma on $X < q/2$, the regime Theorem~1.1
occupies: at the endgame choice $\lambda = \lambda(q)$,
$T = (\log q)^{2+\varepsilon_0}$ that holds for every
$q \ge q_0(\varepsilon_0)$ (Appendix~B.4); there the classes of cases
(i)--(iii) are empty, the case analysis has been stress-tested, and
the same-sign diagonal of case~(iv)(a) --- the one sub-argument that
does invoke $X < q/2$, to get at most one class representative in
$[1,X]$ --- is elementary. At $X \ge q$ all four classes are live and
that sub-argument would have to be redone; the regime is in any case
unreachable from this window, since $X \ge q$ forces
$T \ge 2\pi q^{(1-\lambda)/\lambda}$, a power of $q$. \emph{The
restriction is a matter of scope, not of validity, and it is not a
consequence of Lemma~F}: Lemma~F certifies the \textup{(R2)}
majorant, whereas this lemma's weight hypothesis comes from
step~\textup{(R5)} and the source's (5.10), which carry no
$X$-versus-$q$ condition at all.
Quantitatively, the $(\log qX)^3$-term is $o(Tl)$ at rate
$O((\log q)^{-\varepsilon_0})$ relative to the budget at the
endgame choice $T = (\log q)^{2+\varepsilon_0}$, with derived
constant $16\pi$: the term is $(\log qX)^3 \approx 8(\log q)^3$
(since $\log qX = (1+\lambda)\log q + O(\log\log q) \to 2\log q$),
and the certificate consumes it as a fraction of
$\avg N \asymp Tl/2\pi$ (Lemma~\ref{lem:trace}, Step~4), so the
rate is $2\pi \cdot 8(\log q)^3/(Tl) = 16\pi(\log
q)^{-\varepsilon_0}(1+o(1))$; the specialization
$\varepsilon_0 = 1$ gives $16\pi/\log q$. (Versions through 1.9
printed the constant as $8\pi$, which matched neither the shown
numerator measured against $Tl$, which gives $8$, nor the $\avg
N$-normalisation the certificate uses, which gives $16\pi$; the
undocumented $\pi$ is removed and the honest larger constant is
carried into condition A8 and the thresholds of
Section~\ref{sec:setup}.) This is an explicit rate in
place of the bare $o(\cdot)$; it is the slowest-decaying error in
the assembly and was stress-tested numerically with zero violations
across $q \le 10^7$ and adversarial $q$/$X$-selection
(repository, \texttt{case-iv-stress.md}).


### 2b. The case (iii)-adjacent engine display (for context; the class it
serves is claimed empty in the endgame):

$\le 4n/j$ uniformly and each pair is dominated by
$4\log(2X)\Lambda(n)/j$. The $j$-sum over the pinned class splits
into its least element — run through the $j_0$-cycling engine, $c =
q-2$ coprime to $q$ — and the $q$-spaced tail; the assembled bound
is\footnote{Lean: \texttt{ap\_inv\_sum\_split},
\texttt{cycle\_inv\_sum\_le}, and the end-to-end
\texttt{opp\_sign\_near\_pairs\_le}:
$4\log(2X)[\log X(X/q{+}1)(2{+}\log q) + (1{+}\log
X)(\log 4{+}4)X/q]$.} of the shape $X(\log X)^3/q$ plus a
standalone $(\log q)^3$-term — both $o(Tl)$. The far pairs
$m \ge 2n$ of this class are covered by the residue-choice engine of
case (iv) below with $a(n) := q - (n \bmod q)$.


### 2c. Case (iv) proof (verbatim, complete):

\emph{Case (iv), $mn \equiv \pm 1 \pmod q$.} For each $m$ the class
of $n$ is the single residue class of $\pm\bar m \pmod q$ — but,
contrary to an earlier version of this proof, case (i)'s counting
does NOT apply verbatim: the class's least element $r(m)$ can be
small (e.g.\ $q = 101$, $m = 51$, $n = 2$), and the crude bound
loses a power of $q$. Two repairs, either sufficient. (a) The
weight: $mn \ge q - 1$ on the class (for $(m,n) \ne (1,1)$, which is
all that is needed here; the single pair $m = n = 1$ carries
$\Lambda(1) = 0$), so the
\emph{same-sign} weight is
$\le 2\pi bL \cdot 2/\log(mn) \le 4\pi bL/\log(q-1) \ll 1$ —
not merely $\ll L$: the class lower bound feeds the weight itself,
since $L = \lambda\log(qT/2\pi) \le (1+o(1))\log q$ at polylog
$T$, so $L/\log(mn) \le L/\log(q-1) = O(1)$ — and the accounting
below uses this $O(1)$ form (an earlier reading could take the
displayed $\ll L$ as the factor carried into Cauchy--Schwarz, which
would spoil the log-power bookkeeping at small $\varepsilon_0$);
and by the class lower bound,
the inner sum is $\le \log X(2\sqrt X/q + r(m)^{-1/2})$
\footnote{Lean: \texttt{ap\_rsqrt\_sum\_le\_of\_lb}.}. The
$2\sqrt X/q$-part assembles to $X(\log X)^3/q$ as in case (i); for
the $r(m)^{-1/2}$-part, Cauchy--Schwarz in $m$ against the
$\bar m$-cycling average\footnote{Lean: \texttt{choice\_inv\_sum\_le} (the
generalized-fiber cycling engine — \texttt{cycle\_inv\_sum\_le}
itself handles only linear maps) and the assembled
\texttt{same\_sign\_pairs\_sum\_le\_sharp}; the fiber hypothesis
is discharged for $a(m) = \pm\bar m$ by
\texttt{fib\_of\_class\_choice} (each fiber lies in the single
residue class $m \equiv \pm\bar v$).} gives
$\log X\,(\sum_m \Lambda(m)^2/m)^{1/2}(\sum_m r(m)^{-1})^{1/2}
\ll (\log X)^{2}\,((X/q+1)(2+\log q))^{1/2}$ — of size
$(\log q)^{O(1)}(1 + \sqrt{X/q})$, which is $o(Tl)$.
\emph{The diagonal of this class.} The pairs $m = n$ with
$m^2 \equiv \pm 1 \pmod q$ are present here (the $\chi\chi$-product
has no diagonal restriction; the restriction $m \ne n$ belongs to the
$\chi\bar\chi$-product, whose diagonal is Lemma~\ref{lem:diag}) and
are not covered by the counting above. They are harmless. For
$X < q/2$ each of the residue classes $r$ with
$r^2 \equiv \pm 1 \pmod q$ — two of them ($r = \pm 1$) always,
and two more when $q \equiv 1 \pmod 4$, so at most four — has at
most one representative in
$[1,X]$ --- and the branch $m^2 \equiv 1$ forces $m = 1$, where
$\Lambda(1) = 0$ --- so at most one $m$ per modulus survives; the
bound $mn = m^2 \ge q-1$ holds for it as well, so the same-sign
weight $2\pi bL \cdot 2/\log(m^2) \ll L$ applies unchanged. For that
single surviving $m$, $m \ge \sqrt{q-1}$ and $\Lambda(m) \le \log m$
give $\Lambda(m)^2/m \le (\log m)^2/\sqrt{q-1}$, so the whole
same-sign diagonal contributes
$\ll L\log q/\sqrt q \asymp (\log q)^2 q^{-1/2}$, absorbed by the
standalone $(\log qX)^3$-term with room to spare. (Earlier versions
quoted $O(\log q)$ here, and were wrong in both directions at once:
the figure dropped the per-pair weight $\ll L$ established four lines
above --- which alone raises the crude sum
$\ll \sum_m \Lambda(m)^2m^{-1}(\log m)^{-1} \ll \log X$ to
$\ll L\log X \asymp (\log q)^2$ --- and discarded the $m^2 \ge q-1$
saving this same paragraph establishes, which is worth a further
$\sqrt q$. The term is absorbed under any of the three readings.)
The class
is non-empty: $q = 5, m = 2$; $q = 17, m = 4$; $q = 41, m = 9$;
$q = 73, m = 27$; eight instances for $q < 400$ (enumeration and
accounting: repository, \texttt{boundary-\allowbreak conditions-\allowbreak audit.md}
\S4.2). (b)
Alternatively, for FIXED $\lambda < 1$ (not at the endgame, where
the divisor loss $X^{o(1)}$ beats the vanishing margin
$q/X$): divisor-pair counting on $mn = kq \pm 1$, $k \le X^2/q$,
gives $X^{1+o(1)}/q$. (That $o(1)$ is the divisor bound's; it is
\emph{not} the $\varepsilon$ of this lemma's window hypothesis
$T \ge (\log q)^{2+\varepsilon}$, which is Section~\ref{sec:setup}'s
$T$-range slack. Earlier versions wrote both as $\varepsilon$.)
Repair (a) is the load-bearing one.

Summing the four cases\footnote{Lean: \texttt{lemma44\_total}
collects (i)-sharp, (ii) and the crude form of (iv);
\texttt{opp\_sign\_near\_pairs\_le} is case (iii);
\texttt{same\_sign\_pairs\_sum\_le\_sharp} is the sharp (iv).} and dividing by the main term $\asymp Tl$ gives the
lemma. The four counting estimates are uniform in $T \ge 1$ at fixed
$\lambda < 1$ --- none of them uses a lower bound on $T$ --- and it
is the division by $Tl$, not the counting, that consumes
$T \ge (\log q)^{2+\varepsilon}$. Regime
remark (worth stating): at the endgame choice
$\lambda = 1 - 1/\log\log q$,
$T = (\log q)^{2+\varepsilon_0}$ one has $X < q/2$ for large $q$
(quantified: $\log q > (2+\varepsilon_0)(\log\log q)^2$ suffices,
so the threshold $q_0$ genuinely depends on $\varepsilon_0$),
so the classes of cases (i)--(iii) are EMPTY and the entire
congruence burden is case (iv) via $mn = kq \pm 1$ — the reason its
repair above is load-bearing. Outside that regime, at $X \ge q$, all
four classes are live and the same-sign diagonal count of (iv)(a)
has to be redone, since $X < q/2$ is used there and nowhere else in
this proof; the weight hypothesis is unaffected, coming from
step~\textup{(R5)} and the source's (5.10) rather than from Lemma~F,
which certifies the \textup{(R2)} majorant (see \emph{Scope of the
uniformity claim} in the statement above).
\end{proof}


### 2d. The budget paragraph of the T-range audit (verbatim excerpt):

and condition A7 reads it through $l$ alone. \emph{(b) The divisions by the budget $Tl$:}
Lemma~\ref{lem:offdiag} is already stated with exactly the
lower-range hypothesis $T \ge (\log q)^{2+\varepsilon}$ (its
counting is uniform in $T \ge 1$); the off-diagonal rate generalizes
to $2\pi(\log qX)^3/(Tl) \le 16\pi(1+o(1))(\log q)^{-\varepsilon}$,
and the buffer $4D_0/T$, the trace error $4l/T$
(Lemma~\ref{lem:trace}, Step~2) and Appendix~B.6's ratio
$\asymp (\log T)(\log L)/T \le
A(\log\log q)^2(\log q)^{-(2+\varepsilon)}$ are decreasing in $T$
and controlled at the lower endpoint --- this is where the constants
of a $\asymp$-class are absorbed. \emph{(c) The two upper-side

## 3. THE CANDIDATE CLAIM (to be attacked)

In the endgame regime (lambda = lambda(q) = 1 - 1/loglog q,
T in the polylog range, X < q/2):

(C1) Cases (i)-(iii) are empty: m ≡ ±n (mod q) with m,n ≤ X < q/2 and
     m ≠ n is impossible.

(C2) Case (iv)'s proof, route (a), actually produces the total
     X(log X)^3/q  +  (1+o(1))·C·(log X)^2·(2+log q)^{1/2}  +  O((log q)^2 q^{-1/2})
     and in the endgame X/q → 0 faster than any power of log q, so the
     whole congruence off-diagonal is ≪ (log q)^{5/2}, NOT the stated
     standalone (log qX)^3 ≈ 8(log q)^3.

(C3) Consequently the lemma's passage to o(Tl) holds already for
     T ≥ (log q)^{3/2+ε} (any fixed ε > 0), with rate (log q)^{-ε}
     replacing the article's 16π(log q)^{-ε₀}.

(C4) No OTHER user of this lemma in the quoted material needs the
     (log qX)^3 form specifically; every consumer divides by Tl.

## 4. Attack checklist (minimum; add your own)

- Recompute (C1) from the definitions. Both sign classes. Edge cases m=n.
- Recompute every term of case (iv)(a) including the weight bookkeeping
  (the O(1) same-sign weight — is it really O(1) uniformly? the text warns
  an "earlier reading could take the displayed ≪L as the factor"). Verify
  the Cauchy–Schwarz application: exact exponents of every log factor.
- The X/q → 0 rate at the endgame: verify X/q ≤ e^{-log q/loglog q}·(T/2π)^λ
  and that this beats (log q)^k for every k IN THE WHOLE RANGE
  (log q)^{3/2+ε} ≤ T ≤ (log q)^A — not just at T = (log q)^{2+ε₀}.
  CAUTION: X depends on T through l = log(qT/2π). Does lowering T to
  (log q)^{3/2+ε} keep X < q/2? Does it keep cases (i)-(iii) empty? Check
  A5's inequality log T < l/loglog q + log π at the LOWER end of the range.
- The diagonal-of-class subcase: at most 4 residues, m² ≥ q−1 — verify.
- Hidden T-dependence: does any factor written (log X) or L degrade when
  T is lowered? (l = log(qT/2π) SHRINKS as T shrinks — direction of every
  inequality.)
- (C4): scan the quoted budget paragraph for consumers of the display.

## 5. Deliverable

Verdict per claim: CONFIRMED / REFUTED / PLAUSIBLE-BUT-GAP, with the exact
failing step if refuted, and the exact constant/log-power if confirmed.
State the sharpest T-floor the quoted proof supports as written.
