# BRIEF V2 — Can an Ingham window replace the Gevrey-2 ramp, dropping D0 from l^2 to l(log l)^2?

**This document is self-contained.** Everything you need is quoted below,
verbatim from [ARTICLE] = a manuscript on family-averaged zeros of Dirichlet
L-functions at polylogarithmic height. Do not look for, open, or rely on any
other file, repository, paper, or web resource. Classical real/complex
analysis (Paley–Wiener, Beurling–Levinson log-integral theorem, Ingham's
1934 construction) is fair game and expected. If an [ARTICLE] symbol is not
defined here, say so explicitly rather than guessing.

**Your stance: REFUTE.** The proposal in §4 was sketched tonight by another
instance. Break it if it breaks. Default to "refuted" when uncertain.
Separately verify the claimed lower-bound wall (§5) — walls that are wrong
are worse than repairs that fail.

## 1. The window and its envelope (verbatim from [ARTICLE])

### 1a. Gevrey strip bound (the lemma the proposal replaces):

\begin{lemma}[Gevrey strip bound]\label{lem:gevrey}
For all $r \ne 0$ and $|y| \le 1/2$ (with $w$ the ramp width of
\S\ref{sec:setup}, $w = 1$ in our normalization),
\[
|\widehat\varphi(r - iy)| \;\le\; \e^{L|y|/2}\, C_\varrho\,
(1 + w|r|)\, |r|^{-1}\, \e^{-\frac{2}{3}\sqrt{w|r|}},
\qquad C_\varrho = 2\e^{9/2}/I_b \le 2.6\cdot 10^4 .
\]
\end{lemma}

\begin{proof}[Proof (outline; constants in
Appendix~\ref{app:gevrey}, A.1--A.3)]
The ramp derivative is the pure product $\varrho_B'(x) =
I_b^{-1}h(x)h(1-x)$, $h(t) = \e^{-1/t}$. Cauchy's formula on the
disc $|z - t| = t/2$ gives $\|h^{(k)}\|_{\infty,(0,1)} \le (k!)^2
9^k$\footnote{Lean: \texttt{cauchy\_envelope\_bound}, via
\texttt{pow\_self\_le\_exp\_mul\_factorial} and
\texttt{pow\_mul\_exp\_neg\_le}; the exact $P_k$-recursion check in
\texttt{gevrey\_constants.py} shows the bound holds with margin
$\ge 16\times$ for $k \le 16$.}. By Leibniz, using the exact
evaluation rather than the crude $2^k$-bound,
\[
\|\varrho_B^{(k+1)}\| \le I_b^{-1}\sum_j \binom{k}{j}
(j!)^2 9^j ((k-j)!)^2 9^{k-j}
= I_b^{-1} 9^k k! \sum_j j!(k-j)! \le I_b^{-1}(k+1)(k!)^2 9^k,
\]
so $\varrho_B$ is Gevrey-2 with the constants that the optimization
below actually needs (the crude $18^k$-form would only give exponent
$2/\sqrt{18} = 0.4714\ldots$ times $\sqrt\beta$); the $(k+1)$-factor is absorbed as $(k+1)k \le
1+\beta$ in the polynomial prefactor. For the transform, $k$-fold integration by parts on each
ramp of width $w$ gives
$|\widehat\varphi(r)| \le 2\|\varrho_B^{(k)}\| (w|r|)^{-k}|r|^{-1}$-shape;
optimizing $k \approx \sqrt{w|r|}/3$ (Gevrey-2 optimization) yields
the stretched exponential $\e^{-\frac23\sqrt{w|r|}}$ with
$C_\varrho = 2\e^{9/2}/I_b$. In the strip, $|\e^{-i(r-iy)u}| \le
\e^{|y|L/2}$ on the support $|u| \le L/2$ multiplies the real-axis

### 1b. The tail lemma and its full proof (the consumer):

bound. The measured decay $\e^{-1.444\sqrt\beta}$ is sharper; only
some $c_\varrho > 0$ enters the theorem's shape.
\end{proof}

\begin{lemma}[tail]\label{lem:tail}
With $A_0$ the conductor-uniform local zero-counting constant
($N_\chi(t+1) - N_\chi(t) \le A_0\log(q(t+3))$ for all $t, \chi$),
\[
\lVert \widehat E_\chi\rVert_1 \;\ll\; C_\varrho^2\, X^{1/2}\, L\,
D_0\,\log(qT)\, \e^{-2c_\varrho\sqrt{wD_0}}, \qquad c_\varrho = 2/3 .
\]
\end{lemma}

\begin{proof}
The argument is \cite[Prop.~4.3]{AF26} (v1: \cite[Prop.~4.2]{paper}),
ported per character with the
Gevrey envelope of Lemma~\ref{lem:gevrey} in place of the source's
$\|\varphi''\|_1$ envelope $|\widehat\varphi(r-iy)| \le
X^{1/4}C_1r^{-2}$; the two adaptations that are not bookkeeping are
isolated in Step~4 (the conductor-uniform density and the two-sided
zero distribution) and recorded again at the end. Throughout, $\rho =
\beta + i\gamma$ runs over the \emph{distinct} zeros of $L(s,\chi)$
with $\gamma \notin I'$, each carrying its multiplicity $m_\rho$, and
$D := \mathrm{dist}(\gamma, I) \ge D_0$.

\emph{Step 1: reduction to a scalar shell sum}
\cite[(4.5)]{paper} \textup{(the corresponding step in the released
version, inside the proof of \cite[Prop.~4.3]{AF26}, is stated for the
trace norm directly)}. Each such zero contributes to $E_\chi$ the
rank-one matrix $m_\rho\,u_\rho u_\rho^{T}$ with $u_\rho :=
(\widehat\varphi(\gamma_\rho - \tau_k))_{0 \le k < d}$, and a rank-one
$uu^{T}$ has $\|uu^{T}\|_1 = \|uu^{T}\| = \|u\|_2^2$ (its single
nonzero singular value). Hence
\[
\lVert E_\chi\rVert_1 \;\le\; \sum_{\gamma \notin I'}
m_\rho \lVert u_\rho\rVert_2^2 ,
\]
the source's (4.5), which it states for the operator norm and then
notes holds verbatim for the trace norm by the same chain. The
normalization only helps: $\Ghat_\chi = G_\chi/(aL^2)$ with
$1 - 2w/L \le a \le 1$ and $L \ge 4$ (which is what the factor $2$
requires: $a \ge 1 - 2w/L \ge 1/2$ at $w = 1$, i.e.\ $1/a \le 2$;
condition A3 of Section~\ref{sec:setup}), so $\lVert\widehat
E_\chi\rVert_1 \le 2\lVert E_\chi\rVert_1/L^2$ and we in fact prove
the stated display with $L^{-1}$ in place of $L$. We keep the
source's lossier shape.

\emph{Step 2: the strip.} For an off-line zero put
$y := \beta - \tfrac12 \in (-\tfrac12, \tfrac12)$, so that
$\widehat\varphi(\gamma_\rho - \tau_k) = \widehat\varphi\bigl((\gamma
- \tau_k) - iy\bigr)$. Lemma~\ref{lem:gevrey} at $r = \gamma - \tau_k$,
squared, gives
\[
|\widehat\varphi(r - iy)|^2 \;\le\; \e^{L|y|}\,C_\varrho^2\,F(|r|),
\qquad
F(r) := (1+wr)^2 r^{-2}\e^{-2c_\varrho\sqrt{wr}},
\]
and $\e^{L|y|} \le \e^{L/2} = X^{1/2}$: this is the strip factor, and
it enters here and nowhere else (Appendix~\ref{app:gevrey}, A.4). The
polynomial factor $(1+wr)^2$ is retained rather than discarded; on the
range $r \ge D_0 \gg 1$ it is $(1+w)^2r^2(1+O(1/D_0))$, so
$F(r) \le (1+w)^2\e^{-2c_\varrho\sqrt{wr}}$ there.

\emph{Step 3: the lattice sum.} $F$ is decreasing on $(0,\infty)$:
$(\log F)'(r) = \frac{2w}{1+wr} - \frac2r - c_\varrho\sqrt{w/r}
= -\frac{2}{r(1+wr)} - c_\varrho\sqrt{w/r} < 0$. The $\tau_k$ lie in
$I$ with spacing $h = 2\pi/L$, and every $|\gamma - \tau_k| \ge D$, so
comparing the monotone sum with its integral,
$\sum_{k<d}F(|\gamma-\tau_k|) \le F(D) + h^{-1}\int_D^\infty F$. The
isolated term is absorbed: $\sqrt{D+1}-\sqrt D \le \tfrac12$ for
$D \ge 1$ gives $F(D)/F(D+1) \le (1+1/D)^2\e^{c_\varrho\sqrt w} \le
4\e^{2/3}$, whence $F(D) \le 8\int_D^{D+1}F \le 8\pi h^{-1}\int_D^\infty
F$ (using $h^{-1} = L/2\pi \ge 1/\pi$). Therefore
\begin{multline*}
\lVert u_\rho\rVert_2^2 \;\ll\; X^{1/2} C_\varrho^2\, \frac{L}{2\pi}
\int_D^\infty (1+wr)^2 r^{-2}\e^{-2c_\varrho\sqrt{wr}}\,dr \\
\;\ll\; C_\varrho^2 X^{1/2} L\, \sqrt D\, \e^{-2c_\varrho\sqrt{wD}}
\;=:\; C_\varrho^2 X^{1/2} L\, g(D),
\end{multline*}
by Step~2 and the exact evaluation $\int_D^\infty
\e^{-2c_\varrho\sqrt{wr}}dr = w^{-1}\bigl(\sqrt{wD}/c_\varrho +
1/(2c_\varrho^2)\bigr)\e^{-2c_\varrho\sqrt{wD}}$ (substitute
$r = s^2/w$), with $w \asymp 1$ and $D \ge 1$. Note $g$ is decreasing
for $D \ge 1$, since $(\log g)'(D) = 1/(2D) - c_\varrho\sqrt{w/D} < 0$
once $D > 9/(16w)$.

\emph{Step 4: the shell sum against the conductor-uniform density.}
Let $\mathcal D(t)$ count, with multiplicity, the zeros with
$\mathrm{dist}(\gamma, I) \in [t, t+1)$, $t \ge D_0$. Three blocks, as
in \cite[Prop.~4.3]{AF26} (v1: \cite[Prop.~4.2]{paper}):
$\gamma > 2T + D_0$ (distance
$\gamma - 2T$), $0 < \gamma < T - D_0$ (distance $T - \gamma$), and
$\gamma \le 0$ (distance $T - \gamma \ge T$). The first two are
counted by the hypothesis at heights $\le 2T + t$; the third by the
same hypothesis applied to $\bar\chi$, since $\overline{L(\bar s,
\chi)} = L(s,\bar\chi)$ maps the zeros of $L(s,\chi)$ with $\gamma
\le 0$ bijectively onto those of $L(s,\bar\chi)$ with $\gamma \ge 0$,
and $A_0$ is uniform over the characters mod $q$. Hence
$\mathcal D(t) \le 4A_0\log\bigl(q(2T+t+3)\bigr)$ for every
$t \ge D_0$, and by Step~3
\[
\sum_{\gamma \notin I'} m_\rho \lVert u_\rho\rVert_2^2
\;\ll\; A_0\,C_\varrho^2 X^{1/2} L
\sum_{j \ge 0} \log\bigl(q(2T + D_0 + j + 3)\bigr)\,g(D_0+j).
\]
Split at $j = T$. Here, and only here, the argument uses the standing
hypothesis
\[
D_0 \;\le\; T
\qquad\text{(condition A6 of Section~\ref{sec:setup})},
\]
without which the block $j \le T$ is not controlled: it is $D_0 \le T$
that keeps the argument $q(2T + D_0 + j + 3)$ at $\asymp qT$ there,
whence the logarithm is $\le \log(4qT) \le 2\log(qT)$. The hypothesis
is automatic at the endgame choice, since $D_0 \asymp l^2$ and
$T = (\log q)^{2+\varepsilon_0}$ give $D_0/T \to 0$ (numerically
$D_0 < T/2$ for every $q \ge \e^3$ and every $\varepsilon_0 \ge 0$;
repository, \texttt{boundary-\allowbreak conditions-\allowbreak audit.md} \S5.1), but it is a
hypothesis on the pair $(D_0, T)$ rather than a consequence of the
lemma's own data, so it is stated. For $j > T$ the logarithm is
$\le \log(5qj) \le \log(qT) + \sqrt j$, and the extra $\sqrt j$ is
paid for by half the stretched exponential: that block is
$\ll \e^{-c_\varrho\sqrt{wT}}\sum_j (D_0+j)\,
\e^{-c_\varrho\sqrt{w(D_0+j)}}$, smaller than the $j \le T$ block by
$\e^{-c_\varrho(\sqrt{wT} - 2\sqrt{wD_0})} \to 0$ because
$D_0 \asymp l^2 = o(T)$. For the main block, monotonicity of $g$ and
the same substitution give
\begin{multline*}
\sum_{j\ge0} g(D_0+j) \;\le\; g(D_0) + \int_{D_0}^\infty \sqrt u\,
\e^{-2c_\varrho\sqrt{wu}}\,du \\
= g(D_0) + \frac{2}{w^{3/2}}\int_{\sqrt{wD_0}}^\infty s^2
\e^{-2c_\varrho s}ds
\;\ll\; \frac{D_0}{c_\varrho\sqrt w}\,\e^{-2c_\varrho\sqrt{wD_0}} .
\end{multline*}
Collecting, $\lVert E_\chi\rVert_1 \ll A_0C_\varrho^2X^{1/2}L\,D_0
\log(qT)\e^{-2c_\varrho\sqrt{wD_0}}$, and $A_0$ is absolute, which is
the display.\footnote{The polynomial factor is $D_0 \asymp l^2$, not
the $\sqrt{D_0} \asymp l$ recorded in the outline of earlier drafts:
one factor $\sqrt{D_0}$ comes from the $r$-integral inside
$\lVert u_\rho\rVert_2^2$ (Step~3) and a second from the shell sum
(Step~4). Nothing downstream changes --- Corollary~\ref{cor:tail}
absorbs any fixed power of $l$ --- but the statement now carries the
factor the full argument actually produces.}

\emph{Per-character and conductor adaptations.} Steps~1--3 are
character-blind (linear algebra, then the archimedean window, whose
$\varphi$, $w$, $L$, $\{\tau_k\}$ and $a$ are $\chi$-free); the
adaptation sits in Step~4 at two points. (a) The density input is the
conductor-uniform $N_\chi(t+1)-N_\chi(t) \le A_0\log(q(t+3))$
(repository draft, Appendix~B.4, citing Montgomery--Vaughan Thm.~14.5
and Iwaniec--Kowalski Thm.~5.24) in place of the source's
$A_0\log(t+3)$; the conductor enters only inside the logarithm, which
is why the final bound carries $\log(qT)$ rather than $\log(4T)$, and
$A_0$ is one constant for all $\chi$ mod $q$ --- exactly what lets the
same $\theta_0$ be used for every character. (b) For $\zeta$ the zeros
are conjugate-symmetric and the source disposes of $\gamma \le 0$ as a
single block; for $L(s,\chi)$ with $\chi$ complex the zero multiset is
\emph{not} conjugation-invariant, so the third block is handled by the
$\chi \leftrightarrow \bar\chi$ reflection above, at no cost by the
uniformity of $A_0$. One replacement, finally, is not an adaptation but
a substitution of inputs: the source's $r^{-4}$ envelope (its $\varphi''
\in L^1$) gives a shell sum $\asymp D_0^{-2}$ and permits $D_0 =
\sqrt T$; ours gives the stretched exponential, whose $D_0 \asymp l^2$
is what Corollary~\ref{cor:tail} needs and what
\cite[Remark~7.2(iii)]{paper} named as the obstruction to the
conductor aspect (v1 only: the remark is absent from \cite{AF26}).
\end{proof}

\begin{corollary}\label{cor:tail}
With $D_0 = (3\lambda/8)^2(1+\varepsilon_0/4)^2\, l^2$ the tail is

### 1c. The tail corollary fixing D0 (the l^2 site):

With $D_0 = (3\lambda/8)^2(1+\varepsilon_0/4)^2\, l^2$ the tail is
$O((\log q)^{-K})$ for every $K$, and $D_0 l = o(Tl)$ precisely
because $T = (\log q)^{2+\varepsilon_0}$.
\end{corollary}

\begin{proof}
Take $w = 1$, $c_\varrho = 2/3$. Then $2c_\varrho\sqrt{D_0} =
\tfrac43\cdot\tfrac{3\lambda}{8}(1+\tfrac{\varepsilon_0}{4})\,l =
\tfrac\lambda2(1+\tfrac{\varepsilon_0}{4})\,l$, while $X^{1/2} =
\e^{L/2} = \e^{\lambda l/2}$, so the two exponentials in
Lemma~\ref{lem:tail} combine to
\[
X^{1/2}\e^{-2c_\varrho\sqrt{wD_0}} =
\exp\Bigl(\tfrac{\lambda l}{2} - \tfrac{\lambda l}{2}
\bigl(1+\tfrac{\varepsilon_0}{4}\bigr)\Bigr)
= \e^{-\lambda\varepsilon_0 l/8}
= \Bigl(\frac{qT}{2\pi}\Bigr)^{-\lambda\varepsilon_0/8} ,
\]
a fixed negative power of $q$ (recall $\lambda \to 1$). The surviving
prefactor $C_\varrho^2 L D_0\log(qT) \ll l^4$ is polynomial in
$\log q$, so $\theta_0 \ll l^4 q^{-\varepsilon_0/9} = O((\log
q)^{-K})$ for every fixed $K$ --- this is the whole role of the
$(1+\varepsilon_0/4)^2$ slack in $D_0$: it converts the strip factor
$X^{1/2}$ from a break-even into a power saving. Finally
$D_0 l \asymp l^3$, and $l^3 = o(Tl)$ iff $l^2 = o(T)$, i.e.\ iff
$T/(\log q)^2 \to \infty$, which is precisely the choice
$T = (\log q)^{2+\varepsilon_0}$.

Two things are absorbed in the last display and are recorded here
because they, and not the polynomial $l^4$, are what fixes the
threshold $q_0(\varepsilon_0)$. \emph{(i)} The $\ll$ hides
$C_\varrho^2 = (2\e^{9/2}/I_b)^2 = 6.56\cdot10^8$. Consequently
$\theta_0 < 1$ is a genuine condition and not a formality: written out
with the constant restored it is exactly condition A7 of
Section~\ref{sec:setup},
$C_\varrho^2 L D_0\log(qT)\,\e^{-\lambda\varepsilon_0 l/8} \le 1$,
which is the binding admissibility condition at
$\varepsilon_0 \ge 1$. \emph{(ii)} The passage from the exact factor
$(qT/2\pi)^{-\lambda\varepsilon_0/8}$ to the stated
$q^{-\varepsilon_0/9}$ uses $\lambda/8 \ge 1/9$, i.e.\
$\lambda \ge 8/9$, i.e.\ $\log\log q \ge 9$, i.e.\
$q \ge \e^{\e^{9}} \approx 10^{3519}$ --- a larger threshold than any
other in this paper. It is, however, only a matter of reading this
display: nothing downstream uses the rounded exponent. Condition A7
and the assembly of Section~\ref{sec:assembly} both carry
$\e^{-\lambda\varepsilon_0 l/8}$, and the conclusion
$\theta_0 = O((\log q)^{-K})$ for every fixed $K$ follows from the
exact factor alone at a far lower threshold: $\lambda \ge 1/2$ already
for $q \ge \e^{\e^2} > 1617$, whence $\theta_0 \ll l^4
(qT/2\pi)^{-\varepsilon_0/16} \le l^4 q^{-\varepsilon_0/16}$. Readers
who want a clean power of $q$ below $\e^{\e^9}$ should use that form,
or keep the exponent as $\lambda\varepsilon_0/8$ throughout.
\end{proof}

\section{The averaged trace and second moment}\label{sec:prime}

\begin{lemma}[averaged trace]\label{lem:trace}
\[
\frac{1}{q-2}\sum_\chi \tr \Ghat_\chi = \avg N\,(1 + O(\mathcal
T_q)),
\]
where $\avg N := \frac{1}{q-2}\sum_\chi N_\chi(T,2T)$ and
$\mathcal T_q \to 0$ as $q \to \infty$. \textup{(The symbol

### 1d. Admissibility conditions (verbatim; the rows the swap touches):

A1--A8.}\\*[2pt]
\small
\begin{tabular}{p{0.04\linewidth}p{0.40\linewidth}p{0.46\linewidth}}
\hline
\emph{\#} & \emph{condition} & \emph{where it is used} \\
\hline
A1 & $q \ge 5$ &
$q = 2$ degenerates the normalization ($q - 2 = 0$); at $q = 3$ the
even non-principal block is empty, so the parity count and the
$(q-3)$-denominators of Lemma~F(ii) fail. Lemma~F is stated for
$q \ge 5$ \\
A2 & $LL > 1$, hence $0 < \lambda < 1$ &
the bandwidth is a genuine bandwidth: $\lambda \le 0$ gives $X \le 1$
and an empty prime sum \\
A3 & $L \ge 4$ &
the flat top of $\varphi$ is non-empty and
$a = L^{-1}\int\varphi^2 \ge 1/2$ (Lemma~\ref{lem:tail}, Step~1) \\
A4 & $d = \lfloor LT/2\pi\rfloor \ge 1$ &
the Gabor lattice, hence the Gram matrix, is non-empty \\
A5 & $2 \le X$ and $\lambda l < \ell - \log 2$, i.e.\ $X < q/2$;
sufficient for the second: $\ell > (2+\varepsilon_0)LL^2$ &
the class $m \equiv -n \pmod q$ is empty on $[1,X]^2$ (the class
$m \equiv n$, $m \ne n$, is already empty at $X < q$; only the
opposite-sign one needs the factor $2$ --- Appendix~B.3, Step~2);
both hypotheses of Lemma~F, $2 \le X < q/2$, and hence of the
\textup{(R2)} decoupling (Appendix~\ref{app:decouple}, parts B.2,
B.4); and the scope hypothesis of Lemma~\ref{lem:offdiag}, whose
case~(iv)(a) same-sign diagonal --- one class representative in
$[1,X]$ --- is its largest single consumer \\
A6 & $D_0 \le T$ &
the three-block split of the shell sum (Lemma~\ref{lem:tail}, Step~4)
\\
A7 & $C_\varrho^2\,L\,D_0\log(qT)\,
\e^{-\lambda\varepsilon_0 l/8} \le 1$, with
$C_\varrho = 2\e^{9/2}/I_b$ &
$\theta_0 = o(1)$ with the constants of
Appendix~\ref{app:gevrey} restored rather than absorbed into
$\ll l^4$ (Corollary~\ref{cor:tail}) \\
A8 & $16\pi(\log q)^{-\varepsilon_0} + 4D_0/T + 4l/T + 4q^{-1/2}
< H(\lambda(q))$ &
the assembled error stays below the certificate's budget
(Section~\ref{sec:assembly}) \\
\hline
\end{tabular}
\end{center}

Numerically (largest root of each condition; computed in the
repository, \texttt{boundary-\allowbreak conditions-\allowbreak audit.md} \S1): A1--A4 hold
for $q \ge 10^4$; A5's size half $X < q/2$ holds for every
$q \ge \e^3$ when
$\varepsilon_0 < 1.50981$ and from $q > 10^{13.98}$ on when
$\varepsilon_0 = 2$, and its $X \ge 2$ half from $\log q > 3.34$ on
for every $\varepsilon_0 \le 2$ --- far below the A1--A4 threshold,
so it never binds; A6 holds throughout: $D_0/T \to 0$ for every
fixed $\varepsilon_0 > 0$, and even in the $\varepsilon_0 = 0$
limit the ratio approaches only $(3/8)^2 = 9/64 = 0.1407$,
comfortably inside the $D_0 \le T$ that A6 asks (an earlier
version printed ``$D_0/T < 0.14$ always'' here, rounding that
limit \emph{down} while the limit itself was computed ninety lines
below --- finding m-4 of the v19 read);
A7 and A8 are the binding conditions:

\begin{center}
{\small\textbf{Table 2.} Binding condition and threshold
$q_0(\varepsilon_0)$.}\\*[2pt]
\small
\begin{tabular}{lll}
\hline
$\varepsilon_0$ & \emph{binding condition} & $q_0(\varepsilon_0)$ \\
\hline
$0.5$ & A8 (through the $16\pi(\log q)^{-1/2}$ off-diagonal term)
& $10^{3357}$ \quad ($10^{3356.95}$) \\
$1$ & A7 (the Gevrey tail, with
$C_\varrho^2 = 6.56\cdot 10^{8}$ restored) & $10^{170}$ \quad
($10^{169.45}$) \\
$2$ & A7 & $10^{78}$ \quad ($10^{77.14}$) \\
\hline
\end{tabular}
\end{center}

The exact largest roots are given in parentheses; the quoted
thresholds round them \emph{up}, by the same convention the crossover
moduli below are quoted under — a threshold rounded down is a
threshold this article does not have. (Earlier versions quoted
$10^{169}$ and $10^{77}$, rounded down, against their own stated
rule.) One constant correction is recorded in the same style:
versions through 1.9 carried the off-diagonal constant as $8\pi$,
which its own shown computation did not produce — the display of
Lemma~\ref{lem:offdiag} gives $(\log qX)^3 \approx 8(\log q)^3$, and
the certificate consumes that term as a fraction of $\avg N \asymp
Tl/2\pi$ (Lemma~\ref{lem:trace}, Step~4), so the derived constant is
$2\pi\cdot 8 = 16\pi$; the $\varepsilon_0 = 0.5$ threshold moves
from $10^{914}$ to $10^{3357}$ accordingly, while at
$\varepsilon_0 = 1, 2$ the A8 roots ($10^{47.42}$, $10^{6.77}$)
stay far below the binding A7. A second, smaller correction is of
the same kind: the certificate charges the trace error \emph{four}
times, through $4\tr\widehat A_\chi/\avg N = 4(1 + O(\mathcal T_q))$
with $\mathcal T_q \ll l/T + q^{-1/2+o(1)}$
(Lemma~\ref{lem:trace}, Step~4), exactly as it charges the buffer
four times through $2N_\chi(I')/\avg N = 2(1 + 2D_0/T)$; earlier
versions carried the factor on the buffer term alone and wrote
$l/T + q^{-1/2}$ where A8 now reads $4l/T + 4q^{-1/2}$. The two
terms are numerically negligible at the roots, so no quoted
threshold moves --- only the exact roots, by $+0.05$, $+0.03$ and
$+0.02$ in $\log_{10} q$ at $\varepsilon_0 = 0.5, 1, 2$ --- but a
budget that charges one error at two different rates is not an
audit, which is what this subsection claims to be.

### 1e. The T-range audit's gate (a) (verbatim excerpt):

$T$ enters the chain only through three gates, each range-tolerant.
\emph{(a) The density scale:} every lemma is stated in
$l = \log(qT/2\pi)$, and across the whole range
$l = \log q + O_A(\log\log q)$ --- an additive perturbation absorbed
by every $l$-generic bound; the tail (Lemma~\ref{lem:tail},
Corollary~\ref{cor:tail}) reads $T$ only through $l$ and through the
split at condition A6's $D_0 \le T$, which needs only $T \gg l^2$,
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

## 4. THE PROPOSAL (to be attacked)

Replace the Gevrey-2 flat-top by an Ingham flat-top:

  mu := big-convolution over k >= 1 of (2a_k)^{-1} 1_{[-a_k, a_k]},
  a_k := c0 * w / (k * log^2(k+2)),   c0 normalizing  sum_k a_k = w,
  phi := 1_{[-P, P]} * mu,   P := L/2 - w,

so phi is even, 0 <= phi <= 1, supported in [-L/2, L/2], identically 1 on
[-L/2 + 2w, L/2 - 2w] (same plateau/support structure as the current
flat-top, hence A3's a- and b-constants keep their form). Its transform

  phihat(xi) = (2 sin(P xi)/xi) * prod_k sinc(a_k xi)

is claimed to satisfy the strip envelope

  |phihat(x - iy)| <= e^{L|y|/2} * C_I * (1/|x|) * exp(-c_I * w|x| / log^2(2 + w|x|))

for |y| <= 1/2, with EXPLICIT, small constants C_I, c_I > 0 (c_I roughly
2*c0/e from the count K(x) = #{k : a_k|x| > e} and
sum_{k <= K} log(a_k |x|) ≈ 2K).

Claimed consequences:
(P1) The tail lemma's Steps 2-4 go through with
     F(r) := (1/r^2) exp(-2 c_I w r / log^2(2+wr)) in place of the
     stretched exponential; the shell/integral evaluations close because
     F is decreasing and integrable with the analogous explicit integrals.
(P2) cor:tail holds with D0 := C * l (log l)^2 for a computable C
     (the strip factor X^{1/2} = e^{lambda l/2} is beaten when
     c_I w D0 / log^2 D0 >= (lambda l/2)(1 + eps0/4)), giving tail
     O((log q)^{-K}) for every K, and D0 * l = o(Tl) as soon as
     T / (l (log l)^2) -> infinity.
(P3) A6 and A7 hold with the new D0 and new constants; A7's threshold
     q0 IMPROVES because C_I^2 << C_rho^2 = 6.56e8.
(P4) Nothing else in the quoted material consumes the Gevrey-2 form
     specifically: Steps 1-3 of the tail proof are "character-blind",
     and the only envelope facts used are (i) the strip factor
     e^{L|y|} <= X^{1/2} on |y| <= 1/2, (ii) monotone decay, (iii) the
     explicit tail integrals. [If you find another consumer IN THE QUOTED
     TEXT, name it.]

## 5. THE WALL (verify independently)

Claim: for ANY window phi supported in [-L/2, L/2] with phihat not
identically 0, the Beurling–Levinson log-integral theorem
(integral of log|phihat(r)| / (1+r^2) dr > -infinity) forbids decay
exp(-c r / log r), and admits exp(-c r / (log r)^{1+delta}). Hence any
proof in this architecture (off-line zeros controlled by strip factor
e^{L/2} times envelope decay at distance D0, buffer loss D0*l against
budget Tl) requires D0 >~ L log D0, so T >> (log q)(loglog q) is a hard
floor FOR THIS METHOD, regardless of window choice. State precisely what
"this method" must mean for the wall to be airtight (which steps of the
quoted tail proof are essential to the wall claim), and whether the
(log l)^2 in (P2) vs the log D0 in the wall leaves a genuine gap
(l log l vs l (log l)^2 — which is the true optimum?).

## 6. Attack checklist (minimum; add your own)

- The strip bound for the sinc product: |sinc(a(x-iy))| control BOTH for
  small and large |a z|; does the product really keep the envelope shape
  in the strip, or does the |x|-decay degrade as |y| grows? (The current
  lemma's e^{L|y|/2} multiplies the REAL-AXIS bound — check the proposal
  achieves the same factorization, constants included.)
- Convergence and normalization of c0; the exact decay computation
  (the claimed sum_{k<=K} log(a_k|x|) ≈ 2K — do the loglog corrections
  destroy the log^2 exponent?).
- Step 3's "F(D)/F(D+1) <= ..." isolated-term absorption and the
  monotonicity claims — redo them for the new F.
- Step 4's split at j = T and the j > T block: the current proof pays
  the sqrt-j with HALF the stretched exponential; redo with the new
  envelope. Does log(5qj) <= log(qT) + sqrt(j) still suffice, or does
  the new envelope need a different split?
- A7 rewritten with new constants: exhibit the inequality and check it
  is SATISFIABLE for moderate q (the current binding threshold is
  q0 ~ 10^78 at eps0 = 2 — does the swap really improve or does the
  Ingham C_I hide largeness?).
- (P4): hunt the quoted text for any OTHER use of the specific
  e^{-c sqrt(wr)} form — e.g. the j > T block's "half the stretched
  exponential", the buffer analysis, the isolated-term constant
  4e^{2/3}.
- The wall: is the log-integral theorem correctly invoked for phihat
  (entire of exponential type, L^2 or L^1 on R)? State the exact
  theorem. Is D0 >~ L log D0 the right reading, or L log L, or
  L (log L)(loglog L)^2?

## 7. Deliverable

Verdict per claim (P1)-(P4) and the wall: CONFIRMED / REFUTED /
PLAUSIBLE-BUT-GAP, with exact failing steps, corrected constants where
needed, and the sharpest D0 (hence T-floor) the swap can honestly deliver.
