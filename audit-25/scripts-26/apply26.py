#!/usr/bin/env python3
"""Batch 2.6: apply the corrections to the working copies.

Each entry is (finding id, file, old, new).  `old` must occur exactly once in
the BASE copy; the script rebuilds work/ from base/ on every run, so it is
idempotent.  Usage: python3 apply26.py <batch-26 directory>
"""
import sys, os

E = []
def ed(fid, f, old, new):
    E.append((fid, f, old, new))

FT, RP = 'family-theorem.tex', 'review-package.tex'

# ---------------------------------------------------------------- E1
ed('E1a', FT,
r"""The lower bound on $C$ is what makes $X < q/2$ (Appendix~B.4); the""",
r"""The lower bound on $C$ is what makes $X < q/2$ at this $T$ (Appendix~B.4); the""")
ed('E1a-rp', RP,
r"""The lower bound on $C$ is what makes $X < q/2$ (Article, Appendix~B.4);""",
r"""The lower bound on $C$ is what makes $X < q/2$ at this $T$ (Article, Appendix~B.4);""")
ed('E1b', FT,
r"""particular the constant-factor class
$T \asymp (\log q)^{2+\varepsilon_0}$ is covered. Each gate is listed with the reason it is range-tolerant.""",
r"""particular the constant-factor class
$T \asymp (\log q)^{2+\varepsilon_0}$ is covered when $C > 2 + \varepsilon_0$. Each gate is listed with the reason it is range-tolerant.""")
ed('E1c', FT,
r"""the exact $T := (\log q)^{2+\varepsilon_0}$; replacing $T$ by $cT$
enters A7 only through $l \to l + \log c$, and divides the three
$T$-terms of A8 by $c$ up to the same shift of $l$. The thresholds are not recomputed here.""",
r"""the exact $T := (\log q)^{2+\varepsilon_0}$; replacing $T$ by $cT$
enters A7 only through $l \to l + \log c$, divides the three
$T$-terms of A8 by $c$ up to the same shift of $l$, and turns the half
$X < q/2$ of A5 into
\[
\lambda\log c \;<\; (C - 2 - \varepsilon_0)\log\log q + \log\pi
+ \frac{C\log\log q}{\log q}\,\log\frac{T}{2\pi},
\]
with $\lambda$ and $T$ those of Section~\ref{sec:setup}. For
$C > 2 + \varepsilon_0$ this holds for all large $q$ at every fixed
$c$. At $C = 2 + \varepsilon_0$, the value at which the tables are
computed, it holds for every $c \le \pi$ once $T > 2\pi$ and fails for
all large $q$ when $c > \pi$, so a constant factor $c > \pi$ needs
$C > 2 + \varepsilon_0$. The thresholds are not recomputed here.""")

# ---------------------------------------------------------------- E3
ed('E3', FT,
r"""gives $D_0 \le 0.57\,l^2$ at $\lambda = 2 - \delta$ against Part~I's
$0.14\,l^2$, still $O(l^2)$, so one height
$T = (\log Q)^{2+\varepsilon_0}$ serves all $\lambda < 2$. Both figures are the coefficient of $l^2$ in $D_0$, not the ratio $D_0/T$, whose $\varepsilon_0 \to 0$ limit""",
r"""gives $D_0 \le 0.57(1+\varepsilon_0/4)^2\,l^2$ at $\lambda = 2 - \delta$ against Part~I's
$D_0 \le 0.141(1+\varepsilon_0/4)^2\,l^2$, still $O(l^2)$, so one height
$T = (\log Q)^{2+\varepsilon_0}$ serves all $\lambda < 2$. Both figures bound the factor $(3\lambda/8)^2$ of $D_0$, not the ratio $D_0/T$, whose $\varepsilon_0 \to 0$ limit""")

# ---------------------------------------------------------------- G1
ed('G1', FT,
r"""$N_\chi(t+1)-N_\chi(t) \le A_0\log(q(t+3))$
(Montgomery--Vaughan, \emph{Multiplicative Number Theory I},
Thm.~14.5; Iwaniec--Kowalski Thm.~5.24), in place of the source's""",
r"""$N_\chi(t+1)-N_\chi(t) \le A_0\log(q(t+3))$, which follows from the
Riemann--von Mangoldt formula with its remainder $O(\log q(t+2))$
uniform in $\chi$
(Montgomery--Vaughan, \emph{Multiplicative Number Theory I},
Thm.~14.5; Iwaniec--Kowalski Thm.~5.24), in place of the source's""")

# ---------------------------------------------------------------- G2
ed('G2a', FT,
r"""$\chi$, on the zero side of the explicit formula
\cite[(2.2), (2.10)]{AF26}, the Gram matrix of the Weil Hermitian form of $L(s,\chi)$ against these""",
r"""$\chi$, on the zero side of the explicit formula
(\cite[(2.2), (2.10)]{AF26} for $\zeta$ and even test functions; for
$L(s,\chi)$ and test functions that need not be even,
\cite[Prop.~2.1 with \S7.3(i)]{paper}), the Gram matrix of the Weil Hermitian form of $L(s,\chi)$ against these""")
ed('G2b', FT,
r"""Weil's explicit formula in the spectral form \cite[(2.2)]{AF26}
(v1: \cite[Prop.~2.1]{paper}) therefore applies to $L(s,\chi)$,""",
r"""Weil's explicit formula in the spectral form \cite[(2.2)]{AF26}
(v1: \cite[Prop.~2.1 with \S7.3(i)]{paper}) therefore applies to $L(s,\chi)$,""")

# ---------------------------------------------------------------- G3, M4, M5
ed('G3a', FT,
r"""accessible $q$ and the $T$-range over which the theorem holds are
collected in Appendix~\ref{app:adm}.""",
r"""accessible $q$ and an observation on the range of $T$ are
collected in Appendix~\ref{app:adm}.""")
ed('G3b+M4+M5', FT,
r"""$(\log Q)^2 \le T \le (\log Q)^A$ in \cite{Sono}, the latter with the
same lower exponent as here. The
corollary therefore admits a common-window variant: fix one""",
r"""$(\log Q)^2 \le T \le (\log Q)^A$ in \cite{Sono}, the latter with the
lower exponent $2$ where $2 + \varepsilon$ is required here. Granted
that extension, the
corollary admits a common-window variant when $C \ge A$: fix one""")
ed('G3c+M4', FT,
r"""$(\varepsilon, \varepsilon', A)$. In the unweighted form the
same holds above the $\sqrt Q$ split, with $A + 1$ in place of $A$
at the bottom of the range. The displayed corollary is kept in its""",
r"""$(\varepsilon, \varepsilon', A)$. In the unweighted form the
same holds above the $\sqrt Q$ split with the upper exponent $A + 1$
in place of $A$, since $(\log Q)^A \le (2\log q)^A$ there, so that
the extension is used with $C \ge A + 1$. The displayed corollary is kept in its""")
ed('G3-rp1', RP,
r"""the corollary, the outcome of the dedicated $T$-range audit:
Theorem~1.1 holds uniformly for every $T$ with
$(\log q)^{2+\varepsilon} \le T \le (\log q)^A$, and Remark~1.3
derives a common-window variant of the corollary from it; the""",
r"""the corollary, the outcome of the dedicated $T$-range audit:
the proof of Theorem~1.1 extends, when $C \ge A$, to every $T$ with
$(\log q)^{2+\varepsilon} \le T \le (\log q)^A$, an observation that
the Article does not state as a theorem, and Remark~1.3
states a common-window variant of the corollary conditional on it; the""")
ed('G3-rp2', RP,
r"""repository, \texttt{proof-audit.md} \S C4(i)) extends Theorem~1.1
to every $T$ with $(\log q)^{2+\varepsilon} \le T \le (\log q)^A$,
and Remark~1.3 derives a common-window variant of the corollary
from it. The reviewer is asked to attack that derivation --- in""",
r"""repository, \texttt{proof-audit.md} \S C4(i)) argues that the proof
of Theorem~1.1 extends, when $C \ge A$,
to every $T$ with $(\log q)^{2+\varepsilon} \le T \le (\log q)^A$,
and Remark~1.3 states a common-window variant of the corollary
conditional on it. The reviewer is asked to attack that derivation --- in""")

# ---------------------------------------------------------------- G4
ed('G4a', FT,
r"""constants of Appendix~\ref{app:gevrey}, up to the absolute constant of
Lemma~\ref{lem:tail}, which is argued to fit its $L^2$ slack
(Corollary~\ref{cor:tail}), not computed.""",
r"""constants of Appendix~\ref{app:gevrey}, up to the absolute constant of
Lemma~\ref{lem:tail}, which is not computed; the statement of the
lemma leaves it a slack $L^2$ (Corollary~\ref{cor:tail}).""")
ed('G4b', FT,
r"""restored rather than absorbed into $\ll l^4$
(Corollary~\ref{cor:tail}), is the convention that defines $q_0$ \\""",
r"""restored rather than absorbed into $\ll l^4$
(Corollary~\ref{cor:tail}) and the absolute constant of
Lemma~\ref{lem:tail} set to $1$, is the convention that defines $q_0$ \\""")

# ---------------------------------------------------------------- I2
ed('I2a', FT,
r"""at an arbitrary fixed $\lambda \in (0,1)$; the specialisation
$\lambda = \lambda(q)$ is made in Section~\ref{sec:assembly}. There and""",
r"""at an arbitrary fixed $\lambda \in (0,1)$, except where they evaluate
a threshold, a scope or a rate at $\lambda(q)$ and say so; the specialisation
$\lambda = \lambda(q)$ is made in Section~\ref{sec:assembly}. There and""")
ed('I2a-rp', RP,
r"""the Article's zero side, prime side and reduction all run at an
arbitrary fixed $\lambda \in (0,1)$, and the endgame specialisation
$\lambda = \lambda(q)$ is made only in its assembly section.""",
r"""the Article's zero side, prime side and reduction all run at an
arbitrary fixed $\lambda \in (0,1)$, except where they evaluate a
threshold, a scope or a rate at $\lambda(q)$ and say so, and the
endgame specialisation
$\lambda = \lambda(q)$ is made in its assembly section.""")
ed('I2b', FT,
r"""O_2 \ll XL/(q-2)$, both $o(\mathrm{main})$ since $X/q \to 0$ at
$\lambda < 1$. The full accounting is written out in""",
r"""O_2 \ll XL/(q-2)$, both $o(\mathrm{main})$ since $X/(qTl) \to 0$.
The full accounting is written out in""")
ed('I2b-rp', RP,
r"""$o(\mathrm{main})$ since $X/q \to 0$ at $\lambda < 1$; they are""",
r"""$o(\mathrm{main})$ since $X/(qTl) \to 0$; they are""")
ed('I2c', FT,
r"""$\lambda < 1$ both ratios are $o(1)$ with a power-of-$q$ margin,
which is the \textup{(R1)} claim ``$o(\mathrm{main})$ since
$X/q \to 0$''. At the parameter choice of Theorem~1.1,""",
r"""$\lambda < 1$ both ratios are $o(1)$ with a power-of-$q$ margin,
since $X/q \to 0$. At the parameter choice of Theorem~1.1,""")

# ---------------------------------------------------------------- I3
ed('I3', FT,
r"""$1 \le w \le L/8$ free and remarks that ``the reader loses nothing
by taking $w = 1$''. The exact finite-$L$ taper factor""",
r"""$1 \le w \le L/8$ free and remarks that ``the reader loses nothing
by taking $w = 1$''. The upper bound $w \le L/8$ is not in the list
of its \S7.1. The proofs of its \S\S2--5 use it at two places: for
$C_2L/(4w) \ge 1$ in the computation of its (2.18), where
$C_2 \ge 4$ is the constant of its (2.13) (Appendix~B.6), and for the
remainder of $(L-2w)^3 = L^3 - 6wL^2 + O(w^2L)$ in the proof of its
Proposition~5.6. At $w = 1$ both hold for $L \ge 4$, so condition A3
suffices. The exact finite-$L$ taper factor""")

# ---------------------------------------------------------------- I4
ed('I4', FT,
r"""$5/6$. The error terms are those of Theorem~1.1 with one change: the
coefficient of the $C\log\log q/\log q$ term is $(H^*)'(1) =
\tfrac12\cot^2\tfrac1{\sqrt2} = 0.684755\ldots$, resp.\ half of it,
in place of $H'(1) = 2/3$.""",
r"""$5/6$. The error terms are those of Theorem~1.1 with the functional
and the taper constants of D.5 and the window constants of D.1(v), D.4
and D.7; in particular the
coefficient of the $C\log\log q/\log q$ term is $(H^*)'(1) =
\tfrac12\cot^2\tfrac1{\sqrt2} = 0.684755\ldots$, resp.\ half of it,
in place of $H'(1) = 2/3$.""")

# ---------------------------------------------------------------- I5
ed('I5', FT,
r"""162 have complete proofs; the one \texttt{sorry} is an intentional
specification, the main theorem, pending the full \S3--\S6
formalization. Among them, 27""",
r"""162 have complete proofs; the one \texttt{sorry} is an intentional
specification, pending the full \S3--\S6
formalization. It states the simple-zero clause of Theorem~1.1 without
the rate: for every $\varepsilon_0 > 0$ and $\varepsilon > 0$ there is
$Q_0$ such that, for every prime $q \ge Q_0$ and
$T = (\log q)^{2+\varepsilon_0}$, the inequality of Theorem~1.1 holds
with $2/3 - \varepsilon$ in place of $2/3 - O(\cdot)$. It does not
contain the $5/6$ clause. Among the 163, 27""")

# ---------------------------------------------------------------- I6
ed('I6', FT,
r"""$C_2 \le 31.3$ of the B.6 envelope
$\psi = \min\{L, 2/|r|, C_2/(wr^2)\}$. It moves by $4\%$, and the""",
r"""$C_2 \le 31.3$ of the branch $C_2/(wr^2)$ of the B.6 envelope. It moves by $4\%$, and the""")

# ---------------------------------------------------------------- I7
ed('I7', FT,
r"""(\log q)^{-3-\varepsilon_0}$; the trace error, $O(1/T)$ by
Lemma~\ref{lem:trace} and budgeted as $4l/T$ in condition A8; the""",
r"""(\log q)^{-3-\varepsilon_0}$; the trace error, $O(l/T)$ by
Lemma~\ref{lem:trace} and budgeted as $4l/T$ in condition A8; the""")

# ---------------------------------------------------------------- I8
ed('I8', FT,
r"""correlated evidence from a single experiment. The audit that
preceded this version read every statement against its proof,
recomputed every printed constant, and verified every external
citation at its source. Two further instances read the zero side and
the prime side blind. No external mathematician has reviewed the""",
r"""correlated evidence from a single experiment. The audit of
4--5 September 2026, on Versions 2.4.2 to 2.4.5, read every statement
against its proof, recomputed every printed constant, and checked the
external citations at their sources where these could be obtained; the
theorem numbers cited from the books of Montgomery--Vaughan and
Iwaniec--Kowalski have not been checked. Two further instances read the zero side and
the prime side blind. The batches of changes from Version 2.4.6 to the
bandwidth and the rate of the present version were each read by an
instance that had not written them. The text of 21 November 2026 was
then read end to end by one instance that had not seen it; it
recomputed the thresholds of Table~2 and the roots of conditions
A1--A8 and checked the imports against the source at statement level,
and the corrections it prompted were made afterwards.
Remark~\ref{rem:connes} was written after the batch readings; one
reader, the same, has checked it against Connes's text. No external mathematician has reviewed the""")

# ---------------------------------------------------------------- I9
ed('I9', FT,
r"""Corollary~\ref{cor:tail} ($\theta_0 \ll_{K,\varepsilon_0} (\log q)^{-K}$ for every fixed $K$).""",
r"""Corollary~\ref{cor:tail} ($\theta_0 \ll_{K,\varepsilon_0} (\log q)^{-K}$ for every fixed $K$, uniformly in $\lambda \ge 1/2$).""")

# ---------------------------------------------------------------- M2
ed('M2a', FT,
r"""for every Bruhat--Schwartz function $h$, the operator $W(h)$ is of
trace class and its trace is the sum of
$\widehat h(\tilde\chi,\rho) = \int h(g)\tilde\chi(g)|g|^{\rho}\,d^*g$""",
r"""for every Bruhat--Schwartz function $\eta$, the operator $W(\eta)$ is of
trace class and its trace is the sum of
$\widehat\eta(\tilde\chi,\rho) = \int\eta(g)\tilde\chi(g)|g|^{\rho}\,d^*g$""")
ed('M2b', FT,
r"""$h_F(\kappa t) := \overline{\tilde\chi(\kappa)}\,F(-\log t)$. Then
\[
\operatorname{Tr} W(h_F) \;=\; \sum_{\gamma}\widehat F(\gamma),""",
r"""$\eta_F(\kappa t) := \overline{\tilde\chi(\kappa)}\,F(-\log t)$. Then
\[
\operatorname{Tr} W(\eta_F) \;=\; \sum_{\gamma}\widehat F(\gamma),""")
ed('M2c', FT,
r"""$\bigl(\operatorname{Tr} W(h_{f_k * f_{k'}^\sharp})\bigr)_{0 \le k,k' < d}$""",
r"""$\bigl(\operatorname{Tr} W(\eta_{f_k * f_{k'}^\sharp})\bigr)_{0 \le k,k' < d}$""")

# ---------------------------------------------------------------- M7
ed('M7', FT,
r"""height in $I'$. By Lemma~\ref{lem:blocks}, $c^{*}\widehat A_\chi c$
is the pull-back under""",
r"""height in $I'$. By the proof of the source's Proposition~4.1, run per
character as in Lemma~\ref{lem:blocks}, $c^{*}\widehat A_\chi c$
is the pull-back under""")

# ---------------------------------------------------------------- M8
ed('M8', FT,
r"""(h) is $1 - 2w/L \le b \le a \le 1$ (Lemma~\ref{lem:tail}, Step~1;
the notation of Section~\ref{sec:prime}) at $w = 1$, and the sandwich""",
r"""(h) is $1 - 2w/L \le b \le a \le 1$ (the source's (2.14); the outer
bounds are in Lemma~\ref{lem:tail}, Step~1 and
the notation of Section~\ref{sec:prime}) at $w = 1$, and the sandwich""")

# ---------------------------------------------------------------- M10
ed('M10', FT,
r"""moment, $O(1)$ to $\Frob{\Ghat_\chi}^2$ (Lemma~\ref{lem:offdiag}). The second moment therefore reduces to the""",
r"""moment, $O(1)$ to the family average of $\Frob{\Ghat_\chi}^2$ (Lemma~\ref{lem:offdiag}). The second moment therefore reduces to the""")

# ---------------------------------------------------------------- M11
ed('M11', FT,
r"""\e^{-\frac23\sqrt{w|r|}}$ with $C_\varrho = 2\e^{9/2}/I_b$. Numerically, $|\int_0^1\varrho_B'(y)\e^{-i\beta y}\,dy|$ fits
$\e^{2.88 - 1.53\sqrt\beta}$ on $20 \le \beta \le 400$""",
r"""\e^{-\frac23\sqrt{w|r|}}$ with $C_\varrho = 2\e^{9/2}/I_b$. Numerically, the local maxima of $|\int_0^1\varrho_B'(y)\e^{-i\beta y}\,dy|$ fit
$\e^{2.89 - 1.53\sqrt\beta}$ on $20 \le \beta \le 400$""")

# ---------------------------------------------------------------- M13
ed('M13', FT,
r"""Appendix~\ref{app:hls}, $C_{\mathrm{HLS}} = 16$ & its window is the
Gallagher boxcar, unrelated to $\varphi$ \\""",
r"""Appendix~\ref{app:hls}, $C_{\mathrm{HLS}} = 16$ & used by
Section~\ref{sec:stripthm} only, not by Theorem~1.1 or the variant; its
window is the
Gallagher boxcar, unrelated to $\varphi$ \\""")

def main(root):
    import shutil
    for f in (FT, RP):
        shutil.copyfile(os.path.join(root, 'base', f), os.path.join(root, 'work', f))
    txt = {f: open(os.path.join(root, 'work', f), encoding='utf-8').read() for f in (FT, RP)}
    base = dict(txt)
    ok = True
    for fid, f, old, new in E:
        n = base[f].count(old)
        if n != 1 or txt[f].count(old) != 1:
            print('FAIL %-10s %s: old text occurs %d time(s) in base, %d in work' % (fid, f, n, txt[f].count(old)))
            ok = False
            continue
        txt[f] = txt[f].replace(old, new)
        print('ok   %-10s %s' % (fid, f))
    if not ok:
        sys.exit(1)
    for f in (FT, RP):
        open(os.path.join(root, 'work', f), 'w', encoding='utf-8').write(txt[f])
    print('%d edits applied' % len(E))

if __name__ == '__main__':
    main(sys.argv[1])
