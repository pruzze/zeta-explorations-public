import sys, io
src = "/Users/pruzze/Dev/zeta-explorations/latex/family-theorem.tex"
dst = "/private/tmp/claude-501/-Users-pruzze-Dev-zeta-explorations/cccc8fef-d683-4dab-ab8c-84e4a374968f/scratchpad/review251/ft-251.tex"
t = io.open(src, encoding="utf-8").read()
E = []
def R(tag, old, new):
    E.append((tag, old, new))

R("a1-Ib", r"""\[
\varrho_B(x) := I_b^{-1}\int_0^x h(t)h(1-t)\,dt, \qquad
h(t) := \e^{-1/t}\mathbf{1}_{t>0}, \quad
I_b = 7.0299\cdot 10^{-3},
\]
chosen so that""", r"""\begin{gather*}
\varrho_B(x) := I_b^{-1}\int_0^x h(t)h(1-t)\,dt, \qquad
h(t) := \e^{-1/t}\mathbf{1}_{t>0}, \\
I_b := \int_0^1 h(t)h(1-t)\,dt = 7.02985840661\ldots\cdot 10^{-3},
\end{gather*}
chosen so that""")

R("k-909", r"""range $r \ge D_0 \gg 1$ it is $(1+w)^2r^2(1+O(1/D_0))$, so""",
  r"""range $r \ge D_0 \ge 1$ it is at most $(1+w)^2r^2$, so""")

R("a2-1054", r"""$C_\varrho^2 = (2\e^{9/2}/I_b)^2 = 6.56\cdot10^8$. Consequently""",
  r"""$C_\varrho^2 = (2\e^{9/2}/I_b)^2 \le 6.56\cdot10^8$. Consequently""")

R("b-R2", r"""$L$-, $q$- and $\chi$-independent and equals $1 + O(1/L)$ for this
article's window at $w = 1$, and""", r"""$q$- and $\chi$-independent and equals $1 + O(1/L)$ for this
article's window at $w = 1$, and""")

R("h-1494", r"""Corollary~\ref{cor:tail} ($\theta_0 \le (\log q)^{-K}$, every $K$).""",
  r"""Corollary~\ref{cor:tail} ($\theta_0 \ll_{K,\varepsilon_0} (\log q)^{-K}$ for every fixed $K$).""")

R("f-1551", r"""section's inequality chains or in Proposition~\ref{prop:uniform}(a)--(f)
and (h) does, and (g) holds with $H^*(1) = 0.6725007$ and
$(H^*)'(1) = 0.684755$ in place of $2/3$ (Appendix~\ref{app:mt}).""",
  r"""section's inequality chains does. Proposition~\ref{prop:uniform}(a)--(d)
hold as stated, (e) with $C_\varrho^{\mathrm{MT}}$ of D.4, (f) with
$C_2 \le 32.6$ of D.1(v), (g) with $H^*(1) = 0.6725007$ and
$(H^*)'(1) = 0.684755$ in place of $2/3$, and (h) with the limits of
$a$, $b$ and of the moment functional given in D.5 and D.7
(Appendix~\ref{app:mt}).""")

R("h-1608", r"""\item[(e)] the tail satisfies $\theta_0 \le (\log q)^{-K}$ for every
fixed $K$,""", r"""\item[(e)] the tail satisfies $\theta_0 \ll_{K,\varepsilon_0} (\log q)^{-K}$ for every
fixed $K$,""")

R("d-1610", r"""\item[(f)] the \textup{(R2)} end effects satisfy $\mathcal E_1 +
\mathcal E_2 \ll C_2 L^3l^2(\log L)(\log T)$ against $L^2\bar M \asymp
(b/2\pi)L^3Tl^2$, a relative error $\asymp (2+\varepsilon_0)(\log\log
q)^2(\log q)^{-(2+\varepsilon_0)}$;""", r"""\item[(f)] the \textup{(R2)} end effects satisfy $|\mathcal E_1| +
|\mathcal E_2| \ll C_2 L^3l^2(\log L)(\log T)$ against $L^2\bar M \asymp
(b/2\pi)L^3Tl^2$, a relative error $\ll (2+\varepsilon_0)(\log\log
q)^2(\log q)^{-(2+\varepsilon_0)}$;""")

R("i-1647", r"""$\widehat A_\chi \to \Ghat_\chi$ of cost $O(\theta_0\sqrt{Tl})$, are $O(\exp(-(1+o(1))\log q/\log\log q))$ resp.\ $O((\log q)^{-K})$,
uniformly. (g) is""", r"""$\widehat A_\chi \to \Ghat_\chi$ of cost $O(\theta_0\sqrt{Tl})$, are $O(\exp(-(1+o(1))\log q/\log\log q))$ resp.\ $O((\log q)^{-K})$,
uniformly. The errors of \textup{(R3)} and \textup{(R4)},
$O(l^2\log L)$ and $O(L^2\log L)$ against
$\bar M \asymp (b/2\pi)LTl^2$ (the source's Propositions~5.5
and~5.6), are $O(\log L/(LT))$ relative, and the factor
$1 + O(\ell_{1,\chi}^{-2})$ of \textup{(R3)} is $1 + O(l^{-2})$. (g) is""")

R("g-1700", r"""absorbed by the stretched-exponential Gevrey envelope, exactly as in
the paper's own $\mathcal E_2$ treatment;""", r"""absorbed by the $r^{-2}$ branch of the envelope, exactly as in
the paper's own $\mathcal E_2$ treatment;""")

R("g-1705", r"""$|\mathcal E_2| \ll L^3\bar B_I^2\Psi_0\log T$. Here
$\bar B_I := \sup_{|\tau| \le 2T}\bar B(\tau)$,
$\bar B_I^2 \le l^2/4$ ($l \ge 60$, Lemma~F(iv)), $\Psi_0 \asymp \log L$ and""",
  r"""$|\mathcal E_2| \ll L^3l^2\Psi_0\log T$. Here
$\bar B_I := \sup_{|\tau| \le 4T}\bar B(\tau)$,
$\bar B_I^2 \le l^2/4$ ($l \ge 63$, Appendix~B.6), $\Psi_0 \ll \log L$ and""")

R("d-1711", r"""the relative error is $\asymp (2+\varepsilon_0)(\log\log q)^2(\log""",
  r"""the relative error is $\ll (2+\varepsilon_0)(\log\log q)^2(\log""")

R("c-R3", r"""The majorant $\bar B(\tau)^2 \ll l^2$ is proved in
Appendix~\ref{app:decouple} (Lemma~F), fully uniform in $\tau$ and
with no input from Lemma~\ref{lem:offdiag}.\footnote{The""",
  r"""The majorant $\bar B(\tau) \ll l + \log(2 + |\tau|/T)$,
$\tau \in \mathbb R$, is Lemma~F(iv) of Appendix~\ref{app:decouple}; its
prime part, Lemma~F(iii), is uniform in $\tau$, and it uses
no input from Lemma~\ref{lem:offdiag}.\footnote{The""")

R("g-1797", r"""|\mathcal E_2| \;\ll\; L^3\,\bar B_I^2\,\Psi_0\,\log T, \qquad
\bar B_I^2 \le l^2/4 \ \ \text{(Lemma~F(iv), } l \ge 60),
\]
with $\Psi_0 := \int_0^\infty\psi \asymp \log L$ the mass of the""",
  r"""|\mathcal E_2| \;\ll\; L^3\,l^2\,\Psi_0\,\log T, \qquad
\bar B_I^2 \le l^2/4 \ \ \text{(Appendix~B.6, } l \ge 63),
\]
with $\Psi_0 := \int_0^\infty\psi \ll \log L$ the mass of the""")

R("d-1806", r"""\frac{\mathcal E_1 + \mathcal E_2}{L^2\bar M}
\;\asymp\; (2+\varepsilon_0)\,(\log\log q)^2\,""", r"""\frac{|\mathcal E_1| + |\mathcal E_2|}{L^2\bar M}
\;\ll\; (2+\varepsilon_0)\,(\log\log q)^2\,""")

R("g-1821", r"""$|\mathcal E_2| \ll L^3\bar B_I^2\Psi_0\log T$, the factor $\log T$""",
  r"""$|\mathcal E_2| \ll L^3l^2\Psi_0\log T$, the factor $\log T$""")

R("l-1902", r"""the parity alone, of modulus at most $0.02981\,\tau^{-2}$ for
$|\tau| \ge 1$; (c)""", r"""the parity alone, and is $O(\tau^{-2})$ for $|\tau| \ge 1$ with an
absolute implied constant; (c)""")

R("l-1939", r"""is no $q$ left to be uniform in. Its modulus is at most
$0.02981\,\tau^{-2}$ for $|\tau| \ge 1$, the supremum over both
parities being attained at $\tau = 1$, $\kappa = 0$, with asymptote
$-\tau^{-2}/(48\pi)$ for both parities; the explicit form
$\le \tau^{-2}$ that Appendix~B.3, Step~6 uses follows. The""",
  r"""is no $q$ left to be uniform in. By Stirling's formula for
$\Gamma'/\Gamma$ it is asymptotic to $-\tau^{-2}/(48\pi)$ as
$|\tau| \to \infty$ for both parities, and it is continuous on
$|\tau| \ge 1$, hence $O(\tau^{-2})$ there. Numerically its modulus is
at most $0.02981\,\tau^{-2}$ for $|\tau| \ge 1$, the largest value
found being at $\tau = 1$, $\kappa = 0$; this value is not used.
Appendix~B.3, Step~6 proves the explicit bound it needs. The""")

R("l-2556", r"""overall: $\avg_\chi \mu_{\kappa(\chi)}(\tau)^2 \le M(\tau)^2$. From
the explicit Stirling remainder of Proposition~\ref{prop:G3}(b),
uniform in $q$ and $\kappa$,
$|\mu_\kappa(\tau) - \frac{1}{2\pi}\log\frac{q|\tau|}{2\pi}| \le
\tau^{-2}$ for $|\tau| \ge 1$. For $|\tau| \le 1$,""",
  r"""overall: $\avg_\chi \mu_{\kappa(\chi)}(\tau)^2 \le M(\tau)^2$. For
$|\tau| \ge 1$ and $z = a + i\tau/2$, $a = \frac14 + \frac\kappa2$,
Binet's second formula $\psi(z) = \log z - \frac{1}{2z} -
2\int_0^\infty u\,(u^2+z^2)^{-1}(\e^{2\pi u}-1)^{-1}du$, with
$|u^2 + z^2| \ge |\Im z^2| = a|\tau|$ and
$\int_0^\infty u\,(\e^{2\pi u}-1)^{-1}du = \frac1{24}$, gives
$|\Re\psi(z) - \log\frac{|\tau|}{2}| \le \frac{2a^2}{\tau^2} +
\frac{1}{|\tau|} + \frac{1}{12a|\tau|} \le 2.24$, hence, uniformly in
$q$ and $\kappa$,
$|\mu_\kappa(\tau) - \frac{1}{2\pi}\log\frac{q|\tau|}{2\pi}| \le
0.36$ for $|\tau| \ge 1$. For $|\tau| \le 1$,""")

R("d-2690", r"""$10\Psi_0^2 + 6C_2\Psi_0/h$). The split would therefore inflate both
end effects by a factor $\asymp L/\log L$.""", r"""$10\Psi_0^2 + 6C_2\Psi_0/h$). The split would therefore inflate both
end-effect bounds by a factor $\gg L/\log L$.""")

R("g-2713", r"""$\mathbb R^2$. The growth is absorbed by the stretched-exponential
envelope exactly as in Lemma~\ref{lem:gevrey}. Verifying""",
  r"""$\mathbb R^2$. The growth is absorbed by the $C_2/(wr^2)$ branch of
$\psi$, as in the source's treatment of $\mathcal E_2$. Verifying""")

R("g-2720", r"""$\bar B_I := \sup_{|\tau| \le 2T}\bar B(\tau)$, so
$\bar B_I^2 \le l^2/4$ for $l \ge 60$ by Lemma~F(iv). For the
lattice tail,""", r"""$\bar B_I := \sup_{|\tau| \le 4T}\bar B(\tau)$. On $|\tau| \le 4T$
the bound for $M(\tau)$ in Lemma~F(iv) carries
$\log(4 + 2/T) \le \log 6$ in place of the
$\log(2 + 2/T) \le \log 4$ of $|\tau| \le 2T$, so
$\bar B_I \le 0.4775\,l + 1.34 + \log(3/2)/2\pi \le 0.4775\,l + 1.41$.
Hence, for $l \ge 63$, $\bar B_I^2 \le l^2/4$ and
$\bar B(\tau) \le l/2 + \log^+(|\tau|/4T)$ for all $\tau$. For the
lattice tail,""")

R("d-2731", r"""(or $0$) from $I$, and each carries envelope mass $\asymp \Psi_0$
over $I$. The lattice tail is therefore of size
$\asymp L^3l^2\Psi_0$, not exponentially small. For the truncation
piece,
\[
|\mathcal E_2| \;\ll\; L^3\,\bar B_I^2\,\Psi_0\,
(\log T + \log\Psi_0 + O(1)) \;\ll\; L^3\,\bar B_I^2\,\Psi_0\log T,
\]""", r"""(or $0$) from $I$, where the decay of $\psi$ gives no saving: only
$\int_I\psi(\tau - \tau_k)\,d\tau \le 2\Psi_0$ is used there. The bound
is therefore of size $L^3\bar B_I^2\Psi_0$, not exponentially small. For the truncation
piece the source's proof runs with the last bound in place of its
(5.4). By symmetry, $K_d^2 \le aL^2|K_d| \le
L^2\sum_{k<d}\psi(\tau-\tau_k)\psi(\tau'-\tau_k)$ and
$|W(\tau,\tau')| \le \bar B(\tau)\bar B(\tau')$, with
$\sigma(\tau) := \sum_{k<d}\psi(\tau-\tau_k)$ and
$\Delta := \mathrm{dist}(\tau, I)$,
\[
|\mathcal E_2| \;\le\; 2L^2\,
\sup_{k<d}\int_{\mathbb R}\psi(\tau'-\tau_k)\,\bar B(\tau')\,d\tau'
\cdot\int_{\tau\notin I}\bar B(\tau)\,\sigma(\tau)\,d\tau .
\]
In the first factor the range $|\tau'-\tau_k| \le 2T$ lies in
$|\tau'| \le 4T$ and contributes at most $\Psi_0 l$; the range
$r := |\tau'-\tau_k| > 2T$ has $|\tau'| \le 2r$ and
$\psi(r) \le C_2r^{-2}$, and contributes at most
$2C_2\int_{2T}^\infty(l/2 + \log(r/T))\,r^{-2}dr \ll C_2 l/T$. In the
second, $\psi$ is nonincreasing, so $\sigma(\tau) \le \psi(\Delta) +
\frac{L}{2\pi}\min(\Psi_0, C_2/\Delta)$ and
$\sigma(\tau) \le d\,C_2\Delta^{-2}$. The range $\Delta \le 2T$ lies
in $|\tau| \le 4T$ and contributes at most
$l\bigl(\Psi_0 + \frac{L}{2\pi}C_2(1 + \log^+\frac{2T\Psi_0}{C_2})
\bigr)$; the range $\Delta > 2T$ has $|\tau| \le 2\Delta$ and
contributes at most
$2dC_2\int_{2T}^\infty(l/2 + \log(\Delta/T))\,\Delta^{-2}d\Delta \ll
C_2Ll$. With $2 \le \Psi_0 \ll L$,
\[
|\mathcal E_2| \;\ll\; C_2\,L^3\,l^2\,\Psi_0\,
(\log T + \log\Psi_0 + O(1)) \;\ll\; L^3\,l^2\,\Psi_0\log T,
\]""")

R("g-2745", r"""transcribes here as $\log T = (2+\varepsilon_0)\log\log q$. The two
unbounded-range envelope integrals, the convergence question stated
in B.5, converge with size $\ll C_2 l/T$: the growth
$\log(2+|\tau|/T)$ costs an additive constant, not a factor, and the
$C_2/r^2$ branch absorbs it without the stretched exponential.
Collected, with $\Psi_0 \asymp \log L$,
$\log T = (2+\varepsilon_0)\log\log q$ and $\log\Psi_0 \asymp
\log\log\log q$ (absorbed):
\[
\mathcal E_1 + \mathcal E_2 \;\ll\;""",
  r"""transcribes here as $\log T = (2+\varepsilon_0)\log\log q$. The two
unbounded ranges, the convergence question stated
in B.5, are $r > 2T$ and $\Delta > 2T$ above: the growth of
$\bar B$ costs an additive $\log(\cdot/T)$, not a factor, and the
$C_2/r^2$ branch absorbs it without the stretched exponential.
Collected, with $\Psi_0 \ll \log L$,
$\log T = (2+\varepsilon_0)\log\log q$ and $\log\Psi_0 \le
\log\log L + O(1)$ (absorbed):
\[
|\mathcal E_1| + |\mathcal E_2| \;\ll\;""")

R("d-2766", r"""\frac{\mathcal E_1 + \mathcal E_2}{L^2\bar M} \;\asymp\;
(2+\varepsilon_0)""", r"""\frac{|\mathcal E_1| + |\mathcal E_2|}{L^2\bar M} \;\ll\;
(2+\varepsilon_0)""")

R("a2-3354", r"""against $C_\varrho \le 2.6\cdot10^4$ and $C_\varrho^2 =
6.56\cdot10^8$.""", r"""against $C_\varrho \le 2.6\cdot10^4$ and $C_\varrho^2 \le
6.56\cdot10^8$.""")

R("f-3360", r"""transfers with that one substitution and no other:
Lemma~\ref{lem:tail}, Corollary~\ref{cor:tail}, the far range of
Lemma~\ref{lem:trace}, the $\psi$-envelope of Appendix~B.6, and
condition A7.""", r"""transfers with that one substitution:
Lemma~\ref{lem:tail}, Corollary~\ref{cor:tail}, the far range of
Lemma~\ref{lem:trace}, the Gevrey branch of the $\psi$-envelope of
Appendix~B.6, and condition A7. The $C_2$-branch of that envelope
moves by D.1(v).""")

R("m-3464", r"""than window profiles. At finite $L$, optimising the plateau at fixed
ramp gains only $O(1/L^2)$, and the
$O(1/L)$ convergence rate constant $0.704570$ is not improvable by
any profile change. The ceiling over the wider""",
  r"""than window profiles. The ceiling over the wider""")

R("f-3475", r"""\emph{D.6 (what is inherited verbatim).} The following are
profile-free and are used by the variant exactly as written, with no
re-derivation and no change of constant.""",
  r"""\emph{D.6 (what is inherited verbatim).} The following are
used by the variant as written, with no re-derivation. Within them
the window constants $C_\varrho$ (D.4), $C_2$ (D.1(v)) and $a$, $b$
(D.7) take their values for $\varphi_{\mathrm{MT}}$.""")

R("f-3508", r"""$|\mathcal E_1|+|\mathcal E_2| \ll L^3\bar B_I^2\Psi_0(1+\log T)$
uses ``$\varphi = 1$ on the flat top'' \emph{nowhere}. It sees the
window only through the envelope $\psi$ --- i.e.\ through A.3, i.e.\
through D.4 --- and through $a$, $b$, which cancel. $\Psi_0 = 4 +
2\log\frac{C_2 L}{4w}$ carries $C_2$, not $C_\varrho$,
and is unchanged \\""",
  r"""$|\mathcal E_1|+|\mathcal E_2| \ll L^3l^2\Psi_0(1+\log T)$
uses ``$\varphi = 1$ on the flat top'' \emph{nowhere}. It sees the
window only through the envelope $\psi$ --- i.e.\ through D.1(iv)--(v)
and D.4 --- and through $a \le 1$ and the factor $b$ of $\bar M$.
$\Psi_0 \le 4 + 2\log\frac{C_2 L}{4w}$ carries $C_2$, not $C_\varrho$;
with $C_2 \le 32.6$ the bound rises by $2\log(32.6/31.3) < 0.09$, and
$C_2$ enters no admissibility condition \\""")

R("j-3547", r"""Lemma~\ref{lem:tail}, Step~1 consumes is $1/a \le 2$; the variant has
$1/a \le 1.31$ at $L \ge 6$, so the tail bound \emph{improves}.""",
  r"""Lemma~\ref{lem:tail}, Step~1 consumes is $1/a \le 2$. For $L \ge 6$
and $\lambda \le 1$ this holds: $c \ge \cos(1/\sqrt2)$ on the support
and $\varrho = 1$ on $|u| \le \tfrac L2 - 1$, so
$a \ge (1 - 2/L)\cos(1/\sqrt2) \ge 0.5068$. Numerically the variant has
$1/a \le 1.31$ at $L \ge 6$, so the tail bound \emph{improves}.""")

R("f-3563", r"""$\psi^*_\lambda$. As the paragraph before Lemma~\ref{lem:offdiag}
states, \emph{every} use of $b$ is as a factor common to the diagonal
main term and to the congruence terms, so it cancels in the ratio.
Nothing consumes its value.""",
  r"""$\psi^*_\lambda$. It enters the upper bounds of
Lemma~\ref{lem:offdiag}, Proposition~\ref{prop:G2} and Appendix~B.7
as the factor $b \le 1$, and the main term through $\int v^2$ in D.5.""")

R("a2-3569", r"""$(C_\varrho^{\mathrm{MT}})^2 = \kappa_{\mathrm{MT}}^2 C_\varrho^2 =
7.24\cdot10^8$, a factor $1.1025$.""", r"""$(C_\varrho^{\mathrm{MT}})^2 = \kappa_{\mathrm{MT}}^2 C_\varrho^2 \le
7.24\cdot10^8$, a factor at most $1.1025$.""")

R("f-3583", r"""\emph{Condition A8.} Its left-hand side is window-free and unchanged;
its right-hand side""", r"""\emph{Condition A8.} Its left-hand side changes only in the
congruence term, where $a \ge 0.7636$ ($L \ge 6$) replaces
$a = 1 - 2/L$;
its right-hand side""")

R("f-3596", r"""moves the budget $H$ by less than $0.02$ for $q \ge 10^4$, so its""",
  r"""moves the budget $H$ by less than $0.02$ and the congruence term by
a factor at most $1.72$ for $q \ge 10^4$, so its""")

R("a2-3691", r"""$C_\varrho^2 = 6.56\cdot 10^{8}$ restored)""", r"""$C_\varrho^2 \le 6.56\cdot 10^{8}$ restored)""")

R("e-R5", r"""$q_0(\varepsilon_0)$ itself the effective
proportion is therefore far below $2/3$: the constant $2/3$ is the
limit, and what $q_0$ provides is that the statement is
non-vacuous. The""", r"""$q_0(\varepsilon_0)$ itself $H(\lambda(q))$
is therefore far below $2/3$: the constant $2/3$ is the
limit, and $q_0$ marks the point from which conditions A1--A8 hold
under the constants as they stand; it certifies no positive lower
bound there. The""")

R("d-3793", r"""Appendix~B.6's ratio
$\asymp (\log T)(\log L)/T \le
A(\log\log q)^2(\log q)^{-(2+\varepsilon)}$ are decreasing in $T$""",
  r"""the bound
$\ll (\log T)(\log L)/T \le
A(\log\log q)^2(\log q)^{-(2+\varepsilon)}$ for Appendix~B.6's ratio are decreasing in $T$""")

bad = 0
for tag, old, new in E:
    c = t.count(old)
    if c != 1:
        print("FAIL", tag, "count =", c); bad += 1
    else:
        t = t.replace(old, new)
if bad:
    sys.exit(1)
io.open(dst, "w", encoding="utf-8").write(t)
print("applied", len(E), "replacements")
