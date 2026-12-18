# Adjudication — OpenAI critique of CARLEMAN-NOTE (claim-by-claim verdict)

Date: 25 August 2026.
Adjudicator: independent pass with the sources as the only authority.

Sources consulted directly:

- `hua-yang-note/CARLEMAN-NOTE.tex` — the note, current state (after the
  three morning edits; the built PDF the second reviewer read).
- `external-review/hua-yang-2608.16034v2.pdf` — Hua–Yang v2, extracted
  with `pdftotext -layout` (poppler 26.04); all HY quotes below are from
  that extraction and were located by page context.
- `external-review/openai-critique-carleman-note.md` — the critique
  under adjudication ("the critique").
- `external-review/VERDICT-CARLEMAN-NOTE.md` — the first (in-house
  Fable) verdict ("the first reviewer").

All load-bearing numerics were recomputed independently (Python,
double precision; the c_0 bracket was not re-derived — it is already
double-verified in-house).

---

## Claim 1 — the containment defect: **ACCEPT**

**The critique is right about the literal text.** The note's
Definition 2.1 reads:

> "For $C, R > 0$ let $\Cc(C,R)$ be the set of $f \in C^\infty(\mathbb R)$
> with $\|f^{(m)}\|_\infty \le C R^m M_m$ for all $m \ge 0$"

— no compact support. The status section then asserts:

> "For every $\mathfrak{s} > 1$ one has $\Cc(C,R) \subset
> G^{\mathfrak{s}}_c$, since $(\log(m+2))^{2m} = e^{2m\log\log(m+2)}
> \ll_{\mathfrak{s},C,R} (m!)^{\mathfrak{s}-1}$ uniformly in $m$."

HY's $G^s_c$ is by definition compactly supported (HY §2.2):

> "Write $G^s_c((-1/2,1/2))$ for the compactly supported Gevrey class
> consisting of those $\psi \in C^\infty_c((-1/2,1/2))$ for which there
> exist constants $C_\psi, R_\psi > 0$ such that (2.5.1)
> $\|\psi^{(m)}\|_\infty \le C_\psi R_\psi^m (m!)^s$ $(m \ge 0)$."

The counterexample $f \equiv 1$ is valid: $\|f\|_\infty = 1 \le 1 \cdot
R^0 M_0$ and all higher derivatives vanish, so $f \in \Cc(1,R)$ for
every $R$, and $f$ has no compact support. So "$\Cc(C,R) \subset
G^{\mathfrak{s}}_c$" is literally false.

**The proposed repair is correct and sufficient.** The status argument
only ever applies the containment to *windows* (members of
$\Cc_c((-\tfrac12,\tfrac12))$, which carry compact support in
$(-\tfrac12,\tfrac12)$ by definition), so restricting the statement to
the window class preserves exactly the armor the status section wants:
any missed consumer whose hypothesis is $\psi \in G^{\mathfrak{s}}_c$
is still satisfied.

**The critique's uniform-in-$m$ proof is correct.** With
$\varepsilon = \mathfrak{s}-1$ and Stirling's $m! \ge (m/e)^m$:
$\big(\log^{2m}(m+2)/(m!)^{\varepsilon}\big)^{1/m} \le
e^{\varepsilon}\log^2(m+2)/m^{\varepsilon} \to 0$, so the ratio is
$\le 1$ for $m \ge m_0(\mathfrak{s})$ and the finite prefix is absorbed
into $A_{\mathfrak{s}} < \infty$. Verified numerically that the max is
attained and finite; one nuance the critique does not mention:
$A_{\mathfrak{s}}$ is astronomically large near $\mathfrak{s}=1$
(for $\mathfrak{s} = 3/2$ the max ratio is $\approx e^{3400}$, at
$m \approx 11{,}863$). This is harmless — the constants are fixed with
the window before $q \to \infty$, exactly as $C_\psi, R_\psi$ are in
HY — but it is worth knowing the containment is purely qualitative.

The critique's two associated minor points also stand: (i) the note's
next clause ("no hypothesis of the form $\psi \in G^{\mathfrak{s}}_c$
can fail") already carries the membership-only restriction, so the
requested narrowing of "any consumer of (2.5.1)" is a polish, not the
repair of a second error — **PARTIAL** on that sub-item; (ii) the
schematic display in Definition 2.1,
$\{\text{analytic near } [-\tfrac12,\tfrac12]\} \subset \Cc \subset
G^{\mathfrak{s}}$, mixes a local statement (Lemma 2.3 holds "there",
on the interval — an analytic function need not be bounded on all of
$\mathbb R$) with globally defined classes; tightening accepted as a
minor edit.

## Claim 2 — the verbatim-import defect: **ACCEPT**

All three alleged occurrences exist in HY v2, verbatim as the critique
describes them.

**HY §3, justification of (3.4)** (immediately after the display):

> "Indeed the two relative remainders are
> $O(\log(T+2)/Q) + O(1/(TQ)) \ll_{A_0} \log Q/Q + (\log Q)^{-1-\eta}
> = o_{\eta,A_0}(1)$."

The step $O(1/(TQ)) \ll (\log Q)^{-1-\eta}$ *is* the old floor
$TQ \ge (\log Q)^{1+\eta}$. Under the note's new floor the correct
bound is $1/\Hh \le (\log Q)^{-1}(\log\log Q)^{-2-\eta} = o(1)$ —
still fine, but the line is not verbatim.

**HY §7, proof of Proposition 7.2:**

> "Every raw $O(qQ^2)$ error becomes $O(q)$ after (7.18), hence has
> relative size $O((TQ)^{-1}) \ll (\log Q)^{-1-\eta}$."

Same old-floor use, same harmless repair, same non-verbatim status.

**HY §8 opening** (directly under the section heading "8. The
zero-side matrix and its inertia certificate"):

> "Fix $\eta > 0$ and $A_0 > 0$. Let $0 < \lambda < 1$,
> $0 < \theta < 1/4$, and let $0 \ne \psi \in G^s_c((-1/2,1/2))$,
> $s = 1 + \eta/2$, be real and even. These parameters are held fixed
> while $q \to \infty$..."

So §8 does re-fix the Gevrey standing assumption, independently of
§5's display (whose scope is "this and the following two sections",
i.e. §§5–7, exactly as the note's status section says).

**Does the note's text claim these sections are verbatim?** Yes:

> "Nothing else changes.  \HY{\S\S3--8} and \HY{\S10} use the window
> only through: ... In particular the counting and deletion input
> (\HY{\S3}), the Poisson--Gabor layer and both moments
> (\HY{\S\S5--7}), the rank--trace certificate (\HY{\S8}), and the
> assembly (\HY{\S10}) are imported verbatim, ..."

and the change list (a)–(e) covers only §2.2/(2.13)/(5.4) (item a),
Lemma 9.1 (b), Proposition 9.2 (c), §11 (d), §12 (e). The status
section's floor-side sentence points back to "§1", which does not list
the §3 or §7 lines. The two floor lines falsify "imported verbatim"
for §3 and §§5–7; the §8 standing display and Proposition 2.3's
hypothesis ("every fixed real, even, nonzero
$\psi \in G^s_c((-1/2,1/2))$" — verified, the critique reads Prop 2.3
correctly) are class-side occurrences missed by the enumeration; they
cannot *fail* for a Carleman window (Claim 1's containment), but as
textual occurrences in a "the following, and only the following,
modifications" list they must be acknowledged. The critique's framing
— bookkeeping defect, not mathematical collapse — is exactly right.

## Claim 3 — the (9.2.8) conflict: **ACCEPT the critique; REJECT the first reviewer**

This is the point where the two reviews contradict each other. HY's
§9, quoted in full from the extraction (pp. 27–28):

> "It remains to treat $|\gamma| > 4T + 1$. In that range
> (9.2.6) $\dist(\gamma, J) \ge c_\theta |\gamma|$.
> For near-line zeros, unit-shell summation gives
> (9.2.7) $\ll Q^{24\lambda} \sum_{n\ge1} (Q + \log(n+3))
> \exp[-c(Ln)^\alpha] = O_B(Q^{-B})$.
> For far-line zeros, goodness forces $|\gamma| > Q$, and the same
> argument gives
> (9.2.8) $\ll \sum_{n\ge Q-1} (Q + \log(n+3))(n+1)^{24\lambda}
> \exp[-c(Ln)^\alpha] = O_B(Q^{-B})$.
> The last equalities in (9.2.7)–(9.2.8) follow by comparison with the
> corresponding integrals: since $L \asymp Q$, the first exponential
> already begins with $e^{-cQ^\alpha}$, and the second with
> $e^{-cQ^{2\alpha}}$; either dominates every fixed polynomial in $Q$
> and in the shell index."

Four independent pieces of evidence, all pointing the same way:

1. **The far-line sum starts at $n \ge Q-1$.** Under an
   absolute-ordinate index ($n$-th shell $\approx$ $|\gamma| \in
   (n, n+1]$), goodness $|\gamma| > Q$ gives exactly $n \ge Q-1$.
   Under the note's shifted index (distance beyond $4T$), $|\gamma| >
   Q$ would give $n > Q - 4T - 1$, which is negative through most of
   the range — the printed $n \ge Q-1$ would be unobtainable.
2. **The shell count is $Q + \log(n+3)$.** HY (9.2) counts
   $\ll \log(q(|t|+3)) = Q + \log(|t|+3)$; with $|t| \approx n$ this is
   the printed count. A shifted shell would count
   $Q + \log(4T+n+3)$.
3. **"The second [exponential begins] with $e^{-cQ^{2\alpha}}$."**
   Only the absolute index produces this: the first far-line term
   $n = Q-1$ has $(Ln)^\alpha \asymp (Q \cdot Q)^\alpha = Q^{2\alpha}$.
   Under shifted indexing both sums would start at $n \asymp 1$ with
   the same first exponential $e^{-cQ^\alpha}$.
4. **$(n+1)^{24\lambda}$ then needs no $T$-factor:** in the absolute
   shell $n$ one has $|\gamma| \le n+1$, so $e^{L|\delta|} <
   |\gamma|^{24\lambda} \le (n+1)^{24\lambda}$ directly. HY's display
   is exactly correct as written. (The exponent $\exp[-c(Ln)^\alpha]$
   is also fine: $\dist(\gamma,J) \ge c_\theta|\gamma| \ge c_\theta n$
   and $c$ absorbs $c_\theta^\alpha$.)

**Ruling.** HY (9.2.8) is correct as printed; no $(T+1)^{24\lambda}$
is "silently absorbed" anywhere in HY. The first reviewer misread the
shell index — apparently projecting the note's shifted-shell
parameterization back onto HY's display — and its statement that it
"confirmed this against HY's display" is wrong; the display's own
$n \ge Q-1$ is incompatible with that reading. The second reviewer's
account (absolute-ordinate shells; the note's shifted shells are what
introduce the $T$-polynomial, harmlessly) is correct in every detail.

The note's parenthetical after \eqref{eq:928} ("in \HY{(9.2.8)} it is
implicitly absorbed into the concluding 'dominates every fixed
polynomial' sentence, as we noted in our referee report") is therefore
**false as a claim about HY** and must be removed or rewritten — patch
P5 below.

**Two follow-on flags (outside the .tex patch list):**

- The parenthetical says "as we noted in our referee report". If the
  referee report actually sent to Hua–Yang contains this absorption
  claim, it accuses their (9.2.8) of a bookkeeping gap it does not
  have, and should be corrected in correspondence.
- `VERDICT-CARLEMAN-NOTE.md` lists as least-robust item 2 "HY
  (9.2.8)'s silently absorbed $(T+1)^{24\lambda}$ — the one place the
  note corrects their bookkeeping while importing it." That item is
  wrong and the file deserves a dated correction note.

## Claim 4 — the zero-extension edit: **ACCEPT**

The note's current "One point of care" paragraph argues the Leibniz
estimate pointwise and says "every derivative of $\psi_n$ vanishes off
$\supp\zeta_n$" — presupposing that $\psi_n = (v^*_\lambda)^{1/2}\zeta_n$
is a globally defined function. It is not, without a convention:
$\cos(\sqrt2\lambda s) < 0$ for $|s| > \pi/(2\sqrt2\lambda)$ (first
real zero at $\ge 1.1107$), where the real square root is undefined,
and "$0 \cdot \text{undefined}$" is not a definition. The criticism is
fair about the current wording. The proposed rewrite — define
$\psi_n$ on $(-\tfrac12,\tfrac12)$, extend by zero, smoothness from
$\supp\zeta_n \Subset (-\tfrac12,\tfrac12)$, Leibniz on the support
with the local bounds, locally zero off it — is correct and is the
minimal complete fix. (Equivalently one could work on
$(-1.11, 1.11)$, where $(v^*_\lambda)^{1/2}$ is genuinely smooth; the
zero-extension phrasing is cleaner.) The critique's supporting
computations check out: $|\cos(a(s+it))|^2 = \cos^2(as) + \sinh^2(at)$,
$\sqrt{\cosh(\sqrt2/2)} = 1.1227608100\ldots < 1.13$.

## Claim 5 — the two minor edits

**(a) Proposition 3.1 support sentence: ACCEPT.** The note says "If
$|x| \ge p+\delta$ the interval misses $[-\delta,\delta]$". At
$|x| = p+\delta$ the interval $[x-p, x+p]$ touches $[-\delta,\delta]$
at one endpoint, so "misses" is literally true only for
$|x| > p+\delta$. The stated conclusion survives either way: the
support inclusion (a closed set) needs only vanishing on the open
complement — and in fact $\zeta(p+\delta) = 0$ anyway since $\mu$ is
absolutely continuous ($\mu = \beta_1 * (\cdots)$). Change $\ge$ to
$>$ and note the closed-support point; patch P7.

**(b) The §6 row sentence: PARTIAL — accept the rephrase.** The note
says every other row "is a function of $Q$ and $\Hh$ only and vanishes
as soon as $\Hh \to \infty$". HY's §12 table (p. 32) contains rows
$O_{A_0}(\log Q/Q) + O(q^{-1})$ (archimedean remainder),
$O(q^{\lambda/2-1}Q^{-1})$ and $O(q^{\lambda-1}Q^{-2})$ (principal
subtractions, needing $q \to \infty$ and fixed $\lambda < 1$),
$O(Q^{-2})$ (deletion), and $O(\log(T+2)/Q)$ (needing
$T \le Q^{A_0}$). Within the ambient range the sentence is not
actually false — $\Hh \le Q^{A_0+1}$ forces $Q \to \infty$, and with
the parameters fixed each entry is a function of $(Q,\Hh)$ — but the
attribution of every row solely to $\Hh \to \infty$ is misleading:
several vanish through $Q \to \infty$, fixed $\lambda < 1$, or
$T \le Q^{A_0}$, exactly as the critique says. Adopt the critique's
phrasing "remains $o(1)$ under the new range"; patch P8.

## Claim 6 — errors in the critique itself

Spot-checks of everything the critique re-verified, plus the two items
specifically questioned:

- **$C_{\mathrm{MT}}$, $C_d$:** recomputed
  $C_{\mathrm{MT}} = 3/2 - (1/\sqrt2)\cot(1/\sqrt2) =
  0.6725007036794116$, $C_d = 0.8362503518397058$ — the critique's
  digits are exact. Cross-check via the critique's own $c^*_\lambda$
  formula at $\lambda = 1$: $c^*_1 = 0.7532960678\ldots$, and
  $(4 - 1/c^*_1) - 2 = 0.6725007036794\ldots$ — internally consistent
  with HY Proposition 2.3's display.
- **$C_2$:** recomputed $2\sum_{j\ge0} e^{-\Omega(2\pi j)/(3e)} =
  101.84684410042708$ ($\approx 5{,}970$ terms to convergence) — the
  critique's $101.8468441004$ is exact, confirming the note's
  $101.85$.
- **Fourier–Laplace chain:** the constants check —
  $1/(3e\log^2 2) = 0.2552309525\ldots$ (critique's digits exact; the
  note's cruder $0.48$ bound is consistent), $m < D'$, hence
  $\log^2(m+2) \le \log^2(2+D')$, the $e^{-m} \le e \cdot
  e^{-c_1\Omega(D')}$ step, and the $m = 0$ branch. The $\Omega$
  facts ($h(e-2) = 4-e > 0$; the sup $0.74673\ldots$ at
  $u \approx 3.357$, recomputed) all hold. No error.
- **Interlock:** $A_0 + 24\lambda + 1 \le (1+24\lambda)(A_0+1)$ and
  $(1+24\lambda)A_0 + 1 \le (1+24\lambda)(A_0+1)$ — the critique's
  "sufficient" verdict on $K_B$ is right.
- **The §5 "minor presentation point" (unit-shell count): CORRECT,
  not an error.** In the note's shifted shell the ordinate is
  $|\gamma| \approx 4T + n$, so HY (9.2) gives
  $\ll Q + \log(4T+n+3)$, and $4T+n+3 \le (4T+3)(n+3)$ with
  $T \le Q^{A_0}$ gives $\ll_{A_0} Q + \log(n+3)$. The note's
  one-step "$\ll Q + \log(n+3)$" is valid but silently uses
  $T \le Q^{A_0}$ (and hides the $A_0$-dependence of the implied
  constant). Accepted as patch P9.
- **"HY Proposition 2.3 quantifies over a Gevrey window": TRUE.**
  Verified against the paper: "for ... every fixed real, even, nonzero
  $\psi \in G^s_c((-1/2,1/2))$". Not a critique error. (The note does
  already *re-prove* the Prop 2.3 reduction for the Carleman class in
  Proposition 2.5(iii); what is missing is only the acknowledgment in
  the "only modifications" list — folded into patch P2/P4.)
- **Overstatements found (both mild, neither false):** (i) the demand
  to restrict "any consumer of (2.5.1)" overlooks that the note's
  same sentence already ends "so no hypothesis of the form
  $\psi \in G^{\mathfrak{s}}_c$ can fail" — the restriction is
  present, just after a loose leading clause; (ii) calling the §6 row
  sentence's attribution wrong is slightly stronger than the facts
  (in-range it is defensible), hence PARTIAL on 5(b). Nothing in the
  critique was found to be factually false against the sources.

**Overall:** the critique is accurate, materially more accurate than
the first review on the one point where they conflict, and its patch
direction is adopted essentially in full.

---

# PATCH LIST for CARLEMAN-NOTE.tex (accepted items only)

Apply mechanically; old text is quoted exactly from the current .tex.

### P1 — Definition 2.1: tighten the schematic inclusion (Claims 1/6)

**Old:**
```
\[
\{\text{analytic near } [-\tfrac12,\tfrac12]\}
\;\subset\; \Cc \;\subset\; G^{\mathfrak{s}}
\quad\text{for every } \mathfrak{s} > 1 .
\]
Every window admissible here is admissible in \cite{HY} for every
```
**New:**
```
\[
\{\text{analytic near } [-\tfrac12,\tfrac12]\}
\;\subset\; \Cc \;\subset\; G^{\mathfrak{s}}
\quad\text{for every } \mathfrak{s} > 1
\]
(the first inclusion on a real neighbourhood of
$[-\tfrac12,\tfrac12]$, in the sense of Lemma~\ref{lem:analytic}; the
second as classes on $\mathbb R$, by $M_m \le
A_{\mathfrak{s}}(m!)^{\mathfrak{s}}$ uniformly in $m$ --- see
\S\ref{sec:status}).
Every window admissible here is admissible in \cite{HY} for every
```

### P2 — §1 change list: add item (f) for the floor lines and standing assumptions (Claim 2)

**Old:**
```
\item[(e)] \textbf{\HY{\S12}.}  The two exterior-tail rows of the table
and the closing paragraph change as recorded in \S\ref{sec:table};
every other row is untouched.
\end{enumerate}
```
**New:**
```
\item[(e)] \textbf{\HY{\S12}.}  The two exterior-tail rows of the table
and the closing paragraph change as recorded in \S\ref{sec:table};
every other row is untouched.
\item[(f)] \textbf{Floor and standing-assumption housekeeping.}  In
the justification of \HY{(3.4)} and in the proof of
\HY{Proposition 7.2}, the old-floor comparison
$O((TQ)^{-1}) \ll (\log Q)^{-1-\eta}$ becomes
$O(\Hh^{-1}) \le (\log Q)^{-1}(\log\log Q)^{-2-\eta} = o(1)$.  The
standing-assumption displays opening \HY{\S5} and \HY{\S8}, and the
window hypothesis of \HY{Proposition 2.3}, read
$0 \ne \psi \in \Cc_c((-\tfrac12,\tfrac12))$, real and even, in place
of $\psi \in G^{\mathfrak{s}}_c$, $\mathfrak{s} = 1 + \eta/2$.
\end{enumerate}
```

### P3 — §1: qualify "imported verbatim" (Claim 2)

**Old:**
```
In particular the counting and deletion input (\HY{\S3}), the
Poisson--Gabor layer and both moments (\HY{\S\S5--7}), the rank--trace
certificate (\HY{\S8}), and the assembly (\HY{\S10}) are imported
verbatim, as are the polarization identity \HY{(9.1)}, the unit-shell
count \HY{(9.2)}, and the definition \HY{(9.4)} of $E_\chi$.
```
**New:**
```
In particular the counting and deletion input (\HY{\S3}), the
Poisson--Gabor layer and both moments (\HY{\S\S5--7}), the rank--trace
certificate (\HY{\S8}), and the assembly (\HY{\S10}) are imported with
no change beyond the substitutions recorded in (f), as are the
polarization identity \HY{(9.1)}, the unit-shell count \HY{(9.2)}, and
the definition \HY{(9.4)} of $E_\chi$.
```

### P4 — status section: complete the occurrence enumeration (Claim 2)

**Old:**
```
For completeness we should add two further textual
occurrences we did not list above: the title of \HY{\S5} and its
standing-assumption display fixing $0 \ne \psi \in G^{\mathfrak{s}}_c$,
$\mathfrak{s} = 1 + \eta/2$, which governs \HY{\S\S5--7}.
```
**New:**
```
For completeness we should add four further textual
occurrences we did not list above: the title of \HY{\S5} and its
standing-assumption display fixing $0 \ne \psi \in G^{\mathfrak{s}}_c$,
$\mathfrak{s} = 1 + \eta/2$, which governs \HY{\S\S5--7}; the
standing-assumption display opening \HY{\S8}, which re-fixes the same
hypothesis; and the window hypothesis in the statement of
\HY{Proposition 2.3}.  On the floor side, the justification of
\HY{(3.4)} and the proof of \HY{Proposition 7.2} each compare
$O((TQ)^{-1})$ against the old floor as $\ll (\log Q)^{-1-\eta}$;
these are the two substitutions recorded in
\S\ref{sec:statement}(f).
```

### P5 — remove the false (9.2.8) parenthetical (Claim 3)

**Old:**
```
(We carry the factor $(T+1)^{24\lambda}$ explicitly here;
in \HY{(9.2.8)} it is implicitly absorbed into the concluding
``dominates every fixed polynomial'' sentence, as we noted in our
referee report.  Nothing changes.)
```
**New:**
```
(The factor $(T+1)^{24\lambda}$ is an artefact of our shell index,
which measures separation beyond the local region $|\gamma| \le 4T+1$.
\HY{(9.2.8)} indexes shells by absolute ordinate and starts its
far-line sum at $n \ge Q-1$, so its $(n+1)^{24\lambda}$ bounds
$|\gamma|^{24\lambda}$ directly and needs no $T$-factor; both
bookkeepings are correct, and ours pays only the harmless polynomial
$(5Q^{A_0})^{24\lambda}$, killed by
$e^{-\frac{c_4}{2}\Om(\lambda Q)}$.)
```

### P6 — status section: fix the containment statement (Claim 1)

**Old:**
```
\emph{Half of this exposure can be removed by an observation.}  For
every $\mathfrak{s} > 1$ one has $\Cc(C,R) \subset
G^{\mathfrak{s}}_c$, since
$(\log(m+2))^{2m} = e^{2m\log\log(m+2)} \ll_{\mathfrak{s},C,R}
(m!)^{\mathfrak{s}-1}$ uniformly in $m$.  Consequently \emph{any}
consumer of \HY{(2.5.1)} that our enumeration may have missed is
still satisfied by a Carleman window: the new class is
\emph{contained} in every Gevrey class, so no hypothesis of the form
``$\psi \in G^{\mathfrak{s}}_c$'' can fail.
```
**New:**
```
\emph{Half of this exposure can be removed by an observation.}  For
every $\mathfrak{s} > 1$ one has
$\Cc_c((-\tfrac12,\tfrac12)) \subset
G^{\mathfrak{s}}_c((-\tfrac12,\tfrac12))$: by Stirling,
$(\log(m+2))^{2m} \le A_{\mathfrak{s}}\,(m!)^{\mathfrak{s}-1}$
uniformly in $m \ge 0$ (the $m$-th root of the ratio tends to zero,
and the finite initial segment is absorbed into $A_{\mathfrak{s}}$),
so any $\psi \in \Cc(C,R)$ with $\supp\psi \subset
(-\tfrac12,\tfrac12)$ satisfies $\|\psi^{(m)}\|_\infty \le
(C A_{\mathfrak{s}})\,R^m\,(m!)^{\mathfrak{s}}$, which is
\HY{(2.5.1)}.  (Compact support is part of the claim: $f \equiv 1$
lies in $\Cc(1,R)$ for every $R$ but in no $G^{\mathfrak{s}}_c$.)
Consequently \emph{any} consumer of \HY{(2.5.1)} whose hypothesis on
the window is the membership $\psi \in G^{\mathfrak{s}}_c$ and that
our enumeration may have missed is still satisfied by a Carleman
window: the window class is \emph{contained} in every Gevrey window
class, so no hypothesis of that form can fail.
```

### P7 — Proposition 3.1: the support sentence (Claim 5a)

**Old:**
```
(ii), support and plateau: $\zeta(x) = \mu([x-p,\, x+p])$.  If
$|x| \ge p+\delta$ the interval misses $[-\delta,\delta]$, so
$\zeta(x) = 0$; if $|x| \le p-\delta$ it contains $[-\delta,\delta]$,
so $\zeta(x) = 1$.
```
**New:**
```
(ii), support and plateau: $\zeta(x) = \mu([x-p,\, x+p])$.  If
$|x| > p+\delta$ the interval misses $[-\delta,\delta]$, so
$\zeta(x) = 0$ there, and hence $\supp\zeta \subseteq
[-p-\delta,\, p+\delta]$, the support being closed; if
$|x| \le p-\delta$ the interval contains $[-\delta,\delta]$, so
$\zeta(x) = 1$.
```

### P8 — §6: the row-attribution sentence (Claim 5b)

**Old:**
```
Every other row of the table is a function of $Q$ and $\Hh$ only and
vanishes as soon as $\Hh \to \infty$; none of them refers to the
window class, so none of them moves.
```
**New:**
```
Every other row of the table remains $o(1)$ under the new range
\eqref{eq:newrange}: each entry vanishes using only $\Hh \to \infty$,
$Q \to \infty$, the fixed $\lambda < 1$, and $T \le Q^{A_0}$; none of
them refers to the window class, so none of them moves.
```

### P9 — Piece 3: state the shell-count simplification (Claim 6, critique §5)

**Old:**
```
$|\gamma| \in (4T+n,\, 4T+1+n]$, so $\dist(\gamma, J) \ge c_\theta n$
and, by \HY{(9.2)}, it holds $\ll Q + \log(n+3)$ zeros.
```
**New:**
```
$|\gamma| \in (4T+n,\, 4T+1+n]$, so $\dist(\gamma, J) \ge c_\theta n$
and, by \HY{(9.2)}, it holds $\ll Q + \log(4T+n+3) \ll_{A_0}
Q + \log(n+3)$ zeros (the second bound by $T \le Q^{A_0}$ and
$\log Q \ll Q$).
```

---

## Not patched (rejected or out of scope)

- The critique's suggestion to reuse HY's absolute shell index
  (its §8, item 3) is a stylistic option, not a defect; the note's
  shifted shells are proved valid by both reviewers. No patch.
- The first reviewer's (9.2.8) absorption claim: **rejected** (see
  Claim 3). Two follow-ups outside this .tex: (i) check whether the
  referee report sent to Hua–Yang contains the same false claim about
  their (9.2.8) and correct it in correspondence if so; (ii) add a
  dated correction note to `VERDICT-CARLEMAN-NOTE.md` (its
  "least robust" item 2 and, in part, its "every HY reference
  accurate" line).
