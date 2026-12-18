# Hostile referee, range 2 — Sections 5–10, closing notes, bibliography (2.4.6-draft vs 2.4.5)

Manuscript: `latex/family-theorem.tex` (line numbers below refer to it).
Baseline: `scratchpad/ft-245.tex` (2.4.5). Word diffs of the range:
`scratchpad/ref2/wd-main.txt`, `scratchpad/ref2/wd-close.txt`.
Roles: (1) invariance of prose-borne mathematics and correctness of the
mathematics newly written in 2.4.6; (2) the terse specialist referee of
the style contract (`.claude/skills/math-prose/SKILL.md`, all amendments).

Severity: FATAL = an assertion changed or became false; SERIOUS = meaning
at risk, a fact lost, or a newly written statement a referee would reject
as written; MINOR = clear defect with a local fix; TASTE = register.

Written incrementally, one section at a time.

---

## Section 5 — Assembly and the parameter choice (lines 1400–1528)

Invariance: the running prose of 1402–1444 and of the import convention
is content-equivalent to 2.4.5 (checked sentence by sentence against
1639–1719 of the baseline). The rate paragraph correctly reflects the
sharpening: the $mn \equiv \pm 1$ bound is now $4\pi bL(L+2)$ at rate
$8\pi^2\lambda(\lambda l+2)/T \asymp (\log q)^{-1-\varepsilon_0}$, the
same order as the trace error $4l/T$, and the buffer charge $4D_0/T
\asymp (\log q)^{-\varepsilon_0}$ is the slowest-decaying explicit term;
this matches the display at 327–332 and Lemma 4.4's rate display
(1322–1326). Proposition 5.1 is NEW (from Table 3); its items were
checked against Lemma 4.2 Step 4 (1130–1133), Lemma 4.4 and its proof
(1288–1369), Corollary 3.x (940–950), Appendix E's A5/A8 rows
(3487–3509) and Proposition 7.1. Items (a), (c), (e), (f) are correct
as stated and correctly cited. Items (b), (d), (g) and the closing
"Consequently" have defects, below.

### S5-1 — SERIOUS — line 1442–1444
> "Only $m$ and the value of $H'(1)$ change; nothing in this section's inequality chain or in Proposition~\ref{prop:uniform} does."

False for item (g). Proposition 5.1(g) states $H(\lambda(q)) = 2/3 -
(2/3)/\log\log q + O((\log\log q)^{-2})$, i.e. it carries $H(1) = 2/3$
and $H'(1) = 2/3$ explicitly. Under the Montgomery--Taylor window
$H^*(1) = 0.6725007$ and $(H^*)'(1) = 0.684755$ (Appendix D, the display
"$0.6725007 - 0.684755/\log\log q$"). The baseline sentence pointed at
Table 3, whose last row ("$H$ is $C^1$ near $1$ with $H'$ bounded") was
window-neutral; the new (g) is not. Replacement:

> "Only $m$, and with it $H(1)$ and $H'(1)$, change; nothing in this section's inequality chain or in Proposition~\ref{prop:uniform}(a)--(f) does, and (g) holds with $H^*(1) = 0.6725007$ and $(H^*)'(1) = 0.684755$ in place of $2/3$ (Appendix~\ref{app:mt})."

### S5-2 — SERIOUS — lines 1504–1505 and 1525–1527 (new text)
> "Consequently the inequality chain above holds with $o(1) = O((\log q)^{-\varepsilon_0})$, uniformly in $q$."
> "The largest of (a)--(f) at the parameter choice is (d), of order $(\log q)^{-\varepsilon_0}$."

Newly written conclusion, not in Table 3. It contradicts the rate
paragraph three paragraphs earlier (1458–1460): "The taper and
normalisation terms $a, b = 1 - O(1/L)$ and $m(\lambda_1) - m(\lambda)
= O(1/L)$ are of that order, and decay more slowly than it for
$\varepsilon_0 > 1$." If the $1/L$ terms are errors of the chain, the
chain's $o(1)$ is $O((\log q)^{-\varepsilon_0}) + O(1/L)$ and the
"Consequently" is false for $\varepsilon_0 > 1$. If they are not
(Lemma 4.3, 1245–1251, and Proposition 7.3(c) absorb
$m(\lambda_1) - m(\lambda)$ into the $O(1/\log\log q)$ of Theorem 1.1,
i.e. into $H(\lambda(q))$, not into the error), then the rate paragraph
must not call them errors "in the assembly" that "decay more slowly".
The two passages cannot both stand. Either (i) delete the sentence at
1458–1460 and write the conclusion as

> "Consequently the error terms (a)--(f) of the inequality chain above are $O((\log q)^{-\varepsilon_0})$, uniformly in $q$; the taper terms of order $1/L$ are absorbed in $H(\lambda(q))$ as in the proof of Lemma~\ref{lem:diag}."

or (ii), if $a, b$ enter the chain as genuine errors, write

> "Consequently the inequality chain above holds with $o(1) = O((\log q)^{-\varepsilon_0}) + O(1/L)$, uniformly in $q$."

and reconcile the explicit error display of Section 1 (327–332), whose
remainder is $O((\log q)^{-1-\varepsilon_0})$ with no $1/L$ term. This
tension existed in 2.4.5 between the rate paragraph and the display,
but 2.4.5 made no "Consequently" claim; 2.4.6 does, so it must be
settled now.

### S5-3 — SERIOUS — footnote at lines 1437–1439
> "The $H$-function estimates and the case-(iv) counting bounds used in this section are formalized in Lean; see Appendix~\ref{app:gevrey}, A.5."

Stale after the sharpening. Lemma 4.4's proof no longer has a case (iv)
(the only other occurrence of the label is at 2392); and the counting
bound this section uses is the involution bound $4\pi bL(L+2)$, which
Remark 4.5(iii) says is NOT the route formalized in Lean ("That route
[the fiber count] is the one formalized in Lean"). As written the
footnote claims Lean coverage for a bound that is not formalized.
Replacement:

> "The $H$-function estimates used in this section are formalized in Lean, as is the counting route of Remark~\ref{rem:offdiag}(iii); see Appendix~\ref{app:gevrey}, A.5."

### S5-4 — SERIOUS — Proposition 5.1(b), lines 1487–1488
> "the classes $m \equiv \pm n \pmod q$ contribute nothing to the second moment;"

Scope word lost. The class $m \equiv n \pmod q$ contains the diagonal
$m = n$, which contributes the prime diagonal $(\lambda/3)\avg N$
(Lemma 4.3). Lemma 4.4 restricts its classes to $m \ne n$, and the
baseline's Table 3 row read "off-diagonal $m \equiv \pm n$". Read
literally the item is false. Replacement:

> "the off-diagonal classes $m \equiv \pm n \pmod q$, $m \ne n$, contribute nothing to the second moment;"

### S5-5 — SERIOUS — Proposition 5.1(d), lines 1492–1494
> "the buffer return satisfies $N_\chi(I' \setminus I) \ll D_0 l$, i.e.\ $2N_\chi(I')/\avg N = 2(1 + 2D_0/T)$ with $4D_0/T \asymp (\log q)^{-\varepsilon_0}$;"

An "i.e." that turns a $\ll$-bound into an exact equation between a
per-character zero count and a family average; no such equation holds.
The phrase is lifted from Appendix E (3553–3554), where it describes
how condition A8 *charges* the buffer ("through $2N_\chi(I')/\avg N =
2(1 + 2D_0/T)$"), an accounting convention, not an identity. In a
proposition it is a false statement. What is true, by the
Riemann--von Mangoldt formula on the two buffers of length $D_0$ with
densities differing from that of $I$ by $O(1)$ against $l$:
$\avg_\chi N_\chi(I'\setminus I) = (2D_0/T)(1 + O(1/l))\avg N$, an
absolute error $O(D_0/(Tl)) \asymp (\log q)^{-1-\varepsilon_0}$
absorbed in the display's last term. Replacement for the item:

> "the buffer return satisfies $N_\chi(I' \setminus I) \ll D_0 l$ for every $\chi$, and on the family average $2\avg_\chi N_\chi(I') = 2(1 + 2D_0/T)\avg N\,(1 + O(1/l))$, where $4D_0/T \asymp (\log q)^{-\varepsilon_0}$;"

and for the proof's (d) (line 1518–1521):

> "(d) is the Riemann--von Mangoldt formula for $L(s,\chi)$, uniform in $q$, on the two intervals of length $D_0 = (3\lambda/8)^2(1+\varepsilon_0/4)^2l^2$ that form $I'\setminus I$; their zero density differs from that of $I$ by $O(1)$ against $l$, which gives the $O(1/l)$."

(The parenthetical "(Lemma~\ref{lem:tail}'s density hypothesis)" at
1520 cites the local bound $N_\chi(t+1) - N_\chi(t) \le A_0\log(q(t+3))$,
which yields $\ll D_0 l$ but not the constant $1$ in $2D_0/T$; drop it
or keep it only for the $\ll$ half.)

### S5-6 — MINOR — lines 1460–1462
> "The explicit error display of Section~\ref{sec:setup} shows the crossovers between the three."

"The three" has no antecedent in this paragraph (it names the
$q^{(\lambda-1)/2}$ factors, the off-diagonal bound, the trace error, the
buffer charge and the $1/L$ terms). In Section 1 the three are the
off-diagonal term, the buffer term and $(2/3)/\log\log q$. Replacement:

> "The explicit error display of Section~\ref{sec:setup} shows the crossovers between the off-diagonal term, the buffer charge and $(2/3)/\log\log q$."

### S5-7 — MINOR — proof (g), line 1525
> "(g) $H$ is $C^1$ near $1$ with $H'(1) = 2/3$."

$C^1$ does not give the $O((\log\log q)^{-2})$ remainder claimed in (g);
$H(\lambda) = 2 - 1/\lambda - \lambda/3$ is analytic and the expansion is
$H(1-\delta) = 2/3 - (2/3)\delta - \delta^2 + O(\delta^3)$ (consistent
with 323–324). Replacement:

> "(g) is the Taylor expansion of $H(\lambda) = 2 - 1/\lambda - \lambda/3$ at $\lambda = 1$, where $H(1) = H'(1) = 2/3$."

### S5-8 — MINOR — Proposition 5.1(c), lines 1489–1491
> "contribute at most $4\pi bL(L+2)$, i.e.\ at most $8\pi^2\lambda(\lambda l + 2)/T$ times $\avg N$;"

The rate display after Lemma 4.4 normalises by $Tl/2\pi$ and has only
$\avg N \asymp Tl/2\pi$; "at most ... times $\avg N$" needs $\avg N \ge
Tl/2\pi$, true for large $q$ (Lemma 4.2 gives $\avg N = (T/2\pi)(l - 1 +
2\log 2) + O(l)$) but not stated. Replacement:

> "contribute at most $4\pi bL(L+2)$, i.e.\ at most $(1+o(1))\,8\pi^2\lambda(\lambda l + 2)/T$ times $\avg N$;"

### S5-9 — MINOR — proof (b), lines 1512–1514
> "Outside that regime each class would carry $q^{(\lambda-1)/2} = \e^{-\log q/(2\log\log q)}$, beating every $\log$-power; no uniformity is claimed outside it."

A counterfactual inside a proof, and a repetition of the Scope
paragraph after Lemma 4.4 (1313–1316) and of the rate paragraph
(1446–1451). Say it once: strike the sentence.

### S5-10 — TASTE — lines 1447 and 1514
> "beat every $\log$-power" / "beating every $\log$-power"

Colloquial. Replacement: "decay faster than every power of $\log q$".

### S5-11 — TASTE — lines 1476–1477
> "At $\lambda = \lambda(q)$ every error term must be uniform in $q$, since $\lambda$ now depends on $q$."

A one-sentence paragraph of signposting; the proposition's title says
it. Strike.

### S5-12 — TASTE — lines 1469–1471
> "(\emph{How the two-thirds argument was found}, Anthropic 2026, pp.~45, 48)"

An inline citation by title; use the bibliography entry (\cite with
pages) if one exists, otherwise add one. (Checked below under the
bibliography.)

### S5-13 — TASTE — proof, line 1509–1510
> "(a) is Lemma~\ref{lem:trace}, Step~4: both terms are $\lambda$-free, the zero-counting remainder dominating."

Acceptable, but "Step 4" of a lemma's proof is being cited as if it were
a numbered statement; the display at 1130–1133 is what is meant. Fine
if Step 4 is left as a labelled step; note only.

---

## Section 6 — The reduction through the source paper's §5 (lines 1531–1654)

Invariance: every sentence checked against baseline 1765–1886. All
changes are sentence splits, de-parenthesising and the register
replacements listed in NOTES-B §5; no hypothesis, scope word, cross-
reference target or citation changed. The relocated pointer
"(Section~\ref{sec:methodology}, \emph{Dependency structure})" now sits
in *Decoupling* (1629) and its target exists (1944). No finding under
Role 1 except S6-1, which is a sharpening-induced staleness, not a
prose-pass change.

### S6-1 — MINOR — lines 1618–1620
> "whose four-case counting then bounds all four congruence classes."

Stale after the sharpening: Lemma 4.4's proof no longer has four cases
(two paragraphs: the opposite-sign classes are empty; the same-sign
classes by the involution). Replacement:

> "whose counting then bounds all four congruence classes."

### S6-2 — MINOR (repetition) — lines 1626–1642, the *Decoupling* paragraph
> "The dependency chain within step (R5) is strictly one-directional: ... The Lemma~\ref{lem:offdiag}/(R5) pair is a leaf, used only by the assembly of Section~\ref{sec:assembly}."

Audit register in the main text: a paragraph asserting that the proof
is not circular. Its one mathematical fact (Lemma F's majorant uses no
input from Lemma 4.4) is already stated at 1587–1589. A number theorist
reads the dependency off the proofs. Replacement (whole paragraph):

> "\emph{Decoupling.} Lemma~F supplies the majorant $\bar B(\tau)^2 \ll l^2$ of (R2) from character orthogonality, a Chebyshev--Mertens diagonal bound and $X < q/2$ alone; Lemma~\ref{lem:offdiag} and the weights of (R5) are used only in Section~\ref{sec:assembly}."

(Ledger: the acyclicity statement is (a), duplicated in Section 8's
*Dependency structure* paragraph, 1944ff.)

### S6-3 — TASTE — line 1556
> "They are carried, not dropped."

Defensive; strike.

### S6-4 — TASTE — line 1543
> "and its proof is $\chi$-blind."

Coined term. Replacement: "and its proof does not use $\chi$."

### S6-5 — TASTE — line 1566–1567
> "so we run them on the \emph{averaged} kernel"

Replacement: "so they are applied to the \emph{averaged} kernel".

### S6-6 — TASTE — lines 1574–1575
> "a flat ``$\ll l^2$ pointwise'' claim would be false on the unbounded region."

Scare quotes and a warning to a hypothetical careless reader.
Replacement: "the bound $\ll l^2$ does not hold pointwise on all of $\mathbb R$."

### S6-7 — TASTE — line 1561
> "\emph{(R2) End effects must be averaged first.}"

A heading that asserts. Replacement: "\emph{(R2) End effects.}" with
the first sentence "Both errors must be averaged before they are
estimated." (NOTES-B candidate 5; same for none of the other headings,
which are nouns.)

### S6-8 — MINOR — line 1597
> "The paper's Prop.~5.5 applies per parity $\kappa \in \{0,1\}$ verbatim:"

Label ambiguity: "Prop.~5.5" here is the v1 label (the archimedean
square), while two pages later "\cite[Prop.~5.5]{AF26}" (Appendix B,
2840) is the released paper's Prop.~5.5 (the cross terms, an erratum
item). The renumbering table sits at the very end of the paper. A
reader meeting (R3) first cannot tell which paper is meant. Give the
released label once here (from the table at 3690–3694; see the
closing-notes section of this report for the exact mapping).

---

## Section 7 — Uniform analytic transfers (lines 1656–1899)

Invariance: Propositions 7.1–7.3 were compared word by word with the
baseline's (G1)–(G3) paragraphs (1900–2104 of the baseline). The
statements carry the same displays, constants and claims; the only
substantive changes are the declared notation ($c_\varrho \to C_2$,
$\ell \to \log q$) and, in Proposition 7.1, two hypotheses added to the
preamble ("with the envelope $\psi$ of Appendix~B.6, and with
$\mathcal E_1$ taken on $I \times I$") that encode the baseline's
conditions (i) and (ii) — an improvement, not a change of meaning. The
proofs of 7.2 and 7.3 are the baseline paragraphs, content-equivalent
(all quantifiers, the $O(1/q)$, $(q-1)/(q-3)$, $0.02981\,\tau^{-2}$,
$-\tau^{-2}/(48\pi)$, $T^2 \gg \ell_{1,\chi}$,
$(\log q)^{-3-2\varepsilon_0}$, the Mertens bound, all present). The
quotation "not carried out here" attributed to the preprint's
Remark 7.2(iii) is verbatim in the preprint
(`claude-2026-more-than-two-thirds.pdf`, Remark 7.2(iii): "... and is
not carried out here"). The Lean-plan paragraph (L8) is gone and its
mathematical facts are in Appendix A.5 (2168–2206), as the ledger says.

### S7-1 — SERIOUS — Proposition 7.1, "Proof outline", lines 1716–1724
> "Two derivations, produced independently, reach the displayed bound by different routes and with consistent explicit constants; the consolidated derivation is in the repository.\footnote{Derivations for this section: \texttt{experiment-5.4/} for Proposition~\ref{prop:G1}, ...}"

The proof of a numbered proposition is deferred to a repository. A
journal referee will not accept it, and it is not even accurate about
the paper's own contents: Appendix B.6 (2546–2607) carries the
derivation — the $\bar B$-substitution (absolute convergence per
character and commutation of the family average), the lattice-tail
bound $|\mathcal E_1| \ll C_2 L^3\bar B_I^2\Psi_0$ (2575–2581), the
truncation bound $|\mathcal E_2| \ll L^3\bar B_I^2\Psi_0\log T$
(2589–2592) and the collected ratio (2604–2616). Meanwhile B.6 itself
says twice that the step "is proved in Section~\ref{sec:gaps}
(Proposition~\ref{prop:G1})" (2478–2480, 2565–2567): a circular
pointer with the proof outside the paper. Replacement for the proof
outline (keep the three conditions, re-point the derivation):

> "\begin{proof}[Proof outline] The derivation is Appendix~B.6: the per-character double integrals converge absolutely and the family average commutes with them, so both end effects may be run on the averaged kernel with the majorant of Lemma~F; the lattice tail gives $|\mathcal E_1| \ll C_2L^3\bar B_I^2\Psi_0$ and the truncation piece $|\mathcal E_2| \ll L^3\bar B_I^2\Psi_0\log T$, the factor $\log T$ arising as in the source's own proof. The bound holds under three conditions. (i) The envelope is the \emph{minimum} of the source's (2.17), equivalently its Gevrey intersection (Appendix~B.6(a)); a flat envelope has $\Psi_0 \asymp L$ and does not give the bound. (ii) $\mathcal E_1$ is taken on the window matched to the lattice span, $I \times I$, exactly as in the source's own proof. (iii) The main-term lower bound, that is, no prime-part cancellation in $\bar M$, is the main-term comparison of Appendix~B.7. \end{proof}"

The two B.6 sentences that point back to Section 7 for the proof
(2478–2480, 2565–2567; unit F's range) must then be re-pointed to
B.6's own paragraphs. The footnote's repository names move to the
closing note (S7-5).

### S7-2 — SERIOUS — Proposition 7.1, statement, lines 1683–1695 and 1705
> "(for the source's own envelope, its (2.18), the mass is $4 + 2\log\frac{C_2 L}{4w}$, $C_2$ the source's $c_\varrho$)"
> "The decisive transcription fact, confirmed against the pinned source: the factor $l$ in the source's printed $|\mathcal E_2| \ll L^3B^2l\log L$ is produced in its own proof as $\log T$ (...), and therefore transcribes into the family as $\log T = (2+\varepsilon_0)\log\log q$ — \emph{not} as $\log q$."
> "with two full powers of $\log q$ to spare."

Proof and remark material inside a proposition statement, plus an
audit phrase ("confirmed against the pinned source") and the last em
dash of the range. The transcription sentence is a proof step (it is
where the $\log T$ comes from) and already stands in B.6 at 2593–2596;
the source-envelope mass is a comparison with the source, not a claim
of the proposition; "two full powers to spare" is read off the
display. NOTES-B lists this as sanctioned-edit candidate 1 and left it
because the coordinator declared the statement frozen; but the
environment is new in 2.4.6, so it is the coordinator's text and can
be fixed now. Replacement for the statement's second half (from "with
$\Psi_0 := $" to the end):

> "with $\Psi_0 := \int_0^\infty\psi \asymp \log L$ the mass of the envelope of Appendix~B.6 and $\log T = (2+\varepsilon_0)\log\log q$. On the $\iint$-scale of the source's (5.6), on which $\mathcal E_1, \mathcal E_2$ are defined, the main term is $L^2\bar M \asymp (b/2\pi)L^3Tl^2$, and the relative error is [display unchanged]."

and add to the proof outline, after the first sentence:

> "The factor $l$ in the source's printed $|\mathcal E_2| \ll L^3B^2l\log L$ is produced in its proof as $\log T$ (the display $\le 2B(\Psi_0 + C_2L\log T)$ precedes the $\ll BLl$ transcription, valid there because $\log T = l + \log 2\pi$ for $\zeta$); it therefore transcribes into the family as $\log T = (2+\varepsilon_0)\log\log q$ and not as $\log q$. No power of $q$ and no positive power of $\log q$ survives in the error. For the source's own envelope, its (2.18), the mass is $4 + 2\log\frac{C_2L}{4w}$."

Ledger: every constant and inequality retained, relocated.

### S7-3 — MINOR — lines 1715–1716 (also B.6, 2614–2616)
> "is \textup{(R1)}/\S5.4 content outside this item."

"Outside this item" is audit vocabulary and does not say where the
lower bound is proved. Section 6 (R1) sends the main-term comparison to
Appendix B.7 (1557–1559, 2634). Replacement: "is the main-term
comparison of Appendix~B.7." (Included in the S7-1 replacement.)

### S7-4 — MINOR (ledger miss) — section opening, lines 1658–1669
Baseline 1890–1893 read "conductor-uniform archimedean inputs
(verified numerically to $q = 10^6$)". The parenthetical is gone; the
string "10^6" occurs nowhere in the manuscript and neither NOTES-B nor
V246-changes lists it. Under the deletion rule it needs a class. It is
(c) process evidence, not a proof input; either restore it in the
proof of Proposition 7.3(b) ("... follows; the constant was checked
numerically to $q = 10^6$.") or add the (c) entry to the ledger.

### S7-5 — TASTE — footnote at lines 1720–1724
> "Derivations for this section: \texttt{experiment-5.4/} for Proposition~\ref{prop:G1}, \texttt{g2-weight-import.md} and \texttt{g3-diagonal-import.md} for Propositions~\ref{prop:G2} and~\ref{prop:G3}; protocol in Section~\ref{sec:methodology}."

Repository file names in the main text (audit-log rule). The closing
note already names \texttt{experiment-5.4/}; the proofs of 7.2 and 7.3
are in the paper, so the two \texttt{.md} names add nothing. Strike the
footnote; if the coordinator wants the two names kept, add "the
derivations behind Propositions~7.2--7.3" to the closing note's list.

### S7-6 — TASTE — lines 1771–1777, the second qualification
> "Second, the composite constant was obtained twice, once by the route above and once by the source's own $\mathcal O_1$ route through $|\alpha_n^\pm| \le \pi bL$. These are \emph{not} two independent witnesses: both consume the same Plancherel value $\int\Phi^2 = 2\pi bL$ and the same $2/|\theta|$ oscillation bound, so a normalisation error would corrupt them identically. The shared input was verified directly against the source's (2.14)--(2.15)."

Audit narrative: an account of how the authors reassured themselves,
not mathematics a reader uses. The constant is proved once above.
Strike, or keep one sentence: "Second, the same constant follows from
the source's $\mathcal O_1$ route through $|\alpha_n^\pm| \le \pi bL$,
which rests on the same Plancherel value $\int\Phi^2 = 2\pi bL$."
Renumber "Third" to "Second". Ledger: (a) — the Plancherel value is in
the proof (1759), the $\mathcal O_1$ route is B.7.

### S7-7 — TASTE — lines 1803–1808, between statement and proof of 7.3
> "That transfer is \cite[Thm.~B]{AF26} in the released version. Its six-line proof gives the $\mu$ shift and the substitution $\Lambda(n) \rightsquigarrow \Lambda(n)\chi(n)$, but not the $\ell_{1,\chi}$ bookkeeping; the labels cited here are therefore v1's. The regime is the one the source's own Remark~7.2(iii) calls ``not carried out here''."

A provenance paragraph wedged between a proposition and its proof. Move
it to a footnote on the statement's "\S7.3", or make it the first
sentence of the proof. The last sentence duplicates the source notes
(3675: Remark 7.2(iii) is one of the four v1-only items); one telling
suffices.

### S7-8 — TASTE — proof of 7.3, lines 1854–1863
> "That these are the only $q$-entry points was checked against the source's own \S7.3 sentence and its \S5 proofs. ... A completeness claim over another author's proofs is weaker than a positive computation, and it is labelled as such here."

A hedge inside a proof. The argument is the inspection; state it as
such. Replacement for the two framing sentences:

> "Inspection of the source's \S5 proofs and of its \S7.3 shows that $q$ enters only through (a) and (b)." [then the three sentences 1855–1861 unchanged] — and strike "A completeness claim ... labelled as such here."

### S7-9 — TASTE — lines 1898–1899
> "The prime-side lemma of the 17--24~August versions (their Lemma~D) remains open."

Version archaeology; this paper has no Lemma D. Replacement: "The
prime-side hypothesis $P(\lambda)$ of Section~\ref{sec:partII} remains
open." (Ledger (a): Section 9, 1988–1994, says what remains of
$P(\lambda)$.)

### S7-10 — TASTE — proof of 7.2, lines 1738–1740
> "The weight displays of Lemma~\ref{lem:offdiag} and of step~\textup{(R5)} are derived in this article's own normalisation rather than read off the source paper's (5.10)."

A description of the proof at the head of the proof, and the duplicate
NOTES-B §8(i) flags (Section 6, 1620–1621, says it). Strike; begin the
proof at "Expanding".

### S7-11 — note — Proposition 7.2 labelled "Proof"
The proof is a computation outline that relies on the reader holding
the source's (5.10) and its (2.14)–(2.15); it does not display the
expansion of $P_{X,\chi}(\tau)P_{X,\chi}(\tau')$. For a normalisation
check that is acceptable, and the label "Proof" is defensible; a
referee without the source in hand cannot verify it, which is the
paper's design. No change proposed beyond S7-10.

---

## Section 8 — AI-assisted methodology and provenance (lines 1901–1950)

Invariance: compressed from 2120–2258 of the baseline to three
paragraphs. Every deletion is in V246-changes' ledger as (c) (the
review-process comparison, the credence-0.4 sentence, the inlining
sentence, the blind-protocol narrative with dates/line counts/model
names, the file list). Checked destinations: the two structural
corrections to B.6 are Proposition 7.1's conditions (i)–(ii); $c_\varrho
\le 31.3$ survives as $C_2 \le 31.3$ at 3095; the solvers' bound is
Proposition 7.1's display up to the constant; the 163 theorems and the
axioms are A.5 and the footnote ("the three standard axioms" — AF26 uses
the same phrase); the correlated-evidence caveat is 1933–1935; "no
external mathematician" is 1939. Claims about \cite{AF26} checked
against the PDF: first-page statement, §1.5 ("A Lean 4 formalisation of
Theorems A and B accompanies the paper"), Theorem B for one fixed
primitive $\chi$, the §7.2 enclosures "not checked by the Lean kernel"
— all verbatim-compatible. "Released", never "published": the word
"published" does not occur in the range. Nothing lost under Role 1.

### S8-1 — MINOR — lines 1944–1950, *Dependency structure*
> "Section~\ref{sec:reduction} and Appendix~B.5 record that Lemma~F removes \textup{(R2)} from the cycle of the earlier draft. Step~\textup{(R5)} writes a strictly one-directional chain source~(5.10) $\to$ \textup{(R5)} $\to$ Lemma~\ref{lem:offdiag}. The dependency graph is therefore acyclic as written. Proposition~\ref{prop:G2} makes source~(5.10) an audited input rather than an unexamined import."

Audit log in the main text: the blocklist word "record", "the cycle of
the earlier draft" (a reader has no earlier draft), "audited input".
Third telling of the acyclicity point (Section 6 *Decoupling*, B.7).
Strike the paragraph together with the pointer at 1629 (S6-2). Ledger:
(c) history; the mathematical content (Lemma F needs no input from
Lemma 4.4; Proposition 7.2 derives the weights) lives at 1587–1589 and
in Proposition 7.2.

### S8-2 — MINOR — line 1942
> "are in the repository (the closing note)."

Vague locator. Replacement: "are in the repository snapshot described
under ``Code, data and provenance''."

### S8-3 — TASTE — lines 1924–1926
> "Quality control was adversarial and internal. Fresh AI instances with no stake in the text were repeatedly instructed to break the proofs."

Replacement: "Quality control was internal and adversarial: independent
AI instances were repeatedly instructed to break the proofs."

### S8-4 — TASTE — lines 1926–1928
> "a false ``case (i) applies verbatim'' claim in the same-sign off-diagonal, a real hole with a counterexample;"

"Case (i)" is a label of a superseded proof; unintelligible now.
Replacement: "a false claim that the opposite-sign argument applies
verbatim to the same-sign off-diagonal, a real hole with a
counterexample;"

Otherwise Section 8 says what a reader needs — who did what, how it was
checked, that no human expert has reviewed it — in plain words, and no
more. The list of three repaired errors is defensible evidence; the
sentence "An AI-produced argument is a draft until it has survived
expert human attack" is a maxim but earns its place here.

---

## Section 9 — Part II outlook (lines 1952–2005)

Invariance: every sentence checked against baseline 2263–2309; the
closed-form display, the endpoints, $P(\lambda)$'s two clauses,
$(\lozenge\lozenge)$, quasi-RH-hardness, $0.811$, $0.905$,
$X \le Q^{2-\varepsilon}$, bandwidth $3/2$, $H_2(3/2) = 23/27 = 0.852$
all present. "then evaluates" keeps the dependence on the two
hypotheses. The AF26 claims were checked against the v2 PDF, Remark 7.2:
weights $(1-q/Q)^2$, constant $1.263\ldots$, $X \le Q^{2-\varepsilon}$,
bandwidth $3/2$, Gevrey taper, $\ge 0.811$ and $\ge 0.905$, "We record
only the outcomes; the details ... are omitted", "not included in the
Lean formalisation" — all as the section says ("states without proof",
"omitted details"). Consistent with Section 2's note (489–514) and the
source notes (3666–3669). Dates: AF26 v2 stamp 19 Aug 2026 (title page
21 Aug), HY v2 stamp 24 Aug 2026, HY v1 stamp 17 Aug 2026 with the
"mesoscopic shrinking height" title — matching the bibliography.
$H_2(3/2) = 1 - 4/27 = 23/27$ correct. No Role-1 finding.

### S9-1 — MINOR — lines 1985–1988 (quantifier hygiene)
> "Under $P(\lambda)$, at least $11/12 - \varepsilon$ of primitive Dirichlet zeros at polylogarithmic height are simple and on the critical line, with no use of GRH anywhere."

The modular theorem gives $H_2(\lambda) - o(1)$ under $P(\lambda)$; the
$11/12 - \varepsilon$ needs $\lambda$ near $2$, which the sentence
leaves implicit (pre-existing, but the round-3 rule applies to the
rewritten sentence). Replacement:

> "Under $P(\lambda)$, at least $H_2(\lambda) - o(1)$ of primitive Dirichlet zeros at polylogarithmic height are simple and on the critical line, with no use of GRH anywhere; for $\lambda$ close to $2$ this is $11/12 - \varepsilon$."

### S9-2 — MINOR — lines 1988–1993
> "What remains of $P(\lambda)$ is quantified in the obstruction analysis recorded in the 17--24~August versions of this deposit. Sufficiency reduces to its estimate $(\lozenge\lozenge)$, power-saving in $L^2$ for the $\psi$-error over a short window, whose unconditional proof is quasi-RH-hard."

"Recorded" (blocklist); "$(\lozenge\lozenge)$" is a label defined in
another document and nowhere in this paper — a referee's "undefined
symbol". Replacement:

> "What remains of $P(\lambda)$ is quantified in the obstruction analysis of the 17--24~August versions of this deposit: sufficiency reduces to a power-saving $L^2$ estimate for the $\psi$-error over a short window, whose unconditional proof is quasi-RH-hard."

### S9-3 — MINOR — footnote at lines 1971–1977 (seven Lean identifiers)
The audit-log rule sends identifiers to the appendix; A.5 (2205–2206)
already says "\texttt{PartII} carries the $M(q)$ bound, the closed form
of $H_2$ and the counting step" but not these seven names. Either move
the names into A.5's \texttt{PartII} sentence and reduce the footnote
to "Formalized in Lean; Appendix~\ref{app:gevrey}, A.5", or leave as
the section's one footnote (NOTES-E's choice). Recommend the move; it
is an A.5 edit (unit F).

### S9-4 — MINOR — vocabulary "certificate" (1957, 1968, 2002; and Section 10: 2063, 2089)
> "The certificate of Lemma~\ref{lem:ranktrace} then evaluates in closed form" / "It certifies \emph{on the critical line}" / "the certificate above gives $H_2(3/2)$" / "the certificate arithmetic of Section~\ref{sec:partII}" / "the endpoint values of the certificate are Lean-checked"

Round-2 vocabulary map: "certificate" $\to$ the actual estimate. Lemma
4.1's frozen statement does not contain the word (only the running
text at 2047 calls it "the rank--trace certificate"), so NOTES-E's
reason for keeping it does not hold. Replacements: "The rank--trace
inequality of Lemma~\ref{lem:ranktrace} then evaluates in closed form";
"The bound counts zeros \emph{on the critical line} as well as
\emph{simple}"; "the closed form above gives $H_2(3/2)$"; "the
closed-form arithmetic of Section~\ref{sec:partII}"; "the endpoint
values of $H_2$ are Lean-checked". The identifiers in the footnote keep
their names.

### S9-5 — SERIOUS (referee; pre-existing, not a 2.4.6 regression) — line 1979
> "The modular theorem (repository, \texttt{part2-inertia-port.md}) assumes a single named prime-side hypothesis $P(\lambda)$: ..."

A "theorem" whose statement is informal prose and whose proof is a
repository file. A journal referee sends this back. Since Section 9 is
an outlook, the honest packaging is to call it what it is: "The
conditional statement proved in the repository note
\texttt{part2-inertia-port.md} assumes ..." — or state it as a
displayed, numbered conditional proposition with the proof reference.
See also S10-1.

---

## Section 10 — The strip-conditional theorem (lines 2007–2117)

Invariance: Definition ZFS and Theorem S byte-identical to the
baseline; the surrounding prose (2032–2117) checked sentence by sentence
against 2338–2426: the three GRH-weakening directions, the quadrupled
tail constant ($3\lambda/8$ doubles, $D_0 \le 0.57\,l^2$ vs $0.14\,l^2$
— both correct: $(3/8)^2 = 0.1406$, $(6/8)^2 = 0.5625$), the
non-import of (R1)–(R6) with its reason, $P(\lambda)$-under-ZFS, the
proof architecture ($\Delta_0$, $\Delta_2$, \cite{CIS}, the HLS block,
$X^{1/\lambda-1/2}$, $\varepsilon_C < \varepsilon/2$, $\delta >
2\varepsilon_C$, the $S_{U_0}/S_{L_0}$ pair, the symmetrization
factor, Mellin evenness, the cross-correlation form, CLLR Lemma 5,
$C_{\mathrm{HLS}} = 16$) — all present, same scope words. "The
repository ledger" $\to$ "the repository file" is equivalent; "(G3)(b)"
$\to$ "Proposition 7.3(b)" correct; the A6 pointer moved from Section 1
to Appendix E with the row. No Role-1 finding.

### S10-1 — SERIOUS (referee; pre-existing) — lines 2087–2117, *Proof architecture*
> "The trace, the $\Delta_0$-cancellation and the $\Delta_2$-piece are unconditional \cite{CIS}. ... The hypothesis $\mathrm{ZFS}$ enters the small blocks through the pointwise bound $|A - \mathrm{pole}| \ll X^{1/\lambda - 1/2}\,\mathrm{polylog}$, and the aggregation exponents close under the free-parameter constraints $\varepsilon_C < \varepsilon/2$, $\delta > 2\varepsilon_C$. The $k = 1$ pole content equals the $S_{U_0}/S_{L_0}$ pair of \cite{CLLR} evaluated at our weights (Lemma~P of the repository)."

Theorem S is stated as a theorem; its proof in the paper is this
paragraph, which uses $\Delta_0$, $\Delta_2$, $A$, "the small blocks",
$\varepsilon_C$, $\varepsilon$, $S_{U_0}$, $S_{L_0}$ and "Lemma P",
none defined in this paper, and defers to a repository file. A referee
will ask for either the proof (as an appendix) or a downgrade of the
environment to a conditional statement with an explicit "proof in
[repository note]" label. This is 2.4.5 text and outside the prose
pass; it is the largest single referee exposure in the range. Minimal
local fix if the structure stays: define or drop the symbols —
"The trace and the two cancellation pieces of the CLLR decomposition
are unconditional \cite{CIS}. ... $\mathrm{ZFS}$ enters the
small-conductor blocks through a pointwise bound of relative size
$X^{1/\lambda-1/2}(\log Q)^{O(1)}$ on the pole-subtracted moment, and
the exponents close for $\delta$ large against the sieve loss." — and
"(Lemma~P of the repository)" $\to$ "(repository file
\texttt{part2-inertia-port.md}, Lemma~P)".

### S10-2 — MINOR — lines 2055–2058
> "Both figures are the coefficient of $l^2$ in $D_0$, not the ratio $D_0/T$ that the A6 row of Appendix~\ref{app:adm} bounds by a numerically identical $0.14$."

The A6 row (3497) bounds $D_0/T$ by $1/4$; the $0.1407$ is Appendix E's
evaluation of the ratio at $\varepsilon_0 = 0$ (3523), not the row's
bound. Replacement:

> "Both figures are the coefficient of $l^2$ in $D_0$, not the ratio $D_0/T$, which Appendix~\ref{app:adm} evaluates at a numerically identical $0.14$ against the A6 bound $1/4$."

### S10-3 — TASTE — lines 2041–2042, run-in heading
> "\emph{Which pieces of Part~I are imported, and under which bandwidth hypotheses.}"

A question-shaped heading. Replacement: "\emph{Imports from Part~I.}"

### S10-4 — TASTE — line 2074
> "Neither the companion note nor the repository file \texttt{strip-theorem.md} (\S2, \S5) establishes the (R1)--(R6) statements in that regime."

"The companion note" is defined only at 477 (Section 2, with its DOI),
eight sections earlier. Replacement: "Neither the companion note of
Section~\ref{sec:prior} nor ...".

---

## Closing: "Code, data and provenance", "Notes on the two primary sources", bibliography (lines 3645–3762)

Invariance: the source notes were compared with baseline 3748–3799 and
the bibliography with 3801–3872; the two primary entries are reduced to
bibliographic data, the renumbering table is byte-identical, and the
policy sentences are equivalent. Verified against the PDFs: AF26's
first-page statement (paraphrased correctly), Theorem B ("Theorem A
holds verbatim for $L(s,\chi)$ ... for any fixed primitive Dirichlet
character $\chi$"), Remark 7.2 "outcomes only ... details omitted ...
not included in the Lean formalisation" (= "stated without proof and
outside its formalisation"), AF26 Prop. 5.3 = the archimedean term (so
the table's "Prop.~5.5 $\to$ Prop.~5.3" is right and (R3)'s v1 label is
not an erratum item), the v1 preprint's Remark 7.2 = "(Hybrid range and
other degrees; heuristic)", (iii) "is not carried out here". The
project rule holds: the two erratum statements (AF26 Prop. 5.2's error
term, Prop. 5.5's single bound) are declared "not consumed as printed",
with proof-level imports in B.6/B.7. The bibliography URL for
\cite{paper} resolves (Anthropic research page, dated 10 August 2026,
updated 13 August 2026, linking "Claude's paper"). Two ledger misses:

### C-1 — SERIOUS (fact lost, no ledger entry) — lines 3674–3675
Baseline 3770–3773: "That revision retitled the paper, merged
Theorems A--E into A--B, and removed the preprint's Remark~7.2 entirely
(the Remark~7.2 of version~2 is new and unrelated)." Deleted, and not
in V246-changes' source-notes ledger (which lists only the version-
control phrases). The paper cites "Remark~7.2(iii)" of \cite{paper}
(1807, 3675) and "Remark~7.2" of \cite{AF26} (492, 1996, 3667): two
different remarks under one label — verified: the preprint's is
"(Hybrid range and other degrees; heuristic)", AF26's is "(Dirichlet
$L$-functions, on average)". Without the deleted sentence a reader
conflates them. Restore in the preprint paragraph, after "four items
absent from \cite{AF26}":

> "The preprint is cited only for four items absent from \cite{AF26} (which retitled the paper, merged Theorems A--E into A--B and dropped the preprint's Remark~7.2; the Remark~7.2 of its version~2 is a different remark): Remark~7.2(iii); ..."

### C-2 — MINOR (ledger miss) — line 3665–3667
Baseline 3760–3761: "version~1 (13 August 2026) carries no family
average, no character orthogonality and no polylog window". Deleted
without a ledger entry. It is the fact behind Section 2's independence
claim (486–487); Section 2's note implies it only indirectly ("adds ...
Remark~7.2"). Restore one clause:

> "Its Dirichlet theorem is Theorem~B, Theorem~A for a single fixed primitive $\chi$ with $O_q(\cdot)$ errors; version~1 carries no family average, and version~2 (19 August 2026) adds the family-average Remark~7.2 ..."

### C-3 — MINOR — bibliography, lines 3706–3710 (\cite{paper})
> "preprint, 10 August 2026 (version~1, the version this article was written against), \texttt{https://www.anthropic.com/research/riemann-zeta}; see the notes above."

The page exists but was updated on 13 August 2026 and links the
current PDF; with the sha256 lock and the archived-copy note gone, the
entry no longer lets a reader pin the version cited. Replacement:

> "preprint, 10 August 2026 (version~1, the version this article was written against, identified by checksum in the repository's third-party manifest), \texttt{https://www.anthropic.com/research/riemann-zeta}; see the notes above."

### C-4 — MINOR — no bibliography entry for the account cited at 1470–1471
> "(\emph{How the two-thirds argument was found}, Anthropic 2026, pp.~45, 48)"

The only citation of this document is inline by title with page
numbers; the baseline also cited it at 2193 (deleted). Add a
\bibitem (the repository holds
\texttt{external-review/anthropic-companion-how-found.pdf}; the
coordinator has its date and URL) and cite it as \cite[pp.~45, 48]{...}.

### C-5 — TASTE — line 3733–3734 (\cite{RS62})
> "Cited for Thms.~6, 12 and~15; statements verified against the paper."

"Verified against the paper" is audit log in a bibliography entry.
Replacement: "Cited for Thms.~6, 12 and~15."

### C-6 — TASTE — lines 3758–3761 (\cite{CCLM17})
> "Cited here only through \cite[Lemma~5.6 and \S7.2]{AF26}, for the optimality of the Montgomery--Taylor majorant (its Cor.~14); Appendix~\ref{app:mt} does not use it directly."

Acceptable; the last clause is unnecessary. Replacement: "Cited through
\cite[Lemma~5.6 and \S7.2]{AF26} for the optimality of the
Montgomery--Taylor majorant (its Cor.~14)."

### C-7 — MINOR — line 3700
> "\begin{thebibliography}{9}\enlargethispage{4\baselineskip}"

Fourteen entries: the widest label is [14]; the argument must be
\texttt{\{99\}} or the hanging indent is wrong from [10] on.

### C-8 — note — line 3647–3648
"(build id: git \texttt{@@BUILD@@})" is the build placeholder; fine as
long as the build-id dance fills it. The closing note is in register
and says what is needed.

### C-9 — TASTE — the v1 numbering in the main text
The notes say the preprint "is cited only for four items", which is
true of \cite{paper} citations, but Sections 6–7 use v1 labels
throughout without the released label ("the paper's Prop.~5.5",
"Lemma~5.4", "(5.10)", "Lemma~5.1", "(5.12)--(5.13)", "(2.8)--(2.10)",
"Proposition~5.6"). A reader with only \cite{AF26} must work from the
table at the end. Give the \cite{AF26} label at the first use of each
(S6-8 is the instance that matters, since AF26's Prop.~5.5 is an
erratum item and the v1 Prop.~5.5 is not).

---

## Cross-cutting (Role 2)

- Sentences over 35 words in the range, prose only: nine, all either
  statement environments written as lists (5.1, 7.1, 7.2, 7.3), the
  four-item and renumbering sentences of the source notes, or a
  sentence-plus-footnote. Proposition 7.2's 56-word statement splits
  cleanly at "; in particular" — TASTE. Proposition 7.1's statement is
  S7-2.
- Em dashes: one in the range (1694, Proposition 7.1's statement; S7-2).
- Points made three times: Lemma F needs no input from Lemma 4.4
  (1587–1589, 1631–1634, 1945–1948 — S6-2, S8-1); the (R2) relative
  error $(2+\varepsilon_0)(\log\log q)^2(\log q)^{-(2+\varepsilon_0)}$
  (338–339, 1583–1584, Prop. 5.1(f), Prop. 7.1's display — two frozen;
  restructure item); the weights "derived here, not read off (5.10)"
  (1620–1621, 1738–1740 — S7-10).
- Undefined at first use in the range: $\bar M$ (1582, "the main term
  is $L^2\bar M$" — defined only in B.6); the Section 10 symbols of
  S10-1.
- Blocklist words: "record(ed)" at 1945, 1989 (S8-1, S9-2);
  "certificate" outside "rank--trace certificate" at 1957, 2002, 2063,
  2089 (S9-4); "closure", "campaign", "cell", "source node",
  "adjudicat-", "endgame": none.
- Register against Hua--Yang / Alpöge--Furman (calibrated on HY §1–2
  and AF26 §1): Sections 5–7 now read as mathematics except the
  passages flagged (the *Decoupling* and *Dependency structure*
  paragraphs, the second qualification, the hedge in 7.3's proof, the
  "confirmed against the pinned source" clause). Section 8 is a
  methodology section and reads as one. Sections 9–10 read as an
  outlook, with "certificate" and "Lemma P of the repository" the
  words that would stand out on an AF26 page.

---

## Summary

Counts: FATAL 0; SERIOUS 9 (S5-1, S5-2, S5-3, S5-4, S5-5, S7-1, S7-2,
C-1, and the pre-existing referee exposure S9-5/S10-1 counted once);
MINOR 20 (S5-6, S5-7, S5-8, S5-9, S6-1, S6-2, S6-8, S7-3, S7-4, S8-1,
S8-2, S9-1, S9-2, S9-3, S9-4, S10-2, C-2, C-3, C-4, C-7); TASTE 19;
notes 3.

The three worst:

1. **S5-5 / S5-4 — Proposition 5.1 (new) contains two items that are
   false as written.** (d) asserts "$N_\chi(I'\setminus I) \ll D_0 l$,
   i.e. $2N_\chi(I')/\avg N = 2(1 + 2D_0/T)$", an exact equation between
   a per-character count and a family average lifted from Appendix E's
   accounting sentence; (b) drops "off-diagonal", so the class
   $m \equiv n$ now includes the diagonal that carries $(\lambda/3)\avg N$.
   Both have one-line fixes (given above), but a referee reading the
   proposition first will stop there.
2. **S5-2 — the new conclusion "$o(1) = O((\log q)^{-\varepsilon_0})$
   uniformly" contradicts the section's own rate paragraph**, which
   lists $1/L$ taper terms that "decay more slowly than [the buffer
   charge] for $\varepsilon_0 > 1$". One of the two passages must go;
   the paper must decide whether $a, b = 1 - O(1/L)$ are errors of the
   chain or are absorbed into $H(\lambda(q))$ as Lemma 4.3 does for
   $m(\lambda_1) - m(\lambda)$.
3. **S7-1 — Proposition 7.1 has no proof in the paper.** The "Proof
   outline" defers to the repository while Appendix B.6, which carries
   the actual derivation (2546–2607), twice says the step "is proved in
   Section 7 (Proposition 7.1)". A circular pointer; the fix is to
   re-point the outline at B.6 (text given) and B.6 at itself.

Close behind: S5-3 (the Section 5 Lean footnote now claims formal
coverage of a bound — the involution bound — that Remark 4.5(iii) says
is not the formalized route) and C-1 (the sentence separating the
preprint's Remark 7.2 from AF26's Remark 7.2 was deleted without a
ledger entry, and the paper cites both labels).

Would the styled text survive a specialist referee? The prose pass
itself is clean: in Sections 5–10 I found no sentence whose
mathematics changed by restyling — every hypothesis, scope word,
pronoun target and citation checked equal to 2.4.5, and the ledgers'
destinations hold except for the three unledgered deletions (S7-4,
C-1, C-2). The register is now close to Hua--Yang's in Sections 5–7,
and Section 8 is short and plain. What would not survive is the newly
written structure: Proposition 5.1 was assembled from a table without
the care a statement needs (three of seven items defective, one
conclusion unsupported), Proposition 7.1 is a statement carrying its own
commentary with a proof that lives elsewhere, and Sections 9–10 still
state theorems whose proofs are repository files with undefined
symbols. The first two are an evening's work with the replacements
above; the third is a design decision that a journal, as opposed to a
Zenodo deposit, will force. Fix S5-1 to S5-5, S7-1, S7-2 and C-1 before
the release, and the range is fit to send to a referee as a deposit;
for a journal, resolve S9-5/S10-1 as well.
