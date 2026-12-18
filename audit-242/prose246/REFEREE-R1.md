# Referee report R1 — family-theorem.tex 2.4.6-draft, range: front matter through Section 4

Reader: hostile referee (Fable), 6 Sep 2026. Baseline: ft-245.tex (2.4.5).
Manuscript: latex/family-theorem.tex at the time of reading (line numbers refer to it).
Range: preamble, abstract, Introduction, Sections 1-4 (lines 1-1399).
Method: per-section word diff of paragraph-flattened text (scratch: ref1/wdiff-*.txt),
every changed sentence read; new 2.4.6 prose read against Theorem 1.1, Corollary 1.2,
the Section 1 error display and Table 2 of Appendix E; style contract
.claude/skills/math-prose/SKILL.md applied in full; register calibrated on Hua-Yang
and Alpoge-Furman.

Severity: FATAL (an assertion changed or became false), SERIOUS (meaning at risk or a
fact lost), MINOR (clear defect, local fix), TASTE.

Entries are appended section by section as finished.

## A. Title page and abstract (lines 40-83)

**A1. SERIOUS — line 80-82.** Quoted: "the finite and combinatorial components are formalized in Lean~4."
The definite article claims every finite and combinatorial component. Remark 4.5(iii) says the Lean formalizes the 2.4.5 fiber-count route, not the involution proof of the new Lemma 4.4 — a finite, combinatorial component of this manuscript that is not formalized. The baseline said "Formal verification was used extensively for finite, algebraic and combinatorial components". Overclaim on the abstract page.
Replacement: "finite and combinatorial components of the proof are formalized in Lean~4."

**A2. MINOR — lines 70-72.** Quoted: "the prime side is character orthogonality and congruence counting at bandwidth below one, where the family average removes every congruence class but the same-sign one."
Misattribution and a singular. The family average (character orthogonality) is what *produces* the congruence classes; it is the bandwidth restriction $X < q/2$ that empties the opposite-sign classes $m \equiv \pm n$ — exactly as the Introduction (lines 114-118) says. And the surviving same-sign classes are two ($mn \equiv \pm 1$; Lemma 4.4 and the Version 2.4.6 line both say "classes"), and they are bounded, not removed. The abstract contradicts the Introduction's own account.
Replacement: "the prime side is character orthogonality and elementary congruence counting at bandwidth below one."

**A3. MINOR — lines 74-78.** Quoted: "Hua and Yang have since proved the stronger Montgomery--Taylor constant $0.6725\ldots$ over a height range containing this one, by a different prime-side architecture; the contribution here is an independent proof."
"since" has no reference point in an abstract (since what?). "architecture" is jargon the Introduction itself already replaced by "by different means" (line 141); the abstract still carries it.
Replacement: "Hua and Yang have proved the stronger Montgomery--Taylor constant $0.6725\ldots$ over a height range containing this one, with a different prime side; the proof given here is independent of theirs."

**A4. MINOR — lines 67-72.** One 54-word sentence ("The zero side is ... the same-sign one."). Split at the semicolon: "... so no form of the generalized Riemann hypothesis enters. The prime side is ..." (with A2 applied).

**A5. TASTE — lines 79-80.** Quoted: "A conditional counterpart at bandwidth between one and two is stated with its hypothesis." Every conditional statement is stated with its hypothesis; the sentence says nothing.
Replacement: "A conditional counterpart at bandwidth between one and two is stated under a zero-free-strip hypothesis."

**A6. TASTE — line 62-63 vs 88-89.** The abstract writes $\varepsilon$, the Introduction and Section 1 $\varepsilon_0$; Remark 1.3 uses $\varepsilon$ again for the $T$-range. Harmless but avoidable: write $\varepsilon_0$ in the abstract.

**A7. TASTE — line 64-65.** "of the zeros of $L(s,\chi)$ in the window $(T,2T]$" — $N_\chi$ counts with multiplicity (line 225); Hua--Yang's abstract says "counted with multiplicity". Add ", counted with multiplicity,".

**A8. MINOR — line 50.** Quoted: "record the division of labour" — blocklist verb. Replacement: "give the division of labour".

**A9. TASTE — lines 48-52, 80-82, 158-161, 292.** "Produced with extensive AI assistance" appears on the title page, in the abstract and in the Introduction; "nothing here has been refereed" on the title page (52), in the Introduction (161) and in Section 1's Status paragraph (292). Three homes each. Keep the title-page note and the Introduction's provenance paragraph; delete "and nothing here has been refereed" at line 161 and the Status sentence at 291-292 (see S1-3).

## B. Introduction (lines 86-167)

**B1. TASTE — lines 92-95 vs abstract 64-67.** The Introduction's restatement of Theorem 1.1 ("at least $2/3 - O(1/\log\log q)$ of the zeros of $L(s,\chi)$ with ordinate in $(T, 2T]$ are simple and lie on the critical line, and that at least $5/6 - O(1/\log\log q)$ are distinct, unconditionally") is the abstract's sentence verbatim, and the formal statement follows on page 3. Rule 2 (never restate a theorem informally) is broken twice. Hua--Yang's Introduction instead names the statistics and gives the constants once. Acceptable convention for an introduction; the verbatim duplication with the abstract is not. Suggest cutting lines 92-95 to: "Theorem~1.1 states that, in the normalization of Section~\ref{sec:setup}, the family proportion of simple critical zeros in $(T,2T]$ is at least $2/3 - O(1/\log\log q)$ and the proportion of distinct zeros at least $5/6 - O(1/\log\log q)$."

**B2. MINOR — line 109-110.** Quoted: "so no form of the Riemann hypothesis enters." The abstract (line 69) says "generalized Riemann hypothesis"; for $L(s,\chi)$ that is the relevant one, and the same point is made in both places. Replacement: "so no form of the generalized Riemann hypothesis enters." (or delete here; the abstract has it).

**B3. MINOR — lines 115-116.** Quoted: "At bandwidth $X < q/2$ the classes $m \equiv \pm n \pmod q$ are empty". The class $m \equiv n$ contains the diagonal, which is the main term. The preceding sentence separates "the diagonal and four congruence classes", so the intent is recoverable, but the sentence as written is false.
Replacement: "At bandwidth $X < q/2$ the classes $m \equiv \pm n \pmod q$ with $m \ne n$ are empty".

**B4. MINOR — lines 140-143.** Quoted: "They reach the Montgomery--Taylor constant on the prime side by different means: Selberg's family-averaged argument estimate and a zero-density deletion in place of the congruence counting." The constant is not reached "on the prime side"; the prime side is what differs.
Replacement: "They reach the Montgomery--Taylor constant, and their prime side proceeds by different means: Selberg's family-averaged argument estimate and a zero-density deletion in place of the congruence counting."

**B5. MINOR — lines 154-156.** Quoted: "A zero-free strip $\beta > 1/\lambda$ for conductors up to $Q^{\lambda - 1 + \delta}$ at polylogarithmic height yields it, hence $11/12$ as $\lambda \to 2$." "it" has no clear antecedent ($H_2(\lambda)$ is a function, not a statement), and the paragraph never says which family Part II concerns; the baseline's "primitive Dirichlet zeros" is gone.
Replacement: "A zero-free strip $\beta > 1/\lambda$ for conductors up to $Q^{\lambda - 1 + \delta}$ at polylogarithmic height yields the proportion $H_2(\lambda)$ of simple on-line zeros for the primitive characters of conductor up to $Q$, hence $11/12$ as $\lambda \to 2$." (family wording to be matched to Section 9's statement; see B5' below once checked).

**B6. TASTE — lines 96-99 vs 296-306.** The Montgomery--Taylor variant is described in the Introduction and again in Section 1's "A variant" paragraph with the same constants. One home suffices; the Introduction's three sentences can go ("That variant is stated in Appendix~\ref{app:mt}" survives).

**B7. TASTE — line 100-102.** "Corollary~\ref{cor:bridge} restates the theorem in the conductor-averaged normalization" — Remark 1.3 says "places"; the corollary is an aggregation, not a restatement. Replacement: "Corollary~\ref{cor:bridge} aggregates the theorem over prime conductors in the normalization of Conrey--Iwaniec--Soundararajan."

**B8. TASTE — line 162, 167.** "the verification model" (jargon); "the admissibility audit" — Appendix E is titled "Admissibility conditions and thresholds"; "audit" is process vocabulary. Replacement: "the verification model" → "what was verified and how"; "the admissibility audit" → "the admissibility conditions and thresholds".

**B9. TASTE — lines 143-144, 473-474, abstract 74-78.** "Their theorem contains Theorem~1.1 as a statement" is said in the abstract, the Introduction and Section 2. One home.

## C. Section 1 (lines 174-464)

**C1. SERIOUS — line 386.** Quoted: "the table argues $q$-freeness, not a numerical constant." Dangling reference: the baseline read "(Table~3 of Section~5; ... the table argues ...)"; Table 3 became Proposition 5.1 and the citation was updated (line 384) but "the table" was not. There is no table.
Replacement (lines 384-387): "(Proposition~\ref{prop:uniform}). Here ``uniform'' means a single function $\varepsilon(q) \to 0$ with no hidden dependence on $\lambda$ or the character; Proposition~\ref{prop:uniform} establishes $q$-freeness, not a numerical constant."

**C2. MINOR — lines 207-212.** Quoted: "For each $\chi$ let $f_k(u) := \varphi(u)\e^{i\tau_k u}$ be the lattice states, so that $\widehat f_k(\xi) = \widehat\varphi(\xi - \tau_k)$. On the zero side of the explicit formula \cite[(2.2), (2.10)]{AF26}, the Gram matrix of the Weil Hermitian form of $L(s,\chi)$ against these states is". The states $f_k$ do not depend on $\chi$; the baseline attached "For each $\chi$" to the Gram matrix. The rewrite moved the quantifier onto the wrong object.
Replacement: "Let $f_k(u) := \varphi(u)\e^{i\tau_k u}$ be the lattice states, so that $\widehat f_k(\xi) = \widehat\varphi(\xi - \tau_k)$. For each $\chi$, on the zero side of the explicit formula \cite[(2.2), (2.10)]{AF26}, the Gram matrix of the Weil Hermitian form of $L(s,\chi)$ against these states is"

**C3. MINOR — lines 291-292.** Quoted: "The verification is internal to this project, and nothing here has been refereed." "The verification" has no antecedent since the "derived and independently re-verified" clause was cut; the second half is the third occurrence (A9).
Replacement: delete the sentence. (The Status paragraph then reads: "The three analytic inputs ... diagonal transfer. The analytic Sections ... lists what is." — and then "Status" is a misnomer; rename the paragraph "\emph{Imported inputs.}")

**C4. MINOR — lines 244, 290, 337.** "step~\textup{(R3)}", "step~\textup{(R5)}", "the \textup{(R2)} end-effect error" are used in Section 1 without saying where (R1)--(R6) are defined (Section 6, line 1548). A referee meets undefined labels three times before Section 6.
Replacement at the first use, line 244: "(Lemma~\ref{lem:diag} with step~\textup{(R3)} of the reduction in Section~\ref{sec:reduction})".

**C5. MINOR — line 277 (frozen statement; sanctioned-edit candidate).** Quoted: "\begin{theorem}[family-averaged Theorem E]". "Theorem E" is the label of the unpublished source manuscript (explained only at line 1220, in the proof of Lemma 4.3); at the statement it is undefined. Replacement: "\begin{theorem}[family average at polylogarithmic height]".

**C6. MINOR — lines 259, 312, 321.** "are recorded in", "under the constants currently recorded" (twice) — blocklist. Replacements: line 259 "are in"; lines 312 and 321 "under the constants of Appendix~\ref{app:adm}".

**C7. MINOR — lines 313-317.** Quoted: "are collected in Appendix~\ref{app:adm}, which delivers a boundary audit. The theorem's $o(1)$ is not effective as written, since parts of the tail estimates carry implicit constants." "delivers a boundary audit" lost the contrast that gave it meaning in the baseline ("a boundary audit, not a rigorous effective threshold").
Replacement: "are collected in Appendix~\ref{app:adm}. The thresholds are not effective bounds for Theorem~1.1: its $o(1)$ is not effective as written, since parts of the tail estimates carry implicit constants."

**C8. MINOR — line 346.** Quoted: "All three are $o(1)$ for every fixed $\varepsilon_0 > 0$." The display has four terms and the preceding sentences discuss three quantities; name them. Replacement: "The three explicit terms are $o(1)$ for every fixed $\varepsilon_0 > 0$."

**C9. TASTE — lines 351-352.** "The hypothesis $\varepsilon_0 > 0$ is therefore not cosmetic." Replacement: "The hypothesis $\varepsilon_0 > 0$ therefore cannot be dropped."

**C10. TASTE — lines 246-275 and footnote 258-267.** The proportional-taper comparison ($1.5038$ against $m(0.9) = 1.4111$ at $\eta = 0.2$; "Both conventions satisfy ... At accessible $q$ the proportional one returns the larger right-hand side"), the repository file names, and the Montgomery--Taylor-profile values $a \to \sqrt2\sin(\lambda/\sqrt2)/\lambda$, $m^*(\lambda)$ are verification-appendix material by the audit-log rule and Appendix D material respectively. A number theorist needs lines 241-246 (fixed $w$ gives $a \to 1$ and $m(\lambda)$) and nothing else here. Relocate lines 246-267 to Appendix E and lines 267-275 to Appendix D; the constants are kept, per the round-2 rule.

**C11. MINOR — lines 264-266.** Quoted: "Section~3.2 of the first is the flat-top limit of the second moment". A section of a file is not a limit. Replacement: "Section~3.2 of the first reports the flat-top limit of the second moment".

**C12. MINOR — line 396 and 415.** "discussed in the closing remark" — Remark 1.3 has no label. Add "\label{rem:bridge}" after "\begin{remark}[...]" and write "discussed in Remark~\ref{rem:bridge}".

**C13. TASTE — line 415.** Remark title "[what the bridge does and does not say]" is chatty and "the bridge" is a coined nickname (Rule 1). Replacement: "[normalization and window alignment]".

**C14. TASTE — lines 426-427, 434.** "Two further points. The first is a matter of representation." and "The second point is that" are meta-narration. Replacement: delete the two sentences at 426-427 and begin "The display above is in raw character sums ..."; at 434 write "The windows are per-conductor ...".

**C15. MINOR — lines 185-187 (pre-existing).** Quoted: "Sections~\ref{sec:zero}--\ref{sec:reduction} run at an arbitrary fixed $\lambda \in (0,1)$, and the specialisation $\lambda = \lambda(q)$ is made only in Section~\ref{sec:assembly}." Section 5 lies inside Sections 3--6. Replacement: "Sections~\ref{sec:zero}, \ref{sec:prime} and~\ref{sec:reduction} run at an arbitrary fixed $\lambda \in (0,1)$; the specialisation $\lambda = \lambda(q)$ is made in Section~\ref{sec:assembly}." (to be confirmed against Section 6's own convention; see C15' below).

**C16. TASTE — lines 288-294.** A "Status" paragraph is preprint apparatus; on a journal page it is struck. Keep only the Lean sentence, as a footnote to the theorem.

Invariance verdict for Section 1 (Role 1): every changed sentence read against the baseline. Splits and dash removals preserve content; the scope words (only, exactly, at most, every, single, uniform) are all present with the same referents; the Status paragraph's cut is class (c) as the ledger says, with the three inputs still named and pointed to Propositions 7.1--7.3; the admissibility material's move to Appendix E is byte-identical there (checked Table 2 numbers 10^362/10^170/10^78 and the corollary thresholds 10^723/10^339/10^155 against Section 1 and the Version 2.4.6 line). The error display's new terms are consistent: $8\pi^2\lambda(\lambda l+2)/T = 8\pi^2\lambda^2(1+o(1))(\log q)^{-1-\varepsilon_0}$ and $4l/T \asymp (\log q)^{-1-\varepsilon_0}$ belongs in the $O$-term; the $\varepsilon_0 = 0$ aside is now correct (the off-diagonal term is $\asymp 1/\log q$ there, only the buffer is not $o(1)$); $2 - 9/16 - 4/3 = 0.104$ and "vacuous once $D_0/T \ge 1/6$" check. The $\varepsilon_0 = 0.5$ crossover $10^{19.53}$ against $(2/3)/\log\log q$ recomputes to $0.1751$ vs $0.1752$ (agrees). The one broken reference is C1.


### Additions to B and C after the source checks

**B5' (supersedes B5's placeholder).** Section 9 opens "take the $W(q/Q)$-averaged family of primitive characters". Replacement for lines 154-156: "A zero-free strip $\beta > 1/\lambda$ for conductors up to $Q^{\lambda - 1 + \delta}$ at polylogarithmic height yields the proportion $H_2(\lambda)$ of simple on-line zeros for the $W(q/Q)$-averaged family of primitive characters, hence $11/12$ as $\lambda \to 2$."

**B10. SERIOUS — lines 134-137 (unledgered deletion).** Quoted: "For a single modulus there are unconditional Levinson-type results, most recently $38.2\%$ averaged over the characters mod $q$ \cite{Dickinson}. These require $T \gg q^{\varepsilon}$ or more (\cite{Bauer}, \cite{Wu2019})." The baseline's Positioning paragraph carried "uniform in $q$" for Dickinson, "Bauer: $T$ exponential in $q$; Wu: $q \le T^{o(1)}$", and the disjointness statement "fixed modulus demands $\log q = o(\log T)$, the polylog window has $\log T = O(\log\log q)$". None of these survives anywhere in the manuscript (grep for "exponential in", "T^{o(1)}", "mutually exclusive", "o(\log T)": no hits), and none is in V246-changes.md's ledger. The Introduction now asserts adjacency without the one line that shows why the fixed-modulus class does not reach the window, and the citation "(\cite{Bauer}, \cite{Wu2019})" now reads as support for the requirement rather than as the instances it was.
Replacement: "These require $T \gg q^{\varepsilon}$ or more: $T$ exponential in $q$ in \cite{Bauer}, $q \le T^{o(1)}$ in \cite{Wu2019}; a fixed modulus demands $\log q = o(\log T)$, while in the polylogarithmic window $\log T = O(\log\log q)$."

**C17. MINOR — lines 442-444.** Quoted: "By the $T$-range audit of Appendix~\ref{app:adm}, Theorem~1.1 holds for every $T$ with $(\log q)^{2+\varepsilon} \le T \le (\log q)^A$." Appendix E itself says (line 3606-3607) "That the list is complete is the claim of the repository's audit and is not re-proved here." The remark asserts as a fact what the appendix qualifies.
Replacement: "Appendix~\ref{app:adm} argues that Theorem~1.1 holds for every $T$ with $(\log q)^{2+\varepsilon} \le T \le (\log q)^A$."

**C15'.** Section 6's opening does not state its $\lambda$ convention; C15 stands as written, to be settled by whoever knows whether Section 6 runs at general $\lambda$.

## D. Section 2 (lines 466-521)

Source checks. Hua--Yang v2, Acknowledgements (p. 34): "His questions about the height range prompted the authors to re-examine the uniformity of their argument" — lines 475-477 paraphrase this correctly. AF v2, Remark 7.2 (p. 14-15): weights $(1-q/Q)^2$, constant $1.263\ldots$ times the number of harmonics for $X \le Q^{2-\varepsilon}$, bandwidth $3/2$, Gevrey taper in place of the $C^2$ ramp so that the analogue of Prop. 4.3 holds for $T$ a power of $\log Q$, $\ge 0.811$ and $\ge 0.905$, "We record only the outcomes", checked by independent derivations, not in the Lean formalisation — lines 493-504 are faithful. AF v2 dates (arXiv 19 Aug, "Date: August 21, 2026") match line 489-490. Invariance: the rewrite of the 4 September note redistributes the specification over three sentences with every item intact; "under independent check" is now a sentence with the same dating. No mathematical change.

**D1. MINOR — lines 510-511.** Quoted: "which the certificate of Lemma~\ref{lem:ranktrace} tolerates" — "certificate" outside "rank--trace certificate" (fixed vocabulary). Replacement: "which the inequality of Lemma~\ref{lem:ranktrace} tolerates".

**D2. MINOR — lines 482-487.** Quoted: "The comparison table of earlier versions of this section, and the regime-disjointness discussion it supported, are superseded by that development and have been removed. The versions of 17--24 August remain available under the concept DOI of this deposit." Version-control narration in the article. Replacement (the whole paragraph): "The independent proof of Theorem~1.1 given here was deposited on 17 August 2026, before the Hua--Yang extension; the earlier versions remain under the concept DOI."

**D3. MINOR — lines 516-521.** The "\emph{Version 2.4.6.}" paragraph is a changelog entry under the heading "Relation to prior work", and Remark 4.5(iii) already records the same history (the $(\log qX)^3$ bound of the versions through 2.4.5). Two homes for one historical fact. Replacement: delete here; add to Remark 4.5(iii) the clause "and the threshold $q_0(0.5)$ moves from $10^{3357}$ to $10^{362}$ (Appendix~\ref{app:adm}, Table~2)". Consistency of the numbers themselves: $4\pi bL(L+2)$, $16\pi(\log q)^{-\varepsilon_0}$, $10^{3357}$, $10^{362}$ agree with Lemma 4.4, the Section 1 display, the old Table 2 and the new Table 2.

**D4. TASTE — lines 505-508.** Quoted: "The Gevrey taper is the window of Section~\ref{sec:setup} and Appendix~\ref{app:gevrey}, which is what makes Corollary~\ref{cor:tail} hold at polylogarithmic height here." AF omit the details of their taper; the identification cannot be checked. Replacement: "A Gevrey taper is also the window of Section~\ref{sec:setup} and Appendix~\ref{app:gevrey}; it is what makes Corollary~\ref{cor:tail} hold at polylogarithmic height here."

**D5. TASTE — lines 512-514.** Quoted: "That route is not among those the Part~II obstruction analysis of the 17--24~August versions examined (Section~\ref{sec:partII})." Refers to an analysis that is not in this paper. Delete, or move to Section 9 where the analysis is summarized.

**D6. TASTE — the section.** Two dated notes and a changelog under "Relation to prior work"; the 25 August note's substance is already the Introduction's Hua--Yang paragraph (B9). On a journal page this section is a footnote with the two dates. For the preprint, keep the dates but fold the priority sentence (D2) into the Introduction.

## E. Section 3 (lines 522-1003)

Invariance verdict (Role 1): every hunk of the word diff read. All are sentence splits, dash removals, hoisted definitions or promoted parentheticals; the scope words (only, every, exactly, entirely, single, all, absolute, precisely, genuine) are present with the same referents; no step, case or inequality of any proof was dropped; the Lean identifier's relocation into the section footnote is as the ledger says; "condition A3/A6/A7 of Section 1" now point at Appendix E, where the conditions are. The following are the only places where a rewrite touched a justification or a quantifier, plus one 2.4.6-induced staleness.

**E1. MINOR — line 683 (pre-existing, now more visible).** Quoted: "per character $|\tr\widehat E_\chi| \le \lVert\widehat E_\chi\rVert_1 \le \theta_0$." $\theta_0$ is defined only in Corollary 3.5 (line 944), two lemmas later. Replacement: "per character $|\tr\widehat E_\chi| \le \lVert\widehat E_\chi\rVert_1 \le \theta_0$, with $\theta_0$ the $\chi$-free tail bound of Corollary~\ref{cor:tail}."

**E2. MINOR — lines 989-990 (stale after the sharpening).** Quoted: "and it is the binding admissibility condition at $\varepsilon_0 \ge 1$." True but stale: Table 2 of Appendix E now has A7 binding at every $\varepsilon_0$ (A8 binds nowhere, roots $10^{15.10}$, $10^{7.42}$, $10^{4.66}$); the qualifier "at $\varepsilon_0 \ge 1$" was the 2.4.5 fact that A8 bound at $0.5$. NOTES-D lists the qualification as retained; the recomputation did not reach it.
Replacement: "and it is the binding admissibility condition at every $\varepsilon_0$ of Table~2 in Appendix~\ref{app:adm}."

**E3. MINOR — lines 626-629.** Quoted: "Set $u_\rho := (\widehat\varphi(\gamma_\rho - \tau_k))_{k<d} \in \mathbb R^{d}$, which is real because $\gamma_\rho \in \mathbb R$ and $\varphi$ is real and even." The hoisted quantifier two sentences earlier (line 618-620) lets $\rho$ run over all distinct zeros of height in $I'$, including off-line ones with $\gamma_\rho \notin \mathbb R$; $u_\rho$ is used only for $\rho \in S_1(\chi)$. Pre-existing in substance; the rewrite put the contradiction next to itself.
Replacement: "For $\rho \in S_1(\chi)$ set $u_\rho := (\widehat\varphi(\gamma_\rho - \tau_k))_{k<d} \in \mathbb R^{d}$; it is real because $\gamma_\rho \in \mathbb R$ for an on-line zero and $\varphi$ is real and even."

**E4. MINOR — lines 635-643.** Quoted: "Also $\tr P_1 = \dots \le s_1(\chi)$. Poisson summation for the Gabor system gives the exact full-grid normalization ... and truncating to $0 \le k < d$ only discards nonnegative terms (each $m_\rho = 1$ here)." The baseline's "because" was cut; the inequality now stands as an assertion followed by two unattached facts.
Replacement: "Also $\tr P_1 = (aL^2)^{-1}\sum_{\rho \in S_1(\chi)}\sum_{0 \le k < d}\widehat\varphi(\gamma_\rho - \tau_k)^2 \le s_1(\chi)$, since Poisson summation for the Gabor system gives the exact full-grid normalization $\sum_{k \in \mathbb Z}\widehat\varphi(\tau - \tau_k)^2 = aL^2$ \cite[Lemma~2.1]{AF26} and truncating to $0 \le k < d$ only discards nonnegative terms (each $m_\rho = 1$ here)."

**E5. MINOR — lines 563-564.** Quoted: "The counting inequality is a proposition in v1, and an inline step of the Theorem~A proof in the released version." Bibliographic bookkeeping inside a proof; the source notes carry the renumbering table. Delete.

**E6. TASTE — lines 561-562, 569, 571-574, 640-641, 676-677, 781, 793-795, 858, 935-937.** The v1/released double citations. A referee expects one citation to the released paper; keep "(v1: ...)" only where the released version lacks the cited form (Step 1's general-$c$ inequality; (4.5) for the operator norm) and confine the rest to the source notes.

**E7. TASTE — lines 571-615 (deferred item U2).** Step 1 re-proves \cite[(3.1)]{AF26} in full for general $c$ when only $c = 2$ is used (line 573-574 says so). Rule 3: cite and use. Replacement: state the $c = 2$ form with the citation and delete lines 583-610 (the equality case and the "not scale-invariant" remark, lines 606-615, can stay as one sentence each). Needs sign-off; not a style-pass decision.

**E8. MINOR — lines 710-721.** Adaptation (a) expounds the functional-equation pairing for $L(s,\chi)$ (standard) and ends "This is the content of Lemma~\ref{lem:blocks}" — the third statement of that content (the lemma, lines 542-545, and here).
Replacement: delete (a); begin the paragraph "Steps~1 and~3 are character-blind. The adaptation sits in Step~2: the constant $aL^2$ and the lattice $\{\tau_k\}$ are archimedean and $\chi$-free, so $\tr P_1 \le s_1(\chi)$ holds with the same constant for every $\chi$, and the inequality, linear in $\tr$ and $\Frob{\cdot}^2$ with $\chi$-independent coefficients, averages termwise over the $q-2$ non-principal characters."

**E9. MINOR — lines 925-930.** Adaptation (b) ("For $\zeta$ the zeros are conjugate-symmetric ... handled by the $\chi \leftrightarrow \bar\chi$ reflection above") repeats Step 4, lines 862-867. Delete (b).

**E10. TASTE — line 537.** Quoted: "The mechanism ported here is not the source paper's." No referent for "mechanism". Delete; begin the paragraph at "That the negative index ...".

**E11. TASTE — line 626.** "Regroup one notch finer." Replacement: "Refine the decomposition."

**E12. TASTE — lines 886-888.** Quoted: "It is nevertheless a hypothesis on the pair $(D_0, T)$ rather than a consequence of the lemma's other data, which is why the statement carries it." Meta-justification of a hypothesis. Delete.

**E13. TASTE — lines 764-765.** Quoted: "Only some $c_\varrho > 0$ enters the theorem's shape." Cryptic. Replacement: "The theorem needs only that some $c_\varrho > 0$ exists; the value $2/3$ enters the thresholds alone."

**E14. TASTE — lines 936-937.** Quoted: "That remark is the source preprint's; version~2 of \cite{AF26} carries a different Remark~7.2 (see the closing notes)." Version control; the source notes carry it. Delete.

**E15. MINOR — lines 919-920.** Quoted: "(Montgomery--Vaughan, \emph{Multiplicative Number Theory I}, Thm.~14.5; Iwaniec--Kowalski Thm.~5.24)" — inline references without bibliography entries; the only citation of the conductor-uniform density bound. Add \cite entries.

**E16. TASTE — lines 529-530 (frozen), 540-541.** "the source paper's Proposition~4.1" with no \cite; "the source paper" is nowhere defined in Section 3. Sanctioned-edit candidate: "\cite[Prop.~4.1]{paper}" in the statement.

**E17. TASTE — lines 663-665, 608-610, 650-653.** Commentary parentheticals ("the charges $3 = 2^2-(2-1)^2$ ... are the eigenvalue form of $(m-1)(m-2) \ge 0$"; "the eigenvalue form of Montgomery's integrality step"; "neither independence of the $\ell_{\gamma_\rho}$ nor any control of the individual pair-block traces is needed"). Survey register; a referee strikes them. None carries a fact the proof uses.

Numerical checks made in this section: $C_\varrho = 2\e^{9/2}/I_b = 25609 \le 2.6\cdot10^4$, $C_\varrho^2 = 6.56\cdot10^8$, $\e^{\e^9} = 10^{3519.1}$, $\e^{\e^2} = 1618 > 1617$, the $F(D)/F(D+1) \le 4\e^{2/3} < 8$ chain, $D_0 \ge 1 \Leftarrow l \ge 16/3$ (needs $\lambda \ge 1/2$, which the proof assumes implicitly), and the Section 1 crossover: at $q = 10^{45.01}$, $\varepsilon_0 = 0.5$, $4D_0/T = 0.05153$ equals the off-diagonal term $0.05153$ with $D_0 = (3\lambda/8)^2(1+\varepsilon_0/4)^2 l^2$ — the Section 1 numbers and Corollary 3.5's $D_0$ are consistent.


## F. Section 4 (lines 1005-1399)

Invariance verdict (Role 1): every hunk of the word diff read against the baseline. Lemmas 4.1-4.3 and their proofs: splits, promoted parentheticals and the item-label repairs only; ledger entry 1 (the deleted tail of Lemma 4.3's first paragraph) is verified element by element against the frozen statement of Lemma 4.3, which carries all of it; the Step 2 positivity/monotonicity sentence keeps "By Stirling" attached to both properties; every "condition A$n$ of Section 1" now points at Appendix E. The 2.4.5 Scope paragraph's "Quantitatively ..." block ($16\pi$, the $10^7/10^{14}$ moduli, the $(\log q)^{-1/2}$ slack) is superseded by the sharpening and its history is in Remark 4.5(iii); the "uniformly in $T \ge 1$" and "what needs the window" content moved into the new statement. The new rate display $2\pi\cdot 4\pi bL(L+2)/(Tl) \le 8\pi^2\lambda(\lambda l+2)/T = 8\pi^2\lambda^2(1+o(1))(\log q)^{-1-\varepsilon_0}$ is arithmetic-correct and identical to the Section 1 display and to condition A8 (line 3506); the Introduction's "$O(L^2)$ (Lemma 4.4)" and the Version 2.4.6 line agree with it.

**Lemma 4.4, the involution proof (lines 1330-1369), read as a referee.** Complete and correct as written: (1) $r_+ + r_- = q$ with $r_\pm \in [1,q-1]$, and $q$ odd (forced by $2 \le X < q/2$) gives exactly one of them below $q/2$; (2) a partner $n \le X < q$ equals $r_+$ or $r_-$, and $\max(r_+,r_-) > q/2 > X$, so at most one partner across both signs, $\min(r_+,r_-)$; (3) symmetry of $mn \equiv \pm1$ plus uniqueness gives the involution $\sigma$ on $M$; (4) $mn \ge q-1$ off $(1,1)$ and $L = \log X < \log(q-1)$ give the weight $\le 4\pi b$, $T$-free; (5) AM-GM and $\sigma$ permuting $M$ give $4\pi b\sum_M a_m^2 \le 4\pi b\sum_{m \le X}\Lambda(m)^2/m \le 4\pi bL(L+2)$ (ordered pairs, an upper bound either way); (6) $L(L+2)/(Tl) = \lambda(\lambda l+2)/T \to 0$ iff $T/\log q \to \infty$. Agrees with audit-242/PHASE2-involution-verdict.md. Two defects at the statement/proof interface (F2, F3) and one verification claim that the sharpening made false (F1).

**F1. SERIOUS — lines 1094-1096 (footnote).** Quoted: "The identities and counting estimates of this section are formalized in Lean; see Appendix~\ref{app:gevrey}, A.5." Appendix A.5 (lines 2186-2192) says \texttt{Lemma44} is the fiber-count route of the versions through 2.4.5 and that of the involution argument only the class lower bound $mn \ge q-1$ is formalized. The footnote was true in 2.4.5; in 2.4.6 it claims the new Lemma 4.4 is formalized. Same defect as A1 in the abstract.
Replacement: "The character-sum identities of Lemma~\ref{lem:chars} and the counting estimates of the 2.4.5 route of Lemma~\ref{lem:offdiag} are formalized in Lean; of the involution bound of Lemma~\ref{lem:offdiag} only the class lower bound $mn \ge q-1$ is. See Appendix~\ref{app:gevrey}, A.5."

**F2. MINOR — lines 1292-1296 (frozen statement) against proof lines 1351-1355 (pre-existing).** The statement asserts the same-sign weight $2\pi bL\cdot 2/\log(mn)$ only for pairs with $m \ne n$, yet the total includes the diagonal $m^2 \equiv \pm1$ and the proof applies that weight to the fixed points of $\sigma$ ("On every pair other than $(1,1)$ ... The same-sign weight is therefore ..."). The justification — the $\chi\chi$-product carries no diagonal restriction — sits in Remark 4.5(i), after the proof. The 2.4.5 case (iv)(a) had the same gap.
Replacement, line 1351-1352: "Its fixed points are the diagonal $m^2 \equiv \pm 1$, to which the same-sign weight applies unchanged, the $\chi\chi$-product carrying no diagonal restriction (Remark~\ref{rem:offdiag}(i))." Sanctioned-edit candidate for the statement: delete ", $m \ne n$," from the same-sign clause (line 1293).

**F3. MINOR — line 1344.** Quoted: "The least positive residues $r_+$ of $\bar m$ and $r_-$ of $-\bar m \pmod q$". $\bar m$ as the inverse modulo $q$ is defined nowhere (Lemma 4.2's proof uses $\bar n$ the same way, also undefined; $\bar\chi$, $\bar\rho$ mean conjugation everywhere else).
Replacement: "The least positive residues $r_+$ of the inverse $\bar m$ of $m$ modulo $q$ and $r_-$ of $-\bar m$ satisfy".

**F4. MINOR — lines 1393-1394.** Quoted: "With $\sum_{m \le X} r(m)^{-1} \le 1 + \log q$ and Cauchy--Schwarz this gives" — $r(m)$ was defined in the deleted 2.4.5 proof and is now undefined.
Replacement: "With $r(m)$ that residue, $\sum_{m \le X} r(m)^{-1} \le 1 + \log q$ and Cauchy--Schwarz give $\ll (\log X)^2(\log q)^{1/2}$."

**F5. MINOR — line 1142.** Quoted: "Prop.~5.3 is applied once per parity class." A bare "Prop. 5.3" in a paper whose propositions are 5.1 and 7.1-7.3; it means v1's Prop. 5.3, whose released form is cited at line 1021. Replacement: "\cite[Prop.~4.2]{AF26} is applied once per parity class."

**F6. MINOR — line 1316.** "Lemma~F" first appears in the main text without saying where it lives. Replacement: "Lemma~F of Appendix~\ref{app:decouple}".

**F7. MINOR — lines 1270-1272 against 1320-1321.** Quoted: "Every use of $b$ is as a factor common to the diagonal main term and to the congruence terms. It cancels in the ratio Lemma~\ref{lem:offdiag} forms against the main term $\asymp Tl$." The Scope paragraph instead uses "with $b \le 1$" and normalizes by $\avg N$, which carries no $b$; the lemma forms no ratio. Two treatments of one constant; the display uses the second.
Replacement: "It enters the congruence bound of Lemma~\ref{lem:offdiag} as a factor $b \le 1$ and the diagonal main term through $g(0) = bL$."

**F8. TASTE — lines 1275-1280.** Quoted: "The $2\pi bL$ written in the displays below exceeds this by the factor $2\pi^2$. The larger constant is admissible because the weight enters every estimate below as an upper bound." A referee asks why a constant $2\pi^2$ too large is carried into A8, the error display and the crossover moduli ($8\pi^2 = 2\pi\cdot4\pi$, and $4\pi b$ descends from this $2\pi bL$). Tightening it is a mathematics change; recorded for the restructure, not for this pass.

**F9. TASTE — lines 1282-1286 and 1306-1328.** "\emph{Remark.}" and "\emph{Scope.}" are plain paragraphs: unnumbered, un-\ref-able, outside the freeze (NOTES-C candidate 3), and the Scope paragraph carries load-bearing content (the two uses of $X < q/2$; the rate display). Promote both to numbered remarks.

**F10. TASTE — lines 1025-1026.** Quoted: "The prime part has no analogue in the source: a single $L$-function admits none." The prime part exists for one $L$-function; its family average is what has no analogue. Replacement: "The family average of the prime part has no analogue in the source, which treats one $L$-function."

**F11. TASTE — lines 1152-1154.** Quoted: "(b) \emph{The prime part} is, per character, a positive power of $q$, and polylogarithmic only after the family average (Step~3)." After the average it is $\avg N\cdot O(q^{-1/2+o(1)})$, far below polylogarithmic. Replacement: "and negligible only after the family average (Step~3)".

**F12. TASTE — lines 1247-1249.** Quoted: "That is a factor $\approx 60$ below the margin $1/\log\log q = 0.217$ of the parameter choice of Theorem~1.1 at the same $q$." Numerics narration; the $C^1$ sentence that follows is the argument. Delete (the $3.7\cdot10^{-3}$ and $3.5\cdot10^{-3}$ figures stay; both recompute: $3.58\cdot10^{-3}$, $3.51\cdot10^{-3}$).

**F13. TASTE — lines 1016-1018, 1050-1052, 1157-1158, 1218-1222, 1253-1262.** Commentary toward the source paper: its $\mathcal E_1, \mathcal E_2$ notation; its $\Pi_X$ density absent because $L(s,\chi)$ is entire; the composite-$q$ Ramanujan-sum aside; the 38-word citation sentence; the source's hypothesis list with the "reader loses nothing" quotation and Remark 5.9's taper factor. A number theorist needs none of it inside proofs; the hypothesis list can be one sentence ("The window of Appendix~\ref{app:gevrey} at $w = 1$ satisfies the hypotheses of \cite[\S7.1]{paper}").

**F14. TASTE — lines 1183-1200 and 1288-1304 (frozen).** Lemma 4.3's statement is one 72-word sentence carrying downstream bookkeeping ("feeding $H(\lambda)$ ... the archimedean square of step (R3)"); Lemma 4.4's statement embeds a proof step in a parenthetical. Sanctioned-edit candidates as in NOTES-C.

**F15. TASTE — lines 1372-1385.** With F2 applied, Remark 4.5(i)'s first three sentences duplicate the proof; (i) reduces to the residue analysis and the bound $4\pi b(\log X)^2/\sqrt{q-1}$.

Checks made in this section: $\ell_1 = l + 2\log 2 - 1$ (integral evaluated); $N_\chi(T,2T) = \frac{T}{2\pi}\ell_1 + O(\log qT)$ from Riemann--von Mangoldt; the identity $m(\lambda_1) - m(\lambda) = \frac{2\log2-1}{L}(1 - \lambda\lambda_1/3)$ (verified algebraically) and its two numerical values; the $q = 5, 17, 41$ examples of $m^2 \equiv -1$; $X \ge q \Leftrightarrow T \ge 2\pi q^{(1-\lambda)/\lambda}$; the sufficiency of $\log q > (2+\varepsilon_0)(\log\log q)^2$ for $X < q/2$.

## Summary

**Counts.** FATAL 0. SERIOUS 4 (A1, B10, C1, F1). MINOR 36 (A2, A3, A4, A8; B2, B3, B4, B5; C2, C3, C4, C5, C6, C7, C8, C11, C12, C15, C17; D1, D2, D3; E1, E2, E3, E4, E5, E8, E9, E15; F2, F3, F4, F5, F6, F7). TASTE 34.

**Mechanical sweeps over lines 1-1399.** Em dashes: none (the only `—` is in a comment line). Blocklist/audit words: "record" ×4 (lines 50, 259, 312, 321; all flagged), "certificate" outside "rank--trace certificate" ×1 (line 510, D1) plus the filename at 260, "deliberately" ×1 (986, harmless). Sentences over 35 words in running prose: abstract 54 w (A4), Section 1 footnote 36 w, Version 2.4.6 line 39 w, line 1218 38 w; the rest are frozen statements (Corollary 1.2 41 w, Lemma 3.1 53 w, Corollary 3.5 44 w, Lemma 4.3 72 w, Lemma 4.4 41 w).

**The three worst.**
1. F1 with A1 — the Lean claims. The Step 3 footnote ("the identities and counting estimates of this section are formalized in Lean") and the abstract ("the finite and combinatorial components are formalized in Lean~4") were true of 2.4.5 and are false of 2.4.6: Appendix A.5 says the Lean file is the 2.4.5 fiber-count route and only $mn \ge q-1$ of the involution argument is formalized. For an AI-assisted paper the verification claims are the first thing a referee checks.
2. C1 — "the table argues $q$-freeness, not a numerical constant" (line 386): Table 3 became Proposition 5.1 and the citation was repointed, but "the table" was not. A dangling reference inside the proof of Corollary 1.2.
3. B10 — the fixed-modulus height requirements (Bauer: $T$ exponential in $q$; Wu: $q \le T^{o(1)}$; Dickinson uniform in $q$) and the disjointness line ($\log q = o(\log T)$ against $\log T = O(\log\log q)$) were deleted from the positioning with no ledger entry and survive nowhere; the Introduction now asserts adjacency without the reason, and the Bauer/Wu citations read as support for a claim they were instances of.
Close behind: E2, the stale "binding admissibility condition at $\varepsilon_0 \ge 1$" that the recomputation did not reach (A7 now binds at every $\varepsilon_0$).

**Would the styled text survive a specialist referee?** The mathematics would: nothing in the range changed an assertion, the involution proof is complete, and the Section 1 numbers agree with Corollary 3.5's $D_0$ and Appendix E to the digits I recomputed. The proofs of Sections 3-4 now read at the Hua--Yang register; a referee would mark them "shorten" (Step 1 of Lemma 3.2 re-proves a cited inequality; the per-character adaptation paragraphs expound standard facts and say Lemma 3.1 three times) but not "rewrite". What would come back is the apparatus: an abstract that overstates the formalization, a Status paragraph, two dated notes and a changelog under "Relation to prior work", repository file names in a footnote, a proportional-taper digression with numerics in the setup section, the v1/released double citations and "the source paper's Proposition 4.1" with no \cite, three "nothing here has been refereed", and the undefined labels ((R3), Lemma F, $\bar m$, $\theta_0$, "Theorem E") met before their definitions. With the four SERIOUS items and the MINOR reference repairs made, the paper would get past the front matter; the TASTE items are the difference between "acceptable" and "at home on a page of Alpöge--Furman".
