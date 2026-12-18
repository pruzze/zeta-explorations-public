# REFEREE-R3 — hostile reading of the appendices of 2.4.6 (Appendices A–E)

Reader: hostile referee, two roles (invariance of prose-borne mathematics against the 2.4.5 baseline; the terse specialist of the style contract). Range: `latex/family-theorem.tex` lines 2119–3644 (`\appendix` to the line before `\section*{Code, data and provenance}`). Baseline: `scratchpad/ft-245.tex` lines 2428–3747 (Appendices A–D) and lines 329–561 (the §1 admissibility material that became Appendix E). Method: per-appendix word diffs (`git diff --no-index --word-diff=plain`) in `scratchpad/ref3/diff{A,B,C,D,E}.txt`, every changed sentence read; every cross-reference that a changed sentence invokes checked against the manuscript (Lemma 4.4's new proof, Proposition 7.3's parts, the Scope paragraph, the source notes, AF26 (2.7)); every number in Appendix E checked against Tables 1–2, `V246-changes.md` and `PHASE3-constants.md`. Register calibrated on the first pages of Hua–Yang 2608.16034v2 and Alpöge–Furman 2608.13637v2.

Line numbers refer to `latex/family-theorem.tex` (2.4.6-draft, 3764 lines). Severity: FATAL / SERIOUS / MINOR / TASTE as briefed. Each entry: quote, defect, replacement text ready to paste.

Verdict on the mechanical side first: the diffs confirm what the coordinator states — displays, statements, tables and constants are byte-identical to 2.4.5 except the listed sharpening (A8, Table 2, D.7, the A5 row of Table 1, the Lemma 4.4 row of Table 3, `c_varrho -> C_2`, `ell -> log q`). Nothing below concerns those. Everything below is running prose.

---

## Appendix A — The Gevrey constants (lines 2120–2207)

**Role 1 (invariance).** Every changed sentence read against the baseline. No hypothesis, quantifier, scope word or cross-reference changed meaning. Specifically verified:
- The two Lean footnotes of A.1 and the `(Lean: gevrey_optimize, …)` parenthetical of A.3 are gone from the body and all four identifiers reappear in A.5 (`pow_mul_exp_neg_le`, `cauchy_envelope_bound`, `pow_self_le_exp_mul_factorial`, `gevrey_optimize`). The mathematics they wrapped — the full chain for all $t>0$, $k\ge1$; the choice $k=\lfloor\sqrt x/3\rfloor+1$; the $k=0$ case covering $w|r|<1$ — is retained verbatim in A.1 and A.3.
- "The certified Lean statement is the full chain …" became "The full chain … holds for all $t>0$ and all $k\ge1$" — same assertion, the certification claim now carried by A.5 ("`CauchyEnvelope` carries the scalar chain of A.1–A.2").
- A.5's rewrite of the `Lemma44` entry (the coordinator's, per V246-changes) is consistent with Remark 4.5(iii) ("That route is the one formalized in Lean") and with the new Table 3 row. `HeightAxis.w1_minus_lower` exists in `lean/ZetaGap/ZetaGap/HeightAxis.lean`. `FamilyInputs … behind Proposition 5.1` matches the Table 3 → Proposition 5.1 move. The `H`-endgame → "the $\lambda\to1^-$ arithmetic for $H$" restatement matches the docstring of `Hfun_endgame` (`FamilyTheorem.lean:73`).
- The A.3 fit numbers ($2.88 - 1.53\sqrt\beta$, $R^2 = 0.9999$, factor $\approx 2.3$) are the baseline's and agree with PHASE3-constants M5's recomputation.

No FATAL or SERIOUS finding in Appendix A.

### A-1 [MINOR] line 2120 — audit-log parenthetical in a section title
- Quoted: `\section{The Gevrey constants (from repository Appendix A)}`
- Defect: "from repository Appendix A" is provenance bookkeeping in a title; a referee reads it as an admission that the text is pasted from somewhere else. The provenance belongs in the closing "Code, data and provenance" note, where it already is.
- Replace with: `\section{The Gevrey constants}`

### A-2 [MINOR] lines 2157–2161 — undefined symbol $\beta$ and computation narration
- Quoted: "Measured on $20 \le \beta \le 400$, above the double-precision floor, the decay is $\e^{2.88 - 1.53\sqrt\beta}$ with $R^2 = 0.9999$; the rigorous $2/3$ is conservative by a factor $\approx 2.3$ in the exponent."
- Defect: $\beta$ is not defined anywhere in Appendix A (the variables of A.3 are $r$, $w|r|$, $x$); the only $\beta$'s in the paper are a zero's real part and the Part II strip bound. "Above the double-precision floor" narrates how the fit window was chosen, which no reader needs. It is also not said which function's decay was measured (PHASE3 M5: the ramp transform $\int_0^1\varrho_B'(y)\e^{-i\beta y}dy$). Baseline had the same defect; a referee will still ask.
- Replace with (author to confirm the measured object): "Numerically, $|\int_0^1\varrho_B'(y)\e^{-i\beta y}\,dy|$ fits $\e^{2.88 - 1.53\sqrt\beta}$ on $20 \le \beta \le 400$ ($R^2 = 0.9999$), so the exponent $2/3$ is conservative by a factor of about $2.3$."
- If the measured object cannot be pinned down tonight: strike the sentence. Nothing depends on it.

### A-3 [MINOR] lines 2188–2189 — version history inside the Lean map
- Quoted: "\texttt{Lemma44} is the fiber-count route of Remark~\ref{rem:offdiag}(iii), which was the proof of Lemma~\ref{lem:offdiag} in the versions through 2.4.5;"
- Defect: "in the versions through 2.4.5" is version-control narration in a mapping paragraph (the article's version log is Section 2, where the same fact is stated). More important for a referee: A.5 never says that the involution proof now printed for Lemma 4.4 is *not* formalized beyond the class lower bound; the reader has to infer it from what is listed. The Lean-inventory sentence should say what is and is not covered.
- Replace with: "\texttt{Lemma44} is the fiber-count route of Remark~\ref{rem:offdiag}(iii); \texttt{lemma44\_total} collects its crude form and \texttt{lemma44\_total\_sharp} its sharp form. Of the involution argument that now proves Lemma~\ref{lem:offdiag}, only the class lower bound $mn \ge q-1$ is formalized, as \texttt{HeightAxis.w1\_minus\_lower}."
  (and delete the now-duplicated sentence "The class lower bound $mn \ge q - 1$ of the involution argument is \texttt{HeightAxis.w1\_minus\_lower}." at lines 2193–2195).

### A-4 [MINOR] line 2172 — "the source development" is not a defined referent
- Quoted: "against the Mathlib revision of the source development."
- Defect: "the source" is the source *paper* throughout the article; "the source development" (baseline: "the source campaign's development") means AF26's Lean development, which a reader cannot know from this sentence.
- Replace with: "against the Mathlib revision used by the Lean formalization accompanying \cite{AF26}."

### A-5 [TASTE] lines 2135–2138 — a repository script named in a proof paragraph
- Quoted: "The exact $P_k$-recursion (script \texttt{gevrey\_constants.py}) shows that the final bound holds with margin $\ge 16\times$ for $k \le 16$."
- Defect: a numerical margin nobody consumes, with a filename in the body of A.1. The audit-log rule puts filenames in the verification appendix; A.5 is that place, and the closing provenance note already covers the scripts.
- Replace with: strike the sentence. (If kept: "The final bound is not sharp; the exact $P_k$-recursion gives a margin of at least $16$ for $k \le 16$.")

### A-6 [TASTE] line 2139 — the value of $I_b$ restated
- Quoted: "Here $\varrho_B'(x) = I_b^{-1}h(x)h(1-x)$ with $I_b = 7.0299\cdot 10^{-3}$."
- Defect: $I_b$ and its value are defined at line 196–198 (Section 1). Rule 2: say it once.
- Replace with: "Here $\varrho_B'(x) = I_b^{-1}h(x)h(1-x)$."

### A-7 [TASTE] lines 2168–2207 — A.5 is a paragraph, not the table the round-2 amendment prescribes
- Quoted: "The files map to this article as follows. \texttt{CauchyEnvelope} carries …" (the whole second paragraph of A.5)
- Defect: the style contract asks for "a compact appendix TABLE mapping mathematical claims to Lean declarations". The paragraph is well formed but a referee scanning for "which claims are formalized" cannot read it at a glance. Already queued as a sanctioned edit in NOTES-F; recorded here so it is not lost.
- Replace with: a two-column `tabular` (claim | Lean module and declarations), same content, for the restructured paper. Not a tonight item.

**Appendix A verdict.** Mathematics intact. Two undefined-referent defects (A-2, A-4) and one missing scope statement (A-3) are what a referee would return; the rest is polish.

---

## Appendix B — The freestanding family second moment (lines 2208–2850)

**Role 1 (invariance).** All 62 sentence splits, the 11 unwrapped dash pairs and the 14 promoted parentheticals read against the baseline. Verified in particular:
- The B.6 parenthetical "($\mathcal E_1$ is taken on $I \times I$ … must be matched.)" survives as four sentences (lines 2500–2508) with every fact: region $I\times I$ matched to the lattice span; divergence over $\mathbb R^2$ with its reason ($K_\infty = L\Phi$, $\int\Phi^2 = 2\pi bL>0$, $\nu \asymp \log(q|\tau|)$); the $I'\times I'$ counterfactual with omitted lattice points at distance zero; the conclusion.
- Input (b) of Lemma 5.4 moved from the tail of the $\psi$ discussion to the head of the two-input sentence (lines 2508–2510); both consumers downstream still resolve ("For (a) take", "The substitution replaces (b) by").
- "(For orientation only: …)" in Step 4: the scope fact is carried by the preceding "simply dropped, with no estimate required"; the $O(X\log^2X/q)$ estimate, the $o(1)$ at the parameter choice and the asymptotic-equality remark are intact (lines 2369–2373).
- "as opposed to merely $X<q$" → "not merely $X<q$"; "the sufficient condition displayed above" → "above" (it is inline); "(recall $K_\infty = L\Phi$)" → "since $K_\infty = L\Phi$"; "$\bar B$ lives on the same scale" → "is on"; all equivalent.
- The Montgomery–Vaughan sentence (lines 2757–2770) was reordered (import form first, origin second, application third); the citation now supports exactly the same claims: Lemma 5.2 = \cite[Lemma 2.2]{AF26} with constant $3\pi/2$, MV 1974 Thm 2 for the Hermitian case, $\delta_n^{-1} \le 2n$ from (5.3) = \cite[(2.12)]{AF26}.
- `item (G3)(b)` → `Proposition~\ref{prop:G3}(b)`: Proposition 7.3's statement has parts (a)–(c) and (b) is the archimedean remainder with $0.02981\tau^{-2}$ (line 1794); Step 6 consumes only $\le \tau^{-2}$. Consistent. `(G1)`/`(G2)` → Propositions 7.1/7.2 likewise.
- "the scope discussion of Lemma 4.4" (line 2438) resolves: the `\emph{Scope.}` paragraph after Lemma 4.4 (line 1306) states $\log q > (2+\varepsilon_0)(\log\log q)^2$ and cites B.4 back.
- The `c_varrho -> C_2` renaming inside the B.6 displays is the coordinator's listed change; the inline `C_2 := \|(\varphi^2)''\|_1` matches D.1(v) and line 1685.

One cross-reference invoked by an (unchanged) proof step no longer exists; that is the one SERIOUS item.

### B-1 [SERIOUS] lines 2391–2393 — a proof step invokes a case that the sharpened Lemma 4.4 no longer has
- Quoted: "Its class $mn \equiv 1 \pmod q$ is non-empty for $X^2 > q$, which holds, and its treatment is precisely case~(iv) inside Lemma~\ref{lem:offdiag}'s proof. That is the dependence Lemma~F removes."
- Defect: the 2.4.6 proof of Lemma 4.4 is the involution argument; it has two unnamed paragraphs ("The opposite-sign classes are empty", "The same-sign classes, $mn \equiv \pm1$") and no case (iv). `grep 'case~(iv)'` finds this line and nothing else in the file; the coordinator updated Table 1's A5 row and Table 3's row for the same reason but missed this sentence. As printed, the reader is sent to a nonexistent case; a referee who checks will conclude the appendix was not re-read after the lemma changed.
- Replace with: "Its class $mn \equiv 1 \pmod q$ is non-empty for $X^2 > q$, which holds, and its treatment is the same-sign involution argument in the proof of Lemma~\ref{lem:offdiag}. That is the dependence Lemma~F removes."

### B-2 [MINOR] line 2211 — run-in heading kept in B, deleted in C
- Quoted: "\emph{Purpose.} Step (R2) of Section~\ref{sec:reduction} needs the majorant …"
- Defect: meta-heading; unit G struck the identical "\emph{Purpose.}" from Appendix C (NOTES-G C1), unit F left it here. Inconsistent and unnecessary.
- Replace with: "Step (R2) of Section~\ref{sec:reduction} needs the majorant …"

### B-3 [MINOR] line 2472 — blocklist word
- Quoted: "the acyclicity of the resulting dependency graph is recorded in Section~\ref{sec:reduction}."
- Defect: "record" is on the audit-log blocklist; "recorded" also suggests a log rather than a proof.
- Replace with: "the acyclicity of the resulting dependency graph is established in Section~\ref{sec:reduction}."

### B-4 [MINOR] line 2611 — ambiguous proposition number
- Quoted: "This uses Prop.~5.5's method with $W_{\mathrm{arch}} = (l^2/4\pi^2)(1+O(1/l))$ on $I \times I$"
- Defect: the article now has its own numbered Proposition 5.1 and Propositions 7.1–7.3; a bare "Prop. 5.5" no longer signals the source's numbering (elsewhere the text says "the source's Prop.~5.6", "the source's Prop.~5.7").
- Replace with: "This uses the method of the source's Prop.~5.5 (\cite[Prop.~5.3]{AF26}) with $W_{\mathrm{arch}} = (l^2/4\pi^2)(1+O(1/l))$ on $I \times I$"

### B-5 [MINOR] lines 2517–2518 — the renaming sentence points at a paragraph that never names $c_\varrho$; the remark is made three times
- Quoted: "The constant $C_2$ is the source's $c_\varrho$, renamed here to keep it apart from the Gevrey exponent of A.3."
- Defect: A.3 writes the exponent as $2/3$ and never uses the symbol $c_\varrho$; the symbol $c_\varrho = 2/3$ is introduced in Lemma~\ref{lem:gevrey} (line 776). The same notational note also stands at line 1685 (Section 7, first use) and line 3097 (D.1(v)). Rule 2: one home.
- Replace with (here): "The constant $C_2$ is the source's $c_\varrho$, renamed to keep it apart from the Gevrey exponent $c_\varrho = 2/3$ of Lemma~\ref{lem:gevrey}." — and strike the clause "where $C_2 = \lVert(\varphi^2)''\rVert_1$ is the source's $c_\varrho$" at lines 3096–3097, keeping "The second constant is the $C_2 \le 31.3$ of the B.6 envelope $\psi = \min\{L, 2/|r|, C_2/(wr^2)\}$. It moves by $4\%$, …". (Line 1685 keeps the definition at first use.)

### B-6 [MINOR] line 2665 — audit-log word
- Quoted: "reproduces the source's (5.10) (\cite[(5.12)]{AF26}, byte-identical) with the coefficients inserted."
- Defect: "byte-identical" is version-control vocabulary (the coordinator struck it from the source notes; it survives here and at line 3694).
- Replace with: "reproduces the source's (5.10), identical to \cite[(5.12)]{AF26}, with the coefficients inserted."

### B-7 [MINOR] lines 2694 and 2700 — $D$ versus $D_0$ for the same term; $D_0$ is the paper's shell parameter
- Quoted: line 2694 "the $D + O_1 + O_2$ split of (5.10)"; line 2700 "In its Prop.-5.6 evaluation $D_0 + O_1 + O_2$ the diagonal $D_0$ is merged into Lemma~\ref{lem:diag}'s exact coefficient"
- Defect: the same diagonal is called $D$ and $D_0$ six lines apart, and $D_0$ is, everywhere else in this paper, the buffer parameter of condition A6 ($4D_0/T$). Pre-existing, but a referee will stumble.
- Replace with (line 2700): "In its Prop.-5.6 evaluation $D + O_1 + O_2$ the diagonal $D$ is merged into Lemma~\ref{lem:diag}'s exact coefficient, and $O_1, O_2$ are carried here."

### B-8 [MINOR] line 2816 — blocklist word
- Quoted: "This is the same super-polylogarithmic decay as the other $q$-power terms in the audit of Section~\ref{sec:assembly}."
- Replace with: "This is the same super-polylogarithmic decay as the other $q$-power terms in Section~\ref{sec:assembly}."

### B-9 [MINOR] lines 2838–2840 — dangling "bibliography note", version-control phrasing
- Quoted: "The four-bound v1 form of that proposition is the import, per the bibliography note, and the merged released statement (\cite[Prop.~5.5]{AF26}) is not consumed."
- Defect: there is no "bibliography note"; the material is in the unnumbered, unlabelled `\section*{Notes on the two primary sources}` (line 3659), which describes Prop. 5.7's four bounds. "Released statement" is release-management language.
- Replace with: "The import is the four separate bounds of \cite[Prop.~5.7]{paper}, not the single merged bound of \cite[Prop.~5.5]{AF26}; see the notes on the sources at the end."

### B-10 [MINOR, global] lines 2761–2764 (and Appendix C, lines 2926–2934, 2969–2973) — bibliographic data inline instead of in the bibliography
- Quoted: "Its origin is Montgomery--Vaughan, \emph{Hilbert's inequality}, J. London Math. Soc. (2) 8 (1974), Theorem~2, … see also Montgomery, \emph{Ten Lectures}, Ch.~7."
- Defect: a journal will return inline journal references; Gallagher 1967, Montgomery BAMS 1978, Montgomery–Vaughan Mathematika 1973, Iwaniec–Kowalski, Montgomery *Topics* and *Ten Lectures* have no `\bibitem`. Pre-existing.
- Replace with: add the six entries to the bibliography and cite by key ("\cite[Thm.~2]{MV74}", etc.). Not a tonight item unless the bibliography is being touched anyway.

### B-11 [TASTE] lines 2300–2309 — four defensive sentences about circularity
- Quoted: "That lemma is \S\ref{sec:prime}'s most elementary component, its proof pure finite group theory. It consumes nothing downstream of itself, in particular nothing from \textup{(R2)}, \textup{(R5)} or Lemma~\ref{lem:offdiag}, so no circularity is introduced. B.1 also borrows the \emph{definitions} of $P_{X,\chi}$ and $\nu_{X,\chi}$ from Lemma~\ref{lem:trace}; definitions carry no proof content."
- Defect: this reads as a reply to a reviewer, not as mathematics; "definitions carry no proof content" would not appear on a Hua–Yang page.
- Replace with: "Lemma~\ref{lem:chars} depends on nothing downstream of itself, so no circularity arises; B.1 uses only the definitions of $P_{X,\chi}$ and $\nu_{X,\chi}$ from Lemma~\ref{lem:trace}."

### B-12 [TASTE] lines 2439–2448 — the A5 numerics are stated here and again in Appendix E
- Quoted: "The dependence on $\varepsilon_0$ is quantitative. The sharp criterion $\lambda l < \log q - \log 2$ itself holds for all $\log q \ge 3$ at $\varepsilon_0 \in \{0.1, 1.0\}$, but fails on the band $\log q \in [7.06, 32.18]$ at $\varepsilon_0 = 2$. The referent is the sharp criterion, not the strictly more demanding sufficient condition above, and the band endpoints are the largest computed roots. More generally the sharp criterion holds for every $q \ge \e^3$ precisely when $\varepsilon_0 < 1.50981$, the exact root being $\varepsilon_0^* = 1.509810\ldots$."
- Defect: the same two facts (the root $1.50981$; the band, as $10^{13.98}$) are Appendix E's A5 sentence (lines 3515–3518). "The referent is …" and "The dependence … is quantitative" are audit commentary. Rule 2.
- Replace with: "The sharp criterion $\lambda l < \log q - \log 2$ holds for every $q \ge \e^3$ exactly when $\varepsilon_0 < 1.509810\ldots$; at $\varepsilon_0 = 2$ it fails for $\log q \in [7.06, 32.18]$ (Appendix~\ref{app:adm})."

### B-13 [TASTE] lines 2466–2469 — process language
- Quoted: "A revision wanting the sharp off-diagonal kernel, as (R1) does, is not served by it: there the $mn \equiv \pm 1$ classes return. The sharp-kernel accounting of (R1)'s $-(q-2)^{-1}$-weighted full sums is B.7."
- Replace with: "For the sharp off-diagonal kernel that (R1) needs, the $mn \equiv \pm 1$ classes return; that accounting is B.7."

### B-14 [TASTE] line 2832 — meta-sentence
- Quoted: "Three points remain."
- Replace with: strike; begin the paragraph at "(1) The $\mu_\kappa \times P$ cross terms …".

### B-15 [TASTE] lines 2716–2722, 2770 — $\psi$ is the envelope in B.6 and Chebyshev's function in B.7
- Quoted: "partial summation from $\psi(x) < 1.03883\,x$ for all $x > 0$" (B.7) against "$\psi(r) := \min\{\ldots\}$" (B.6).
- Defect: two meanings of $\psi$ in consecutive subsections. Chebyshev's $\psi$ is standard; the envelope is the source's notation. A referee will note it.
- Replace with: no local fix without touching a display; note for the restructure (rename the envelope $\Psi$ or the Chebyshev function $\psi_{\mathrm{Ch}}$ throughout B.7).

**Appendix B verdict.** One genuine regression relative to the baseline's proof structure (B-1), caused by the sharpening rather than by the prose pass, but sitting in a proof step. Everything else is polish and cross-reference hygiene; the prose pass itself lost nothing.

---

*(Appendix C follows Appendices D and E below; it was finished last because its one substantive finding needed the Section 9 use site.)*

## Appendix D — The Montgomery–Taylor variant (lines 3003–3448)

**Role 1 (invariance).** Every changed sentence read. Verified:
- The three deleted duplicates (NOTES-G A3, C5, C6) have homes: the AF26 Theorem A constants are the frozen Status line of theoremMT (line 3300–3301) and D.5; "they remain this article's primary claim" is carried by "nothing below is used anywhere else in the paper"; the roadmap half is gone without loss.
- "The source's minimal hypothesis list for its \S\S4–5 is its \S7.1, quoted in the proof of Lemma 4.2" was pulled out of an em-dash aside into its own sentence (lines 3051–3052); the claim "satisfies that list with explicit constants" still binds to it.
- The D.8 item became the footnote at line 3262; its two facts (the closed forms; the $10^{-15}$ agreement) survive there, and the Remark's struck parentheticals (the minimisation's derivation, the parity-block verification, the cotangent-identity evaluation, `window-hunt.md` §6 for the rate constant) are all in the same footnote.
- `(G3)` → Proposition 7.3 in D.1(iv) and the Status line; `(G1)–(G3) closure records` → "Propositions 7.1–7.3" in the Status line; Table 3's Lemma 4.4 row updated to the involution bound; all consistent with V246-changes.
- The coordinator's D.7 rewrite checked numerically: $\Delta\log_{10}q_0 \approx 0.43/\varepsilon_0$ against the printed shifts $0.85$, $0.43$, $0.21$; $10^{362.17}$ rounds up to $10^{363}$; $0.0180884/0.0058341 = 3.1005$ is now the correct rounding (PHASE3 M6 fixed; exact $3.100498$); "A8 binds nowhere" agrees with Appendix E's roots $10^{15.10}, 10^{7.42}, 10^{4.66}$; "the variant's thresholds are those of A7 above" is right.
- AF26 (2.7) checked in the PDF: the source's cutoff is indeed a $C^\infty$ function it calls $\chi$ — which is what makes D-1 below a defect and not a typo.

No FATAL or SERIOUS finding in Appendix D.

### D-1 [MINOR] lines 3046–3049 — $\chi$ is a cutoff and a character in one sentence
- Quoted: "Only its cutoff is a generic $C^\infty$ $\chi$, adequate for its fixed $\chi$; the family needs the quantified Gevrey decay, which is why the ramp here stays $\varrho_B$."
- Defect: the first $\chi$ is the source's cutoff function (AF26 (2.7): "Fix $\chi \in C^\infty(\mathbb R)$ nondecreasing …"), the second is the fixed Dirichlet character of the source's Theorem B. In this paper $\chi$ is a character on every other line. It is a pun a referee will mark, and a reader who does not open AF26 cannot decode it. Decision: defect, fix it.
- Replace with: "Only its cutoff is a generic $C^\infty$ function (the $\chi$ of \cite[(2.7)]{AF26}), which suffices for one fixed character; the family needs the quantified Gevrey decay, which is why the ramp here stays $\varrho_B$."

### D-2 [MINOR] line 3271 — a false scale comparison, and "Both" for three items
- Quoted: "Both are $O(1/\log q)$, two log-levels below the theorem's stated $O(1/\log\log q)$ and hence invisible at its precision."
- Defect: $1/\log q$ is one logarithm below $1/\log\log q$, not two; and the preceding sentence lists three expansions ($\lambda=1$, $\lambda=0.9$, flat). Pre-existing in 2.4.5.
- Replace with: "All three are $O(1/\log q)$, a full logarithm below the theorem's $O(1/\log\log q)$, and hence invisible at its precision."

### D-3 [MINOR] lines 3262–3270 — the new footnote is ungrammatical and overloaded
- Quoted: "Numerical verification of this appendix, in the repository. All its constants are evaluated in closed form by \texttt{mt\_window\_\allowbreak constants.py}, with its log and extending \texttt{gevrey-window-functional.md}; each closed form agrees with independent quadrature to $10^{-15}$. The minimisation of the remark below, its symbolic verification over all parity blocks, and an independent cotangent-identity evaluation of the constant are in \texttt{window-hunt.md} (\S6 for the rate constant $0.704570$) and \texttt{window-hunt-verification.md}."
- Defect: the first sentence has no verb; "with its log and extending …" attaches to nothing; the second sentence is 50 words with four filenames; "parity blocks" is unexplained in a window-minimisation context. The skill's ceiling is a terse footnote.
- Replace with: "\footnote{Every constant of this appendix is evaluated in closed form by \texttt{mt\_window\_constants.py} in the repository and agrees with independent quadrature to $10^{-15}$; the minimisation of the remark below and the rate constant $0.704570$ are derived and independently checked in \texttt{window-hunt.md} and \texttt{window-hunt-verification.md}.}"

### D-4 [MINOR] line 3355 (Table 3, frozen) — blocklist phrase in a row label
- Quoted: "Proposition~\ref{prop:G2} and Proposition~\ref{prop:G3} closure records & the two inner integrals are …"
- Defect: "closure records" is audit-log vocabulary; it survived because the table is frozen. Queued in NOTES-G as a sanctioned edit; a referee sees it now.
- Replace with: "Propositions~\ref{prop:G2} and~\ref{prop:G3} & the two inner integrals are …"

### D-5 [MINOR] line 3317 — a numerical claim whose problem is not stated
- Quoted: "At finite $L$, optimising the plateau at fixed ramp gains only $O(1/L^2)$, numerically $\approx 0.08/L^2$, and the $O(1/L)$ convergence rate constant $0.704570$ is not improvable by any profile change."
- Defect: the constrained variational problem behind "$\approx 0.08/L^2$" (what is held fixed on the ramp, over which class the plateau varies) is stated only in the repository (PHASE3-constants: NOT RECOMPUTABLE, setup underdetermined in the tex). A number a referee cannot reproduce from the paper should not be printed.
- Replace with: "At finite $L$, optimising the plateau at fixed ramp gains only $O(1/L^2)$, and the $O(1/L)$ convergence rate constant $0.704570$ is not improvable by any profile change."

### D-6 [TASTE] line 3006 — defensive opener
- Quoted: "This appendix is a \emph{variant}, not a correction."
- Replace with: strike; begin "Theorem~1.1 and its constants $2/3$ and $5/6$ are proved for the Gevrey flat-top of Section~\ref{sec:setup} and stand unchanged; nothing below is used anywhere else in the paper."

### D-7 [TASTE] line 3184 — odd English
- Quoted: "\emph{(c) The hypothesis $w = 1$ is used, and cannot be dropped upward.}"
- Replace with: "\emph{(c) The hypothesis $w = 1$ does not extend to $w > 1$.}"

### D-8 [TASTE] line 3412 — "declared"
- Quoted: "so the interval $[1-2w/L, 1]$ declared for $b$ is simply replaced by this value."
- Replace with: "so the interval $[1-2w/L, 1]$ of $b$ is simply replaced by this value."

### D-9 [TASTE] lines 3224, 3244 — "v1's (7.1)/(7.3)", "v1's (7.4)" without the citation the convention uses elsewhere
- Quoted: "This shape is v1's (7.1)/(7.3), the $\lambda$-parametrised ancestor of \cite[(5.13)]{AF26}."; "which is v1's (7.4)."
- Defect: everywhere else "v1" comes with "\cite[…]{paper}" (lines 561, 569, 640, 677, 781, …); here it is bare.
- Replace with: "This shape is \cite[(7.1), (7.3)]{paper}, the $\lambda$-parametrised ancestor of \cite[(5.13)]{AF26}." and "which is \cite[(7.4)]{paper}."

### D-10 [TASTE] lines 3445–3447 — the "since" is not the reason
- Quoted: "Since A8 binds at no $\varepsilon_0$ (Appendix~\ref{app:adm}, Table~2), the larger budget changes no threshold; the variant's thresholds are those of A7 above."
- Defect: below $q = 10^{9.65}$ the variant's budget is the *smaller* one, so the ε₀ = 2 root of A8 ($10^{4.66}$) can move up under the variant; the conclusion holds because A8's roots sit some 60–350 orders of magnitude below A7's, not because A8 "binds nowhere" in the flat case. The statement is true; the argument as written is not the one that proves it.
- Replace with: "A8's roots ($10^{15.10}$, $10^{7.42}$, $10^{4.66}$; Appendix~\ref{app:adm}) lie far below A7's under either budget, so the variant's thresholds are those of A7 above."

### D-11 [TASTE] lines 3096–3099 — third statement of the $C_2$/$c_\varrho$ note (see B-5).

**Appendix D verdict.** Mathematics intact, the new D.7 numbers right. D-1 is the one item a referee would write in the margin; D-2 is a pre-existing false sentence with a one-word fix; the footnote (D-3) needs to be rewritten before anyone reads it.

---

## Appendix E — Admissibility conditions and thresholds (lines 3449–3644)

**Role 1 (invariance and numerics).** Diffed against the baseline's §1 admissibility material (ft-245 lines 329–561). Every number checked:
- A1–A4 for $q \ge 10^4$; A5: $q \ge \e^3$ when $\varepsilon_0 < 1.50981$, $q > 10^{13.98}$ at $\varepsilon_0 = 2$ (= $\e^{32.18}$, B.4's band), $\log q > 3.37$ (PHASE3 M1 fixed); A6: $9/64 = 0.1407$, $D_0/T \le 0.035$ — all as in the baseline.
- Table 2: A7 at every $\varepsilon_0$; $10^{362}$ ($10^{361.32}$), $10^{170}$ ($10^{169.45}$), $10^{78}$ ($10^{77.14}$) — V246-changes.
- A8 roots $10^{15.10}$, $10^{7.42}$, $10^{4.66}$ — V246-changes; "binds nowhere" consistent.
- Corollary thresholds $10^{362}, 10^{170}, 10^{78}$; squares $10^{723}, 10^{339}, 10^{155}$ from $10^{722.64}$ ($= 2 \times 361.32$), $10^{338.89}$, $10^{154.27}$ — consistent.
- $H \ge 0.5$: $\log\log q \ge 5.37$, $q \ge 10^{93.53}$ (PHASE3 M2 fixed); $H \ge 0.6044$: $12.15$, $10^{81905}$, exact $81904.13$; $H \ge 2/3 - 0.01$: $68.16$, $10^{10^{29.24}}$, $1.7276\cdot10^{29} = 10^{29.238}$; $5/6$ variant vacuous for $\lambda \le 0.3467$ — baseline values, PHASE3 MATCH.
- The crossovers $10^{19.53}$, $10^{6.18}$, none; $10^{45.01}$, $10^{35.18}$, $10^{22.18}$ are **not in Appendix E**: they are in Section 1's error paragraph (lines 340–344), consistent with V246-changes. This relocation is what breaks two cross-references below (E-2, E-3).
- The deleted 8π → 16π correction history is (c) process; its surviving fact (the move of $q_0(0.5)$) is Section 2's Version 2.4.6 line (line 516).
- The A5 sentence: "Both roots lie below the A7 thresholds of Table~2, so A5 never binds." True at each tabulated $\varepsilon_0$ ($\e^3$, $10^{13.98}$, $\e^{3.37}$ against $10^{362}, 10^{170}, 10^{78}$) and sufficient for those; see E-6 for the quantifier.
- The T-range paragraph: the quantifier rewrite "for every fixed $\varepsilon > 0$ and every constant $A \ge 2+\varepsilon$" → "Fix $\varepsilon > 0$ and a constant $A \ge 2+\varepsilon$. The conclusion … then holds … uniformly over every choice" preserves the universal quantification. The A5 criterion $\log T < l/\log\log q + \log\pi$ re-derived: correct.

### E-1 [SERIOUS] lines 3616–3618 — a false description of Lemma 4.4's hypothesis
- Quoted: "Lemma~\ref{lem:offdiag} is already stated with exactly the lower-range hypothesis $T \ge (\log q)^{2+\varepsilon}$, and its counting is uniform in $T \ge 1$."
- Defect: the 2.4.6 statement of Lemma 4.4 (lines 1288–1304) reads "Let $q$ be prime and $2 \le X < q/2$ … together contribute at most $4\pi b\,L(L+2)$, uniformly in $T \ge 1$, which is $o(Tl)$ as soon as $T/\log q \to \infty$." It carries no hypothesis $T \ge (\log q)^{2+\varepsilon}$; that was the 2.4.5 lemma. The T-range conclusion survives (the new lemma is stronger), but the sentence asserts something about a lemma's statement that is not so — the first thing a referee checking the T-range claim will open.
- Replace with: "Lemma~\ref{lem:offdiag} is stated uniformly in $T \ge 1$, and its bound is $o(Tl)$ as soon as $T/\log q \to \infty$, which covers the whole range."

### E-2 [MINOR] lines 3545–3547 — "below" now points at Section 1
- Quoted: "the quoted thresholds round them \emph{up}, and the crossover moduli below are quoted under the same convention."
- Defect: when this sentence lived in §1 the crossover moduli followed it; in Appendix E nothing below is a crossover modulus (they are at lines 340–344 of Section 1).
- Replace with: "the quoted thresholds round them \emph{up}, and the crossover moduli of Section~\ref{sec:setup} are quoted under the same convention."

### E-3 [MINOR] line 3571 — "the errors above" now points at nothing
- Quoted: "The proportion it delivers at a given $q$ is $H(\lambda(q))$ less the errors above, not $2/3$,"
- Defect: same relocation; the explicit error display is in Section 1. In Appendix E "above" is Table 1 and Table 2, which are not errors.
- Replace with: "The proportion it delivers at a given $q$ is $H(\lambda(q))$ less the explicit errors of Section~\ref{sec:setup}, not $2/3$,"

### E-4 [MINOR] line 3456 — "as defined above" across an appendix boundary
- Quoted: "and $l$, $\lambda$, $L$, $X$, $T$, $D_0$, $d$ are as defined above."
- Replace with: "and $l$, $\lambda$, $L$, $X$, $T$, $D_0$, $d$ are as in Section~\ref{sec:setup}."

### E-5 [MINOR] lines 3640–3642 — "divides A8's terms by $c$" is not exact
- Quoted: "replacing $T$ by $cT$ enters A7 only through $l \to l + \log c$ and divides A8's terms by $c$."
- Defect: A8's fourth term $4q^{-1/2}$ is $T$-free, and the terms carrying $l$ (the off-diagonal term, $4l/T$, $D_0$) also see $l \to l + \log c$. The coordinator's rewrite is looser than the baseline's ("multiplies the binding A8 term by $1/c$").
- Replace with: "replacing $T$ by $cT$ enters A7 only through $l \to l + \log c$, and divides the three $T$-terms of A8 by $c$ up to the same shift of $l$."

### E-6 [MINOR] lines 3518–3520 — the quantifier of "never"
- Quoted: "Both roots lie below the A7 thresholds of Table~2, so A5 never binds."
- Defect: true and sufficient at the three tabulated $\varepsilon_0$; nothing is said for other $\varepsilon_0$ (the band's growth in $\varepsilon_0$ is not stated), and Table 2 is a forward reference. The baseline's "far below the A1–A4 threshold" was wrong at $\varepsilon_0 = 2$ (NOTES-G §5.3); the new sentence is the correct repair, one word short.
- Replace with: "Both roots lie far below the A7 thresholds of Table~2 at each tabulated $\varepsilon_0$, so A5 does not bind."

### E-7 [MINOR] line 3459 — blocklist word
- Quoted: "hold under the constants currently recorded."
- Replace with: "hold under the constants as they stand." (Same phrase at line 312 in Section 1, outside my range.)

### E-8 [SERIOUS, referee-level, pre-existing] lines 3595–3608 — a uniform-in-$T$ theorem whose completeness rests on a repository document
- Quoted: "The conclusion of Theorem~1.1 then holds, with the same $O(1/\log\log q)$ rate, uniformly over every choice $T = T(q)$ with $(\log q)^{2+\varepsilon} \le T \le (\log q)^A$ … The three gates through which $T$ enters the chain are listed below, each with the reason it is range-tolerant. That the list is complete is the claim of the repository's audit and is not re-proved here."
- Defect: the paragraph asserts a theorem-strength statement (uniformity over a range of $T$, the rate preserved) and then says its only non-trivial step — that $T$ enters nowhere else — is not proved in the paper. A journal referee will not accept "holds" on that basis; Section 1's Corollary remark leans on this paragraph for the common-window variant. Not a regression: the baseline said the same. Two honest options.
- Replace with (option 1, downgrade): "The proof extends, with the same $O(1/\log\log q)$ rate, to every choice $T = T(q)$ with $(\log q)^{2+\varepsilon} \le T \le (\log q)^A$, provided $T$ enters only through the three gates listed below; that this list is complete has been checked in the repository and is not re-proved here." — and in Section 1 say "extends" rather than "holds" where the T-range is invoked.
- Option 2 (prove it): replace "That the list is complete is the claim of the repository's audit and is not re-proved here." by an actual enumeration of every $T$-occurrence in Sections 3–7 (each lemma's $T$-dependence in one clause). Author's decision; not a tonight item.

### E-9 [TASTE] line 3591 — "audit" in a paragraph title that is cross-referenced by name
- Quoted: "\emph{Robustness in $T$ (the $T$-range audit).}"
- Defect: "audit" is audit-log vocabulary; the name is cited from Section 1 (the source-notes footnote and the Corollary remark, "By the $T$-range audit of Appendix~\ref{app:adm}"), so renaming is a three-site edit.
- Replace with: "\emph{Uniformity in $T$.}" here, and "By the uniformity in $T$ of Appendix~\ref{app:adm}" / "the uniformity in $T$ (Appendix~\ref{app:adm})" at the two citing sites.

### E-10 [TASTE] lines 3462–3464 — "boundary audit"
- Quoted: "What Table~1 delivers is therefore a boundary audit, not a rigorous effective threshold."
- Replace with: "Table~1 therefore gives the point from which each side condition holds, not an effective threshold."

**Appendix E verdict.** The numbers are right everywhere and agree with V246-changes and PHASE3. The relocation out of Section 1 left two dangling "above/below" pointers (E-2, E-3) and the sharpening left one false sentence about Lemma 4.4 (E-1); those three are tonight's fixes. E-8 is the one thing in the appendices that a journal referee would send back on substance, and it predates 2.4.6.

---

## Appendix C — The hybrid large sieve constant (lines 2851–3002)

**Role 1 (invariance).** Every changed sentence read. Verified:
- The two deleted duplicates (NOTES-G A1, A2) have one home, Step 2 (lines 2926–2934): Selberg's unpublished sharp form with $N-1+\delta^{-1}$ and constant exactly $1$ (Montgomery BAMS 1978 Thm. 3; Iwaniec–Kowalski Thm. 7.7), Montgomery–Vaughan 1973 Thm. 1 with $N+\delta^{-1}$; "unpublished" relocated from remark (iii) into Step 2 (D1). Remark (iii) now says "the additive sieve is Selberg's, cited in Step~2"; remark (iv)'s necessity claim ($15.9191(1+K^{-2})$, above $16$ for $K \le 14$) is intact.
- The provenance sentence became the footnote at line 2862 with the same filename; "mismatch ledger" → "comparison", "recomputation record" → "recomputation" are packaging.
- Step 3's reordering ("Fixing the product $hT_0$ is what makes the $K^2$-coefficient exactly linear in $T_0$") is the same statement; the monotonicity argument for the $X$-coefficient ($u \mapsto (\e^{cu}-1)/u$ increasing, so $T_0(\e^{2/(5T_0)}-1) \le \e^{2/5}-1$) unchanged.
- The instantiation paragraph: every fact kept ($K = K_1 = 2\kappa$, $T_0 = 2T$, the window containment, $T_0 \ge 1$, $a_m$ and $M_2$, block $\le$ full sum, primitivity, $128/256/32$, RS62 Thm. 15 with $C_0 \le 2$, the $\log\log$ carried, the conclusion). "the module ledger's" → "the small-block module's" takes the term from Section 9 (line 2022).

No FATAL or SERIOUS finding in Appendix C.

### C-1 [MINOR] lines 2879–2882 — "a fortiori" runs the wrong way
- Quoted: "The left side is unweighted; since $k/\varphi(k) \ge 1$ the same bound holds a fortiori with the classical $k/\varphi(k)$-weights inserted."
- Defect: inserting weights $\ge 1$ enlarges the left side, so the weighted bound does not follow a fortiori from the stated unweighted one. What is true is the converse: the proof bounds the weighted sum (step (C.2) applies the large sieve to $\sum^*_\chi \frac{k}{\varphi(k)}|\cdot|^2$), and the unweighted statement follows by dropping the weights. Pre-existing; a referee who knows the classical form will circle it.
- Replace with: "The proof bounds the sum with the classical $k/\varphi(k)$-weights inserted (step (C.2)); since $k/\varphi(k) \ge 1$, the unweighted statement follows. The sign of the exponent is immaterial: $|F(-t)| = |\bar F(t)|$, and the window is symmetric."

### C-2 [MINOR] lines 2989–2990 — jargon at the use site
- Quoted: "primitivity matches $\sum^*_\chi$; and the unweighted statement is the safe direction."
- Defect: "the safe direction" says nothing a reader can check; the point is that the sum at the use site carries no $k/\varphi(k)$-weights.
- Replace with: "primitivity matches $\sum^*_\chi$; and the sum at the use site carries no $k/\varphi(k)$-weights, so the unweighted statement applies."

### C-3 [MINOR] lines 2998–3001 — constants that exist only in the repository
- Quoted: "The small-block module's placeholder constants $16/32/4$ become $128/256/32$. No exponent moves, and that module's conclusion $\ll Q^{1+\varepsilon-\varepsilon_C}(\log Q)^A$ stands verbatim."
- Defect: Section 9 never displays the constants $16$, $32$, $4$, nor anything called a placeholder; it says only "$C_{\mathrm{HLS}} = 16$ … The derivation and its instantiation at this use site are Appendix~\ref{app:hls}" (lines 2113–2118). A referee cannot check what "$16/32/4$ become $128/256/32$" refers to. "Placeholder" is also audit vocabulary. Pre-existing.
- Replace with: "In the block assembly of Theorem~\ref{thm:strip} (repository module) the constants $16/32/4$ become $128/256/32$; no exponent moves, and the conclusion $\ll Q^{1+\varepsilon-\varepsilon_C}(\log Q)^A$ stands." — or, if the repository module is not to be cited from the paper, strike the first sentence and keep "No exponent moves, and the conclusion $\ll Q^{1+\varepsilon-\varepsilon_C}(\log Q)^A$ of Theorem~\ref{thm:strip} stands."

### C-4 [TASTE] line 2996 — "a polylog that is carried"
- Quoted: "with $C_0 = \e^{\gamma}+o(1) \le 2$ in our range, the $\log\log$ being a polylog that is carried;"
- Replace with: "with $C_0 = \e^{\gamma}+o(1) \le 2$ in our range, the $\log\log$ factor being carried;"

### C-5 [TASTE] lines 2984–2986 — internal jargon
- Quoted: "The symmetric window $[-2T,2T]$ contains the shifted $(T,2T]$ and the $\tau$-twist's effective ordinates stay inside it,"
- Defect: "the $\tau$-twist's effective ordinates" is Section 9's private vocabulary; a reader of the appendix alone cannot decode it. Acceptable only because Section 9 (line 2103) uses the same phrase.
- Replace with: "The symmetric window $[-2T,2T]$ contains the shifted $(T,2T]$ and the ordinates shifted by the $\tau$-twist of Section~\ref{sec:stripthm},"

**Appendix C verdict.** The cleanest of the five: mathematics intact, register right, one logical inversion (C-1) that a sieve specialist will notice at once and that the prose pass did not introduce.

---

## Summary

**Counts.** FATAL 0 · SERIOUS 3 · MINOR 27 · TASTE 18 (48 entries).

| appendix | SERIOUS | MINOR | TASTE |
|---|---|---|---|
| A | 0 | 4 | 3 |
| B | 1 | 9 | 5 |
| C | 0 | 3 | 2 |
| D | 0 | 5 | 6 |
| E | 2 | 6 | 2 |

**Invariance verdict (Role 1).** The prose pass itself changed no mathematical assertion in Appendices A–E: every split, unwrapped dash and promoted parenthetical was checked against the baseline, every deleted fact in NOTES-F/NOTES-G has the home the ledgers claim (the B.6 parenthetical as four sentences, input (b) at the head of the two-input sentence, the C and D footnotes, the Selberg citations in Step 2), and every number in Appendix E agrees with Tables 1–2, V246-changes and PHASE3. The three SERIOUS items are collateral of the *sharpening* and the *relocation*, not of the styling: two sentences that describe Lemma 4.4 as it was in 2.4.5 (B-1, E-1) and one pre-existing referee-level weakness (E-8).

**The three worst.**
1. **B-1 (SERIOUS, line 2392).** B.3 Step 5 sends the reader to "case (iv) inside Lemma 4.4's proof"; the 2.4.6 involution proof has no case (iv). One-line fix given.
2. **E-1 (SERIOUS, lines 3616–3618).** The T-range paragraph says Lemma 4.4 "is already stated with exactly the lower-range hypothesis $T \ge (\log q)^{2+\varepsilon}$"; the 2.4.6 lemma is stated uniformly in $T \ge 1$ with no such hypothesis. False as a description of the lemma; the conclusion survives. One-line fix given.
3. **E-8 (SERIOUS, referee-level, pre-existing, lines 3595–3608).** The uniform-in-$T$ claim rests on "That the list is complete is the claim of the repository's audit and is not re-proved here." A journal referee will not accept "holds" on that basis; downgrade to "extends … provided $T$ enters only through the three gates" or enumerate the $T$-occurrences in the paper.

Next in line, all one-line fixes: the two dangling pointers left by moving the audit out of Section 1 (E-2 "the crossover moduli below", E-3 "the errors above"); the $\chi$-cutoff/$\chi$-character pun in D.1 (D-1); the inverted "a fortiori" in Appendix C (C-1); the undefined $\beta$ in A.3 (A-2); the ungrammatical Appendix D footnote (D-3); "two log-levels" (D-2).

**Would the styled text survive a specialist referee?** On register, yes: sentence length is now Hua–Yang's, the em dashes are gone from everything editable, the run-in headings are consistent except one leftover "\emph{Purpose.}", and the proofs of B, C and D read as proofs. What a specialist would still send back is not style but hygiene: a handful of cross-references and descriptions that were true of 2.4.5 and are not true of 2.4.6 (B-1, E-1, E-2, E-3), one logical inversion (C-1) and one notation pun (D-1), the residual audit vocabulary that survived in frozen table cells and two paragraph titles ("closure records", "$T$-range audit", "boundary audit", "currently recorded"), inline journal references that belong in the bibliography, and — the only substantive point — a uniform-in-$T$ theorem whose completeness step is delegated to a repository document (E-8). With the SERIOUS and MINOR items applied, the appendices would pass a referee's first reading; without B-1 and E-1 they would not, because those are the two places a referee checking the new Lemma 4.4 lands first.
