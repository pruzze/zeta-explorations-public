# NOTES — unit R3 (Appendices A–E of family-theorem.tex 2.4.6-draft)

Referee report: `audit-242/prose246/REFEREE-R3.md`. Edits confined to
`unit.tex`; nothing under `latex/` touched. Baseline `orig.tex` is the
coordinator's state (A-1, A-2, A-3, A-4, B-1, B-6, B-7, C-1, D-1, D-2,
D-4, D-5, D-10, E-1..E-9 and the B.6 pointer sentences already in).

## Closing audit

- `math_freeze_check.py orig.tex unit.tex` → **PASS** (56 frozen blocks
  in OLD, 56 in NEW).
- `prose_lint.py unit.tex` → **0 blocklist hits** (exit 0); one
  pre-existing REPEAT x3 "at the parameter choice of theorem", also
  present in `orig.tex`.
- Delimiters: `$` count even, braces balanced, no em dash introduced
  (the single Unicode em dash and the six `---` are pre-existing and
  all sit in frozen statements, tables or the D.6/A5 rows).
- Scope-word watchlist diffed on the whitespace-normalised file. Every
  change is accounted for by an applied entry: `all` −2 (B-12, D-3),
  `only` +1 (B-11), `exactly` +1 (B-12, replacing "precisely"),
  `single` +1 (B-9), `every` net +1 (B-12 rephrase, D-3 "Every
  constant" for "All its constants"). No other scope word moved.

## Entry status

| entry | status |
|---|---|
| A-5 | applied, KEPT variant |
| A-6 | applied |
| B-2 | applied |
| B-3 | applied |
| B-4 | applied, SAFE variant (no AF26 citation added) |
| B-5 | applied, both sites (B.6 here-variant + D.1(v) clause struck) |
| B-8 | applied |
| B-9 | applied |
| B-11 | applied |
| B-12 | applied (root and band retained) |
| B-13 | applied |
| B-14 | applied |
| C-2 | applied |
| C-3 | applied, option 1, "(the repository's small-block module)" |
| C-4 | applied |
| C-5 | applied, with `Section~\ref{sec:stripthm}` |
| D-3 | applied, coordinator's compact form |
| D-6 | applied |
| D-7 | applied, coordinator's variant |
| D-8 | applied |
| D-9 | applied, both sites |
| E-10 | applied |
| A-7 | not applied — out of scope (sanctioned edit: A.5 paragraph → table, queued for the restructure) |
| B-10 | not applied — out of scope (bibliography work) |
| B-15 | not applied — out of scope (the $\psi$ rename touches displays; freeze) |
| D-11 | not applied — covered by B-5's strike in D.1(v) |

All quoted texts were located and replaced exactly once each; nothing
was skipped for a missing quote.

## Deleted-fact ledger

Classification: (a) duplicated elsewhere, (b) standard derivation
intentionally suppressed, (c) process history, (d) must be retained
(then retained or relocated).

1. **A-5** — deleted "(script `gevrey_constants.py`)". **(c)** repository
   provenance; the closing "Code, data and provenance" note carries the
   scripts. The mathematics (the exact $P_k$-recursion, the margin, its
   range $k \le 16$) is retained in the KEPT variant.
2. **A-6** — deleted the value "$I_b = 7.0299\cdot 10^{-3}$". **(a)**
   defined in the display at `latex/family-theorem.tex` lines 196–200
   (Section 1, the ramp $\varrho_B$). $I_b$ is used symbolically
   downstream (A.3's $C_\varrho = 2\e^{9/2}/I_b$, D.1(v), D.3's $R_n$,
   condition A7) and every such use survives.
3. **B-2** — deleted the run-in heading "*Purpose.*" only. **(c)** no
   mathematics.
4. **B-5b** — deleted the clause "where $C_2 = \lVert(\varphi^2)''\rVert_1$
   is the source's $c_\varrho$" in D.1(v). **(a)** the definition stands
   at its first use in B.6 ("$C_2 := \|(\varphi^2)''\|_1$", unit line
   392) and, per the report, at manuscript line 1685; the "source's
   $c_\varrho$" identification stands in B.6 as amended by B-5a. The
   retained sentence keeps $C_2 \le 31.3$, the envelope
   $\psi = \min\{L, 2/|r|, C_2/(wr^2)\}$ and the $4\%$ move.
5. **B-8** — deleted "the audit of" before "Section~\ref{sec:assembly}".
   **(c)** audit-log vocabulary; the cross-reference is unchanged.
6. **B-9** — deleted "The four-bound v1 form of that proposition is the
   import, per the bibliography note, and the merged released statement
   (\cite[Prop.~5.5]{AF26}) is not consumed." **(a)** both facts are
   restated in the replacement (the import is the four separate bounds
   of \cite[Prop.~5.7]{paper}; the merged \cite[Prop.~5.5]{AF26} is not
   it). "the bibliography note" had no referent and becomes "the notes
   on the sources at the end" (the unnumbered `\section*{Notes on the
   two primary sources}`).
7. **B-11** — three sentences deleted.
   (i) "That lemma is §5's most elementary component, its proof pure
   finite group theory." **(b)** description of a proof carried out in
   Section 5; no estimate depends on it.
   (ii) "It consumes nothing downstream of itself, in particular nothing
   from (R2), (R5) or Lemma 4.4, so no circularity is introduced."
   **(a)** the general claim is retained verbatim in the replacement
   ("depends on nothing downstream of itself, so no circularity
   arises"); the "in particular" list is an instance of it, and the
   dependency graph of Section 3 is cited in B.5.
   (iii) "definitions carry no proof content." **(c)** justification, no
   mathematics.
   Scope note: "B.1 also borrows the *definitions*" → "B.1 uses only the
   definitions". The restriction was already carried by the italicised
   *definitions* and by the preceding emphasised sentence ("nothing is
   used except the character-orthogonality identities of Lemma 5.1"), so
   "only" is equivalent, not stronger.
8. **B-12** — compression of four sentences to one.
   Retained: the sharp criterion $\lambda l < \log q - \log 2$; the root
   $\varepsilon_0 < 1.509810\ldots$; the band $\log q \in [7.06, 32.18]$
   at $\varepsilon_0 = 2$; a pointer to Appendix E.
   (i) "holds for all $\log q \ge 3$ at $\varepsilon_0 \in \{0.1, 1.0\}$"
   **(a)** implied by the retained iff statement (both values lie below
   the root) and restated in Appendix E's A5 sentence.
   (ii) "The referent is the sharp criterion, not the strictly more
   demanding sufficient condition above" **(a)** the replacement names
   the criterion inside the sentence, so the referent is explicit.
   (iii) "the band endpoints are the largest computed roots" **(c)**
   computation provenance; Appendix E prints the same roots.
   (iv) "$\varepsilon_0 < 1.50981$, the exact root being
   $\varepsilon_0^* = 1.509810\ldots$" → "$\varepsilon_0 < 1.509810\ldots$":
   the same assertion with the truncation dropped in favour of the exact
   root. Appendix E keeps $1.50981$.
9. **B-13** — deleted "$-(q-2)^{-1}$-weighted full sums" from the
   pointer to B.7. **(a)** B.7's own run-in heading is "the (R1)
   accounting: the $-(q-2)^{-1}$-weighted full bilinear sums
   $\mathcal O_1$, $\mathcal O_2$". "A revision wanting the sharp
   off-diagonal kernel, as (R1) does, is not served by it" and its
   consequence are restated in the replacement.
10. **B-14** — "Three points remain." struck. **(c)** meta-sentence; the
    (1)–(3) enumeration is intact.
11. **C-3** — deleted "placeholder" and "verbatim"; "that module's
    conclusion" → "the conclusion". **(c)** audit vocabulary. The
    constants $16/32/4 \to 128/256/32$, "no exponent moves" and the
    conclusion $\ll Q^{1+\varepsilon-\varepsilon_C}(\log Q)^A$ are
    retained, now anchored to Theorem~\ref{thm:strip}.
12. **C-4** — deleted the classification of the $\log\log$ as "a
    polylog". **(b)** immediate from the factor itself, which is
    retained and appears in the two bounds that follow
    ($C_0\log\log(4\kappa)$, $C_0\log\log(4K)$).
13. **D-3** — footnote rewritten to the compact form.
    Retained: closed-form evaluation by `mt_window_constants.py`;
    agreement with independent quadrature to $10^{-15}$; symbolic
    verification of the minimisation over all parity blocks; the
    independent cotangent-identity check of the rate constant
    $0.704570$; `window-hunt.md` and `window-hunt-verification.md`.
    Deleted: `gevrey-window-functional.md` (which the script extends),
    "with its log", and the "§6" pointer inside `window-hunt.md`.
    **(c)** provenance; the closing "Code, data and provenance" note
    carries the repository.
14. **D-6** — "This appendix is a *variant*, not a correction." struck.
    **(c)** defensive framing; the variant status is carried by the
    section title, by the theoremMT Status line and by the retained
    "nothing below is used anywhere else in the paper".
15. **D-7** — run-in title "is used, and cannot be dropped upward" →
    "is used and cannot be relaxed to $w > 1$". No deletion: the
    paragraph's own reason ($2w^{1-n}R_n$ shrinks in $n$ while (b) does
    not, so $\Xi_n$ grows like $w^{n-1}$) is unchanged, and the title
    now states exactly what the paragraph proves.
16. **D-8** — "declared for $b$" → "of $b$". **(c)** vocabulary; D.6
    keeps "the definitional interval $b \in [1-2w/L, 1]$".
17. **E-10** — deleted "boundary audit" and "rigorous". **(a)/(c)** the
    retained sentence still denies effectivity, the reason is in the two
    preceding sentences (imported implied constants not discharged; tail
    estimates still carrying implicit $\ll$-constants), and "the point
    from which each side condition holds" restates the paragraph's own
    "The numbers below are the largest root of each condition".

No entry required a (d) retain-or-relocate action: nothing deleted was a
fact without another home.

## Non-deleting edits (recorded for completeness)

B-3 ("recorded" → "established"), B-4 (attribution of Prop. 5.5 to the
source, SAFE variant), B-5a (the Gevrey exponent named as
$c_\varrho = 2/3$ of Lemma~\ref{lem:gevrey}), C-2 (the reason the
unweighted statement applies), C-5 (the $\tau$-twist's referent named as
Section~\ref{sec:stripthm}), D-9 (v1 cited as \cite{paper}).

## Flag for the coordinator

The D-3 compact form writes `\texttt{mt\_window\_constants.py}` without
the `\allowbreak` that 2.4.6 has inside that filename. If tectonic
reports an overfull hbox in that footnote, restore
`\texttt{mt\_window\_\allowbreak constants.py}`.

Line wrapping of the edited paragraphs was reflowed to the file's ~70
column style; the reflow was verified to leave the whitespace-normalised
text byte-identical.
