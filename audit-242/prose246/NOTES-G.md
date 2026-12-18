# Unit G — Appendices C, D, E (2.4.6 style pass)

Source: `latex/family-theorem.tex`, Appendix C (`app:hls`), Appendix D
(`app:mt`), Appendix E (`app:adm`). Edited file: `unit.tex`;
reference: `orig.tex` (untouched).

## 1. Numbers (before / after)

Metric definition: comments stripped; display environments, `\[...\]`
and (second table) `tabular` blocks removed; inline `$...$` replaced by
one token; sentences split at `. ` / `? ` / `! `; em dashes counted as
`---` plus U+2014 outside math.

The metrics script counts `tabular` cell text as prose, so the first
table is the number the pass was briefed on and the second is the real
prose picture.

### tabular blocks INCLUDED (comparable to the briefing numbers)

| scope | words | words/sentence | em dashes /1000 | longest "sentence" | >35 w |
|---|---|---|---|---|---|
| whole unit | 3925 → 3918 | 26.0 → 18.5 | 9.4 → 1.5 | 275 → 195 | 32 → 13 |
| App C | 647 → 634 | 23.1 → 15.5 | 10.8 → 0.0 | 58 → 35 | 5 → 0 |
| App D | 2130 → 2119 | 22.4 → 18.6 | 8.9 → 1.4 | 91 → 91 | 16 → 8 |
| App E | 1148 → 1165 | 41.0 → 20.4 | 9.6 → 2.6 | 275 → 195 | 11 → 5 |

### tabular blocks EXCLUDED (running prose only)

| scope | words | words/sentence | em dashes /1000 | longest sentence | >35 w |
|---|---|---|---|---|---|
| whole unit | 3433 → 3426 | 23.5 → **16.6** | 9.3 → **0.3** | 96 → 45 | 27 → 7 |
| App C | 647 → 634 | 23.1 → 15.5 | 10.8 → 0.0 | 58 → 35 | 5 → 0 |
| App D | 1883 → 1872 | 20.7 → 17.0 | 9.0 → 0.5 | 73 → 45 | 13 → 5 |
| App E | 903 → 920 | 33.4 → 16.4 | 8.9 → 0.0 | 96 → 42 | 9 → 2 |

Prose sentences 116 → 172 (+56 splits). Semicolons 53 → 32. Open
parentheses in prose 82 → 50.

**Em dashes: 32 → 1 in editable prose.** The six that the raw count
still sees are all inside frozen blocks: theoremMT's Status line (1),
Table 3 (2), Table 1 (3). Zero remain in prose I was allowed to touch.

**The 271-word "sentence" in Appendix E: found.** It is not a
run-together list or caption — it is the body of **Table 1** (the
A1–A8 tabular), whose cells contain few full stops, so the metrics
script reads the whole table as one sentence. Table 1 is frozen, so it
cannot be shortened here; the residual 195-word run after the pass is
exactly that table, and the prose that had been glued onto its front
(the "Numerically (largest root ...)" chain, which produced the extra
80 words) is now six separate sentences. Appendix D's 91-word run is
Table 3, likewise frozen. Both are recorded as sanctioned-edit
candidates below.

Longest editable prose sentence after the pass: 45 words (D.4's
"Everything the article draws from Lemma~\ref{lem:gevrey} therefore
transfers ..."; it is a list of five cross-references, one thought).

## 2. Verification

1. `python3 scripts/math_freeze_check.py orig.tex unit.tex` → **PASS**
   (31 frozen blocks in OLD, 31 in NEW; the corrected 5 Sep script,
   run from the repository by absolute path).
2. `python3 scripts/prose_lint.py unit.tex` → **zero blocklist hits**,
   exit 0; repetition report empty (no repeated 6-grams at n≥3, no
   near-duplicate sentences). Reviewed: after the two deletions in
   §4(a) the sieve attribution has one home (Step 2) and the AF26
   Theorem A constants one home (the frozen theoremMT Status).
3. Manual pass over every deleted mathematical assertion → §4.
4. Structural sanity: braces balanced, `$` even, 24 `\[`/24 `\]`,
   11 `\begin`/11 `\end`, no non-ASCII characters left (all U+2014 em
   dashes gone), two `\footnote`s added (one in C, one in D).
5. Scope-word invariance (all, only, exactly, nonempty, empty,
   uniform(ly), at most, at least, for every, some, unique, single,
   plus every/each/both/never/no other/verbatim/unchanged/not):
   unchanged except for four accounted-for cases —
   - `all` 10 → 9: D.8's "All of the above is checked" (→ footnote,
     §4 C8);
   - `exactly` 20 → 18: the deleted AF26-constants sentence (§4 A3)
     and "exactly as it charges the buffer" → "in the same way";
   - `for every` 9 → 8 and `every` 22 → 20: the single quantifier
     rewrite "for every fixed ε>0 and every constant A ≥ 2+ε" → "Fix
     ε > 0 and a constant A ≥ 2 + ε" (universal quantification
     preserved, per the skill's quantifier-hygiene rule);
   - `not` 19 → 17: the deleted heading "Why the change is not free"
     and "(pair-correlation kernels, not window profiles)" →
     "namely pair-correlation kernels rather than window profiles".

## 3. Change classes (counts)

| class | n | notes |
|---|---|---|
| sentence splits | 56 | net gain in prose sentences |
| em-dash asides removed | 15 sites, 31 dashes | every one in editable prose |
| math-carrying parentheticals → clause or own sentence (content kept) | ~25 | see §4(d) for the ones that also moved |
| repository filenames → one terse footnote per appendix | 6 mentions at 4 sites → 2 footnotes | C: `chls-resolution.md`; D: `mt_window_constants.py` (+log), `gevrey-window-functional.md`, `window-hunt.md`, `window-hunt-verification.md` |
| audit-log vocabulary replaced | 6 | "mismatch ledger" → "comparison"; "recomputation record" → "an independent recomputation"; "module ledger's" → "the small-block module's"; "records" → "states"; "its D.6 ledger" → "the objects listed in its D.6"; "the theorem's declared O(...)" → "stated" |
| meta-narration / run-in process headings removed | 3 | "\emph{Purpose.}", "\emph{Why the change is not free.}", the roadmap half of "It then derives ... and states the resulting variant" |
| duplicate assertions deleted | 3 | §4(a) |
| numbered item removed (content relocated) | 1 | D.8 → the Appendix-D footnote |
| quantifier made explicit | 1 | App E, T-range |
| statements, displays, tables, constants touched | **0** | freeze PASS |

## 4. Deleted-fact ledger

Every deletion or shortening of a sentence carrying mathematics.
Classes: (a) duplicated elsewhere, (b) standard derivation
suppressed, (c) history/process, (d) retained/relocated.

### (a) duplicated elsewhere

- **A1.** App C remark (iii): "the additive sieve with $N+\delta^{-1}$
  is Montgomery--Vaughan (Mathematika 1973), and the sharp
  $N-1+\delta^{-1}$ is Selberg's (unpublished; Montgomery, BAMS 1978,
  Thm.~3)" → "the additive sieve is Selberg's, cited in Step~2".
  Both forms, both constants, both citations and "unpublished" now
  stand once, in Step 2, where the sieve is applied.
- **A2.** App C remark (iv), second sentence ("That sharp form is
  Selberg's, available as Iwaniec--Kowalski Thm.~7.7 and Montgomery,
  BAMS 1978, Thm.~3; the Montgomery--Vaughan large sieve carries
  $N+\delta^{-1}$.") deleted — verbatim repetition of Step 2. The
  necessity claim it prefaced ($15.9191(1+K^{-2})$, above 16 for
  $K \le 14$) is kept in full.
- **A3.** App D intro: "The constants it reaches, $0.6725007\ldots$
  and $0.8362503\ldots$, are exactly those \cite{AF26} prints in the
  second sentence of its Theorem~A for $\zeta$." deleted. The frozen
  theoremMT Status states it ("The two constants above are those
  \cite{AF26} prints in the second sentence of its Theorem~A for
  $\zeta$."), and both numbers appear in D.5 and in theoremMT.

### (b) standard derivation suppressed

- none. No derivation, inequality, constant or counting fact was
  suppressed anywhere in this unit.

### (c) history / process

- **C1.** "\emph{Purpose.}" (App C run-in heading).
- **C2.** "the mismatch ledger against the use site" → "the comparison
  with the use site" in the new footnote. The reconciliation itself is
  performed in the paper, in Appendix C's closing "Instantiation at
  the use site" paragraph, which is untouched.
- **C3.** "the independent recomputation record" → "an independent
  recomputation" (same footnote).
- **C4.** "The module ledger's placeholder constants" → "The
  small-block module's placeholder constants" (term taken from
  §\ref{sec:stripthm}, "the small-block module"). The constants
  $16/32/4 \to 128/256/32$, "no exponent moves" and the conclusion
  $\ll Q^{1+\varepsilon-\varepsilon_C}(\log Q)^A$ are all retained.
- **C5.** "they remain this article's primary claim" — editorial
  status, already carried by "This appendix is a \emph{variant}, not a
  correction" and by "nothing below is used anywhere else in the
  paper", both kept.
- **C6.** "and states the resulting variant" (roadmap). The
  substantive half, "the window constants that this forces are derived
  at the same level of explicitness as in Appendix~\ref{app:gevrey}",
  is kept.
- **C7.** "\emph{Why the change is not free.}" (run-in heading). The
  two uses of the flat top and their failure for a product window are
  kept, now as "First, ... Second, ... Both fail for a product
  window".
- **C8.** D.8 (heading + "All of the above is checked in the
  repository, `mt_window_constants.py` with log
  `mt_window_constants.log`") → the Appendix-D footnote, which opens
  "Numerical verification of this appendix, in the repository. All its
  constants are evaluated in closed form by `mt_window_constants.py`,
  with its log ...". The log's separate filename collapses to "with
  its log".
- **C9.** "Numerically (largest root of each condition; computed in
  the repository):" → "The numbers below are the largest root of each
  condition, computed in the repository." Packaging only; every root
  below it is unchanged.

### (d) retained / relocated

- **D1.** "(unpublished)" for Selberg's sharp form → relocated from
  remark (iii) into Step 2: "Selberg's unpublished form".
- **D2.** "symbolic verification of all parity blocks" and "an
  independent cotangent-identity evaluation of the constant", with
  `window-hunt.md` and `window-hunt-verification.md` → relocated from
  the Remark's parenthetical into the single Appendix-D footnote.
- **D3.** "`window-hunt.md` §6" as the source for "the $O(1/L)$
  convergence rate constant $0.704570$ is not improvable by any
  profile change" → same footnote, "(§6 for the rate constant
  $0.704570$)". The mathematical claim stays in the Remark.
- **D4.** "each closed form agreeing with independent quadrature to
  $10^{-15}$" → same footnote. The three expansions it certified
  ($m^*(\lambda) + 0.704570/L + O(L^{-2})$ at $\lambda = 1$,
  $+0.847935/L$ at $\lambda = 0.9$, $4/3 + 0.6429136/L$ for the flat
  profile) stay in D.5's running text.
- **D5.** `mt_window_constants.py`, `gevrey-window-functional.md` →
  same footnote (from D.5's running text).
- **D6.** "Full numerics ... repository, `chls-resolution.md`" →
  Appendix C's footnote.
- **D7.** "(the $\log\log$ is a polylog and is carried)" → clause "the
  $\log\log$ being a polylog that is carried", in place.
- **D8.** "the declared interval $[1-2w/L,1]$" → "the interval
  $[1-2w/L, 1]$ declared for $b$" (D.7); the referent is named rather
  than left to "declared".
- **D9.** "exactly as it charges the buffer four times through ..." →
  "It charges the buffer four times in the same way, through ..."
  (App E). Same assertion, new sentence.

## 5. Sanctioned-edit candidates (NOT made; frozen or statement-level)

1. **Table 3 (App D, frozen).** Row label "Proposition~\ref{prop:G2}
   and Proposition~\ref{prop:G3} closure records" carries the
   audit-log phrase "closure records"; it should read
   "Propositions~\ref{prop:G2} and \ref{prop:G3}". The same table
   holds two of the six surviving em dashes ("through the envelope
   $\psi$ --- i.e.\ through A.3, i.e.\ through D.4 --- and through
   $a$, $b$"), which a restructure should split.
2. **Table 1 (App E, frozen).** Its cells are the 195-word run the
   metrics script reports as one sentence; the A5 cell alone is a
   100-word chain with two em dashes. In the restructured paper, split
   the A5 cell (size half / $X \ge 2$ half) into two rows, or move its
   justification into the prose below the table.
3. **App E, A5's non-binding claim.** The sentence now reads: "A5's
   size half $X < q/2$ holds for every $q \ge \e^3$ when
   $\varepsilon_0 < 1.50981$, and from $q > 10^{13.98}$ on when
   $\varepsilon_0 = 2$; its $X \ge 2$ half holds from $\log q > 3.37$
   on for every $\varepsilon_0 \le 2$, far below the A1--A4 threshold,
   so A5 never binds." The clause "far below the A1--A4 threshold"
   **cannot** cover the size half at $\varepsilon_0 = 2$, whose root
   $10^{13.98}$ exceeds the A1--A4 threshold $10^4$; A5's non-binding
   there follows from A7's $10^{78}$ instead. The original's em-dash
   clause was ambiguous in the same way and I preserved the only
   reading that is true (attachment to the $X \ge 2$ half). Recommended
   restatement: "...; both roots lie far below $q_0(\varepsilon_0)$,
   so A5 never binds."
4. **D.1 notation.** "Only its cutoff is a generic $C^\infty$ $\chi$,
   adequate for its fixed $\chi$" — $\chi$ names both the source's
   cutoff and (everywhere else in the paper) a Dirichlet character,
   and the second "$\chi$" may be a slip for the source's fixed
   cutoff. Left byte-identical; needs the author's decision.
5. **theoremMT Status (frozen).** Retains an em dash and the phrase
   "neither more nor less secure than the main theorem"; a restructure
   could split it into two sentences.

## 6. Deferred / notes for the assembler

- "\emph{Robustness in $T$ (the $T$-range audit).}" keeps its
  parenthetical **deliberately**: the main text cites it by that name
  twice (§1's source-notes footnote and the Corollary discussion, "By
  the $T$-range audit of Appendix~\ref{app:adm}"). Deleting the label
  would orphan two cross-references.
- "certificate" is left in place throughout (D.5's $H^*$, the Remark's
  "bandwidth-one certificates", Table 1's A8 row). It is the paper's
  standing term for $H(\lambda) = 2 - m(\lambda)$, used in §1 and §9 of
  the main text; replacing it here would desynchronise the appendices
  from the body. Not the round-2 "certificate" jargon.
- Footnote budget: Appendix C 1, Appendix D 1, Appendix E 0 (it cites
  no filenames). No Lean identifiers occur in this unit; the one Lean
  mention is the cross-reference "the Lean certification A.5, which
  covers exactly A.1--A.2" in D.4, which is a mathematical scope claim
  and is kept.
- Nothing in this unit was renumbered except the removal of D.8, which
  is referenced nowhere in `family-theorem.tex` (checked); D.1–D.7 and
  every `\ref` target are unchanged.
