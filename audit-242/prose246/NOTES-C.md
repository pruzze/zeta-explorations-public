# Unit C — Section 4, "The averaged trace and second moment" (2.4.6 style pass)

Scope: Lemma 4.1 + proof (4 steps) + per-character adaptation paragraph;
Lemma 4.2 + proof; Lemma 4.3 + proof; the notation paragraph on the
constant b and its Remark; Lemma 4.4 + Scope paragraph + proof (two
parts); Remark 4.5. Frozen: all displays, the bodies of Lemmas 4.1-4.4,
all constants, the proof structures.

## Numbers (before -> after)

Whole unit (running prose; displays and multline blocks stripped, inline
math counted as one token):

| metric | before | after |
|---|---|---|
| words | 1883 | 1905 |
| sentences | 61 | 122 |
| words per sentence | 30.87 | **15.61** |
| em dashes (`---` + U+2014) | 14 | **0** |
| em dashes per 1000 words | 7.43 | **0.00** |
| semicolons in prose | 29 | 8 |

Editable prose only (the four frozen lemma bodies and Remark 4.5's
environment wrapper excluded, so this is the part the pass could act on):

| metric | before | after |
|---|---|---|
| words | 1489 | 1511 |
| sentences | 50 | 101 |
| words per sentence | 29.78 | **14.96** |
| longest single sentence | 80 words | **37 words** |

The two longest sentences remaining in the unit (77 and 48 words) are the
frozen bodies of Lemma 4.3 and Lemma 4.4; both are logged below as
sanctioned-edit candidates. Word count rose by 22 (+1.2%): sentence
splitting pays for itself in connectives, and only one clause was deleted.
The 2.4.6 target was sentence length and em-dash density, not volume.

## Change classes

| class | count | notes |
|---|---|---|
| Sentence splits (new sentence boundaries in editable prose) | 51 | 50 -> 101 sentences |
| Em-dash constructions removed | 9 | 5 paired asides, 4 single; each became its own sentence or a comma |
| Non-parallel semicolons resolved to full stops | 21 | 8 semicolons remain, all between parallel clauses (v1-vs-released pairs, the Lean footnote, "Fix m <= X; q does not divide m", the frozen Lemma 4.4 body, the example list in Remark 4.5(i)) |
| Mathematics-carrying parentheticals promoted to sentences (kept) | 4 | Step 2 conductor-uniformity justification; Lemma 4.3's source-citation block; the (5.12)-(5.13) margin figure; Remark 4.5(i) residue classes |
| Audit-log / narration words removed | 6 | see ledger (c) entries |
| Deleted mathematical clause | 1 | see ledger (a) entry |
| Inline math groups merged (no content change) | 2 | see below |
| Logical-precision repairs to my own new prose | 1 | Step 2: positivity of mu_kappa must not read as a consequence of mu_kappa' > 0; restored to "By Stirling, mu_kappa is positive and increasing on [T-h,2T]: mu_kappa'(tau) = ... > 0 for tau >= 1" |

Inline math groups were diffed as a multiset between orig.tex and
unit.tex. Only these differences exist, all intended:
- `$\lambda = \lambda(q)$ ($= 1 - 1/\log\log q$)` merged to
  `$\lambda = \lambda(q) = 1 - 1/\log\log q$` (Scope paragraph);
- `$4\pi b(\log X)^2/ \sqrt{q-1}$` -> `$4\pi b(\log X)^2/\sqrt{q-1}$`
  (a line-wrap space inside the group, removed by rewrapping);
- `$b$`, `$m(\lambda) = 1/\lambda + \lambda/3$`, `$1/\lambda$`,
  `$H(\lambda)$` — ledger entries 1 and 8 below.

## Deleted-fact ledger

1. **(a) duplicated.** Lemma 4.3, proof, end of first paragraph:
   "--- the prime part of $m(\lambda) = 1/\lambda + \lambda/3$, whose
   $1/\lambda$ is the archimedean square of step~(R3); together they are
   the input to $H(\lambda)$."
   Every element is already in Lemma 4.3's own (frozen) statement: "the
   prime part $\lambda/3$ of the moment functional $m(\lambda) = 1/\lambda
   + \lambda/3$ feeding $H(\lambda) = 2 - 1/\lambda - \lambda/3$, the
   $1/\lambda$ being the archimedean square of step~(R3)". Checked
   element by element (prime part; the functional; that it feeds H; the
   identification of $1/\lambda$). The quantitative content of the same
   sentence, "yielding $(\lambda/3)\,\avg N\,(1+o(1))$ after
   normalization", is NOT part of the statement and was retained in place.

2. **(c) process/narration.** "Quantitatively," (Scope paragraph opener).
   No mathematical content.

3. **(c) process/narration.** The word "item" before
   `Proposition~\ref{prop:G3}(b)`, twice (Step 2; adaptation (a)). A
   leftover from an earlier item-label repair; the \ref is untouched.

4. **(c) process/narration.** "device" in "The source's (5.12)--(5.13)
   device evaluates the coefficient at ...". The citation and the
   evaluation point $\lambda_1$ are untouched.

5. **(c) process/narration.** "used" in "the citation for the
   per-character detail used below" -> "... detail below". The citation
   scoping is preserved.

6. **(c) audit-log verb.** "recording that the unimodular factors ..."
   -> "It states there that the unimodular factors ...". The two
   assertions recorded (the factors leave $\mathcal D$ unchanged since
   $|\chi(n)|^2 = 1$ and enter every other bound only through $|a_n|$;
   $\mu_\chi$ satisfies (2.8)-(2.10) with $\ell_1 \to \ell_{1,\chi}$) are
   both retained, now as two sentences.

7. **(b) descriptor, estimate retained.** "the bound" before
   `$\sum_{m \le X} r(m)^{-1} \le 1 + \log q$` in Remark 4.5(iii). The
   inequality itself is retained verbatim.

8. **(d) retained in place.** The standalone `$b$` in "an outer constant
   $b$, defined by $b := L^{-1}\int\varphi^4 \in [1-2w/L,\,1]$" was
   dropped when the two were merged into "an outer constant
   $b := L^{-1}\int\varphi^4 \in [1-2w/L,\,1]$". The symbol is still
   introduced, by its own `:=`, in the same clause.

9. **(d) relocated.** The adjective in "the prime sum terminating at
   $n \le X = \e^L$". It now sits one sentence earlier, in the new
   sentence "The prime density is" that introduces the same object
   $P_{X,\chi}$ before its display.

10. **(c) rhetorical connective.** "but" in Step 3(ii) ("... does not
    apply at this bandwidth (its effective $\lambda$ would exceed $1$),
    but the trivial bound suffices"). Both assertions retained as two
    sentences; the parenthetical carrying $\lambda > 1$ is untouched.

Manual re-verification (audit item 3): a word-level diff of orig.tex
against unit.tex was read in full, and the inline-math multiset diff above
was computed. Every hunk is one of: a sentence split, an em-dash removal,
a semicolon-to-period change, or a numbered ledger entry. Scope words were
checked one by one and are all intact: "exactly two facts", "only
additively", "exactly 1", "at most $X/q+1$", "only after the family
average", "the only step using $q$ prime", "exactly $-2/(q-1)$", "nothing
at all when $X < q$", "every other bound only through $|a_n|$", "empties",
"empty", "no opposite-sign pair exists", "$T$ never enters", "exactly one
of them lies below $q/2$", "at most one partner ... across both signs",
"uniform in $T$", "uniformly in $\lambda$", "nonempty", "only at $m = 1$",
"not at all", "at most one $\Lambda$-weighted fixed point", "exactly when
$T/\log q \to \infty$", "one element per fiber".

## Closing audit results

1. `math_freeze_check.py orig.tex unit.tex` -> **PASS** (no frozen block
   removed, none added).
2. `prose_lint.py unit.tex` -> **zero blocklist hits**, exit 0.
   Repetition report: empty, both before and after (no 6-gram occurring
   three or more times, no near-duplicate sentence pair above Jaccard
   0.7). Additional audit-word sweep for "record", "closure", "campaign",
   "source node", "endgame", "note that", "observe that": zero hits.
3. Manual pass over every deleted mathematical assertion: done, above.
4. Numbers: above.
5. Structural check: dollar signs even, `\begin`/`\end` multiset balanced,
   braces balanced, 11 `\[` / 11 `\]` in both files.

## Sanctioned-edit candidates (NOT executed)

1. **Lemma 4.3's statement is one 77-word sentence** and is now the
   longest sentence in the section. It carries three separable
   assertions: (i) the diagonal coefficient is exactly 1 for prime $q$;
   (ii) the $m = n$ terms reproduce the source's $\mathcal D$ with density
   $l$, in the displayed form; (iii) the normalized value is the prime
   part $\lambda/3$ of $m(\lambda) = 1/\lambda + \lambda/3$, feeding
   $H(\lambda)$. Candidate: keep (i)-(ii) in the statement and move (iii)
   to a short paragraph or remark after it. (iii) is bookkeeping about how
   the lemma is consumed downstream, which by the round-2 rule does not
   belong in a statement. This is also what forced ledger entry 1: the
   proof re-told (iii) because the statement carries it.

2. **Lemma 4.4's statement embeds a proof step.** The parenthetical "(the
   $\chi\chi$-product carries frequency $(mn)^{i\tau}$, so the class
   weight is the same-sign one)" justifies the weight assignment rather
   than stating it. Candidate: move it into the proof's same-sign
   paragraph, where the involution argument uses it.

3. **Two unnumbered display-less paragraphs should be environments.** The
   `\emph{Remark.}` after the notation-on-$b$ paragraph and the
   `\emph{Scope.}` paragraph before Lemma 4.4's proof are plain
   paragraphs: they cannot be `\ref`ed, and they are invisible to
   `math_freeze_check.py` (whose environment list is
   equation/align/gather/multline/theorem/lemma/proposition/corollary/
   definition + the four mirrored envs). Candidate: promote both to
   numbered `remark` environments. Note that this also means the Scope
   paragraph's load-bearing content ($X < q/2$ enters twice; the $X \ge q$
   regime; the rate display normalized by $\avg N$) currently sits in
   unprotected prose.

4. **A bare cross-reference.** Adaptation (a) says "Prop.~5.3 is applied
   once per parity class"; this is `\cite[Prop.~5.3]{paper}`, established
   in the proof's opening paragraph. Candidate: write the citation
   explicitly. Not done here — changing a citation is a mathematics-level
   edit, and the choice between the v1 number (Prop. 5.3) and the released
   number (`\cite[Prop.~4.2]{AF26}`) interacts with the standing rule on
   AF26 citation level.

## Deferred / flagged

- The cross-section deduplication pass (skill: run AFTER tightening, list
  every mathematical point and give it one home) was not run beyond this
  unit's boundary. Within the unit, the only duplicate found was ledger
  entry 1. Points that plausibly recur elsewhere and should be checked by
  whoever runs the global dedup: the $X < q/2$ regime story (Scope
  paragraph here vs. Section 7 / Appendix B.4); the $b$-cancels story
  (notation paragraph here vs. Section 7's proof that (5.10) supplies it);
  the "uniform version as $q \to \infty$ is proved in Section 7" pointer,
  which occurs twice within this unit (Lemma 4.3's proof and the notation
  paragraph on $b$) but for two different objects — the $\mathcal D$
  transfer and the (5.10) weights respectively, so both were kept.
- Remark 4.5(iii) keeps "The versions of this article through 2.4.5",
  per the brief (a dated fact about the proof's history). It was shortened
  from one 85-word sentence to four sentences; the $(\log qX)^3$ bound,
  the fiber-counting method, the $\sum r(m)^{-1} \le 1 + \log q$
  inequality, the $\ll (\log X)^2(\log q)^{1/2}$ consequence, the Lean
  pointer and the constant $16\pi(\log q)^{-\varepsilon_0}$ are all kept.
- The section keeps exactly one footnote (the Lean pointer to
  Appendix A.5, Step 3), unchanged. No repository filenames occur in
  running prose.
