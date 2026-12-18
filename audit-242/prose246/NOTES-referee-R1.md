# Unit R1 — Introduction and Sections 1-4 — referee pass (REFEREE-R1.md)

File: `unit.tex` (edited in place); `orig.tex` is the untouched reference.
Unit = `latex/family-theorem.tex` lines 85-1390 (Version 2.4.6-draft).

Closing audit:
- `math_freeze_check.py orig.tex unit.tex` -> **PASS** (45 frozen blocks in
  OLD, 45 in NEW).
- `prose_lint.py unit.tex` -> **zero blocklist hits** (exit 0). One
  repetition-report line survives, `REPEAT x3: at the parameter choice of
  theorem`, pre-existing and the sanctioned vocabulary replacement of the
  style contract; the pre-existing NEARDUP ("The adaptation sits entirely in
  Step~2, at two points." / "The adaptation sits in Step~4 at two points.")
  is gone as a side effect of E8/E9.
- Build check: splicing `unit.tex` back between manuscript lines 1-84 and
  1391-end compiles under tectonic with **zero undefined references**; the
  new `\label{rem:bridge}` and the `\ref{app:decouple}` of F6 both resolve.

## Entry ledger

### Applied

- **A9** — Introduction: "and nothing here has been refereed" deleted from
  "The author takes responsibility for the content, and nothing here has been
  refereed."; sentence closed at "for the content." Title-page note untouched
  (outside this unit).
- **B1** — the Introduction's restatement of Theorem 1.1 replaced by the
  report's sentence, verbatim. Applied to both opening sentences (see the
  note under *Judgement calls*).
- **B2** — "so no form of the Riemann hypothesis enters." ->
  "so no form of the generalized Riemann hypothesis enters."
- **B4** — "They reach the Montgomery--Taylor constant on the prime side by
  different means: ..." -> "They reach the Montgomery--Taylor constant, and
  their prime side proceeds by different means: ..." (verbatim).
- **B5'** — "yields it, hence $11/12$ as $\lambda \to 2$." -> "yields the
  proportion $H_2(\lambda)$ of simple on-line zeros for the
  $W(q/Q)$-averaged family of primitive characters, hence $11/12$ as
  $\lambda \to 2$." (verbatim; the family wording matches Section 9's own
  opening, checked at manuscript line 1936).
- **B6** — the two Introduction sentences on the Montgomery--Taylor variant
  deleted; the surviving pointer written in its self-standing equivalent,
  "The Montgomery--Taylor variant is stated in Appendix~\ref{app:mt}."
  ("That variant" would have had no antecedent after the cut; the report's
  and the coordinator's "or its equivalent" is used here.)
- **B7** — "Corollary~\ref{cor:bridge} restates the theorem in the
  conductor-averaged normalization of Conrey--Iwaniec--Soundararajan,
  restricted to prime conductors." -> "Corollary~\ref{cor:bridge} aggregates
  the theorem over prime conductors in the normalization of
  Conrey--Iwaniec--Soundararajan." (verbatim).
- **B8** — both sites: "the verification model" -> "what was verified and
  how"; "the admissibility audit" -> "the admissibility conditions and
  thresholds".
- **C4** — first use only: "(Lemma~\ref{lem:diag} with step~\textup{(R3)})"
  -> "(Lemma~\ref{lem:diag} with step~\textup{(R3)} of the reduction in
  Section~\ref{sec:reduction})". The later bare "(R5)" and "(R2)" uses are
  left as the entry specifies (first use only).
- **C7** — "..., which delivers a boundary audit. The theorem's $o(1)$ is not
  effective as written, ..." -> "... . The thresholds are not effective
  bounds for Theorem~1.1: its $o(1)$ is not effective as written, ..."
  (verbatim).
- **C11** — footnote: "Section~3.2 of the first is the flat-top limit" ->
  "Section~3.2 of the first reports the flat-top limit".
- **C12** — `\label{rem:bridge}` added to the bridge remark; the single
  citing site "discussed in the closing remark" -> "discussed in
  Remark~\ref{rem:bridge}". A grep over the whole manuscript for "closing
  remark" finds no second citing site, so one citation was repointed, not
  two. `rem:bridge` is not otherwise used in the manuscript.
- **C13** — remark title "[what the bridge does and does not say]" ->
  "[normalization and window alignment]".
- **C14** — "Two further points. The first is a matter of representation."
  deleted, paragraph resumes at "The display above is in raw character
  sums ..."; "The second point is that the windows are per-conductor" ->
  "The windows are per-conductor".
- **D4** — "The Gevrey taper is the window of Section~\ref{sec:setup} and
  Appendix~\ref{app:gevrey}, which is what makes ..." -> "A Gevrey taper is
  also the window of Section~\ref{sec:setup} and Appendix~\ref{app:gevrey};
  it is what makes ..." (verbatim). This deliberately withdraws the
  identification of AF's taper with ours, which is the entry's purpose.
- **E5** — "The counting inequality is a proposition in v1, and an inline
  step of the Theorem~A proof in the released version." deleted.
- **E8** — the "Per-character adaptation" paragraph of Lemma 3.2's proof
  replaced by the report's text, verbatim; item (a) gone, item (b)'s content
  kept as the body of the sentence.
- **E9** — item (b) of Lemma 3.4's "Per-character and conductor adaptations"
  deleted. Consequential wording fix: "The adaptation sits in Step~4 at two
  points. (a) The density input ..." -> "The adaptation sits in Step~4. The
  density input ...". The count "two points" and the "(a)" label had to go
  with the deleted item; leaving "two points" standing would have been a
  false scope word.
- **E10** — "The mechanism ported here is not the source paper's." deleted;
  paragraph begins at "That the negative index ...".
- **E11** — "Regroup one notch finer." -> "Refine the decomposition."
- **E12** — "It is nevertheless a hypothesis on the pair $(D_0, T)$ rather
  than a consequence of the lemma's other data, which is why the statement
  carries it." deleted.
- **E13** — "Only some $c_\varrho > 0$ enters the theorem's shape." -> "The
  theorem needs only that some $c_\varrho > 0$ exists; the value $2/3$
  enters the thresholds alone." (verbatim).
- **E14** — "That remark is the source preprint's; version~2 of \cite{AF26}
  carries a different Remark~7.2 (see the closing notes)." deleted.
- **E17** — all three commentary parentheticals deleted (the $3 = 2^2-(2-1)^2$
  charge gloss; "the eigenvalue form of Montgomery's integrality step"; the
  "neither independence ... nor any control ..." clause).
- **F6** — "not a consequence of Lemma~F" -> "not a consequence of Lemma~F of
  Appendix~\ref{app:decouple}". This is the first occurrence of "Lemma~F" in
  the manuscript (manuscript line 1306; the next is 1579).
- **F10** — "The prime part has no analogue in the source: a single
  $L$-function admits none." -> "The family average of the prime part has no
  analogue in the source, which treats one $L$-function." (verbatim). The
  following sentence "It is estimated on the family average." was deleted as
  a consequence: after the replacement its subject is the family average
  itself, so the sentence became circular. Ledgered below.

### Skipped

- **A8** — *site outside this unit.* "record the division of labour" sits in
  the title-page `\thanks` (manuscript line 50); this unit starts at
  `\section*{Introduction}` (manuscript line 85). The Introduction's parallel
  sentence already read "give the division of labour" before this pass, so
  nothing in the unit matches the quoted text. No action taken.

### Not applied by instruction (left as found)

A6, A7, B9, C5, C10, C16, D6, E6, E7, E15, E16, F8, F9, F13, F14.

## Deleted-fact ledger

Classification: (a) duplicated elsewhere, (b) standard derivation/gloss
intentionally suppressed, (c) process or bibliographic history, (d) fact that
must be retained (then retained or relocated). No (d) arose.

1. **B1**, "Theorem~1.1 concerns the ratio of counts aggregated over the
   $q-2$ non-principal characters modulo $q$, in the normalization of
   Section~\ref{sec:setup}." — the family (the $q-2$ non-principal characters
   mod $q$) and the ratio-of-aggregated-counts reading: **(a)**. Section 1's
   opening ("all $q-2$ non-principal characters $\chi$ mod $q$ are
   primitive") and Theorem 1.1's frozen display
   ($\frac{1}{q-2}\sum_{\chi\ne\chi_0}$ on both sides) carry both; the
   replacement points there by "in the normalization of
   Section~\ref{sec:setup}".
2. **B1**, "unconditionally" in the Introduction's restatement — **(a)**. The
   abstract (title page, outside this unit) states it, and the Introduction's
   next paragraph states the substance: "No positivity is assumed, so no form
   of the generalized Riemann hypothesis enters." The constants
   $2/3 - O(1/\log\log q)$, $5/6 - O(1/\log\log q)$ and both "at least" are
   carried over verbatim in the replacement.
3. **B6**, "The pair $(2/3, 5/6)$ belongs to the flat window profile." and
   "The Montgomery--Taylor profile lifts it to $(0.6725007\ldots,
   0.8362503\ldots)$, the constants of \cite[Thm.~A]{AF26} for $\zeta$." —
   **(a)**. Section 1's "A variant, kept separate." paragraph carries every
   element: the flat profile, both constants, and their identification as the
   \cite{AF26} Theorem~A constants.
4. **A9**, "and nothing here has been refereed" — **(c)**; no mathematics.
   Retained on the title page.
5. **C14**, "Two further points. The first is a matter of representation."
   and "The second point is that" — **(c)**; meta-narration, no mathematics.
6. **E5**, "The counting inequality is a proposition in v1, and an inline
   step of the Theorem~A proof in the released version." — **(c)**;
   bibliographic. Both citations survive in the preceding sentence
   (\cite[Lemma~3.2 and \S6]{AF26}; v1 \cite[Lemma~3.2 and
   Prop.~4.4(ii)]{paper}).
7. **E8**, item (a): "For $\zeta$ the zeros are invariant under both
   $\rho\mapsto\bar\rho$ and $\rho\mapsto1-\rho$. For $L(s,\chi)$ neither
   holds separately, and only the composite $\rho\mapsto1-\bar\rho$ preserves
   the zeros of the same $L$-function ($\overline{L(\bar s,\chi)} =
   L(s,\bar\chi)$, $\chi\leftrightarrow\bar\chi$). The block classification
   uses that composite: off-line zeros pair within one $L(s,\chi)$ with
   $m_{1-\bar\rho} = m_\rho$, on-line zeros stay $1\times1$, and $G_\chi$ is
   real symmetric. This is the content of Lemma~\ref{lem:blocks}."
   - invariance under $\rho\mapsto1-\bar\rho$, $\overline{L(\bar s,\chi)} =
     L(s,\bar\chi)$, $G_\chi$ real symmetric: **(a)**, Lemma~\ref{lem:blocks}
     (frozen statement) states all three.
   - the $1\times1$ / hyperbolic $2\times2$ block classification and
     $m_{1-\bar\rho} = m_\rho$: **(a)**, Step 2 of the same proof performs it
     explicitly, and Section 1 states the off-line pair block.
   - "for $L(s,\chi)$ neither $\rho\mapsto\bar\rho$ nor $\rho\mapsto1-\rho$
     holds separately": **(b)**, standard for a non-real character and used
     by no step; every step invokes Lemma~\ref{lem:blocks}'s invariance, not
     the failure of the two individual maps. This is the one "only" lost in
     the unit (24 -> 23).
   - "matrix algebra, then arithmetic on integer counts" and "at two points":
     **(b)**/count adjustment; "two" is false once (a) is gone.
8. **E9**, item (b): "For $\zeta$ the zeros are conjugate-symmetric, and the
   source disposes of $\gamma\le0$ as a single block. For $L(s,\chi)$ with
   $\chi$ complex the zero multiset is not conjugation-invariant, so the
   third block is handled by the $\chi\leftrightarrow\bar\chi$ reflection
   above, at no cost by the uniformity of $A_0$."
   - the reflection handling of the third block: **(a)**, Step 4 of the same
     proof states it in full ("The third is counted by the same hypothesis
     applied to $\bar\chi$: $\overline{L(\bar s,\chi)} = L(s,\bar\chi)$ maps
     the zeros of $L(s,\chi)$ with $\gamma\le0$ bijectively onto those of
     $L(s,\bar\chi)$ with $\gamma\ge0$, and $A_0$ is uniform over the
     characters mod $q$").
   - "at no cost by the uniformity of $A_0$": **(a)**, surviving item (a) of
     the same paragraph says "$A_0$ is one constant for all $\chi$ mod $q$",
     and Corollary~\ref{cor:tail}'s statement repeats it.
   - "the source disposes of $\gamma\le0$ as a single block": **(c)**, source
     comparison; no fact of this proof.
9. **E10**, "The mechanism ported here is not the source paper's." — **(c)**;
   no mathematics. The attribution that follows (Bombieri \cite{Bom00},
   \cite[\S3]{AF26}, the source's Proposition 4.1) is untouched.
10. **E12**, "It is nevertheless a hypothesis on the pair $(D_0, T)$ rather
    than a consequence of the lemma's other data, which is why the statement
    carries it." — **(a)**. The hypothesis $1 \le D_0 \le T/4$ is in
    Lemma~\ref{lem:tail}'s frozen statement and is displayed two sentences
    earlier as condition A6, with "without which the block $j\le T$ is not
    controlled" retained.
11. **E14**, "That remark is the source preprint's; version~2 of \cite{AF26}
    carries a different Remark~7.2 (see the closing notes)." — **(c)**;
    version control. The citation itself is \cite[Remark~7.2(iii)]{paper}
    (the v1 key), and Section 2's note of 4 September 2026 describes AF26
    v2's Remark 7.2 in full.
12. **E17(i)**, "(the charges $3 = 2^2-(2-1)^2$ per simple on-line zero and
    $4 = 2^2$ per other site are the eigenvalue form of $(m-1)(m-2)\ge0$)" —
    **(a)** for the numbers (the charges 3 and 4 stand in the frozen display
    immediately above, $-3s_1 - 4s_2 - 4p$, and in the arithmetic
    $3s_1+4s_2+4p \le s_1+2N_\chi(I')$ that follows), **(b)** for the
    identification with $(m-1)(m-2)\ge0$, which no step uses.
13. **E17(ii)**, "the eigenvalue form of Montgomery's integrality step" —
    **(b)**; gloss on $(x-1)^2\ge0$, which is retained together with
    "sharpness exactly at multiplicities $1$ and $2$".
14. **E17(iii)**, "neither independence of the $\ell_{\gamma_\rho}$ nor any
    control of the individual pair-block traces is needed" — **(a)**; the
    retained "Only $\tr Q'$ and $n_+(Q')$ enter." is the same assertion in
    positive form.
15. **F10 follow-up**, "It is estimated on the family average." — **(a)**;
    the replacement sentence ("The family average of the prime part has no
    analogue in the source ...") and Step 3's own heading, "\emph{Step 3: the
    prime part, averaged.}", carry it, and Step 3 estimates
    $|\avg_\chi\int S\,P_{X,\chi}|$ explicitly. Deleted because after the F10
    replacement its subject is the family average itself, making the sentence
    circular.

## Scope-word audit (orig vs unit, case-insensitive counts)

Unchanged: all (15), exactly (11), nonempty (1), empty (2), at most (11),
at least (3), for every (10), some (1), unique (0), every (26), three (5),
four (3).

Changed, each accounted for above:
- **only** 24 -> 23 — ledger 7 (E8(a), "only the composite ... preserves").
- **uniform\*** 26 -> 25 — ledger 8 (E9(b), "by the uniformity of $A_0$";
  the fact survives twice).
- **single** 8 -> 6 — ledger 8 ("as a single block") and F10, where "a single
  $L$-function" became the report's "one $L$-function". "A single character
  with an off-line zero high in the strip" is untouched.
- **two** 23 -> 20 — E8 "at two points", E9 "at two points" (both counts made
  false by the deletions the entries prescribe) and C14 "Two further points".
  "The same inequality is written two ways" is untouched.
- **unconditionally** 2 -> 1 — ledger 2. The survivor is the AF26 Remark 7.2
  report in Section 2, which is unrelated.

No inequality, constant, threshold or numerical value was deleted anywhere in
the unit; the freeze check confirms no display, theorem, lemma, corollary,
definition or tabular block changed.

## Judgement calls and observations for the coordinator

1. **B1 span.** The report's line range (92-95) covers only the "It states
   that ... unconditionally." sentence, but its replacement text is a full
   sentence beginning "Theorem~1.1 states that, in the normalization of
   Section~\ref{sec:setup}, ...". Applying it to that sentence alone would
   have produced "in the normalization of Section~\ref{sec:setup}" twice in
   consecutive sentences. It was therefore applied to both opening sentences,
   verbatim, with the two deleted facts ledgered at 1 and 2 above.
2. **B6 pointer.** Keeping "That variant is stated in Appendix~\ref{app:mt}"
   verbatim would have left "That variant" without an antecedent once the two
   preceding sentences went. The self-standing equivalent was used, as the
   coordinator's instruction allows.
3. **E9 count repair.** Deleting item (b) forced "at two points" and the
   "(a)" label to go; the same repair was needed in E8, where the report's
   own replacement text already removes the count.
4. **C6** (listed as already applied) is applied at two of its three sites.
   "The numerical checks cited in this section are recorded in ..." (unit
   line 175, manuscript line 259) still reads "are recorded in". Left
   untouched per instruction. It is not a `prose_lint.py` blocklist term, so
   the lint still passes.
5. **A8** is reported as skipped above; its site is on the title page.
6. Line re-wrapping to the file's ~72-column convention was done on every
   paragraph touched. A whitespace-normalized token diff confirmed that the
   re-wrap pass changed no text other than the F10 follow-up deletion.
