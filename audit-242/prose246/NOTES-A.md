# Unit A — front matter of latex/family-theorem.tex (2.4.6 style pass)

Scope: unnumbered Introduction; §1 "Setup and statement" (conventions,
Theorem 1.1, Status, variant, Admissibility, explicit error display,
Corollary 1.2 with proof, Remark 1.3); §2 "Relation to prior work"
(three dated notes). Contract: `.claude/skills/math-prose/SKILL.md`
(all three rounds) + `repositioning/fullpass/PROTOCOL.md` + the 2.4.6
sentence-length / em-dash / register rule.

## Verification

- `python3 scripts/math_freeze_check.py orig.tex unit.tex` — **PASS**
  (theorem, corollary and all display blocks byte-identical).
- `python3 scripts/prose_lint.py unit.tex` — **zero blocklist hits**,
  zero repeated 6-grams, zero near-duplicate sentences (exit 0).
- Independent invariance checks (beyond the freeze script):
  - inline math: 276 → 276 segments, multiset identical except one
    whitespace normalisation inside `$\widehat\varphi(\xi) := \int
    \varphi(u)\e^{-iu\xi}\,du$` (a line break inside math removed;
    TeX-identical).
  - numeric tokens 430 → 431 (the one addition is "3.2" in the
    footnote sentence that now names `\S3.2` explicitly); `\ref` 52 →
    52 identical; `\cite` 15 → 15 identical; `$` and brace counts
    unchanged.
  - the frozen `\emph{Version 2.4.6.}` paragraph: byte-identical.
- Audit-word sweep over the final file: no hit for *record claim*,
  *the cell*, *source node*, *campaign*, *closure/closed*, *import
  obligation*, *blind adjudication*, *outcomes only*, *not a
  competitor / competes*, *the record of*, *endgame*, *load-bearing*,
  *machinery*. "certificate" survives only as `rank--trace
  certificate` (×2), `the certificate of Lemma~\ref{lem:ranktrace}`
  (×1) and the filename `certificate-empirical-check.md` (×1).

## Numbers

Method: comments and displays stripped, `$...$` replaced by one token,
sentences split at `. ` boundaries, em dashes = `---` plus U+2014
outside math.

| | before (orig.tex) | after (unit.tex) |
|---|---|---|
| prose words (math token counted) | 2640 | 2632 |
| prose words (math token excluded) | 2365 | 2357 |
| raw `wc -w` | 3281 | 3259 |
| sentences | 84 | 157 |
| **words / sentence** | **31.4** | **16.8** |
| em dashes | 20 | **0** |
| em dashes / 1000 words | 7.6 | **0.0** |
| sentences > 25 words | 52 | 19 |
| sentences > 30 words | 42 | 10 |
| longest sentence | 112 w | 46 w |

The register models sit at 15–22 words/sentence; the unit now reads at
16.8. Of the ten sentences still above 30 words, three are frozen text
(46 w and 32 w inside the Corollary 1.2 statement, 41 w in the frozen
Version 2.4.6 paragraph) and two are artefacts of the measurement
(a single sentence interrupted by a display is counted whole).

## Change classes

| class | count | sites |
|---|---|---|
| Sentence splits, no words deleted (S) | 73 net new sentence boundaries | every paragraph; heaviest in Remark 1.3 (112 w → 5 sentences), §2's 4 September note (110 w → 4 sentences), the Introduction's argument paragraph (75 w → 3), the §1 counting-notation block (110 w → 4) |
| Em-dash chains dissolved (E) | 13 sites / 20 dashes → 0 | Gram-matrix apposition; counting notation; ramp footnote; Status list; variant constants; proof's "uniform" gloss; proof's raw-sums apposition; remark's composite-moduli clause, non-aligned-windows clause, window-shape pair, family-axis pair; §2's "outcomes only" pair and "remark's route" pair |
| Register / fixed vocabulary replacements (R) | 13 | "certificate" → `rank--trace certificate` ×2; "the dated record of" → "dates"; "records, as outcomes only" → "states without proof"; "remain the record" → "remain available"; "remains the record of the independent proof … whose deposit precedes" → "was deposited before"; "competes with" → "implies"; "acknowledgements record that" → "state that"; "The numerical records cited" → "The numerical checks cited … are recorded in"; "deliberately kept separate" → "kept separate"; "a different prime-side architecture" → "on the prime side by different means"; "mathematically fine" → "legitimate"; "neighbour the theorem" → "are adjacent to the theorem"; "records the division of labour" → "give the division of labour" |
| Mathematics-carrying parentheticals promoted to sentences/clauses (P) | 4 | the flat-vs-MT profile parenthetical closing the ramp paragraph (3 sentences, still in the paragraph); the "``uniform'' here means…" gloss in the proof of Corollary 1.2; "(the normalization of Section 1)" → "in the normalization of Section 1"; the ramp footnote (one 63-word sentence → three sentences, every file name and number kept) |
| Dangling cross-reference repairs (X) | 2 | "the positioning paragraph of the extended summary" → "the Introduction"; "the conductor-averaged one of the extended summary's first axis" → "the conductor-averaged one". `grep -n "extended summary" latex/family-theorem.tex` returns exactly these two sites in the whole manuscript: the extended summary was replaced by the Introduction and both pointers were dead |
| Deletions of running prose (D) | 4 | see ledger (c)/(a) entries below |

Nothing in the theorem, the corollary, any display, any constant, any
date or any scope word was changed. Scope-word watchlist diffed
explicitly: *all, only, exactly, empty, uniform(ly), at most, at
least, for every, some, single* — every occurrence preserved,
including the load-bearing "only" in "The weight becomes $W(q/Q)(q-2)$
**only** when the inner sums are read as per-modulus averages".

## Deleted-fact ledger

Every deletion or reshaping of a sentence carrying mathematics or a
dated fact, classified (a) duplicated elsewhere, (b) standard
derivation suppressed, (c) history/process, (d) retained/relocated.

1. **(a)** Introduction ¶1, "and that variant is stated, *with its
   window constants derived*, in Appendix D" — the derivation clause
   deleted; §1's variant paragraph now carries "stated in Appendix D,
   **where its window constants are derived**".
2. **(a)** §1 ramp paragraph, "the two conventions are computed side
   by side" deleted from the main-text sentence (which now reads "is
   measured in the repository"). The footnote states it and names the
   file: `certificate-empirical-check.md` §6.
3. **(c)** §1 Status, "that earlier versions declared open" deleted.
   Version history; the mathematical content (which three analytic
   inputs are Propositions G1–G3) is stated in full.
4. **(c)** §1 variant heading, "deliberately" deleted (process).
5. **(d)** §1 admissibility, "what that appendix delivers is a
   boundary audit" relocated into the preceding sentence as "collected
   in Appendix E, which delivers a boundary audit"; the
   non-effectivity sentence stands alone, unchanged in content.
6. **(d)** §1 ramp footnote: the parenthetical "(the latter the
   flat-top limit of the second moment, 1.41088 against
   m(0.9) = 1.41111, checked per character over 8·10⁴ instances)"
   becomes its own sentence naming §3.2. All three file names, both
   section numbers, both constants and the instance count retained.
7. **(d)** §1 Gram matrix, "— the bilinear product, not the
   sesquilinear one:" becomes "The product is the bilinear one, not
   the sesquilinear one." (a mathematical assertion, kept as a
   sentence of its own).
8. **(d)** Proof of Corollary 1.2, the meaning of "uniform" (a single
   function ε(q) → 0 with no hidden dependence on λ or the character;
   the table argues q-freeness, not a numerical constant) moved out of
   the citation parenthesis into a following sentence, verbatim.
9. **(d)** Remark 1.3, "neither follows from nor **competes with**"
   → "neither follows from nor **implies**". Equivalence check: the
   two clauses that follow assert non-implication in both directions
   ("their 56%–60.44% says nothing about prime conductors
   specifically", "the 2/3 here says nothing about the full conductor
   family"), so "implies" is exactly the relation the passage
   supports; "competes" is not a mathematical relation.
10. **(d)** Remark 1.3, the em-dash clause "— whose treatment by the
    present method would require the family trace and second moment
    over composite moduli (where imprimitive characters enter)"
    becomes a sentence; both facts kept.
11. **(d)** Remark 1.3, the window-shape comparison (CIS2
    (log Q)^6 ≤ T ≤ (log Q)^A, Sono (log Q)^2 ≤ T ≤ (log Q)^A, "the
    latter with the same lower exponent as here") moved from an
    em-dash aside into its own sentence, unchanged.
12. **(d)** Remark 1.3 / §2, the two "extended summary" pointers: the
    first repointed to the Introduction (whose third paragraph is the
    positioning text), the second dropped, its mathematical content
    ("the conductor-averaged family, not the fixed prime modulus of
    Theorem 1.1") retained in place. See change class X.
13. **(d)** §2, 25 August note: "under independent check by Hua and
    Yang at the time of this deposit" moved out of the DOI parenthesis
    into a sentence; DOI and date untouched.
14. **(d)** §2, 25 August note: "the versions of 17–24 August under
    the concept DOI of this deposit remain the record" → "remain
    available under the concept DOI of this deposit"; "This deposit
    remains the record of the independent proof of Theorem 1.1, whose
    deposit precedes the Hua–Yang extension" → "The independent proof
    of Theorem 1.1 given here was deposited before the Hua–Yang
    extension". Both facts (the proof is deposited here; its deposit
    precedes theirs) preserved.
15. **(d)** §2, 4 September note: "records, as outcomes only — … —"
    → "states without proof", with the three qualifications (details
    omitted; outside the Lean formalisation; described as checked by
    independent derivations) kept as a closing sentence. The variant's
    specification is redistributed over three sentences with every
    item intact: primitive characters mod q ≤ Q, weights (1 − q/Q)²,
    proportions ≥ 0.811 and ≥ 0.905 unconditionally, the weighted
    large-sieve constant 1.263… times the number of harmonics in place
    of the Montgomery–Vaughan diagonal bound for X ≤ Q^{2−ε},
    bandwidth raised to 3/2, Gevrey taper in place of the C² ramp so
    that the tail estimate holds for T a power of log Q.
16. **(d)** §2, 4 September note: "which the certificate of
    Lemma 3.2 tolerates, the second moment entering with a minus sign"
    kept as "…tolerates, **with** the second moment entering with a
    minus sign". Deliberately not rewritten as "because": the original
    asserts no causal link and none was added.

No entry is class (b): no derivation was suppressed in this unit.

## Sanctioned-edit candidates (not made; for the restructure)

1. **Corollary 1.2's statement** carries a 46-word sentence
   ("Throughout, ε₀ of Section 1 is fixed and enters via T_q and the
   threshold q₀: …") and an example-style parenthetical ("(raw-count
   sums over all primes q ≤ Q; this reading provides the closest
   raw-count analogue within the prime-conductor subfamily)").
   Splitting the first and moving the second to the remark is a
   statement edit; frozen here.
2. **Theorem 1.1** opens "With the above choices", i.e. its
   hypotheses live in a page of conventions. A restructured paper
   should carry q prime, q ≥ 5, T = (log q)^{2+ε₀} and λ = λ(q) in
   the statement.
3. **Remark 1.3 has no `\label`**, yet the proof of Corollary 1.2
   refers to it as "the closing remark". Add a label and a `\ref`.
4. **Remark 1.3's title**, "[what the bridge does and does not say]",
   is chatty for a numbered environment; and its body (~430 words) is
   two remarks (normalization/representation; window alignment).
5. **The `\emph{Version 2.4.6.}` paragraph** is a changelog entry
   inside the article. It belongs in a version note or the repository;
   frozen for this pass.

## Deferred / flagged

- **Dedup, pending the separate pass** (information preserved on
  purpose): the Montgomery–Taylor variant is described in the
  Introduction ¶1 and again in §1's "A variant" paragraph; the
  placement of Corollary 1.2 in the CIS normalization is stated in the
  Introduction ¶1 and again in Remark 1.3's opening. The linter finds
  no near-duplicate at threshold 0.7, and the Introduction is a
  summary, so both keepers stand until the restructure decides.
- The Introduction was written the day before this pass and needed
  polish only: five paragraph-level rewrites, all sentence splits plus
  the "certificate" and "the dated record of" replacements.
- `\texttt{}` file names survive at exactly one footnote in §1 (the
  protocol ceiling of one terse footnote per section); §2 and the
  Introduction contain none.
