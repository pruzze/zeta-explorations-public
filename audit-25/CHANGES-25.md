# Version 2.5: the change record

15 November 2026. Baseline: 2.4.8-draft (content commit `c5311a2`).
Version 2.5 records the developments of 18 August to 15 November 2026
and changes no statement, constant or proof of Part I. Sources read
for the batch: `hua-yang-companion-assessment.md`,
`johns-assessment/README.md`, and the two papers themselves
(`external-review/THIRD-PARTY-MANIFEST.md`). Verification of the
batch: `VERIFY-25.md` in this directory.

## What changed, by location

| Location | Change |
|---|---|
| Abstract | Hua–Yang: both papers named with their dates (arXiv:2609.27808, arXiv date 18 August 2026; version 2 of arXiv:2608.16034, 24 August 2026; its version 1, at shrinking height, 17 August 2026); "the proof given here, at polylogarithmic height, … first deposited later on the same day" in place of "deposited before that extension"; "with a zero-density input" dropped, since the companion does not use one. Part II: "for a conductor-averaged family" added; one clause on Johns's unconditional bound. |
| Introduction, the paragraph on adjacent results | A clause on Johns for the conductor-averaged class. The Hua–Yang passage rewritten: version 1 (shrinking height), version 2 and the companion named separately; what each adds to the shared architecture; the involution argument dated to both versions of their first paper; the deposit date placed after version 1 and before the other two. |
| Introduction, the Part II paragraph | One sentence on Johns with a pointer to Section 9. |
| Section 2, "Relation to prior work" | A note dated 15 November 2026, two paragraphs: the companion (statement, method as the paper describes it, what it cites, the dates against our deposit and against the correspondence); Johns (family, weights, statements, formalization status, what was and was not checked here). The notes of 25 August and 4 September are untouched. |
| Section 7, closing paragraph | A clause after "remains open" pointing to the paragraph of 15 November in Section 9. |
| Section 9, "Part II outlook" | The closing sentence of the paragraph on Remark 7.2 of Alpöge–Furman removed (ledger below); a paragraph dated 15 November 2026 on Johns's route: the certificate with a majorant, the constant profile and this article's closed form, the three steps, the constants for the three weights, the relation to the obstruction analysis and to Theorem S. One new display (Johns's extremal problem). |
| Code, data and provenance | Version stamp; `audit-247/` and `johns-assessment/` named. |
| Bibliography | `HY26b`, `Johns26`. |
| Title page | Version 2.5-draft, November 15, 2026. |
| Review package | Stamps; a scope note for Version 2.5. |

## Deleted-fact ledger

One sentence containing mathematics was deleted.

- Section 9: "If the remark's omitted details hold, that family admits
  an unconditional completion without zero-free-strip input, at the
  price of the constant." Classification: (d), a fact to be retained
  in corrected form. The retained part (an unconditional completion
  without strip input exists for a conductor-averaged family) is now
  stated with proofs to cite, in the paragraph that follows; the
  dropped part ("at the price of the constant") is false as a general
  statement about the route: with weights spread evenly over the
  scales of the conductor the large-sieve constant tends to 1
  (Johns, Theorem 1.1). The remark's own constant 1.263 and its
  proportions 0.811 and 0.905 remain in the paragraph above and in
  Section 2's note of 4 September.

One clause was shortened.

- Abstract: "by the same architecture with a zero-density input".
  Classification: (a), duplicated elsewhere. The zero-density input
  (Hiary–Zhao) is attributed to arXiv:2608.16034 in the Introduction;
  it is not an input of the companion, so the abstract's joint
  sentence cannot carry it.

## Verification of the batch (VERIFY-25.md)

Two passes by a hostile Fable reader against the three sources.

First pass: FATAL 0, SERIOUS 2, MINOR 8, TASTE 5.

- S1 (Section 9). The first draft said that Johns proves a large sieve
  inequality for the weighted family with constant tending to 1. His
  paper says that Theorem 1.1 does not go through that inequality: the
  constant tending to 1 belongs to a positive semidefinite Toeplitz
  form that dominates the family form only on Q-rough vectors
  (Propositions 6.21 and 6.24, Lemma 6.22); for the family form on all
  vectors he proves 1.2688, which is his Theorem 1.2 (0.8859).
  Checked by me in his TeX source (line 747) and corrected; the same
  wording in `johns-assessment/README.md` §4 corrected with a dated
  note.
- S2 (abstract, Introduction, Section 2). The dates given set the first
  deposit against 18 and 24 August and omitted that version 1 of
  arXiv:2608.16034 appeared on 17 August at 03:01 UTC, about eleven
  hours before the deposit, with the compression, the orthogonality
  step, (7.9)–(7.10), the rank–trace inequality and the variational
  step, at shrinking height. Checked by me in the version-1 PDF. The
  three places now name version 1, and the priority the text claims is
  confined to polylogarithmic height.
- M1–M8: a lost referent ("an unconditional completion"), the scope of
  the O(Q^{-A}) statement, the range of 0.7224, two pointers, missing
  "at least" and limits, three sentences of the unchanged text
  (the conductor-averaged class in the Introduction; "remains open" at
  the end of Section 7; "this deposit" in the note of 25 August),
  `audit-25/` in the provenance note, repetitions. All executed, M8 in
  part: the dates in Section 2 are the record and stay.

Second pass on the revised text: FATAL 0, SERIOUS 1, MINOR 1, TASTE 3.

- R1 (Introduction). A sentence inherited from 2.4.8 credited the
  floor of Hua–Yang's version 2 to Selberg's estimate and the
  Hiary–Zhao zero-density estimate. Both are already in version 1,
  whose floor is (log q)^{-α}; what lowers the floor in version 2 is
  the Gevrey decay of the window (their §12: "The Gevrey estimate
  removes the fixed-power requirement"). Checked by me in both PDFs.
  The error was in 2.4.8 and became visible once version 1 was named;
  the verifier's replacement text is adopted.
- R2 (Section 9). "remain without a published proof" replaced by what
  the sources support: stated there without proof, and not among
  Johns's results (his §8.6).
- R3 adopted (the order of the two events of 17 August in the
  abstract). R4 and R5 not adopted: the rounded constants lie below the
  certified values, and the repeated dates of Section 2 are the record.

The fixes of the second pass were not read a third time by an
independent reader: R1 and R2 are the verifier's own wording, and R3
is a restatement of two dated facts.

Correction, 15 November, late evening. That decision was wrong, and R1
above is half wrong as written: "both are already in version 1" holds
for the Hiary–Zhao zero-density estimate and not for Selberg's
estimate. Version 1 uses Hiary–Zhao's explicit argument estimate for
|t| ≤ 1 and says Selberg's "is not needed here"; version 2 uses
Selberg's in the range |t| ≤ q^{1/4−ε}. The replacement text adopted
under R1 therefore put a false attribution into the Introduction. The
external review found it (next section).

## Third pass: the external review (external-review/openai-critique-v25.md)

ChatGPT, with the reviewer memo and the four source PDFs: FATAL 1,
no other finding, about forty attributions confirmed with page
references. Three edits, each verified at source by me before it was
made:

| Location | Change |
|---|---|
| Introduction | The argument estimate attributed by version (Hiary–Zhao's explicit estimate for \|t\| ≤ 1 in version 1; Selberg's in version 2); the Hiary–Zhao zero-density estimate to both; in version 2 the Gevrey decay for the floor and a local–remote decomposition of the exterior zeros for the polylogarithmic range, in place of "and serves the polylogarithmic range as well". |
| Introduction, abstract | Independence attached to the first deposit: "The proof as first deposited on 17 August 2026 … was developed independently"; "the first deposit of this article, with an independently developed proof at polylogarithmic height, followed later on the same day". |
| Section 9 | "raises H_2(2) = 11/12 to at least 0.9322 (his Proposition 7.3)" in place of "the optimal profile … raises … to 0.9322". |

Ledger for the first edit. Deleted: "which give access to shrinking
height", said of Selberg's estimate and the zero-density estimate
jointly. Classification (d), retained in corrected form: the sentence
now opens "For the counting denominator at shrinking height" and
assigns the |t| ≤ 1 estimate to version 1. Deleted: "and serves the
polylogarithmic range as well", said of the Gevrey decay.
Classification (d), corrected: the upper range is carried by the
local–remote decomposition (their Proposition 9.2 and Section 12).

A hostile Fable reading of these edits followed, and it corrected
them in four places (the scope of "at shrinking height"; "decay of the
transform"; the date in Remark 4.5(iii), which said that (7.9)–(7.10)
was released on 24 August where version 1 of 17 August has it; "an
explicit step profile" for Johns's Proposition 7.3, which certifies
and does not optimize). Each was checked by me at the cited source
lines before it was applied; the list is the addendum of
external-review/openai-critique-v25.md. Remark 4.5(iii) is the one
change of 2.5 inside Part I: a date in a remark, no statement, display
or constant.

Last reading before the deposit (16 November, 00:05; addendum 2 of
the critique): a second hostile Fable reader found the five changed
sentences supported and, sweeping the whole text, four more places in
the same chain of dates and attributions: two sentences of the note of
25 August in Section 2 (the present-tense "independent proof … given
here"; "now uses", false on the note's date), the heading of the
same-sign classes in the proof of Lemma 4.4 (the attribution is to the
class +1), and the capital of the quotation in Remark 4.5(iii). The
changes of 2.5 inside Part I are therefore three, all attributions or
dates in prose: Remark 4.5(iii) twice and that heading. No statement,
display or constant. The version stamp is 16 November 2026.

The deposit timestamp is now verified: the Zenodo record 21980225 was
created 2026-08-17T13:53:11 UTC (API, read 15 November), ten hours
and fifty-two minutes after arXiv:2608.16034v1.

Not verified by either pass: the proofs in the three papers; the
Zenodo timestamps (ours is taken from WORKLOG, Johns's from his git
log); the arXiv announcement date of 2609.27808, which is why the
article says "an identifier of September 2026" and no more.

## Mechanical gates (15 November, after the second pass and again after the third)

- `scripts/math_freeze_check.py` against 2.4.8: article 114 blocks old,
  115 new, none changed or removed, one added (the display of Section
  9); review package 15 and 15. PASS.
- `scripts/prose_lint.py`: output identical to 2.4.8's.
- `scripts/check_consistency.py`: PASS, 0 failures, 41 warnings (the
  count of 2.4.8).
- tectonic builds both documents without errors or undefined
  references: 49 and 21 pages.

## Not done in 2.5, on purpose

- No restructuring. The repositioned paper (PLAN-HUMAN, 5/9 and 7/9)
  is the arXiv edition, and `repositioning/PART-I-CUT.md` lists what a
  cut of Part I out of this text touches.
- The claims of 6 October 2026 about a zero-free half-plane are not
  mentioned in the article: they are known to this repository from
  secondary sources only (`literature-sweep-2026-11.md`).
- The chain-mode round with fresh readers asked for in the 2.4.8 log
  entry is scheduled for the arXiv edition.
