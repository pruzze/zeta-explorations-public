# Assessment of the ChatGPT review of 2.5-draft (family-theorem-v25-referee-review.pdf, 15 Nov 2026)

Run by Fredrik with the reviewer memo (openai-review-prompt-v25.md),
the draft PDF and the four source PDFs. Archived as
external-review/family-theorem-v25-referee-review.pdf (md5
932719e1edb07d7cb38f9ef9e7584d72), six pages. Scope as requested: the
sentences about other papers, each against its source; no re-reading
of Part I. Counts: FATAL 1, SERIOUS 0, MINOR 0, TASTE 0, and about
forty attributions marked correct with page references.

## The one finding: correct, and the error was ours twice

**Finding 1 (Introduction).** The draft said that both versions of
arXiv:2608.16034 add Selberg's family-averaged argument estimate.
Version 1 does not: its (3.3) is Hiary–Zhao's explicit estimate with
the constant 1075 for |t| ≤ 1, followed by "They also recall Selberg's
broader O_ε(1) estimate in a larger height range, but that result is
not needed here." Version 2's (3.3) is Selberg's Theorem 8 "in the
form recalled by Hiary–Zhao" for |t| ≤ q^{1/4−ε}, with "the
qualitative wider range (3.3) is what is needed here". Both versions
use the Hiary–Zhao zero-density estimate (Theorem 3.3, Lemma 3.4).
Verified by me in both extractions (v1 lines 315–323, v2 lines
375–383) before any edit.

How it got there: the sentence is the replacement text adopted in the
second verification pass of this batch (R1 in audit-25/VERIFY-25.md),
which moved "Selberg and Hiary–Zhao" from version 2 to "both
versions" in order to credit the lower floor to the Gevrey decay. The
Gevrey part was right; the Selberg part was not checked against
version 1's Section 3 by the verifier or by me. CHANGES-25.md
recorded that the second-pass fixes "were not read a third time". The
one error the external review found is in exactly that text. The
log entry of 25 August already had the fact ("Selberg's
family-averaged counting … replaces the explicit |t| ≤ 1 argument
bound").

The reviewer's replacement also names a component the draft
compressed away: in version 2 the Gevrey decay lowers the floor, and a
local–remote decomposition of the exterior zeros carries the tail
estimate through the upper, polylogarithmic part of the range (their
abstract; Proposition 9.2; Section 12, "Uniformity through T ≍ Q").
The draft's "and serves the polylogarithmic range as well" credited
that to the Gevrey decay alone. Verified in the version-2 text; no
such decomposition in version 1.

Applied (Introduction): the argument estimate attributed by version;
the zero-density estimate to both; the Gevrey decay for the floor; the
local–remote decomposition for the upper range.

## Suggestions adopted

- **Independence attached to the first deposit.** The reviewer notes
  that "developed independently" is a provenance claim, and that it
  should refer to the argument as first deposited, since the count of
  Lemma 4.4 was replaced on 5 September by the argument that is
  (7.9)–(7.10) of Hua–Yang (the text says so two sentences earlier).
  Introduction: "The proof as first deposited on 17 August 2026 … was
  developed independently." Abstract: "the first deposit of this
  article, with an independently developed proof at polylogarithmic
  height, followed later on the same day." Narrower than before and
  what the record supports. These two sentences are among those
  Fredrik accepts or rewords (PLAN-HUMAN).
- **0.9322 as a lower bound with its source.** Section 9 now reads
  "to at least 0.9322 (his Proposition 7.3)". Johns: p(1) ≥ 0.932282
  by Proposition 7.3, and p(1) = 0.93228… in his text.

## Not adopted

- "Explicitly adding f ∈ L² would make the admissible class fully
  stated." The draft's class is Johns's (1.3) as he prints it (f ≥ 0
  even, supp f ⊂ [−1, 1], ∫ f = 1); the functional contains ∫ f².

## The four clauses the reviewer could not verify, and where the record is

- "developed independently": the repository's log from 11 August; the
  first deposit record. Not checkable from the papers, as the reviewer
  says.
- "Lemma 4.4 has used [the argument] since 5 September 2026": WORKLOG,
  5 September 00:26 (the 2.4.4 baseline) and the commit of that date.
- "the correspondence … began on 19 August": letters/ and WORKLOG,
  19 August 22:16 and 22:40.
- "the versions of this article through 2.4.8 do not cite it":
  `git show HEAD:latex/family-theorem.tex | grep -c 2609.27808` gives
  0 at the 2.4.8 commit.

## Useful data

- **The deposit timestamp.** The reviewer read the Zenodo API: the
  first version record was created 17 August 2026, 13:53:11 UTC.
  Confirmed by me at https://zenodo.org/api/records/21980225
  (`created: 2026-08-17T13:53:11.709957+00:00`, version 2.1-draft).
  The log had "about 13:50". arXiv:2608.16034v1 is stamped 03:01:23
  UTC: ten hours and fifty-two minutes earlier. The article says "some
  hours" and needs no change.
- **arXiv listings** as the reviewer found them: 2608.16034 at version
  2, 2609.27808 at version 1 (submitted 18 August 2026, 05:51:31 UTC),
  2608.13637 at version 2.
- The reviewer confirms the distinction that our own first draft got
  wrong: Johns's constant tending to 1 belongs to the Toeplitz
  majorant on Q-rough vectors, not to the family form on all vectors.
- Theorem 1.1 follows from either Hua–Yang paper as an asymptotic
  statement; "this does not transfer this manuscript's particular
  error accounting or nominal thresholds".

## The three positioning answers

1. Hua and Yang: fair after the Selberg correction; no under-claim.
2. Johns: every statement checked is supported; Sections 9–10 keep the
   open asymptotic P(λ) apart from the unconditional upper-bound route;
   Theorem S as a conditional statement for its own weights is
   legitimate; keep naming the different weights.
3. Part I alone on arXiv: acceptable to a specialist "as a
   contemporaneously developed treatment of the polylogarithmic-height
   prime-modulus family", its value being the uniform transfers, the
   Gevrey estimates, the error accounting and the delimited formal
   verification. Conditions: name those contributions concretely; say
   early that both Hua–Yang papers contain the headline statement with
   stronger constants (and that the companion avoids the zero-density
   deletion); attach independence to the original deposit; keep
   computed window constants and nominal thresholds apart from
   effective thresholds; remove the Part II promises from the abstract
   and the Introduction; "chronology documents the development but does
   not by itself establish a new mathematical contribution". Recorded
   for the arXiv edition (repositioning/PART-I-CUT.md, PLAN A++++++).

## Verification of the three edits

Mechanical gates after the edits: freeze PASS against 2.4.8 (114 old
blocks unchanged, the one added display), lint output identical to
2.4.8's, consistency checker PASS (0 failures, 41 warnings), tectonic
build 49 pages.

## Addendum: the hostile reading of the edits (15 November, 23:40)

A Fable reader checked the three edited passages against the source
texts, with line references. Verdicts: the attribution by version, the
zero-density estimate in both, the Gevrey decay for the floor and the
local–remote decomposition for the upper range SUPPORTED (version 1
has no such decomposition; version 2 calls its predecessor "the
earlier shortcut"); the dates of the abstract, the Introduction and
Section 2 mutually consistent. Four corrections, each checked by me at
the cited lines before it was made:

1. My first wording opened "For the counting denominator at shrinking
   height" and so implied that Selberg's estimate replaced
   Hiary–Zhao's for the shrinking range. The source says the opposite:
   version 2 needs the wider range because its heights grow (it fixes
   ε = 1/5 and uses endpoints up to q^{1/20}). Now: version 1's
   estimate "suffices at shrinking height; the second version, whose
   heights reach fixed powers of log q, uses Selberg's estimate, which
   holds for |t| ≤ q^c with any fixed c < 1/4".
2. "the Gevrey decay of the window" is the decay of the window's
   transform. Reworded.
3. Outside the three passages, in the same chain of dates: Remark
   4.5(iii) said that (7.9)–(7.10) of Hua–Yang was "released on
   24 August 2026". Version 1 has it (17 August), as the Introduction
   and the note of 15 November already say. Inherited from 2.4.8;
   corrected to "in both versions of that paper, the first of
   17 August 2026".
4. Section 9: Johns's Proposition 7.3 certifies the bound with one
   explicit step function (1600 cells, exact rational evaluation); it
   does not optimize. "an explicit step profile at λ = 2 gives at
   least 0.9322, above H_2(2) = 11/12 (his Proposition 7.3)".

Gates after these four: freeze PASS, lint identical to 2.4.8's,
checker PASS, 49 pages.

## Addendum 2: the last reading before the deposit (16 November, 00:05)

Fredrik asked ChatGPT a different question in place of round 2
(whether the document is fit for arXiv; that report concerns the arXiv
edition and is not assessed here), so the round-2 memo was not run.
In its place a second hostile Fable reader checked the five changed
sentences and swept the whole text for other statements that date or
attribute the Hua–Yang ingredients wrongly. Verdict on the five
sentences: SUPPORTED, with source lines (Section 7.2 and the numbers
(7.9)–(7.10) are the same in both versions; Proposition 7.3 at
C = 1, n = 1600, on [−1, 1]). The sweep found one SERIOUS and four
MINOR items; four were applied, each checked by me in the text first:

1. SERIOUS, Section 2, the note of 25 August: "The independent proof
   of Theorem 1.1 given here was deposited on 17 August 2026", read in
   the present tense, contradicts the Introduction, since the proof
   given here has used the argument of (7.9)–(7.10) since 5 September.
   Now: "The proof of Theorem 1.1 as first deposited on 17 August 2026
   predates the Hua–Yang extension".
2. The same note: "the involution argument that Lemma 4.4 now uses"
   was false on the note's own date; now "has used since 5 September
   2026".
3. Proof of Lemma 4.4, the heading of the same-sign classes: the
   parenthesis attributed the treatment of both classes mn ≡ ±1 to
   (7.9)–(7.10), which treats nm ≡ 1. Now "(for the class +1, the
   argument of [(7.9)–(7.10)])".
4. Remark 4.5(iii): the quotation begins "Inversion", as in the source.
5. Not applied: "the floor … from (log q)^{−α}" where version 1 treats
   the exact scales T = (log q)^{−α}; accurate in substance.

Also adopted from that reading: "Selberg's family-averaged estimate".
Gates after these: freeze PASS, lint identical, checker PASS, 49
pages, no overfull box in either document.

Not verified by anyone tonight: Selberg's Theorem 8 and Hiary–Zhao's
Theorem 1 at their own sources (read only as Hua–Yang recall them);
Johns's certificate was not rerun for this check (the rebuild of
johns-assessment/ concerns the Lean side). A note for the record: the
"~15:30 UTC" for our deposit in hua-yang-assessment.md is local time;
the Zenodo record says 13:53:11 UTC.
