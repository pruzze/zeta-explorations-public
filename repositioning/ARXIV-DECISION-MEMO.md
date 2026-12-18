# The arXiv edition: decisions needed, with a recommendation

17 November 2026, by Claude for Fredrik. One page. It replaces nothing:
the open items are PLAN-HUMAN.md 5/9 ("which repositioned paper") and
7/9 ("theorem hierarchy"); this memo restates them against what has
changed since September and says what Claude would do.

## What has changed since September

- Part I is contained as a statement in Hua–Yang: version 2 of
  arXiv:2608.16034 (24 Aug) and the companion arXiv:2609.27808 (arXiv
  stamp 18 Aug), which gives the Montgomery–Taylor constant at every
  T = (log q)^A, A > 1. Their version 1 preceded our first deposit by
  10 h 52 min. Our claim is independence of the proof as first
  deposited, not priority of the statement.
- Part II is overtaken twice: Johns (weighted family, 0.9322
  unconditional, rebuilt here) and D'Souza (unweighted, 0.7235
  unconditional, 0.9059 from published density theorems; assessed
  here). Theorem S stands as stated and is passed in value.
- ChatGPT's arXiv report (15 Nov) agrees with our own diagnosis: the
  main theorem follows from Hua–Yang, the paper's own contribution is
  spread over transfers and appendices, and "if no substantial
  difference survives the comparison" a technical or expository note
  is the honest form. It asks for a lemma-by-lemma comparison with
  Hua–Yang (our Lemma F against their Lemma 6.2, Proposition 7.1 and
  B.6 against their Lemma 6.3).
- 2.5.1 has corrected every statement found false or unproved as
  printed; the main theorem was never touched.

## Decision 1: what kind of paper (5/9)

(A) The same theorem as an independent proof, 28–32 pages, Part II
and most process material removed (repositioning/PART-I-CUT.md). (B)
The structural paper of the 26 August outline (height floor, Carleman
attainment, function-field obstruction), two gates still unverified.
(C) A short technical note on what is ours: the explicit error budget
and thresholds, the decoupling lemma, the end-effect transfer and the
Lean-checked parts. (D) No arXiv paper; 2.5.1 on Zenodo is the record.

**Recommendation: decide after one piece of work, not before.** The
comparison with Hua–Yang lemma by lemma is the gate that every option
depends on, and nobody has done it. It takes one Fable reader one
session. If it finds two or three contributions that are ours and not
theirs (candidates: the explicit thresholds and error display; Lemma
F's freestanding family second moment; the q-uniform transfer of the
source's Section 5; the Lean-checked identities), then (A) with a
contribution paragraph naming exactly those. If it finds less, then
(C) or (D), and Claude would say so plainly. (B) stays out of this
paper either way: its gates are unverified and it would be a second
paper.

## Decision 2: theorem hierarchy and title (7/9)

Unchanged recommendation: 2/3 as Theorem 1.1, the model case with the
transparent certificate H(λ) = 2 − 1/λ − λ/3; the Montgomery–Taylor
constants (0.6725007…, 0.8362503…) as Theorem 1.2 in Section 1, not
in an appendix. Hua–Yang hold the optimal constant either way, so
leading with it gains nothing and hides the mechanism. Title along
the lines of "Simple zeros of Dirichlet L-functions at
polylogarithmic height, on average over characters to a prime
modulus". Only matters if Decision 1 is (A) or (C).

## Decision 3: Part II

Recommendation: Part II does not go to arXiv. It stays in the Zenodo
record (2.5, and 2.5.1 when released) with a dated note that Johns and
D'Souza have overtaken it; the obstruction paragraphs are corrected
there, not rewritten into a new paper. Confirms the half of the
15 November proposal that was never confirmed separately.

## Endorsement

Not solved by any of the above. arXiv math.NT needs an endorser for a
first submission. Asking anyone before the comparison is done would
be asking them to endorse a paper whose contribution we cannot yet
state. Recommendation: no request until Decision 1 is made.

## What Claude would start next, on a yes

The lemma-by-lemma comparison with Hua–Yang (both papers, all
versions), hostile, by a Fable reader who has not worked on our text,
written to repositioning/HUA-YANG-COMPARISON.md.
