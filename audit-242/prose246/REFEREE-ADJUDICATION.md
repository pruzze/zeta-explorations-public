# Adjudication of the three hostile referee reports on 2.4.6 (6 Sep 2026)

Readers (Fable, two roles each: invariance of prose-borne mathematics
against 2.4.5, and the terse specialist of the style contract):
`REFEREE-R1.md` (front matter, §1–4), `REFEREE-R2.md` (§5–10, closing
notes, bibliography), `REFEREE-R3.md` (Appendices A–E). Totals:
FATAL 0, SERIOUS 16, MINOR 83, TASTE 71.

**Role-1 verdict, all three readers:** the sentence-level prose pass
changed no mathematical assertion anywhere; every ledger destination
held except five unledgered deletions (R1 B10; R2 S7-4, C-1, C-2; and
the Introduction's version-control paragraph), all restored below. The
SERIOUS findings are (i) descriptions of Lemma 4.4 that were true of
2.4.5 and false of 2.4.6 (the Lean claims of the abstract, the Step-3
footnote and the §5 footnote; "case (iv)" in B.3; "at ε₀ ≥ 1" in
Corollary 3.5's proof; the T-hypothesis in Appendix E), (ii) defects in
the text newly written for 2.4.6 (Proposition 5.1(b), (d) and its
conclusion; Proposition 7.1's statement and proof pointer; "the table"
in Corollary 1.2's proof), and (iii) three pre-existing referee-level
exposures (Appendix E's completeness claim; the repository-proved
statements of §9–10).

## Executed by the coordinator (mathematical or structural; script `tier1.py`, 96 replacements)

R1: A1 (abstract: "finite and combinatorial components of the proof"),
A2/A4, A3/A5, B3 (m ≠ n), B10 (fixed-modulus requirements and the
disjointness line restored, Dickinson "uniform in q"), C1, C2, C3,
C6, C8, C9, C15 (Sections 3, 4 and 6 at fixed λ; §6 runs at fixed λ
per its own import convention), C17, D1, D2, D3 (the §2 version line
deleted; the threshold move now in Remark 4.5(iii)), D5 (relocated to
§9), E1, E2, E3, E4, F1, F2, F3, F4, F5, F7 (b enters as the factor
b ≤ 1 of the Scope paragraph and through ∫Φ² = 2πbL), F11, F12, F15.

R2: S5-1, S5-2 (**decision: option (ii)** — the taper terms a, b =
1 − O(1/L) and m(λ₁) − m(λ) = O(1/L) are errors of the chain relative
to H(λ(q)); Proposition 5.1 gains item (h) and concludes o(1) =
O((log q)^{−ε₀}) + O(1/log q); the explicit error display of §1 has its
remainder weakened from O((log q)^{−1−ε₀}) to O(1/log q), with the
sentence after it naming the taper terms and noting that they decay
more slowly than the buffer term for ε₀ > 1; "beyond which the buffer
is the largest explicit error" becomes "the larger of the two".
Theorem 1.1, condition A8, Table 2 and the crossovers are unaffected;
the 2.4.5 display was over-precise and this is recorded in
V246-changes.md), S5-3, S5-4, S5-5 (item (d) and its proof), S5-6,
S5-7, S5-8, S5-9, S5-10, S5-11, S5-12 (bibliography entry HowFound),
S6-1, S6-2, S6-8, S7-1 (proof outline re-pointed at B.6, the
transcription fact moved from the statement into it; B.6's two
back-pointers re-pointed), S7-2, S7-3, S7-4 (restored), S7-5 (names
moved to the closing note), S8-1 (one sentence kept as the single
home of acyclicity), S9-1, S9-2 (with D5's relocated clause), S9-3
(identifiers moved to A.5), S9-5 (wording downgrade), S10-1 (locator
only), S10-2, C-1, C-2 (restored), C-3, C-5, C-6, C-7.

R3: A-1, A-2 (the measured object named per PHASE3 M5), A-3 (A.5 now
says the involution and the AM–GM step are not formalized), A-4,
B-1, B-6, B-7, C-1 (the a fortiori inverted, per R3's check of step
(C.2)), D-1, D-2, D-4 (Table 3 row label; a tabular block, changed
deliberately), D-5, D-10 (rewritten with a verifiable argument; the A8
roots under the variant's budget were recomputed as 10^15.05, 10^7.40,
10^4.65 against the flat 10^15.10, 10^7.42, 10^4.66, same D₀),
E-1, E-2, E-3, E-4, E-5, E-6, E-7, E-8 (option 1: "the proof extends
... provided T enters the chain only through the three gates";
Remark 1.3 says "argues that ... extends"), E-9 (paragraph renamed
"Uniformity in T"; the §1 footnote follows; the review package keeps
its descriptive phrase).

## Delegated (register items, applied verbatim from the reports by three Opus agents; `tier2/*/NOTES.md`)

R1: A8, A9, B1, B2, B4, B5', B6, B7, B8, C4, C7, C11, C12, C13, C14,
D4, E5, E8, E9, E10–E14, E17, F6, F10.
R2: S6-3–S6-7, S7-6–S7-10, S8-2–S8-4, S9-4, S10-3, S10-4, and the
definition of M̄ at first use.
R3: A-5 (kept variant), A-6, B-2, B-3, B-4 (safe variant), B-5, B-8,
B-9, B-11–B-14, C-2, C-3 (option 1), C-4, C-5, D-3 (compact), D-6,
D-7 (variant), D-8, D-9, E-10.

## Deferred (queued in repositioning/SANCTIONED-EDITS.md or PLAN.md), with reasons

- Statement-level: C5 (Theorem 1.1's title "family-averaged Theorem E"
  — mirrored env, edit both files at the restructure), F2's statement
  clause ", m ≠ n," (the proof now carries the fixed-point clause),
  F9 (numbered remarks for "Remark"/"Scope" after Lemma 4.4 — changes
  the checker's anchors), F14, E16, B-15 (ψ double meaning), A-7 (A.5
  as a table), Proposition 7.2's 56-word statement.
- Bibliography pass: B-10, E15, C-4-style inline references (Gallagher,
  Montgomery 1978, Montgomery–Vaughan 1973/1974, Iwaniec–Kowalski,
  Montgomery–Vaughan MNT I, Ten Lectures, Topics) — a separate pass
  with verified bibliographic data.
- Structural: C10 (relocate the proportional-taper numerics to
  Appendix E/D), E7/U2 (compress Step 1 of Lemma 3.2 to a citation —
  needs a classification-(b) decision), E6/C-9 (v1/released double
  citations), F8 (the constant 2π² carried into A8 — a mathematics
  change), F13.
- Referee-level exposures, pre-existing, for the journal version:
  E-8 option 2 (enumerate every T-occurrence), S9-5/S10-1 (state the
  repository-proved statements as numbered conditional propositions
  with proofs in the paper, or move them out — the Part II split).

## Rejected, with reasons

- A6 (ε vs ε₀ in the abstract): the abstract is self-contained.
- A7 ("counted with multiplicity" in the abstract): Theorem 1.1's frozen
  statement governs the counting convention.
- B9 (containment said three times): the abstract's sentence is the
  A3 replacement; the Introduction's positioning sentence and §2's
  dated note serve different readers.
- C16 (delete the Status paragraph): with C3 it names the three
  imported inputs and points at Propositions 7.1–7.3; kept as
  "Imported inputs".
- D6 (§2 to a footnote): the dated notes stay in the preprint.
- S5-13, S7-11, C-8: notes, no change.
- D-11: covered by B-5.
