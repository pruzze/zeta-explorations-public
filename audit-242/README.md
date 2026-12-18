# audit-242 — the final audit of v2.4.2 before the reworked version

Four phases, run in order on 4–5 September 2026 (plan and rationale in
WORKLOG, 4 September):

- `PHASE0-mechanical.md` — builds, reference integrity, textual leftovers,
  Lean inventory, cross-artifact consistency, dated claims.
- `PHASE0-citations.md` — verify-at-source pass on the external citations
  (agent report, adjudicated).
- `PHASE1-statements.md` — statement hygiene (hypotheses used vs stated),
  the dependency graph, the sanctioned statement edits executed as 2.4.3.
- `PHASE2-hostile-read.md` — the blind end-to-end hostile reading
  (prose-borne mathematics, blind re-proof of the off-diagonal lemma,
  three reader personas) and its adjudication.
- `PHASE2-reproof-B.md` — the blind re-proof of Lemma 4.4 and its comparison
  with the article's proof; `PHASE2-involution-verdict.md` — the hostile
  verification of the sharper bound it found; `PHASE2-lean-register-C.md` —
  every Lean claim checked against the sources, and the moderator read;
  `PHASE2-hostile-read-A1.md` and `-A2.md` — the two blind hostile
  readings of 2.4.4 (zero side / prime side); `PHASE2-adjudication.md` — the coordinator's verdict on every finding of
  Phases 2 and 3 and what was executed.
- `PHASE3-constants.md` (+ `scripts/`) — every printed constant recomputed by
  independent code, with finite-q checks of Lemmas 4.4 and F;
  `PHASE3-information-preservation.md` — the 2.4.2 deleted-fact ledgers
  verified against the surviving text.
- `af26-v2-assessment.md` — Alpöge–Furman version 2 (19 Aug 2026): the diff,
  Remark 7.2 verbatim, the timeline, consequences and decisions.

- `V246-changes.md` — Version 2.4.6 (the presentation edition): the change
  list and the coordinator's deleted-fact ledger; `prose246/` — the
  per-unit notes of the sentence-level prose pass (units A–G: the
  before/after numbers, change classes, deleted-fact ledgers and
  sanctioned-edit candidates of each unit); `prose246/REFEREE-R1.md`,
  `-R2.md`, `-R3.md` — the three hostile referee readings of the
  assembled 2.4.6 (invariance against 2.4.5 and the style contract);
  `prose246/REFEREE-ADJUDICATION.md` — the coordinator's verdict on
  every finding; `prose246/NOTES-referee-R*.md` — the agents' notes on
  the executed register items.
- `zenodo-description-248.md` — the draft record description for a 2.4.6
  deposit (Fredrik's decision).

Nothing in this directory is cited by the article; it is the audit trail.
