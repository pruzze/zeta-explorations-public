# Style pass — Notes on the two primary sources + bibliography

2.4.2 treatment of `notes-sources/section.tex` (138 lines). Contract:
`.claude/skills/math-prose/SKILL.md` incl. round-2/3 amendments;
dispositions: `repositioning/PROSE-INVENTORY.md` (R2, linter NEARDUP
4444–4451 vs 4514–4518). Unit brief: **this section is R2's keeper**
— exactly one full telling of the AF26 v1/v2 provenance formula;
provenance is its legitimate content, in the fact register.

## Verification

- `python3 scripts/math_freeze_check.py orig.tex section.tex` — **PASS**
- `python3 scripts/prose_lint.py section.tex` — **zero blocklist hits,
  empty repetition report** (the NEARDUP pair is resolved)

## Word count

| | total (`wc -w`) |
|---|---|
| orig.tex | 871 |
| section.tex | 831 |
| reduction | −4.6% |

## Change classes

| class | count | sites |
|---|---|---|
| R2 bibliography duplicates cut to pointer clauses | 2 | AF26 bibitem: the verbatim provenance formula ("released, human-authored and human-verified form of the silent August 13 revision (v2) … primary reference for every imported statement that survives in it") deleted — the pointer sentence "Provenance and scope in ``Notes on the two primary sources'' above." remains; paper (v1) bibitem: "its released successor is \cite{AF26}" dropped (the successor relation is the Notes' first paragraph), identification + pointer sentences kept |
| Register fix (Rule 1) | 1 | "its verdict is that no statement this article imports changed mathematically" → "no statement this article imports changed mathematically" (fact, not the file's verdict-narration) |

## Deleted-fact ledger

| fact | class | destination / justification |
|---|---|---|
| AF26 = released, human-authored/human-verified form of the silent Aug 13 revision (v2) | (a) duplicated | Notes ¶1 (the keeper telling, retained verbatim) |
| AF26 = primary reference for every imported statement that survives in it | (a) duplicated | Notes ¶1, retained |
| v1's released successor is AF26 | (a) duplicated | Notes ¶1 states the v1→v2→release chain; AF26 bibitem sits directly above with the pointer |
| the v1/v2 diff file's "verdict" framing | (c) narration | the mathematical fact (no imported statement changed) retained with the repository pointer |

## Kept, with reasons

- The p.1 division-of-labor quote ("discovered and written by
  Claude… authors verified the proof…") kept **here**: R2 rules the
  quote lives in §8 OR the Notes, not both, and the unit brief makes
  this section the keeper. **Cross-unit flag: the s08-methodology
  unit (untouched as of this pass) must compress its copy (orig.tex
  line ~15 / manuscript 2600–2603) to a \ref per R2.**
- The full renumbering table v1 → AF26 and the four v1-only pinned
  items: this is the citation-policy record, told once, here — its
  single home per R2 (§2 keeps only the one-sentence citation
  policy; that disposition belongs to the s01/s02 units).
- Lean repository reference (anthropics/zeta-23-lean, tag v1.0,
  Mathlib pin) and the AF26 proof/Lean-level citation scope: standing
  rule content (AF26 cited at proof/Lean level for Prop 5.2/5.5),
  legitimate in the sources section.
- RS62 "statements verified against the paper" and CCLM17's scope
  annotation: one-clause verification/scope facts, register-clean.
- "silent August 13 revision": retained — it is the project's fixed
  factual descriptor of an unannounced revision, part of the keeper
  formula itself.

## Sanctioned-edit candidates

None.

## Deferred

Nothing deferred beyond the cross-unit flag above (s08's R2
compression belongs to that unit, not this one).
