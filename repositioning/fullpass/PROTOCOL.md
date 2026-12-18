# The calibrated 2.4.2 section protocol (binding for every styling agent)

You are styling one or more extracted sections of
latex/family-theorem.tex for version 2.4.2. The protocol below was
calibrated on a sample (§4) through three external referee rounds;
every rule exists because its absence produced a real defect.

## Read first, in this order
1. .claude/skills/math-prose/SKILL.md — ALL of it, including the
   round-2 and round-3 amendments at the end. Binding.
2. repositioning/PROSE-INVENTORY.md — the entries for YOUR sections
   (defect sites with line numbers refer to the pre-phase-1 file;
   find the sites by content, not line number).
3. repositioning/sample-s4/after.tex — skim 100 lines for register
   calibration (this is the approved target register), and
   repositioning/sample-s4/NOTES.md for ledger format.

## Operation
Edit section.tex in your unit directory (orig.tex is the untouched
reference — never edit it). Apply the inventory dispositions plus
the skill's rules. FROZEN (byte-identical): display math, all
theorem/lemma/proposition/corollary/definition statements,
constants, proof structures — and prose-borne mathematical
relations. Lexical replacements inside mathematical claims must be
equivalence-checked (the scope-word watchlist). New prose fixes its
quantifiers explicitly. Mathematics living inside a footnote or
commentary you delete is RELOCATED first — ledger every deletion.

Lean identifiers and repository filenames: collapse to at most one
terse footnote per section citing the appendix; never in running
text. Statement-level changes you find desirable: do NOT make them —
record them in your NOTES.md as sanctioned-edit candidates.

## Cross-section repetition stories (keepers fixed globally)
Consult PROSE-INVENTORY's repetition stories. If your section holds
a NON-keeper occurrence: delete it, cross-reference the keeper. If
yours holds the keeper: keep exactly one telling. Keepers of the big
stories: G1-G3 closure -> §7; AF26 v1/v2 provenance formula -> the
closing "Notes on the two primary sources"; the 8pi->16pi correction
-> Appendix C (where derived); the acyclicity story -> §8
(methodology). If unsure, keep and flag in NOTES.

## Closing audit (mandatory, in your unit directory)
1. python3 scripts/math_freeze_check.py <unit>/orig.tex <unit>/section.tex  -> PASS
2. python3 scripts/prose_lint.py <unit>/section.tex -> zero blocklist
   hits; repetition report reviewed.
3. Manual pass over every deleted mathematical assertion against
   your ledger.
4. Write NOTES.md: word counts before/after, change classes with
   counts, the deleted-fact ledger (classification a/b/c/d with
   destinations), sanctioned-edit candidates, anything deferred.
