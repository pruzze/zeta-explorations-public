# Style pass — Appendix C (the hybrid large sieve constant C_HLS = 16)

2.4.2 treatment of `appC-HLS/section.tex` (163 lines). Contract:
`.claude/skills/math-prose/SKILL.md` incl. round-2/3 amendments;
dispositions: `repositioning/PROSE-INVENTORY.md` (C67, U12).

## Verification

- `python3 scripts/math_freeze_check.py orig.tex section.tex` — **PASS**
  (thmHLS statement and all displays incl. (C.1), (C.2), the multline
  byte-identical)
- `python3 scripts/prose_lint.py section.tex` — **zero blocklist hits,
  empty repetition report**

## Word count

| | total (`wc -w`) |
|---|---|
| orig.tex | 1045 |
| section.tex | 943 |
| reduction | −9.8% |

## Change classes

| class | count | sites |
|---|---|---|
| Verification-narration compressed (C67 / "stress-test narration dies") | 1 | the Status line's per-check inventory ("every constant below (15.9191, 15.6589, the optimum 15.7103 at hT0=0.202733, 7.829<8, the downstream 128–16 and 256–32), together with the Gauss-sum reduction, the Farey spacing and the edge cases…; verdict, the constant 16 is admissible") compressed to the repository pointer sentence, per the inventory's exact disposition |
| Uneven-level tutorial clauses cut (U12) | 3 | "This is a finite sum of indicator functions" (Step 1); "the classical identity-then-inequality" (Step 2); Remark (ii)'s "the familiar (K²T+N)-shape with room" gloss |
| Remarks halved per U12 | 2 | (ii) reduced to statement + constant; (iii) citations kept in full, the boxcar/Fejér color sentence cut. (i) kept essentially as-is (already one sentence of mathematics); (iv) kept in full per U12 ("keep (iv), the necessity of N−1") |
| Register fixes (Rule 1) | 3 | "a number cannot be read off without auditing an implied constant through two chapters of reductions" → "no numerical constant can be read off"; "having been checked to stay inside" (process voice) → "stay inside" (the assertion itself); "with enormous room" dropped ("$T_0 \ge 1$ since $T = (\log Q)^{2+\varepsilon_0}$" retains the exact hypothesis-verification) |

## Deleted-fact ledger

| fact | class | destination / justification |
|---|---|---|
| Status enumeration: 15.9191, 15.6589 | (a) duplicated | derived in Step 3 (both survive there, frozen) |
| Status enumeration: optimum 15.7103 at hT0 = 0.202733 | (a) duplicated | Remark (i), retained |
| Status enumeration: 7.829 < 8 | (a) duplicated | Remark (ii), retained |
| Status enumeration: downstream 128–16 and 256–32 | (a) duplicated | Instantiation paragraph (128κ²T + 16X, 256KT + 32X/κ₊), retained |
| edge cases T0 = 1, K = 1, small X recomputed | (b) verification record | repository `chls-resolution.md`, pointer retained in the surviving sentence ("the independent recomputation record") |
| "verdict, the constant 16 is admissible" | (a) duplicated | the theorem statement asserts exactly this |
| "the familiar (K²T+N)-shape" | (b) standard observation | a professional reads the shape off the retained display |
| "The window is a boxcar in x — the sinc² Fejér shape appears in t" | (b) standard observation | expository color; the displays of Step 1 exhibit both facts |
| "with enormous room" (margin comment on T0 ≥ 1) | (b) | the retained clause verifies the hypothesis exactly; margin size not load-bearing |
| "auditing an implied constant through two chapters of reductions" | (c) process narration | the retained clause states the mathematical reason (no numerical constant readable) |

## Keeper flag (8π → 16π) — FLAGGED per protocol's "if unsure" rule

The unit brief and PROTOCOL.md name Appendix C as the keeper of the
8π→16π correction story "where it is derived". **The story does not
occur in Appendix C** (grep over orig.tex: zero hits for 8π/16π):
this appendix derives the unrelated constant C_HLS = 16. The
inventory's R3 assigns the keeper to lem:offdiag's Scope note
(§4, lines 1811–1819), and the approved sample-s4 pass already
executed exactly that ("R3: 16π derivation kept, its version
parenthetical cut"). The protocol line appears to conflate
C_HLS = 16 with the off-diagonal 16π. **No action taken here** —
importing a telling into App C would duplicate §4's keeper and
violate Rule 2. The brief's operative instruction for this unit
("the stress-test narration dies") maps onto C67 and was executed.

## Sanctioned-edit candidates

None. (Remark (iv)'s citation nuance on Montgomery–Vaughan vs
Selberg is bibliographic scope already stated as such, not a
statement change.)

## Deferred

Nothing deferred.
