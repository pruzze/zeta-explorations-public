# Style pass — §9 (Part II outlook: the family window at support 2)

2.4.2 treatment of `s09-partII/section.tex` (37 lines). Contract:
`.claude/skills/math-prose/SKILL.md` incl. round-2/3 amendments;
dispositions: `repositioning/PROSE-INVENTORY.md` (§9: clean, zero
defect sites). Unit brief: every definition FROZEN ($P(\lambda)$,
$H_2(\lambda)$, $m_F(\lambda)$, the closed-form certificate that
§10 consumes); the Lean identifier parenthetical collapses per the
audit-log rule.

## Verification

- `python3 scripts/math_freeze_check.py orig.tex section.tex` — **PASS**
  (the closed-form display byte-identical; no theorem environments in
  this section)
- `python3 scripts/prose_lint.py section.tex` — **zero blocklist hits,
  empty repetition report**
- The $P(\lambda)$ definition (the appositive "the family trace and
  second moment asymptotics … close by the large sieve") is
  byte-identical; §10's references to it resolve unchanged.

## Word count

| | total (`wc -w`) |
|---|---|
| orig.tex | 223 |
| section.tex | 241 |
| change | +8.1% |

The section GREW: the growth is the repair of a dangling
cross-reference (see below), which adds the in-place gloss of
$(\lozenge\lozenge)$. Information preservation wins over word count
(reviewer-conflict rule).

## Change classes

| class | count | sites |
|---|---|---|
| Audit-log collapse (Lean identifiers → one terse footnote) | 1 | the inline `\emph{(Lean: …)}` parenthetical with three identifiers became `\footnote{Lean: \texttt{…}}` after "monotone." — sibling-unit footnote style; identifier set unchanged |
| Dangling-reference repair | 1 | "quantified in the frontier section below" pointed at §11 (Lemma D / four-wall map), pruned in phase 1 (OUTLINE.md map: §11 DIES; current tex jumps from `sec:stripthm` to the appendices). Repaired per the front-matter precedent ("the obstruction analysis of the 17--24~August versions of this deposit records the map"): now "quantified in the obstruction analysis recorded in the 17--24~August versions of this deposit". The undefined-here symbol $(\lozenge\lozenge)$ is glossed at use per the nonstandard-terminology rule, with the companion note's own wording ("power-saving in $L^2$ for the $\psi$-error over a short window", `latex/part2-note.tex` "bottom of the well"); "the strip-conditional theorem" now carries `(Section~\ref{sec:stripthm})` |
| Register fixes (Rule 1) | 2 | "its evaluation rides on a zero-free-strip input" → "depends on" (equivalence-checked: same dependence relation); decorative `\emph` dropped on "exactly" (the word — a watchlist scope word — is kept) |

Kept deliberately: "(repository, `part2-inertia-port.md`)" — a
proved-in citation for the modular theorem, the class every executed
sibling unit retains in running text; the `\emph` on "on the critical
line"/"simple" (contrastive, not decorative); "the certificate of
Lemma~\ref{lem:ranktrace}" (the lemma's own name).

## Deleted-fact ledger

| fact | class | destination / justification |
|---|---|---|
| Lean identifiers `certificate_closed_form`, `certificate_support_two`, `family_mean_square_counting` | (d) relocated | the section's one terse footnote; set unchanged |
| "the frontier section below" (locator) | (d) relocated | replaced by the working locator "the 17--24~August versions of this deposit"; nothing mathematical deleted — the $(\lozenge\lozenge)$ sufficiency claim, its quasi-RH-hardness, and the sharpest-formulation claim all retained verbatim |

No mathematical assertion was deleted in this unit.

## Repetition stories

"the family trace and second moment" (×3 document-wide) — the §9
occurrence is a hypothesis statement, inventory-marked benign, kept.
"simple and on the critical line" — benign technical phrase, kept.
No keeper stories (G1–G3, AF26 provenance, 8π→16π, acyclicity) touch
this section.

## Sanctioned-edit candidates

None. (The modular theorem stays an informal prose statement with
its repository citation; OUTLINE.md marks §9 DIES in the
repositioned paper, so no promotion to a formal environment is
queued.)

## Deferred

Nothing deferred.
