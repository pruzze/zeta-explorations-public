# Style pass — Appendix A (Gevrey constants)

2.4.2 treatment of `appA-gevrey/section.tex` (67 lines). Contract:
`.claude/skills/math-prose/SKILL.md` incl. round-2/3 amendments;
dispositions: `repositioning/PROSE-INVENTORY.md` (C53, C54).
Constants and displays frozen per the unit brief (the section has no
display environments; every inline constant retained byte-identical).

## Verification

- `python3 scripts/math_freeze_check.py orig.tex section.tex` — **PASS**
- `python3 scripts/prose_lint.py section.tex` — **zero blocklist hits,
  empty repetition report**

## Word count

| | total (`wc -w`) |
|---|---|
| orig.tex | 442 |
| section.tex | 361 |
| reduction | −18.3% |

## Change classes

| class | count | sites |
|---|---|---|
| Version-history parenthetical compressed (V) | 1 | C53: the 13-line "(An earlier version printed the maximum as $(3k)^k\e^{-k}$…)" parenthesis reduced to the one-line Lean cross-check the inventory sanctions ("The certified Lean statement is the full chain $k!(2/t)^k e^{-2/(9t)} \le (k!)^2 9^k$ for all $t>0$, $k\ge1$; only the final $(k!)^2 9^k$ is consumed downstream.") |
| Register fixes (Rule 1) | 3 | emphatic capitals "EXACT" → "exact" (A.2); "engine" vocabulary neutralized ×2 in A.5 ("A.1–A.3 analytic engine" → "A.1–A.3", "the four counting engines" → "the four counting lemmas", "$M(q)$ engine" → "$M(q)$ bound" — three lexical sites, all descriptions of Lean file contents, no mathematical claim touched) |

## Deleted-fact ledger (C53 parenthetical)

| fact | class | destination / justification |
|---|---|---|
| the maximum value at $t = 2/(9k)$ is $(9k)^k\e^{-k}$ | (a) duplicated | main text of A.1 already prints "$\|h^{(k)}\|_\infty \le k!\,(9k)^k\e^{-k}$" two lines above |
| base 9 is what the exponent $c_\varrho = 2/3 = 2/\sqrt 9$ requires | (a) duplicated | A.2 states "Gevrey-2 with base 9, which is what the 2/3-exponent optimization needs"; A.3 prints the $2/3$ exponent |
| certified Lean chain $k!(2/t)^k e^{-2/(9t)} \le (k!)^2 9^k$, all $t>0$, $k\ge1$ | (d) retained | kept verbatim in the surviving one-line parenthetical |
| only the final $(k!)^2 9^k$ is consumed downstream | (d) retained | kept in the surviving parenthetical |
| earlier version printed $(3k)^k\e^{-k}$ / would have produced base 3 | (c) process history | repository changelog material (WORKLOG); deleted per the global V-disposition |
| proof route "via pow_mul_exp_neg_le with $s=1/t$, $a=2/9$, through $(9k/\e)^k$" | (a)/(b) | the footnote two lines above already cites both Lean identifiers; the substitution detail is the Lean file's content |
| "every constant of A.2–A.4 stands unchanged" | (c) process reassurance | no mathematical content beyond what A.2–A.4 themselves state |

## Kept, with reasons

- C54 (measured decay $\e^{2.85-1.444\sqrt\beta}$, $R^2=0.995$,
  factor ≈2.2): **App A is the keeper** — the inventory (U4) kills
  the §3 twin at 1186–1187 in that unit, "keep once at most" keeps
  it here, one clause, constants frozen.
- Both A.1 Lean footnotes kept: this appendix is the audit-log
  destination the round-2 amendment names; identifiers are its
  legitimate content (same ruling as sample-s4 kept its two
  footnotes pointing here).
- A.1's "disc bound is itself lossy" parenthetical kept: it is
  mathematics (true sup $\e^{-2/(3t)}$ at $z=3t/2$; provenance of
  the 9 via $\Re(1/z) \ge 2/(9t)$), not narration.
- A.2's "crude $2^k$-form, base 18, would only give $2/\sqrt{18}$"
  kept: the counterfactual is a load-bearing scope fact for the
  base-9 requirement.

## Sanctioned-edit candidates

None.

## Deferred

Nothing deferred.
