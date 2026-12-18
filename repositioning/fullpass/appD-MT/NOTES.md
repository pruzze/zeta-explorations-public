# Style pass — Appendix D (the Montgomery–Taylor variant)

2.4.2 treatment of `appD-MT/section.tex` (467 lines). Contract:
`.claude/skills/math-prose/SKILL.md` incl. round-2/3 amendments;
dispositions: `repositioning/PROSE-INVENTORY.md` (C68, C69, C70,
U13, U16, R21, blocklist #7). Theorem 1.1-MT statement frozen per
the unit brief — not touched.

## Verification

- `python3 scripts/math_freeze_check.py orig.tex section.tex` — **PASS**
  (theoremMT statement, the boxed D.3 claim, and all display blocks
  byte-identical)
- `python3 scripts/prose_lint.py section.tex` — **zero blocklist hits
  (the one baseline hit, "note that" in D.3, removed), empty
  repetition report**

## Word count

| | total (`wc -w`) |
|---|---|
| orig.tex | 3111 |
| section.tex | 2913 |
| reduction | −6.4% |

## Change classes

| class | count | sites |
|---|---|---|
| Blocklist fix | 1 | D.3(b): "and note that $L$ cancels in $\Xi_1$" → "$L$ cancels in $\Xi_1$" |
| Enthusiasm/meta-commentary cut (E) | 3 | C68: "This is the structural point of the whole appendix." deleted, the Gevrey-1-vs-Gevrey-2 mathematics that follows stands unchanged; C69: "What is not invisible, and is the entire point, is the permanent gap…" → "The gap $m(1)-m^*(1) = 0.0058341$ between the two limits is permanent."; C70: "This is the one place where the variant is \emph{cheaper} rather than dearer." → "A8 is the only condition whose threshold the variant lowers." (scope word "only" checked equivalent to "the one place": D.7 shows A7's root rises, A3 is restated not binding, all else inherited) |
| Uneven-level compressions (U13, prose only) | 3 | D.1(i): intermediate step ($\varrho_B'$ formula, infinite-order vanishing at both endpoints) suppressed to the conclusion; D.1(iv): "a product of nonnegative nonincreasing functions is nonincreasing" textbook clause cut, the mistaken "(by (i))" attribution of the argument bound removed with the rewrite; D.1(ii),(iii),(v) already minimal — (v) kept in full (its display is frozen and its constants are the content) |
| Verification-log compression (U16) | 1 | D.8's 17-line per-check inventory → one sentence + repository pointer, per the inventory's exact disposition |
| Register fixes (Rule 1) | 3 | "the profile freedom is worth even less:" dropped (Remark); decorative \emph removed on "exactly" (D.1(iv)) and "not" (D.3(b)) — scope words themselves untouched |

## Deleted-fact ledger

| fact | class | destination / justification |
|---|---|---|
| $\varrho_B' = I_b^{-1}h(x)h(1-x)$ vanishes to infinite order at $x=0$ and $x=1$ | (a) duplicated | the formula is A.2's definition; the vanishing is restated from $h$'s infinite-order vanishing, retained |
| "analytic on a neighbourhood of the support *by the display above*" | (a) | the justification ($c \ge 0.760244 > 0$) is three lines up in the D.1 preamble, retained |
| product of nonnegative nonincreasing functions is nonincreasing | (b) standard | textbook; nonnegativity is (ii), retained immediately above |
| D.8: closed form $m^*(\lambda)$ vs quadrature to $6.7\cdot10^{-16}$ at six $\lambda$ | (b) verification record | repository `mt_window_constants.py` / `.log`, pointer retained |
| D.8: Euler–Lagrange claim vs 400 random even perturbations at $\lambda = 0.9, 1$ | (b) | same |
| D.8: $O(1/L)$ convergence with the rate constants of D.5 | (a)+(b) | rate constants 0.704570 / 0.847935 retained in D.5 with provenance clause |
| D.8: D.2 envelope vs mpmath derivatives to $j = 12$, worst ratio 0.86, margin 1.16× | (b) | repository log |
| D.8: D.3 Leibniz ratio for $n \le 80$, worst 1.0379 vs claimed 1.041536; $\Xi_n$ worst $6.90\cdot10^{-3}$ | (a)+(b) | 1.041536 and $6.90\cdot10^{-3}$ both retained at their derivations in D.3 |
| D.8: $a$, $b$ at eleven values of $L$; exact A3 threshold | (b) | repository log; the working values ($a = 0.7636$ at $L=6$, $a \ge 1/2$ for $L \ge 2.3745$) retained in D.7 |
| D.8: A7 model reproduces printed roots $10^{169.45}$, $10^{77.14}$ to two decimals | (a)+(b) | both roots retained in D.7's display; the reproduction check is repository material |
| "This is the structural point of the whole appendix." | (c) fanfare | no mathematical content; the point itself (Gevrey-1 scale $A=O(1/L)$ cannot degrade a Gevrey-2 base; ratio $A/9 \le 0.0328$; only $C_\varrho$ moves, by 5%) retained verbatim |
| "What is not invisible, and is the entire point" | (c) | the fact (gap 0.0058341, permanent) retained; contrast with the invisible $O(1/L)$ terms retained in the preceding sentence |
| "the profile freedom is worth even less" | (c) | the quantitative content ($O(1/L^2)$, ≈0.08/L², rate constant not improvable) retained in full |

## Sanctioned-edit candidates (recorded, NOT made)

1. **R21 duplicate inside the frozen theoremMT statement.** The
   status note's final sentence ("The two constants above are those
   \cite{AF26} prints in the second sentence of its Theorem A for
   $\zeta$.") duplicates the keeper telling in this appendix's intro
   (kept, per R21). The inventory's disposition — compress to "the
   AF26 Theorem A constants" + \ref — is a statement edit; queue for
   `repositioning/SANCTIONED-EDITS.md`.
2. **U13 full execution.** The inventory wants D.1(i)–(v) as "one
   display-less paragraph"; the (v) display
   ($\le 13.1$ / $\le 32.6$) is frozen, so only the prose-level
   compression was performed. Merging the five items and inlining
   the display is a freeze-breaking restructure; queue if the
   restructured paper wants it.

## Kept, with reasons

- The intro's R21 telling (0.6725007…/0.8362503… = AF26 Theorem A's
  second-sentence constants): **App D intro is R21's keeper.**
- D.5's rate-constant paragraph with repository provenance clause
  (`mt_window_constants.py`, extending
  `gevrey-window-functional.md`): Rule 3 numerics-with-provenance in
  one clause; not D.8-style per-check inventory.
- The Remark's optimality proof sketch and the window-hunt
  repository pointers: information-preserving, one clause each.
- Table 5 (D.6) untouched: it is the item-by-item profile-freeness
  map, table entries are the sanctioned terse form.
- D.1's source-window comparison parenthetical (AF26 (2.7)): scope
  mathematics (why the ramp stays $\varrho_B$), not narration.

## Deferred

Nothing else deferred.
