# Cutting Part I out of Version 2.5 for the arXiv edition

15 November 2026. A mechanical pass over `latex/family-theorem.tex`
(2.5-draft) for every reference from outside Sections 9–10 to the
labels `sec:partII`, `sec:stripthm`, `thm:strip`, and for every
mention of Part II, Theorem S, H_2, ZFS or the hybrid large sieve
outside those sections. The proof of Theorem 1.1 uses nothing from
Sections 9–10: every hit below is a pointer, a status sentence or
material that serves Part II only. Line numbers are those of
2.5-draft before the release commit, after the verification fixes.

## What the cut removes or rewrites

| Where | What | Action |
|---|---|---|
| Abstract | the sentence on the conditional counterpart and on Johns | remove, or keep one clause pointing to a separate note |
| Introduction, the paragraph on adjacent results | the clause on Johns after the 56%–60.44% sentence | keep; it concerns the adjacent class, not Part II |
| Introduction, lines 171–182 | the Part II paragraph | remove |
| Section 2, note of 15 November, the paragraph on Johns | context for the conductor-averaged class | may shrink to two sentences |
| Section 2, note of 4 September | Remark 7.2 of Alpöge–Furman, which concerns the conductor-averaged family | keep as context or shorten |
| Section 7, closing paragraph (lines 1989–1996) | "Part II is separately conditional …" | remove |
| Section 8, methodology (line 2025) | "a threshold inconsistency in the Part II frontier" among the errors found | remove the clause |
| Sections 9–10 | Part II outlook; the strip-conditional theorem | remove |
| Appendix A.5 (lines 2348–2349) | the Lean inventory's `PartII` file and the closed form of H_2 | keep the inventory honest: list the file as outside the paper's scope, or drop its rows |
| Appendix C | the hybrid large sieve constant C_HLS = 16, used only by Theorem S | remove |
| Appendix E, the table row for Appendix C | the row for Appendix C | remove |
| Bibliography | CLLR, Özlük, CIS (asymptotic large sieve) | drop those cited only from the removed text; check with a build. Johns stays: the Introduction cites it for the adjacent class |

## What stays untouched

Sections 1–8 otherwise, Appendices A (Gevrey constants), B (the
decoupling lemma), D (the Montgomery–Taylor variant) and E
(admissibility and thresholds), the notes on the two primary sources.

## Open before the arXiv edition

- PLAN-HUMAN 5/9: which repositioned paper; 7/9: the theorem
  hierarchy (Montgomery–Taylor as Theorem 1.2 or as the main theorem)
  and with it the title.
- The stopping criterion of the 2.4.8 log entry: one more chain-mode
  round with fresh readers.
- Whether Part II becomes a separate note. After Johns it would be a
  conditional theorem in a family where an unconditional and, for some
  weights, stronger one is public (`johns-assessment/README.md`, §5).
