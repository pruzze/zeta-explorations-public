Status: 2026-12-12, written by the coordinator (Claude), not by the M6a prover. The Fable subagent that ran milestone M6a stopped at about 05:27 CET on 12 December 2026 when the account's Fable usage limit was reached (API error 429), before writing its record. This file records what is on disk and verified; it is shorter than the earlier milestone records and has no pace analysis beyond file timestamps. Not yet reviewed by anyone.

# Paper 1 in Lean 4, milestone M6a (partial): the start of Section 4

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition). Previous record: `PAPER1-M4d.md` (its plan defines M6a: Lemmas lem:B, lem:C, lem:coef, Propositions prop:exact, prop:Eprime).

## Step 0 (comment-only housekeeping)

The prover applied the documentation points M4c-D1 (recounted Section 3 and Lemma 2.3(e) line references) and M4c-D2 (KernelReal.lean header) of `PAPER1-M4c-HOSTILE.md` to the six M4c files and `PAPER1-M4c.md`. Coordinator check: with comments stripped, each of KernelNearOne, KernelRatioBound, KernelReal, KernelRealB, WeightFourier, WeightFourierBounds is identical to the committed version (script comparison); the M4d reviewer had checked the same at 04:41. Which rows were applied and whether any was corrected is not recorded (the prover stopped first).

## Files committed (six, 1,695 lines, 87 theorem/lemma declarations)

| File | Content (from its header) |
| --- | --- |
| `S4FunctionalEq.lean` | the Gauss-sum form (eq:X) of X(1−s,χ̄), lines 185-188, from M3a's Gamma-quotient form by the duplication and reflection formulas, for Re s > 0 |
| `S4Exact.lean` | Proposition prop:exact (lines 778-803): term-by-term integration on Re s = 3/2 and the identification of the inner integrals with V_± |
| `S4ExactSum.lean` | the sum over the non-principal characters by Lemmas 4.1, 4.2 and W_± = e(±r)V_±: `exact_formula` |
| `S4Coef.lean` | the coefficients a₁ = Λ*log, a₂ = −Λ*log*log*b (line 379) and the pointwise bounds of Lemma lem:coef with explicit B_P |
| `S4CoefSums.lean` | Lemma lem:coef, the sums over n ≤ x with explicit constants |
| `S4CoefTail.lean` | Lemma lem:coef, the tail over n > x by dyadic blocks, explicit `tailK` |

Not committed: `S4Eprime.lean` (Proposition prop:Eprime), work in progress; it currently has three errors (lines 308, 357, 396) and is not imported by the umbrella. Lemmas lem:B and lem:C: no file found; status unknown.

## Verification (coordinator)

* `lake build` in lean/ZetaGap: `Build completed successfully (8877 jobs)`.
* Greps over the six files: no `sorry`, `admit`, `native_decide`, `axiom`.
* `#print axioms` over the 87 theorem/lemma names grepped from the six files: 85 print `[propext, Classical.choice, Quot.sound]`; two names did not resolve in the scratch file (a namespacing artefact of the grep, names beginning `Gamma`), not checked. Update 17 December 2026: with the full namespace, `ZetaGap.Paper1.Gammaℝ_div_Gammaℝ_one_sub` and `ZetaGap.Paper1.Gammaℝ_add_one_div_Gammaℝ_two_sub` (S4FunctionalEq.lean:60, 116) print `[propext, Classical.choice, Quot.sound]` too (both statement reviews, and re-run on 17 December 2026), so 87 of 87.
* No existing statement changed: the six M4c files changed in comments only (above); the umbrella `ZetaGap/Paper1.lean` gained six import lines and a header paragraph (edited by the coordinator to say S4Eprime is not imported).
* The trust boundary of Theorem 1.1 is unchanged: `theorem11_of_moments : MomentsInput → Theorem11`.

## Pace

File timestamps 04:46 (S4FunctionalEq) to 05:20 (S4CoefTail), S4Eprime until 05:27; the session began after commit e13545b (about 04:33). Roughly 50 minutes for about 1,700 committed lines.

## What is left of M6a

Completed on 12 December 2026 by an Opus prover: see PAPER1-M6a-completion.md.

Proposition prop:Eprime (finish S4Eprime.lean), Lemmas lem:B and lem:C, and a full record. The hostile statement review of the six files is pending.

## After the hostile statement review

See the section "After the statement reviews (17 December 2026)" below.

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group A (`PAPER1-A-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-A-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) found no FAIL in the six files of this record. Change made here: the axiom check of the Verification section is completed (87 of 87 names print the standard three axioms; the two `Gammaℝ_…` names resolve with the full namespace). Fable's remark that (eq:X) is lines 184-188 rather than 185-188 was checked and not applied: `\begin{equation}\label{eq:X}` is TeX line 185 and the display is 186-187, so 185-188 is right. "What is left of M6a" is superseded by `PAPER1-M6a-completion.md`.
