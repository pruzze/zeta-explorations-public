# Blind comparison of hostile statement reviews: Opus (12 December 2026) and Fable (Monday 14 December 2026)

Fredrik's decision (12 December 2026): the hostile statement reviews of the Opus-proved milestones M5a-M5e, M6a-M6f (and M7 when done) are run now with Opus, because the Fable usage limit is reached. Their results are sealed outside the repository and not read by anyone. When the Fable limit resets, the same reviews are run with Fable on the same commit with the same prompt, and the two sets are compared. Until the Fable reviews have run, the milestones remain candidates in the sense of the standing rule (agent mathematics is a candidate until a hostile Fable verification).

## Fixed conditions

* Target commit: `ad8a89d` (main, 12 December 2026, Sections 4 and 5 complete). Both runs review this commit, in a detached worktree with its own copy of `lean/ZetaGap/.lake`, never the moving main tree. The Fable run uses a fresh worktree, so no scratch file of the Opus run is visible to it.
* Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` at that commit.
* Groups (one reviewer each):
  * A: M6a (PAPER1-M6a.md, PAPER1-M6a-completion.md), M6b (PAPER1-M6b.md)
  * B: M6c, M6d
  * C: M6e, M6f
  * D: M5a, M5b, M5c
  * E: M5d, M5e
  * F: M7, on commit ce388d2
  * G: M8 (PAPER1-M8.md), on commit 01a2cb1
* Prompt: the template below, with only `{GROUP}`, `{RECORDS}`, `{WORKTREE}` and `{OUTFILE}` filled in. The model is the only other difference.
* Opus outputs: `/Users/pruzze/Dev/zeta-sealed-reviews/opus-2026-12-12/REVIEW-{GROUP}.md`, outside the repository. Their SHA-256 hashes are recorded in WORKLOG.md when they are written; the contents are not read by the coordinator or passed to any agent before the Fable run has finished. The reviewers' final messages to the coordinator contain no verdicts.
* Fable outputs (Monday): `lean/ZetaGap/PAPER1-{GROUP}-HOSTILE-FABLE.md` in the repository, as usual. After all Fable reviews have finished, the sealed Opus files are unsealed (hashes re-checked), copied into the repository as `PAPER1-{GROUP}-HOSTILE-OPUS.md`, and compared: verdict per item, FAILs found by one and not the other, false alarms, documentation points.

## Prompt template

> You are a hostile reviewer of statement fidelity for the Lean 4 formalization of paper 1 (repository /Users/pruzze/Dev/zeta-explorations). Review group {GROUP}: the milestones whose records are {RECORDS} (in lean/ZetaGap/ of the worktree). Work ONLY in the detached worktree {WORKTREE} (commit ad8a89d), whose lean/ZetaGap/.lake is already built; PATH needs ~/.elan/bin; run scratch files with `lake env lean <file>` from {WORKTREE}/lean/ZetaGap. Read-only: do not modify, create or delete any file in the worktree or in the main repository; put scratch files under {WORKTREE}/../review-scratch-{GROUP}/ . Do not read any file whose name contains "HOSTILE" for these milestones, and do not look for other reviews of them.
>
> The proofs are kernel-checked; your job is the statements. The question for every definition and every theorem the records list as a result of the paper: does the Lean statement say what the paper says, or something at least as strong on at least the paper's domain, so that the paper's consumers can use it? Check in particular:
> 1. Definitions against the paper's TeX (after-grh/paper1-arxiv/cgg-family-arxiv.tex): normalisations, signs, conjugations, ranges of sums, (2 pi i)^{-1} factors, orientation of contours, the meaning of "primitive", "squarefree", "coprime".
> 2. Junk values: Gamma at poles, logDeriv at zeros, riemannZeta 1 and its inverse, tsum of a non-summable family (= 0), integral of a non-integrable function (= 0), cpow at 0, division by 0, Nat subtraction. A statement that holds only because of a junk value is a FAIL.
> 3. Hypotheses: are they satisfiable in the intended use (vacuity)? Is every hypothesis structure (ZetaRHBounds, LindelofBounds, and any other) a true statement, i.e. a faithful rendering of the cited result (Titchmarsh 14.2) under RH/GRH, including uniformity in the modulus and imprimitive characters? A false hypothesis makes every dependent theorem vacuous: FAIL.
> 4. Quantifier order and the dependence of constants; whether the downstream consumer (later milestones, and the Theorem 7.2 assembly at the paper's lines ~2070-2113) can use the statement as stated. Test consumers in scratch where cheap.
> 5. Parenthesisation of integrals, sums and tsums (`set_option pp.parens true`), coercions.
> 6. Every deviation the records declare: is it true that it is no weaker than the paper, or that the weakening suffices for its consumer?
> 7. The records' claims of "no paper error" and their remarks on the paper: check each against the TeX.
> 8. `#print axioms` on the main theorems: only [propext, Classical.choice, Quot.sound] or subsets.
>
> Verdict per item: HOLDS, HOLDS WITH MINOR POINTS (documentation only), or FAIL (with a concrete reason, line numbers in the paper and the Lean file, and if possible a Lean counterexample or a test). Separate rule violations from taste. Write the review to {OUTFILE} in English, no emojis, in this structure: a status paragraph (commit, what was read, what was run), "## Verdicts" (a table), one section per item with the evidence, "## Documentation points", "## What was not checked". Your final message to the coordinator must contain ONLY: the output path, the number of lines written, and the number of items reviewed. Do not state any verdict, finding or count of FAILs in the final message.

## Execution of the Fable run (16 December 2026)

* Fresh worktrees scratchpad/fable/wt-review (ad8a89d), scratchpad/fable/wt-review-f (ce388d2), scratchpad/fable/wt-review-g (01a2cb1), each with a fresh clone of `.lake` and a clean `lake build`; scratch directories scratchpad/fable/review-scratch-{GROUP}, so no Opus scratch file is in reach of the worktree's parent.
* The seven prompts are the Opus prompts with only the worktree path and the output path changed (checked mechanically: after normalising group, records, worktree and output path, all fourteen prompts have the same hash).
* Deviation: the Fable outputs go to /Users/pruzze/Dev/zeta-sealed-reviews/fable-2026-12-16/REVIEW-{GROUP}.md, not into the repository, because the prompt forbids writing to the repository; the coordinator copies them in as PAPER1-{GROUP}-HOSTILE-FABLE.md afterwards.
* The sealed Opus directory was made unreadable (`chmod 000`) for the duration of the Fable run; its SHA-256 hashes were recorded again just before.

