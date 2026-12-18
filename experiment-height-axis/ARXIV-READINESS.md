# arXiv source readiness — inspection memo (night 23-24 Aug)

Read-only check of `latex/family-theorem.tex` against the submission
checklist in PLAN-HUMAN (execute when endorsement lands; nothing
changed here — header edits are submission-edition work since TeX
comments become archival on arXiv).

**Compatibility: CLEAN.**
- Packages: amsmath/amssymb/amsthm, geometry, array, hyperref — all
  core TeXLive; no shell-escape, no \includegraphics, no \input, no
  external files. Single self-contained file confirmed.
- Compiles under Tectonic (XeTeX-based); arXiv runs pdfLaTeX from
  TeXLive — the package set is safe under both. One residual risk:
  unicode characters in the source (em-dashes etc. are fine under
  pdfLaTeX only if the file is pure ASCII or inputenc is configured —
  ACTION at submission: run a pdflatex smoke test or add
  \usepackage[utf8]{inputenc} to the submission edition).

**The 5 header comments (lines 1-5), verbatim status:** line 1 still
says "LaTeX skeleton" (stale — it is the article of record); lines 2-4
call the markdown files "source of truth" (stale since v1.x; the tex IS
the article); line 5 "Compile: pdflatex (no external packages beyond
ams*)" is doubly stale (geometry/array/hyperref are used). ACTION at
submission edition: replace with an accurate 3-line header.

**Abstract for arXiv (plain text, no macros):** to be drafted at
submission — the current abstract is macro-light already; five-minute
job as PLAN-HUMAN notes.

**Comments field draft** (per PLAN-HUMAN): "57 pages; supporting
lemmas formalized in Lean 4; repository with the full audit trail
deposited at doi:10.5281/zenodo.21980224."
