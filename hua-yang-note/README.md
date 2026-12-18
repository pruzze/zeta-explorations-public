# hua-yang-note

**`CARLEMAN-NOTE.tex`** — a self-contained technical note for Zhixu Hua
and Xiufan Yang (arXiv:2608.16034v2), written at their request,
dated 25 August 2026.

## What it is

Our referee report on their v2 (see
`../external-review/hua-yang-v2-referee-notes.md`, Part B) proposed
replacing their Gevrey window class by the Carleman class with weights
`M_m = m! (log(m+2))^{2m}`, lowering the height floor of their
Theorem 2.1 from `T >= (log Q)^{1+eta}/Q` to
`T >= (log Q)(log log Q)^{2+eta}/Q` (Q = log q), with the constants
C_MT and C_d unchanged. The authors asked for the complete details —
specifically the cutoff construction, the Fourier–Laplace estimate,
and the modified proof of their Proposition 9.2 — so they can verify
the improvement independently before deciding how to incorporate it.
This note is that document, written in their notation, with numbered
equations they can cite back.

Contents: §1 statement and exact list of what changes; §2 the class
(algebra property, analytic containment, why their §11 runs verbatim);
§3 the explicit box-convolution cutoff with the computed normalizer
c_0 = 0.5296605…; §4 the modified sampled-vector bound (decay
exp[−c D/log²(2+D)]); §5 the modified Proposition 9.2, four pieces plus
the Siegel-zero coverage, with the new interlock; §6 the two changed
rows of their §12 table; §7 honest status.

## Status

- **Candidate, for the authors' independent verification.** Checked
  adversarially in-house in two passes (23–25 Aug 2026, second pass
  hostile); **not refereed** by anyone outside the project.
- Machine-verified pieces are only those listed precisely in the
  note's §7 (elementary counting arithmetic and the companion K-box
  envelope in `../lean/ZetaGap/ZetaGap/HeightAxis.lean`); the Carleman
  construction itself is **not** machine-verified.
- All numerical constants recomputed for this note (session of
  25 Aug 2026) with two-sided error brackets; sources of record:
  `../experiment-height-axis/TAIL-REWRITE.md` §4,
  `../experiment-height-axis/envelope_constants.py`,
  `../experiment-height-axis/v2_pending_check.py`.
- The note's weakest step is named in its §7 (completeness of the
  enumeration of consumers of their Gevrey hypothesis (2.5.1)).

## Build

`tectonic CARLEMAN-NOTE.tex` (or `pdflatex`, twice for references).
No external macros; 13 pp.
