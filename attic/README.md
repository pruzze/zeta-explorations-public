# attic — superseded run logs

Nothing here is deleted; nothing here is load-bearing. Each file below is a
run transcript that a later run replaced, kept because the repository is an
audit trail and a superseded measurement is itself part of the record: it
shows what the number looked like *before* the fix.

Files were moved here on 2026-08-15 while `README.md` was rewritten as a
front door for an external reader. Nothing in the article, the review
package, `proof-audit.md`, `referee-notes.md` or `PLAN.md` cites any of them.

| File | Superseded by | Why |
| --- | --- | --- |
| `dirichlet_sweep.log` | `../dirichlet_sweep_windowed.log` | **Pre-fix run.** Same conductors (q = 19, 43, 101, 163), but the per-χ Weil residual column reads 5.8·10⁻¹ … 6.8·10⁻¹ — the identity had not yet been evaluated on a matched window. The windowed rerun gives 5.3·10⁻⁶ … 4.4·10⁻⁷ for the same rows and extends the sweep to q = 307. The 4·10⁻⁷ figure quoted throughout the project is the windowed one. The old README cited *this* file for that number, which was a mis-pointer; fixed 15/8. |
| `dirichlet_sweep_big.log` | `../dirichlet_sweep_windowed.log` | Partial run covering only the tail of the sweep (q = 211, 251, 307). The windowed log covers those rows and everything below them. The two agree on the Weil residuals to the printed digits; the `kollaps` column differs in the third decimal (0.0097 vs 0.0034 at q = 211, and similarly at 251/307) because the two runs used different windows — the same reason this file was rerun. |
| `synth_calibrate.log` | `../synth_batch.log` | First, single-seed synthetic calibration (CUE and Poisson at q = 151, λ ∈ {1, 1.4, 1.73}). `synth_batch.log` is the 12-seed batch that replaced it and carries the means, the error bars and the family comparison — that is the run cited as "synthetic CUE calibration (12 seeds), 30σ" in `../gevrey-family.md` §4q(c)–(d). |

## What is *not* here, and why

Deliberately left in the working tree, though a first pass might flag them:

- `../G_zero.npy`, `../meta.npy`, `../tau.npy` — regenerable in ~2 s by
  `python3 zeta_gram.py`, but `zeta_synth.py` reads them, and the documented
  run order depends on them being present. See the `.gitignore` note.
- `../mdd_kappa.py` — contains no executable code; the C20 run was done
  inline and only the docstring survives. It is nevertheless the *only*
  record of that measurement, and `../gevrey-family.md` cites it by name.
  Flagged in the file map rather than moved.
- `../arch_check.py`, `../parity_check.py` — small, runnable corroboration
  scripts (Appendix B archimedean integrals; parity-resolved orthogonality
  at q = 43) that no document happened to cite by filename. Undocumented,
  not dead; now listed in the main `README.md` file map.
- `../external-review/` — provenance, kept verbatim by standing instruction.
