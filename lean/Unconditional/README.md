# Unconditional: Theorem 1.1 of paper 1 without hypotheses

`Unconditional.theorem11 : ZetaGap.Paper1.Theorem11Conclusion` is Theorem 1.1
of paper 1 (summed over the q - 2 non-principal characters χ modulo a large
prime q, at least 19/27 - ε of the zeros of the L(s, χ) with |γ| ≤ T are
simple, for T₀ ≤ T ≤ (log q)^A) with no hypothesis. It is `ZetaGap.Paper1.theorem11_M8` (Theorem 1.1 under GRH, in
`../ZetaGap`) applied to `LFunction_eq_zero_re`, the theorem
`DirichletLZerosOnLine` of the Lean proof of GRH for Dirichlet L-functions.

Archived on Zenodo as a Software record: doi:10.5281/zenodo.25375796 (version 1.0.0, 18 December 2026; concept DOI 10.5281/zenodo.25375795 for all versions), a snapshot of the public repository https://github.com/pruzze/zeta-explorations-public at commit 4825e3c.

## Dependencies

| Package | Source | Pin |
|---|---|---|
| ZetaGap | `../ZetaGap` (this repository) | path |
| GRH | github.com/lsernau/grh-lean, subdirectory `grh-compact` (Apache-2.0; a rewriting of Levent Alpöge's proof, written by Claude by its README, published by L. Sernau) | commit 72fead102f663d5c7a407964a13dc0cf9d977207 |
| Mathlib | leanprover-community/mathlib4 | 56a005855ea17e0b0958f73ec801ae140b0a1679 (the same pin in both packages) |

Toolchain `leanprover/lean4:v4.35.0`. grh-compact is a dependency fetched by
lake, not vendored; nothing from it is copied here.

`ZetaGap.Paper1.DirichletLZerosOnLine` is a verbatim copy of grh-compact's
`DirichletLZerosOnLine` from `src/Statements.lean` (the defining text is
byte-identical), so the capstone type-checks by unfolding both definitions.

## Build and check

```
lake exe cache get
lake build
```

On 17-18 December 2026 (18 cores): `Build completed successfully (10145 jobs)`
in 24 minutes, peak memory about 7 GB. `#print axioms Unconditional.theorem11`
gives `[propext, Classical.choice, Quot.sound]`, as do
`Unconditional.dirichletLZerosOnLine` and grh-compact's `LFunction_eq_zero_re`.

## Trust base

The Lean kernel at v4.35.0, Mathlib at the pin above, ZetaGap (reviewed:
`../ZetaGap/REVIEW-COMPARISON-OPUS-FABLE.md`, `PAPER1-TOP-HOSTILE-FABLE.md`),
and grh-compact at the pinned commit. Before building, grh-compact's `src/`
(794 files, 112,827 lines) was searched for `#eval`, `run_cmd`, `initialize`,
IO, `extern`, `implemented_by`, `unsafe`, `axiom`, `sorry`, `native_decide`,
`debug.skipKernelTC`, and for `elab`/`macro`/`syntax` declarations and
`import Lean`: none occurs in code (its `Challenge.lean`, which states the
five theorems with `sorry` for the comparator tool, is not imported). Its
`lakefile.toml` sets `maxHeartbeats`, a stack size and elaboration options
(`autoImplicit`, `maxSynthPendingDepth`, pretty-printing); none affects the
kernel. A. Sutherland's page on the shorter proof
(math.mit.edu/~drew/shortgrh/, read on 26 November 2026) reports that both
editions compile, that the five theorems depend on the three standard axioms
only, and that `lake comparator --paranoid` accepts both. By grh-lean's
top-level README, no mathematician has read the proof through.
