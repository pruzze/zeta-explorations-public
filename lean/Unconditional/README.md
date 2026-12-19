# Unconditional: Theorem 1.1 of paper 1 without hypotheses

`Unconditional.theorem11 : ZetaGap.Paper1.Theorem11Conclusion` is Theorem 1.1
of paper 1 (summed over the q - 2 non-principal characters χ modulo a large
prime q, at least 19/27 - ε of the zeros of the L(s, χ) with |γ| ≤ T are
simple, for T₀ ≤ T ≤ (log q)^A) with no hypothesis. It is `ZetaGap.Paper1.theorem11_M8` (Theorem 1.1 under GRH, in
`../ZetaGap`) applied to `LFunction_eq_zero_re`, the theorem
`DirichletLZerosOnLine` of the Lean proof of GRH for Dirichlet L-functions.

Archived on Zenodo as a Software record: version 1.1.0 (19 December 2026, Lean v4.37.0), doi:10.5281/zenodo.25416450, a snapshot of the public repository https://github.com/pruzze/zeta-explorations-public; version 1.0.0 (18 December 2026, Lean v4.35.0), doi:10.5281/zenodo.25375796, the snapshot at commit 4825e3c; concept DOI 10.5281/zenodo.25375795 for all versions. Version 1.0.0 depends on grh-lean's compact edition (below, "History").

## Dependencies

| Package | Source | Pin |
|---|---|---|
| ZetaGap | `../ZetaGap` (this repository) | path |
| GRH | github.com/leanprover-community/riemann-hypothesis (Apache-2.0; the Lean community's maintained edition of the GRH proof: its `main` branch is the readable edition `grh/` of L. Sernau's grh-lean at commit 72fead10, a rewriting of Levent Alpöge's proof written by Claude by its README, moved to the repository root and maintained since) | commit 7debf309b516d638efd26ab3da8f8975bae00ac5 (18 December 2026) |
| TauCeti | github.com/TauCetiProject/TauCeti (Apache-2.0; by its README, a library of formal mathematics on human-directed roadmaps, implemented and maintained by AI contributors, incubated by the Lean FRO and the Mathlib Initiative), required by GRH: 545 of its 819 source files import 896 distinct Tau Ceti modules | tag `v4.37.0` = commit 8da081f38942c3b2b4930ac863f772106d6ef9d8 (16 December 2026) |
| literature-links | github.com/mathlib-initiative/literature-links (Apache-2.0), required by GRH for its citation exporter only; lake clones it, no module of ours or of GRH imports it, and `lake build` does not compile it | commit 330833d6e53fcc9a67e69549fce9b9db908deaf6 |
| Mathlib | leanprover-community/mathlib4 | b19a33db3379b26e9dd8e640ee93c4f0548fca0a (the same pin in all packages; GRH's, Tau Ceti's and ZetaGap's manifests agree on every transitive package) |

Toolchain `leanprover/lean4:v4.37.0`. GRH and Tau Ceti are dependencies fetched by
lake, not vendored; nothing from them is copied here.

`ZetaGap.Paper1.DirichletLZerosOnLine` is a verbatim copy of
`DirichletLZerosOnLine` from `src/Statements.lean` of the GRH proof (the
defining text is byte-identical in grh-lean's compact edition and in
leanprover-community/riemann-hypothesis at the pinned commit, checked with
`cmp` on 19 December 2026), so the capstone type-checks by unfolding both
definitions. The GRH repository's `src/Statements.lean` and `src/Main.lean`
use the module system (`module`, `public import`, `@[expose] public section`);
the four definitions are exposed, so the unfolding works from this
non-`module` project as before.

## Build and check

```
lake exe cache get          # Mathlib's official cache, nothing else
lake build --no-cache       # GRH and Tau Ceti are compiled from source
```

`lake build --no-cache` compiles the GRH proof and the Tau Ceti modules it
imports from source. The GRH repository configures two artifact caches of its
own (`rh-cache.taucetiproject.org`, `cache.taucetiproject.org`; Tau Ceti a
third, `trusted-cache.taucetiproject.org`) and a `lake exe cache` that fetches
from them; none is used here. Lake downloads from a configured cache only when
`LAKE_ARTIFACT_CACHE` or the root package's `enableArtifactCache` is set, and
neither is; `--no-cache` and `LAKE_ARTIFACT_CACHE=false` were set as well. The
GRH repository's own `CACHE.md` says of its cache that "the cached files were
built from an unverified third-party proof, and the cache does not verify
anything. ... To check the proof, build it from source yourself, without this
cache."

On 19 December 2026 (18 cores, `LEAN_NUM_THREADS=12`): ZetaGap alone
`Build completed successfully (19049 jobs)` in 4 minutes (239 s) from a clean build directory, the memory in use on the
machine growing by at most 4.6 GB during the build (the largest single lean
process 6.1 GB); this project `Build completed successfully (32611 jobs)`:
the build from source of the GRH proof (811 modules) and of the Tau Ceti
modules it imports (5,962 modules) took 24 minutes (1413 s), memory growth
at most 3.3 GB (largest process 2.7 GB); the capstone module itself 33 s.
`#print axioms Unconditional.theorem11` gives `[propext, Classical.choice,
Quot.sound]`, as do `Unconditional.dirichletLZerosOnLine`, GRH's
`LFunction_eq_zero_re` and ZetaGap's `theorem11_M8`.

## Comparator

`Challenge.lean` (project root) states `Unconditional.theorem11` with
`sorry` in place of the proof, for the tool Comparator, on the model of the
GRH repository's own `Challenge.lean`; it imports only
`ZetaGap.Paper1.Statement` (whose imports are Mathlib's alone, plus
`ZetaGap.Paper1.Defs` and `GRHStatements`), nothing of the proof of either
theorem, and nothing imports it. It is the only `sorry` in this project and
is not a default build target (`lake build Challenge` compiles it).
`comparator.json` names the challenge module, the solution module
`Unconditional`, the theorem `Unconditional.theorem11` and the permitted
axioms `propext`, `Quot.sound`, `Classical.choice`, as the GRH repository's
`comparator.json` does for its five theorems.

Comparator has not been run here: a kernel replay of the whole environment
(Mathlib, Tau Ceti, the GRH proof and ZetaGap) exhausted the memory of a
64 GB machine twice on 17-18 December 2026 (`lean/Unconditional/COMPOSITION-HOSTILE-FABLE.md`,
WORKLOG 18 December). `comparator-workflow.yml.draft` is a GitHub Actions
workflow, not activated, on the model of the GRH repository's
`.github/workflows/comparator.yml`: it compiles the challenge against the
statement modules and checks that it has exactly one `sorry`; like the model
it does not run Comparator and is no verdict on the proof.

## Trust base

The Lean kernel at v4.37.0, Mathlib at the pin above (from its official
cache), ZetaGap (reviewed: `../ZetaGap/REVIEW-COMPARISON-OPUS-FABLE.md`,
`PAPER1-TOP-HOSTILE-FABLE.md`), the GRH proof at the pinned commit and the
Tau Ceti modules it imports, both compiled from source here. Before building,
on 19 December 2026, the GRH repository's `src/` (819 files, 489,727 lines,
every file a `module`) was searched for `#eval`, `run_cmd`, `initialize`,
IO, `extern`, `implemented_by`, `unsafe`, `axiom`, `sorry`, `native_decide`,
`debug.skipKernelTC`, `import Lean` and the `meta` keyword: none occurs in
code (three `axiom` hits are prose in comments). Its `elab`/`macro`/`syntax`
declarations are three tactic macros (`scale_arith`, `scale_split`,
`scale_grind` in `src/New/Reduction/Data/Magnitudes.lean`, `syntax` plus
`macro_rules` expanding to `linarith`, `grind` and `simp`) and two
notations; eight `set_option synthInstance.maxHeartbeats 40000 in`; one
`import all` (of a Tau Ceti module); the imports outside Mathlib, Tau Ceti
and itself are Aesop and `Std` modules that Mathlib itself depends on. Its
`Challenge.lean` (the five theorems with `sorry`) is not imported by anything
under `src`, and its `lakefile.toml` sets `maxHeartbeats 200000`, a stack
size (`--tstack=400000`) and elaboration options, none of which affects the
kernel. The same search over Tau Ceti's `TauCeti/` tree (71,790 files,
17.3 million lines, every file a `module`) found no `#eval`, `run_cmd`,
`initialize`, `extern`, `implemented_by`, `unsafe`, `axiom`, `sorry`,
`native_decide`, `skipKernelTC` or `import Lean` in code (hits of `axiom`,
`sorry`, `unsafe`, `#eval` and `IO` are prose in docstrings or a local
notation named `IO`), 92 `local macro` tactic macros and no `elab`, and
1,840 uses of `decide +kernel`. The `scripts/` directories of both
repositories (cache clients, CI, axiom audits) are not built when they are
dependencies.

The GRH repository's README states that the proof "belongs to its author
Levent Alpöge with Claude" and that the repository is a community effort to
clean up and maintain the formalization; whether any mathematician has read
the proof through is not claimed there.

## History

Version 1.0.0 (17-18 December 2026, Zenodo doi:10.5281/zenodo.25375796) required
grh-lean's compact edition (github.com/lsernau/grh-lean, subdirectory
`grh-compact`, commit 72fead102f663d5c7a407964a13dc0cf9d977207) at Lean
v4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679: `Build completed
successfully (10145 jobs)` in 24 minutes, peak memory about 7 GB, same axioms.
grh-compact's `src/` (794 files, 112,827 lines) had been searched as above with
the same result (no hit in code; `Challenge.lean` not imported; `lakefile.toml`
with `maxHeartbeats 4000000` and `--tstack`). A. Sutherland's page on the
shorter proof (math.mit.edu/~drew/shortgrh/, read on 26 November 2026)
reports that both editions compile, that the five theorems depend on the
three standard axioms only, and that `lake comparator --paranoid` accepts
both. By grh-lean's top-level README, no mathematician has read the proof
through. The hostile review of the composition
(`COMPOSITION-HOSTILE-FABLE.md`) concerns that version; the capstone file
and both statements are unchanged since.
