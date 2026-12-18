# Hostile review: the composition `Unconditional.theorem11`

Reviewer: Claude (Fable 5.1), hostile mode. Date: 18 December 2026.
Repository state: commit 0ac79e2 (clean working tree). Scope: the claim

> "Theorem 1.1 of paper 1 is proved in Lean without hypotheses":
> `Unconditional.theorem11 : ZetaGap.Paper1.Theorem11Conclusion`, with axioms
> `[propext, Classical.choice, Quot.sound]`.

What was done: reading of `lean/Unconditional/*`, `lean/ZetaGap/ZetaGap/Paper1/{Statement,GRHStatements,GRHBridge,Defs,M8Final}.lean`,
grh-compact's `src/{Statements,Main}.lean`, `src/New/Main.lean` (top), `lakefile.toml`, `README.md`, `NOTICE`, `Challenge.lean`,
`comparator.json`; elaboration of four scratch files against the built capstone with `lake env lean` (no `lake build`,
no `lake update`, no network); kernel replay with the toolchain's `leanchecker`; greps of both source trees; manifest and
git-checkout comparison. Nothing in the repository was modified except this file. The faithfulness of
`Theorem11Conclusion` to the paper was reviewed before (`../ZetaGap/PAPER1-TOP-HOSTILE-FABLE.md`, items 1-4 HOLDS) and
was not redone; one observation about it is in item 5.

## Verdicts

| # | Item | Verdict |
|---|------|---------|
| 1 | Name resolution and shadowing in the capstone | HOLDS |
| 2 | `DirichletLZerosOnLine` is GRH for all Dirichlet L-functions in the strip; the types match by honest defeq | HOLDS |
| 3 | Axioms, and absence of trust-weakening constructs in ZetaGap and grh-compact | HOLDS |
| 4 | Pins: manifest, checked-out commits, identity of transitive pins with ZetaGap | HOLDS |
| 5 | README wording | MINOR (taste; two sentences could mislead, no rule broken) |
| 6 | Kernel replay with a locally available tool | HOLDS (capstone and grh-compact's top modules; see item 6 for scope) |

Overall: HOLDS. The claim stands as stated, with the trust base named in the README. (Items 6 and this line were completed by the coordinator after the review session was cut off by a machine crash; see item 6.)

## 1. Name resolution and shadowing

Module of origin of every name that matters, from `Lean.Environment.getModuleIdxFor?` in a scratch file importing
`Unconditional` (all 12,507 modules of the closure loaded):

```
Unconditional.theorem11                : module Unconditional.Theorem11
Unconditional.dirichletLZerosOnLine    : module Unconditional.Theorem11
ZetaGap.Paper1.Theorem11Conclusion     : module ZetaGap.Paper1.Statement
ZetaGap.Paper1.Theorem11               : module ZetaGap.Paper1.Statement
ZetaGap.Paper1.DirichletLZerosOnLine   : module ZetaGap.Paper1.GRHStatements
ZetaGap.Paper1.theorem11_M8            : module ZetaGap.Paper1.M8Final
LFunction_eq_zero_re                   : module Main            (grh-compact)
DirichletLZerosOnLine                  : module Statements      (grh-compact)
New.grh, New.zeros_on_line             : module New.Main        (grh-compact)
DirichletCharacter.LFunction           : module Mathlib.NumberTheory.LSeries.DirichletContinuation
riemannZeta                            : module Mathlib.NumberTheory.LSeries.RiemannZeta
NeZero                                 : module Init.Data.NeZero
DirichletCharacter                     : module Mathlib.NumberTheory.DirichletCharacter.Basic
InWindow, N, Ns, zerosUpTo, nonprincipal, mult, IsZero, simpleZerosUpTo : module ZetaGap.Paper1.Defs
analyticOrderNatAt, Set.ncard, finsum, Real.log, Nat.Prime : Mathlib
```

`#print Unconditional.dirichletLZerosOnLine` (run outside any namespace) prints the value `LFunction_eq_zero_re`, the
root-level constant; `#print LFunction_eq_zero_re` gives `theorem LFunction_eq_zero_re : DirichletLZerosOnLine :=
New.zeros_on_line New.grh`, which is the text of grh-compact's `src/Main.lean`. The imported module `Main` is
grh-compact's (`lakefile.toml`: `lean_lib Main`, `roots = ["Statements", "Main"]`); ZetaGap has no module outside
`ZetaGap.*`, and `Challenge` (the `sorry` stubs) is not loaded (checked: `moduleNames.contains `Challenge = false`).

A scan of all 60,509 constants in ZetaGap, Unconditional and grh-compact modules found no declaration in namespace
`ZetaGap` coming from a grh-compact module, and no declaration from grh-compact named `DirichletCharacter.*`,
`riemannZeta*`, `NeZero.*`, `Complex.re*` or `Real.log*` other than auto-generated `NeZero.*._simp_n` simp lemmas and
its own `riemannZeta_eq_zero_re`. grh-compact's global settings file `src/Lib/General/LinearAlgebra/Base.lean`
(instance priorities, `Classical.propDecidable` at low priority, simp-set changes) and ZetaGap's
`Upstream/Prelude/InstancePriorities.lean` only steer elaboration; the capstone elaborates no binder, numeral or
instance of its own: both of its theorems have a closed constant as type and a closed constant (applied) as value, so
no instance or notation in scope can change what they mean. The `pp.all` print of `Theorem11Conclusion` shows only
Mathlib instances (`Real.instLT`, `Complex.instField`, `Nat.instMulZeroClass`, ...).

Independent re-derivation in the scratch file, with fully qualified names and `_root_.LFunction_eq_zero_re`:
`review_t11 : ZetaGap.Paper1.Theorem11Conclusion := ZetaGap.Paper1.theorem11_M8 review_bridge` elaborates and
`#print axioms review_t11` gives `[propext, Classical.choice, Quot.sound]`.

Verdict: HOLDS.

## 2. The hypothesis is GRH, and the types match by honest defeq

Text. `sed`-extracted bodies of the four `def`s in `ZetaGap/Paper1/GRHStatements.lean` and
`grh-compact/src/Statements.lean` are byte-identical (`diff` empty, blank lines ignored); the only differences in the
files are the `namespace ZetaGap.Paper1` wrapper and the header comment.

Meaning. `DirichletLZerosOnLine` says: for every `N : ℕ` with `NeZero N`, every `χ : DirichletCharacter ℂ N`, every
`s : ℂ` with `0 < s.re < 1`, `DirichletCharacter.LFunction χ s = 0 → s.re = 1/2`. Mathlib's
`DirichletCharacter.LFunction χ s` unfolds to `ZMod.LFunction χ s = N^(-s) * ∑ j, χ j * hurwitzZeta (toAddCircle j) s`
(`#print`), the analytic continuation of the Dirichlet series; its only junk point is `s = 1` (the Hurwitz zeta's),
which lies outside the open strip, so inside the strip the Prop speaks about the true L-function of χ as a character
modulo N (for imprimitive χ, with the Euler factors at p | N, which do not vanish for Re s > 0, `GRHBridge.lean`,
`dirichletLZerosOnLine_iff_primitive`). N = 1 is included (`LFunction_modOne_eq`: L(s,1) = ζ(s)), so the Prop
contains RH. The principal-character pole at s = 1 is irrelevant to the strip. The Prop is GRH as usually stated,
not weaker and not vacuous; this agrees with the earlier review (`PAPER1-TOP-HOSTILE-FABLE.md`, item 2) and with
grh-compact's README ("All moduli N ≥ 1 and all characters are covered, primitive or not").

What the composition needs is only that `theorem11_M8` consumes exactly this Prop:
`ZetaGap.Paper1.Theorem11 = DirichletLZerosOnLine → Theorem11Conclusion` (`#print`), `theorem11_M8 : Theorem11`,
and `dirichletLZerosOnLine : ZetaGap.Paper1.DirichletLZerosOnLine`. So the only unification is
`ZetaGap.Paper1.DirichletLZerosOnLine =?= DirichletLZerosOnLine`.

Is that defeq accidental? The elaborated values are not syntactically identical (`Expr ==` is false; `Expr.eqv`
false). A structural diff found exactly two differences:

1. the hygienic name of the instance binder (`inst._@.ZetaGap.Paper1.GRHStatements...` vs `inst._@.Statements...`),
   which the kernel ignores (binder names are not part of the term up to alpha);
2. the numeral `2` in `1 / 2` is `@OfNat.ofNat ℝ 2 (@instOfNatAtLeastTwo ℝ 2 Real.instNatCast p)` with
   `p = ZetaGap.Paper1.RiemannZetaZerosOnLine._proof_1` on one side and `RiemannZetaZerosOnLine._proof_1` on the
   other: two auxiliary lemmas, each of type `Nat.AtLeastTwo (1 + 1)`, which is a `Prop` (`class Nat.AtLeastTwo (n : ℕ)
   : Prop`). They are equal by proof irrelevance, a kernel rule, not a coincidence.

Everything else (universe levels, every instance path, `Complex.instField`, `Real.instLT`, the `HDiv` instance) is
identical. `Meta.isDefEq` returns true, and the kernel accepted the declaration (item 6). The defeq is delta on two
`def`s plus proof irrelevance: standard and robust (it would survive, e.g., a Mathlib bump that kept the statements
elaborating). Nothing in the composition depends on reducibility attributes, `abbrev`, unification hints, or
`backward.isDefEq.respectTransparency` (which is an elaborator option; both occurrences in the two projects are
inside proofs and never in the capstone).

Verdict: HOLDS.

## 3. Axioms and trust-weakening constructs

Re-run in the scratch file (`lake env lean`, from the built oleans):

```
'Unconditional.theorem11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unconditional.dirichletLZerosOnLine' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_M8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Environment-wide: the only axiom declarations in the whole 12,507-module environment are Lean core's
(`propext`, `Classical.choice`, `Quot.sound`, `sorryAx`, and the compiler-internal `lcProof`, `lcErased`, `lcCast`,
`lcVoid`, `lcAny`, `lcUnreachable`, `Quot.lcInv`, `isScalarObj`, all in `Init.Prelude`/`Init.Core`). No axiom is
declared by Mathlib, ZetaGap, Unconditional or grh-compact. Among the 60,509 constants of the ZetaGap, Unconditional
and grh-compact modules there is one `opaque`: `Mathlib.Tactic.LinearCombinationPrime.expandAdditiveCombo`
(a `partial def` in ZetaGap's vendored `additive_combination` tactic, meta code; kernel-irrelevant). A scan of
types and values for `sorryAx` found nothing, but it is only informative for definitions: at v4.35.0 the imported
environment carries no proof bodies for theorems (`hasValue = false` for all 50,591 theorems of these modules), so the
authoritative check is `#print axioms`, which reads the proofs from the server/private olean parts. Control: `#print
axioms ZetaGap.Family.family_averaged_two_thirds` (the intentional `sorry` of `FamilyTheorem.lean`, loaded by `import
ZetaGap`) correctly reports `[propext, sorryAx, Classical.choice, Quot.sound]`, so the clean triple for
`Unconditional.theorem11` is a real result, not an artifact of missing bodies. (`leanchecker` likewise loads all three
olean parts before replaying, `LeanChecker.lean` lines 17-31.)

Source greps (`grep -rn --include='*.lean'`), both trees:

ZetaGap (`lean/ZetaGap/ZetaGap`): `implemented_by` 0, `@[extern` 0, `unsafe` 0, `opaque` 0, `skipKernelTC` 0,
`ofReduceBool` 0, `native_decide` 0, `run_cmd` 0, `#eval` 0, `initialize` 0. `axiom`: 8 textual hits, all prose or
inside a docstring's fenced example (`Upstream/FromPNTPlus/Tactic/AdditiveCombination.lean:232-233`, `axiom qc : ℚ`
inside the `/-- ... -/` block that documents the tactic; confirmed not a declaration by the environment scan above).
`sorry`: 6 hits; 5 are prose, 1 is the intentional specification `ZetaGap.Family.family_averaged_two_thirds`
(`FamilyTheorem.lean:372`), which `import ZetaGap` does load but which no constant in the axiom closure of
`theorem11` uses (its `#print axioms` is the clean triple). `set_option`: 33 hits, all `maxHeartbeats`,
`linter.*`, `lang.lemmaCmd`, or `backward.isDefEq.respectTransparency false` (elaborator-side; the kernel re-checks
the resulting terms). `syntax`/`elab_rules`: the vendored `additive_combination` tactic only. One instance-priority
file (`Upstream/Prelude/InstancePriorities.lean`, `attribute [instance 10] LieAlgebra.toModule`), not in the import
closure of `Paper1/Statement.lean` (which imports only `Defs` and `GRHStatements`, each importing only `Mathlib`).

grh-compact (`src/`, 794 files, 112,827 lines): `implemented_by` 0, `unsafe` 0, `opaque` 0, `skipKernelTC` 0,
`ofReduceBool` 0, `native_decide` 0, `sorry` 0, `run_cmd` 0, `#eval` 0, `initialize` 0, `import Lean` 0, `macro` 0,
`syntax` 0, `elab` (word) 0. `extern`: 6 hits, all the word "external" in comments. `axiom`: 5 hits, Mathlib's
lemma `axiomOfChoice` (3) and the words "axiomatised"/"axioms" in comments (2). `notation`: 2 hits in comments.
`set_option`: 45 hits, all `backward.isDefEq.respectTransparency false`, `synthInstance.maxHeartbeats`,
`synthInstance.maxSize` or `warning.simp.varHead` (none affects the kernel). `lakefile.toml`: `maxHeartbeats
4000000`, `--tstack=400000`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`,
`pp.unicode.fun` (none weakens checking). `Challenge.lean` (five `sorry` stubs for the Comparator) is a separate
`lean_lib` with `srcDir = ".."`, imported by nothing (`grep Challenge src` empty; not among loaded modules).
Global settings in `src/Lib/General/LinearAlgebra/Base.lean`: `attribute [instance ...]` re-prioritisations,
`attribute [instance low] Classical.propDecidable`, simp-set edits; no axiom, as its README says.

Verdict: HOLDS.

## 4. Pins and checked-out state

`lake-manifest.json` of Unconditional: GRH, `url = https://github.com/lsernau/grh-lean`, `subDir = grh-compact`,
`rev = inputRev = 72fead102f663d5c7a407964a13dc0cf9d977207`; ZetaGap by path `../ZetaGap`. Against
`lean/ZetaGap/lake-manifest.json`: every package present in both (mathlib 56a00585..., plausible dfa4f381...,
LeanSearchClient d6b4c7be..., importGraph a41f0e9a..., proofwidgets df72b022..., aesop 4a174c49..., Qq dce0ad79...,
batteries 66e46918..., Cli c24fe607...) has the same rev; the only entries not in ZetaGap's manifest are GRH and
ZetaGap itself. grh-compact's own `lake-manifest.json` has the same nine pins. Toolchain `leanprover/lean4:v4.35.0`
in all three `lean-toolchain` files, and `lean --version` of the elan toolchain used by `lake env` is 4.35.0.

Checkouts (`git -C .lake/packages/<p> rev-parse HEAD` and `status --porcelain`): all ten git packages are at exactly
the manifest rev and clean (GRH at 72fead10; mathlib at 56a00585). The grh-compact build directory holds `Main.olean`
and `Statements.olean` (built 17 Dec 23:5x-18 Dec 00:00). No ZetaGap source is newer than its olean (0 stale/missing of
all `ZetaGap/**/*.lean`); `Theorem11.olean` is newer than `Theorem11.lean`. So the oleans that `lake env lean` and
`leanchecker` consumed correspond to the sources in the clean working tree.

Verdict: HOLDS.

## 5. README wording (rule vs taste)

Checked against the facts above and against grh-compact's own documents. No rule violation (nothing false that
affects the mathematical claim). Points of taste, in decreasing weight:

* "at least 19/27 - ε of the zeros of L(s, χ), χ non-principal modulo a large prime q, |γ| ≤ T, are simple" can be
  read per character. The theorem is about the family aggregate, Σ_χ N_s ≥ (19/27 − ε) Σ_χ N over the q − 2
  non-principal characters; no per-χ statement is proved. Suggest "of the zeros of the L(s, χ), summed over the q − 2
  non-principal χ modulo a large prime q".
* "grh-compact has passed external machine checks (A. Sutherland, math.mit.edu/~drew/shortgrh/, including the
  comparator)": not verifiable offline in this review, and grh-compact's README states only its own runs ("we ran
  Comparator ... and it accepted the proofs"). The paper's Remark 9.1 attributes Sutherland's report to the Alpöge
  development released 20 November 2026, whereas the capstone uses Sernau's compact rewriting (25 November);
  the statements are the same (NOTICE: `src/Statements.lean` "taken from that proof unchanged"), the proof text is
  not. If the README keeps the Sutherland sentence it should say what the cited page checks (which edition); if the
  paper's remark is to be updated to "without hypothesis", it should name the edition actually composed.
* "by its README, no mathematician has read the whole proof": the sentence ("No mathematician has read it through")
  is in the repository's top-level `README.md` (grh-lean), not in `grh-compact/README.md`.
* "Its lakefile.toml sets maxHeartbeats and a stack size only": it also sets `autoImplicit = false`,
  `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3` and `pp.unicode.fun`. None matters; "only" is slightly
  off.
* "compact edition by L. Sernau": grh-compact's README says "The Lean text and the documents in this project were
  written by Claude (AI)"; Sernau is the publisher of the repository. "published by L. Sernau" would match its own
  attribution.
* Line counts (794 files, 112,827 lines of `src/`) are correct (`find | wc`, `cat | wc -l`); grh-compact's
  README says "113,000 lines in all", consistent. The build figures (10145 jobs, 24 minutes, ~7 GB) match the
  WORKLOG entry (1452 s wall, 7.2 GB peak RSS) and were not reproduced here (no `lake build` by instruction).
* "without hypotheses" is correct in the Lean sense: the type of `theorem11` has no hypothesis, and the axiom
  closure is the standard triple. The trust base paragraph states the remaining trust (kernel, Mathlib, ZetaGap,
  grh-compact at the pin) correctly.
* Stale comment, not in this README but adjacent: `ZetaGap/Paper1/GRHStatements.lean` header says "Verified to
  elaborate at this project's pin (Lean v4.33.0-rc2, Mathlib v4.33.0-rc2)"; the project is now at v4.35.0 /
  56a00585 (the verification is now stronger, since the capstone type-checks the copy against the original).

Also noted for the caller: the review brief pointed at `after-grh/paper/grh-family-simple-zeros.tex` as "the paper";
its Theorem 1.1 is a different result (N* ≤ (c_0 + C E) N, c_0 ≈ 1.32). The Lean statement and
`Statement.lean`'s line references match `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (Theorem 1.1 there is the
19/27 statement; Remark 9.1 names `LFunction_eq_zero_re`). The capstone README does not name a file, so this is a
brief error, not a repository error.

Verdict: MINOR (taste only).

## 6. Kernel replay

Available without downloading: the v4.35.0 toolchain ships `leanchecker` (Kim Morrison / Sebastian Ullrich's
`lean4checker` logic, `src/lean/LeanChecker.lean`), run as `lake env leanchecker <module>`; it re-adds each
constant of the named module(s) to the kernel environment built from the module's imports (`replayFromImports`),
and with `--fresh` replays the entire import closure into an empty environment. grh-compact's readable-edition
README recommends the same tool. `lean4lean`/`nanoda_bin` binaries are also in the toolchain's `bin/` but were not
used.

Runs (exit code 0, no "leanchecker found a problem"):

```
lake env leanchecker Unconditional                 # all modules with prefix Unconditional, i.e. Unconditional and Unconditional.Theorem11
lake env leanchecker -v Unconditional.Theorem11    # "replaying Unconditional.Theorem11"
```

Completed by the coordinator on 18 December 2026 (the review session ended in a machine crash before item 6 was
written up; the runs were repeated after a rebuild, commit 838171a sources), from `lean/Unconditional`, one
`lake env leanchecker <prefix>` per line, exit code and wall time:

```
Unconditional   exit 0     9 s   (Unconditional, Unconditional.Theorem11)
Statements      exit 0    33 s   (grh-compact's statements)
Main            exit 0    11 s   (grh-compact's five theorems)
ZetaGap         exit 137  208 s  (killed by the system: out of memory)
New             exit 137   90 s  (killed by the system: out of memory)
Lib             stopped by the coordinator (the machine ran out of memory)
```

Not done: `leanchecker --fresh Unconditional.Theorem11` (replay of all 12,507 modules, Mathlib included, into an empty
kernel environment); this takes hours and was out of scope for this session. The per-module replays above re-verify
the two capstone declarations (the composition itself) and grh-compact's `Statements` and `Main` against the kernel; trust in the
imported oleans of Mathlib and the remaining grh-compact modules rests on their own builds (the kernel checked every
declaration when they were compiled on this machine on 17-18 December).

Replaying whole module groups (ZetaGap with about 300 modules, grh-compact's `New` and `Lib`) loads the full import
closure per run and exhausted the 64 GB machine twice (the crash of the night of 17-18 December was most likely the
reviewer's own run). Those groups were not replayed; their declarations were kernel-checked when they were compiled.

Verdict: HOLDS for the composition; the full replay of ZetaGap and grh-compact is not done.

## Not checked

* Faithfulness of `Theorem11Conclusion` to Theorem 1.1 (done in `PAPER1-TOP-HOSTILE-FABLE.md`).
* The mathematics of grh-compact (76k lines) and of ZetaGap's proof of `theorem11_M8`; only their kernel acceptance
  and axiom closure.
* A fresh (whole-closure) kernel replay; external claims (Sutherland's page) needing network.
