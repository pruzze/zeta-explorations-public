# The RH/GRH claim at alpo.ge: read-only inspection of the Lean archive

2026-11-20 16:18, by Claude for Fredrik. Status: the archive was read, not
built. Nothing here confirms or refutes the claim.

## Sources

- http://alpo.ge/remark.pdf, fetched 2026-11-20; 4 pages; PDF creation date
  20 Nov 2026 13:52 CET; md5 d61417f86060f4bfd51159ce360d7933. The file
  carries no author name, in the text or in the metadata. Attribution
  to L. Alpoge rests on the domain and on the content and was not
  verified.
- https://alpo.ge/lean.tar.gz.part01 ... part14, fetched 2026-11-20
  (13 parts of 18,000,000 bytes and one of 5,275,554; 239 MB joined;
  md5 of the joined file 9dcd1b062ac7c6b389c2e31ae7c33737; gzip test
  passes). A part15 does not exist (the server returns an HTML page).
  The archive is kept outside the repository.

## What the note claims

A proof of the Riemann Hypothesis found with Claude, extending to the
Generalized Riemann Hypothesis for Dirichlet L-functions, formalized
in Lean "without assumptions"; only the Lean is presented. Pages 3-4
are a 20-item timeline (6 Oct to 16 Nov 2026) which the author says is
partly a paraphrase of an AI summary. The note contains no
mathematics that can be checked.

## What the archive contains

- 175,187 `.lean` files, 17,374,215 lines, 1.03 GB uncompressed, plus
  `lean-toolchain` (leanprover/lean4:v4.33.1), `lakefile.toml` and
  `lake-manifest.json` (Mathlib at rev 0df444a360ea...; the usual
  Mathlib dependencies). All entries are regular files; no absolute
  paths, no `..`.
- `src/Statements.lean` imports only Mathlib and defines four
  propositions; `src/Main.lean` (12 lines) proves five theorems:
  `riemannHypothesis : RiemannHypothesis` (Mathlib's definition), the
  same in an explicit form, non-vanishing of
  `DirichletCharacter.LFunction chi s` for Re s > 1/2 (every modulus,
  every character, excluding chi = 1 at s = 1), and zeros in the open
  strip on Re s = 1/2 (all characters; primitive characters).
- The statements are the correct formalizations as far as reading
  goes: they use Mathlib's `riemannZeta`, `RiemannHypothesis` and
  `DirichletCharacter.LFunction`, no local redefinition of these names
  exists in the tree (two unrelated `LFunction` definitions sit inside
  other namespaces), and `Main.lean` uses no notation.
- The proof chain from `Main.lean` runs through
  `Supplements/Kernels/MainTheorems.lean` to
  `Development/AutomorphicArithmetic/CharacterBoxes/MainConclusion.lean`
  (`UpperTheory.FinalTheorems.everyCharacter`), with no hypotheses left
  on the final theorems.

## Text search over all files

Zero occurrences of: the `axiom` keyword (the 296 hits of the string
are identifiers such as `AxiomsFromFamilies`), `sorry`, `sorryAx`,
`admit`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`,
`implemented_by`, `@[extern`, `opaque`, `debug.skipKernelTC`,
`initialize`, `#eval`, file or process access (`IO.FS`, `IO.Process`,
`readFile`, `writeFile`).

Present and looked at:
- one metaprogram that calls `addDecl` to copy definitions and
  theorems under new names
  (`Formalism/HermitianCurvature/HermitianCurvatureProofs/CutCptCopy.lean`);
  `addDecl` goes through the kernel;
- 4 `elab`, 87 `macro` (tactic shorthands in the ones read), 1,695
  `local notation`;
- 5 `run_cmd` lines in `BuildAid/` that add names to a
  library-suggestion deny list;
- options `allowUnsafeReducibility` (37), `genSizeOfSpec` (181),
  `genInjectivity` (179), `hygiene` (31), which affect elaboration,
  not the kernel.

## What this does and does not establish

Established by reading: the five final statements say what the note
claims, and the source text contains no declared axiom, no `sorry`
and none of the known ways to bypass the kernel.

Not established: that the project compiles; that `#print axioms` on
the five theorems returns only `propext`, `Classical.choice` and
`Quot.sound`; that 17 million lines contain a correct proof. A text
search cannot see an elaboration failure, and it does not replace the
kernel. Only a build decides, followed by an axiom audit, ideally
with an independent checker (lean4checker or an external kernel).

A build executes the archive's metaprograms at compile time and is
therefore the execution of third-party code. It needs Fredrik's
separate decision and a sandbox without network access after the
Mathlib cache is fetched. The size (about eight times Mathlib by line
count, `maxHeartbeats = 4000000`) suggests days of CPU time; that is
an estimate.

## Consequences for this project, if the claim holds

"On the line" in Theorem 1.1 becomes automatic. The unconditional
pair-correlation results of 2026 (AF26, Hua-Yang, ours, Johns,
D'Souza) reduce to the earlier GRH literature. Simplicity of zeros
does not follow from GRH and remains open.

## Build (2026-11-20, in progress)

Checked before building: the pinned Mathlib revision 0df444a360ea...
is not on Mathlib's master branch, but it is the official tag
`v4.33.1` of leanprover-community/mathlib4: the tag `v4.33.0`
(db584cd6..., on master) plus one commit by Kim Morrison that changes
only `lean-toolchain` from v4.33.0 to v4.33.1. Mathlib is unmodified.

Setup: Docker container under OrbStack (not an OrbStack Linux
machine, which would see the host's home directory). The container
sees one named volume, the archive read-only and two scripts
read-only; it runs as a non-root user with all capabilities dropped.
Phase A, with network: elan, Lean v4.33.1, unpacking, `lake exe cache
get` (8,690 prebuilt Mathlib files from the official cache); no file
of the archive is elaborated in this phase. Phase B, started
2026-11-20 16:35 CET with `--network none`, 14 cores, 38 GB: `lake
build` of all default targets, then `#print axioms` for the five
theorems of `Main.lean`.

After four minutes: 95 files of the archive built, no error, 6.7 GB
of memory in use. At that rate the 175,187 files take about five
days; the rate of the first files need not hold.

Status 2026-11-20 20:20 CET (3 h 45 min): 20,456 of the archive's
175,187 modules have an `.olean`, no error line in the build log,
7.0 GB of memory in use. The earlier counts in this section were read
from the log's check-mark lines, which undercount; the `.olean` count
is the measure from here on. Average rate about 90 modules a minute,
which puts the end of the build about a day away if it holds.

Disk: for every module lake writes a `*.setup.json` listing the
artifacts of all transitive imports, 5 to 7 MB each. After 20,456
modules these files took 108 GB against 14 GB of `.olean` files, and
the volume had 141 GB left; the build would have filled the disk
within hours. From 20:25 a loop outside the build compresses the
setup file of each finished module with zstd (`zstd -3 --rm`, about
20 to 1, restores to the identical file). A module counts as finished
when its `.olean` exists and the setup file is older than ten
minutes. `lean` reads the setup file once at startup; no process had
one open when checked. Sources, `.olean` files and the build process
are not touched. If lake nevertheless misses a setup file, that shows
as a lake error about a missing file, not as a Lean error, and the
files can be restored with `zstd -d`.

Status 2026-11-21 06:20 CET: 34,052 modules, no error. Two changes
on the evening of 20 November: at 22:25 the container was limited to
eight cores' worth of CPU (`docker update --cpus 8`, no restart), at
Fredrik's request; and at 22:41 the Mac went to idle sleep, so that
almost nothing was built until it was woken at 06:16. From 06:20 a
`caffeinate -i -s` process tied to the container holds a no-sleep
assertion; no power setting was changed. The SHA-256 of our copy of
the archive equals the one on A. Sutherland's verification page
(9631b4f0...f49c7fc); his full build and several kernel replays have
passed, see external-review/rh-grh-two-claims-status-2026-11-21.md.

Status 2026-11-22 06:22 CET: 108,544 modules, no error. The rate
fell from about 90 modules a minute on the first evening to 24 a
minute in the night to 22 November (heavier modules in
`Development/AbelianVarietyTheory`; all 14 cores busy).

What became public on 21 and 22 November (both pages fetched and read
by a subagent on 22 November, about 09:10 CET; not read by Claude
directly):

- https://leanprover-community.github.io/blog/posts/riemann-hypothesis/ ,
  dated 2026-11-21 13:55: a joint statement of the Lean and Mathlib
  communities, endorsed by the Lean FRO and the Mathlib Initiative,
  certifies the statement and the proof of Mathlib's
  `RiemannHypothesis`. It rests on: the Mathlib statement vetted by
  people it describes as experts in Lean and number theory;
  compilation reproduced by dozens of people with the same export
  file; `comparator` and `con-leche --compare` matching the proved
  theorem to the Mathlib statement; the export accepted by Lean's
  official kernel, by con-leche and con-ron, and by several
  third-party checkers. It names no individual, does not mention the
  Dirichlet L-function statements, and says nothing on why the proof
  works.
- https://math.mit.edu/~drew/grh/ , stamped 2026-11-22 04:35 UTC:
  A. Sutherland has added an independent `lake build Main` in a
  bubblewrap sandbox without network on a second machine (finished
  21 November 18:07 UTC); its export is identical to the published
  one, and 175,186 of 175,187 compiled files are identical to his
  manifest, the exception being one module that compiles
  non-deterministically (Lean issue #15498). The page says the
  per-file hashes depend on the build directory. Still running at the
  stamp: Lean's default and paranoid kernels on the export, and the
  end-to-end `lake comparator` run. New: Robin's and Lagarias's
  inequalities obtained by combining the proof with an existing
  formalization (kimihiro64/Robin1984).
- http://alpo.ge/remark.pdf is unchanged (same md5 as on
  20 November). No human-readable account of the proof was found.

Outcome: stopped, not completed. The container was paused on
22 November at 12:17 CET (the laptop was closed for travel), resumed
at 23:25 with four cores, and stopped at 23:35 on Fredrik's decision:
117,349 of 175,187 modules built, no error line in the log, no
`#print axioms` run. Reason: the one thing this build could add, a
full `lake build` in a sandbox, has been done by Sutherland, and the
compilation has been reproduced by many others; the comparison with
his manifest would in any case not be direct, since the hashes depend
on the build directory. What our run establishes: two thirds of the
archive compiles without error in a sandbox with no network. It is
not a verification of the claim. The volume `rhbuild-vol` (289 GB)
and the stopped container are kept until Fredrik decides; `lake
build` is incremental, so the run can be resumed.
