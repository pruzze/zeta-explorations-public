# zeta-explorations

Working repository for a draft theorem in analytic number theory:

> At least **2/3 − o(1)** of the zeros of Dirichlet *L*-functions in the
> low-lying window (T, 2T], T = (log q)^(2+ε), are **simple and on the
> critical line**, on average over the q−2 non-principal characters mod a
> prime q.

This is the statement flagged as open in Remark 7.2(iii) of *"More than two
thirds of the zeros of the Riemann zeta function lie on the critical line"*
(Anthropic, 2026-08-10; the local copy is
`claude-2026-more-than-two-thirds.pdf`, "the source paper"), whose inertia
machinery the argument ports to the family setting. The zero side is
unconditional — no GRH. The prime side is closed by character orthogonality
and elementary congruence counting at bandwidth λ < 1. The story is
**inertia + family averaging + character orthogonality**; the Gevrey-2 window
is infrastructure, not the idea.

The repository also contains a second, unfinished program (Part II) that aims
at 11/12 under one named prime-side hypothesis, and — more usefully — a
complete map of why that hypothesis is currently out of reach.

## What this project is, honestly

The mathematics, the prose, the Lean formalizations and the numerics were
produced by Anthropic's Claude in extended autonomous sessions, directed by
Fredrik Prüzelius, who set the goals, made every strategic decision, and takes
responsibility for the content. It began on 2026-08-11 as a numerical
replication of the source paper and turned into an attempt at the family
extension that paper explicitly leaves open. That provenance is not a
disclaimer buried in a footnote — it is stated in the article's abstract, in
its `\thanks` note, and at length in its methodology section, and it is the
reason this repository exists at all: an AI-produced argument is worth nothing
without an audit trail, so everything that was tried, including what failed,
is written down here.

**Nothing here has been refereed, and no external mathematician has yet read
the argument.** What has happened instead is internal adversarial review: five
rounds in which fresh model instances with no stake in the text were
instructed to break the proofs. Those rounds found real errors — most
seriously a false "case (i) applies verbatim" claim in the mn ≡ ±1
off-diagonal, which was a genuine hole with a counterexample and needed a
different argument to repair; also a mutually inconsistent threshold pair in
the Part II frontier, and a misattributed unconditionality in a cited contour
lemma. All of them are documented, with the repairs, in `referee-notes.md` and
`proof-audit.md`. In parallel, the finite, algebraic and combinatorial
components have been machine-checked in Lean 4 + Mathlib; the analytic
argument as a whole has not. The validation model we are aiming at is the
source paper's — an AI-produced argument is a promising draft until it has
survived expert human attack — and this repository is at the stage just
*before* that step, not after it.

## Current status (2026-08-15)

| | |
| --- | --- |
| **Part I (2/3)** | Draft complete with declared gaps. Article at v1.5; §§2–5 written out. |
| **Part II (11/12)** | Zero side done in outline; prime side reduced to one open lemma (Lemma D), which the obstruction analysis argues is beyond current technology. Theorem S is the modular conditional result. |
| **Lean** | **70 theorems, 1 intentional `sorry`** — the specification of the main theorem itself (`lean/ZetaGap/ZetaGap/FamilyTheorem.lean`). Every engine underneath it is fully proved. Lean 4 `v4.37.0`, Mathlib pinned to `b19a33db3379` (the pins of leanprover-community/riemann-hypothesis at commit 7debf309; until 18 December 2026 `v4.35.0` with Mathlib `56a005855ea1`, grh-lean's pins, and until 17 December 2026 `v4.33.0-rc2`). |
| **Internal review** | **Five adversarial rounds** (4 parallel referees in round 1, then rounds 2–5), all findings addressed. See `referee-notes.md`. |
| **External review** | **None.** Three critical readings in `external-review/` were produced outside the working session but are *not* human expert review. |
| **Numerics** | Every quantitative claim in the article has a script and a committed log or dataset in this repo. |
| **Consistency** | `scripts/check_consistency.py` is green (0 failures). |

## Reading order for a skeptical expert

Read these five in order. The first two are enough to decide whether the
argument is worth attacking; the rest exist so that you can check us rather
than trust us.

1. **`latex/review-package.pdf`** — *start here.* Not an exposition: a compact
   first-pass audit package written for someone who wants to break the main
   theorem. Exact statement and setup, proof architecture, the two lemmas that
   carry the load, the two averaging-before-estimating steps, the uniformity
   ledger at the endgame, and an exact inventory of what is imported from the
   source paper. §4 is flagged as ex-counterexample terrain and as the most
   likely place for the next error. ~20 pp.
2. **`latex/family-theorem.pdf`** — the article itself. The full argument,
   §§2–5 written out, the R1–R6 reduction, declared gaps in §"Declared gaps",
   the prior-work table (which explains why the percentages of neighboring
   results are context and not competitors), and the methodology/provenance
   section. Source: `latex/family-theorem.tex`.
3. **`proof-audit.md`** — one row per critical step: claim, what it depends
   on, **failure mode**, machine-verification status, human-review status,
   and a status color. This is where to look if you want to know what we
   ourselves think is weakest. The red-zone rows (C1 averaging-before-
   estimating, C5 possible circularity) are the honest ones.
4. **`referee-notes.md`** — the five internal review rounds as delivered,
   including the findings that were *not* comfortable. Round 4 is titled
   "CLOSURE DENIED".
5. **The working notes** — where the reasoning actually happened, in rough
   form, with dead ends left in place. `gevrey-family.md` (1350 lines) is the
   main scaffold; then `family-theorem-draft.md` for Part I's original
   theorem/lemma/proof form, and `part2-inertia-port.md` → `strip-theorem.md`
   → `part2-dispersion-draft.md` for Part II and the four-wall obstruction map.

If you have limited time and want the single highest-yield target: `case-iv-stress.md`
and §B4 of `proof-audit.md`. That is the paragraph where a referee already
found one real hole, and where an adversarial numerical stress test
(q ≤ 10⁷, every layer, every window) found the repair holds but with a thin
*rate* margin.

## File map, by role

### The article and the review package
| Path | Role |
| --- | --- |
| `latex/family-theorem.tex`, `latex/family-theorem.pdf` | The article. v1.5-draft. Built with Tectonic. |
| `latex/review-package.tex`, `latex/review-package.pdf` | The audit package for a reviewer. Everything in it is copied from the article or the repository prose, with provenance marked; nothing is re-derived. |
| `claude-2026-more-than-two-thirds.pdf` | The source paper being extended. |

### Audit trail
| Path | Role |
| --- | --- |
| `proof-audit.md` | Per-step audit: claim / dependencies / failure mode / verification status / color. |
| `referee-notes.md` | The five internal adversarial review rounds and their findings. |
| `external-review/` | Provenance, kept verbatim: three critical readings of the project (Swedish) plus `external-review/review_package_v2.pdf`, the exact snapshot they read. Not human expert review. |
| `case-iv-stress.md` | Adversarial numerical stress test of the case (iv) repair — the single point of failure. Generated by `stress_case_iv.py`. |
| `literature-fixed-modulus.md` | Dedicated literature search that **falsified** an earlier version of our own novelty claim, and re-scoped it to the cell that is genuinely unoccupied. |

### Working notes (rough; dead ends left in)
| Path | Role |
| --- | --- |
| `gevrey-family.md` | The main theory scaffold — explicit arithmetic, the GRH audit of CLLR, the dispersion analysis §§4e–4q. Not a proof; a map of one. |
| `family-theorem-draft.md` | Part I in theorem/lemma/proof form, v0.5, with the declared gap list. Cited as provenance by the review package. |
| `part2-inertia-port.md` | The modular Part II theorem: hypothesis P(λ) ⟹ H₂(λ) = 1 − 1/(3λ²), unconditionally. |
| `strip-theorem.md` | Theorem S — the flagship conditional result of Part II, post rounds 4–5. |
| `part2-dispersion-draft.md` | Lemma D, the five-step program, the risk register, and §9's four-wall obstruction map (the part with independent value). |
| `freestanding-l2-lemma.md` | The R2 decoupling lemma, made logically independent of the rest so the flagged circularity cannot arise. |
| `shift-computation.md` | The U₀/L₀ shifted-argument cancellation, carrying a referee-round-4 correction at the top. |
| `chls-resolution.md` | Resolution of the C_HLS = 16 constant, hostile-referee verified. |
| `fejer-deficit-analysis.md` | The Fejér deficit 0.82: decomposed, and dissolved as a pooling artifact. |
| `NOTE.md` | The original research note on the ζ replication (Phase 1–2), with jackknife error bars. |

### Lean 4 formalization
`lean/ZetaGap/` — 70 theorems, 1 intentional `sorry`.

Theorem 1.1 of paper 1 is proved in `lean/ZetaGap/` under GRH (`ZetaGap.Paper1.theorem11_M8`) and without hypotheses in `lean/Unconditional/` (`Unconditional.theorem11`, composed with the Lean proof of GRH). Archived on Zenodo as a Software record: version 1.1.0 (19 December 2026, Lean v4.37.0), doi:10.5281/zenodo.25416450, a snapshot of the public repository https://github.com/pruzze/zeta-explorations-public; version 1.0.0 (18 December 2026, Lean v4.35.0), doi:10.5281/zenodo.25375796, the snapshot at commit 4825e3c; concept DOI 10.5281/zenodo.25375795 for all versions.

| File | Contents |
| --- | --- |
| `lean/ZetaGap/ZetaGap/CauchyEnvelope.lean` | The Appendix A core: the exact Leibniz Cauchy bound behind the Gevrey envelope. |
| `lean/ZetaGap/ZetaGap/Lemma44.lean` | All four congruence engines of Lemma 4.4, incl. the sharpened case (iv) and the project's Mertens bounds. The largest file (27 theorems). |
| `lean/ZetaGap/ZetaGap/Lemma42.lean` | Orthogonality: full / pair / parity-resolved. |
| `lean/ZetaGap/ZetaGap/DecouplingLemma.lean` | The R2 decoupling identity, exact and averaged, fully proved. |
| `lean/ZetaGap/ZetaGap/PartII.lean` | The counting core of the family averaging (2^ω(q), congruence characterization, moduli counting). |
| `lean/ZetaGap/ZetaGap/FamilyTheorem.lean` | Spec, the H₂ endgame in closed form, the prime-q Möbius layer. **Contains the one deliberate `sorry`: the main theorem's own specification.** |
| `mathlib-pr/` | A lemma that was believed missing from Mathlib. See that directory's README for the current verdict. |

Scope claim, stated the way we would want it stated about us: *formal
verification was used extensively for finite, algebraic and combinatorial
components; the analytic argument as a whole has not been formally verified.*

### Numerics
Pure `numpy` unless noted; every script prints its own result. Runtimes are on
a laptop.

**ζ replication (Phase 1 — validates the pipeline against the source paper):**
`zeta_gram.py` (Gram matrix from zeros vs from primes; the two sides agree to
5.7·10⁻¹⁰), `zeta_synth.py` (inertia certificates on real and off-line-paired
synthetic data — never over-certifies), `zeta_windows.py` (multi-window
collapse), `zeta_high.py` (certificate up to height 1.4·10²¹; MT overtakes flat
at 10¹²), `zeta_sdp2.py` (the LP; needs `scipy`, ~2 min), `zeta_moments.py`
(the HL* moment probe), `zeta_errorbars.py` (block jackknife).

**The Dirichlet family:** `dirichlet_family.py` (q = 19 lab),
`dirichlet_sweep.py` (vectorized Euler–Maclaurin–Hurwitz sweep; 1.5·10⁻¹³
against mpmath — log: `dirichlet_sweep_windowed.log`),
`dirichlet_composite.py` (composite conductor q = 45, Möbius collapse to
3·10⁻¹⁶), `dirichlet_lambda.py` (the λ experiment out to √3 over 38 prime
conductors — logs `lambda_run1.log`, `lambda_run2.log`),
`cleanroom_mstar.py` (independent character builder + the M* clean-room
computation).

**Pair correlation / Fejér:** `fejer_check.py` (the C29 statistic),
`fejer_deficit_calc.py`, `fejer_tweighted.py` (t-weighted δ_D — a *negative*
result: closes only 5.6–6.3 % of the gap), `fejer_wide_analysis.py` +
`wide_window_calc.py` (the pre-registered wide-window discriminator at
q = 151, which killed the pure-mechanical-L model), `synth_calibrate.py`
(synthetic CUE/Poisson ground truth — log: `synth_batch.log`).

**Supporting checks:** `stress_case_iv.py` (the case (iv) stress test →
`case-iv-stress.md`), `gevrey_decay.py` and `gevrey_constants.py` (transform
decay and the exact P_k recursion), `tail_demo.py`, `k1_choke.py` (the H7
measurement), `mq_check.py` (the M(q) identity to 3·10⁻¹²),
`lambda_excess.py`, `mdd_profile.py`, `arch_check.py` (Appendix B archimedean
integrals), `parity_check.py` (parity-resolved orthogonality at q = 43).

Two honest notes about this list. `mdd_kappa.py` contains **no executable
code** — the C20 run was done inline and only its docstring survives as the
record. And the Swedish-docstring caveat that used to sit here is **resolved**:
the translation pass has been extended from the prose documents to the Python
sources, so docstrings, comments and printed headers are now English too.

One deliberate exception, and it is deliberate in both directions. Nine
scripts have their runs archived as tracked evidence — `cleanroom_mstar.py`,
`dirichlet_family.py`, `dirichlet_lambda.py`, `dirichlet_sweep.py`,
`fejer_check.py`, `k1_choke.py`, `lambda_excess.py`, `mdd_profile.py`,
`synth_calibrate.py`. Their *printed* strings are still Swedish, verbatim, so
that the code keeps matching the committed run logs; each says so in a
comment next to the print block. Their docstrings and comments are English.
`hr_crossval.py` keeps one column name, `svans`, for the same reason:
`hughes-rudnick-crossval.md` refers to that column by name.

### Data
`data/` (~10 MB, tracked deliberately — see `.gitignore`):

- `data/zeros1.txt` — the first 100 000 zeros of ζ. `data/zeros3.txt`,
  `data/zeros4.txt`, `data/zeros5.txt` — 10⁴ zeros each at zero number 10¹²,
  10²¹, 10²² (offsets; base value in the file header). Source:
  [Odlyzko's tables](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/).
- `data/zeros_fam_q*.npz` — computed low zeros of every non-principal
  L(s,χ) for the 38 prime conductors q ≤ 307. `data/zeros_ext_q*.npz` —
  the pre-registered extension to q = 503, 701, 1009 (separate namespace so
  it is not picked up by the original glob). `data/zeros_wide_q151.npz` —
  the wide-window discriminator run.
- `data/dirichlet_q19.npz`, `data/lambda_excess.npz` — per-experiment caches.
- `G_zero.npy`, `meta.npy`, `tau.npy` in the root are outputs of
  `zeta_gram.py`, consumed by `zeta_synth.py`.

### Tooling and process
| Path | Role |
| --- | --- |
| `scripts/check_consistency.py` | The repo's own consistency checker — see below. |
| `WORKLOG.md` | Continuous chronological log, oldest first. Also carries the phase-by-phase history that used to live in this README. |
| `PLAN.md` | Forward work plan with checkboxes. The only place that answers "what is left?". |
| `PLAN-HUMAN.md` | Decisions that require a human, kept separate on purpose. |
| `monday-scenarios.md` | Correspondence templates. |
| `attic/` | Superseded run logs, moved rather than deleted. `attic/README.md` says what each one was replaced by. |

## Building and running

**The article and the review package** (Tectonic, self-contained — it
downloads what it needs):

```bash
cd latex
tectonic family-theorem.tex
tectonic review-package.tex
```

**The Lean library** (needs `elan`; the first build downloads Mathlib and takes
a while — `lake exe cache get` first if you want the prebuilt `.olean`s):

```bash
cd lean/ZetaGap
lake exe cache get      # optional but strongly recommended
lake build              # the root module pulls in the whole library
```

Expect exactly one `sorry` warning, from
`lean/ZetaGap/ZetaGap/FamilyTheorem.lean`. Any other
`sorry` is a regression.

**The numerics**: `python3 <script>.py` from the repository root. Only
`numpy` is required, plus `scipy` for `zeta_sdp2.py` and `mpmath` for the
sweep's validation column. `zeta_synth.py` expects `zeta_gram.py` to have been
run first (it reads `G_zero.npy`, ~2 s to regenerate).

**The consistency checker** — run it before committing anything that touches
`latex/` or the prose documents:

```bash
python3 scripts/check_consistency.py           # report; exit 1 on failures
python3 scripts/check_consistency.py --debug   # + recomputed numbering and
                                               #   citation attribution
python3 scripts/check_consistency.py --strict  # warnings become failures
```

It guards four things.

1. **Numbering drift.** The lemma/corollary/theorem numbering of
   `latex/family-theorem.tex` is recomputed from source (amsart
   `[section].[counter]`, one counter shared across
   lemma/corollary/theorem/definition/remark), and every hard-coded
   "Article, Lemma X.Y" / "Article §N" reference in
   `latex/review-package.tex` is checked against it — including that declared
   names match their numbers, that text cited as verbatim from a section
   really lives there (8-gram probe), and that the four mirrored statements
   (`thmE`, `corbridge`, `lemRT`, `lemOD`) still match the article token for
   token. The parser self-tests against three anchors read off the compiled
   PDF and, when `pdftotext` and `latex/family-theorem.pdf` are present,
   against the full PDF numbering.
2. **File pointers** in `proof-audit.md`, `PLAN.md`, `README.md`,
   `referee-notes.md` and the `\texttt{...}` pointers of both tex files must
   resolve to files that exist.
3. `\ref` ↔ `\label` integrity inside each tex file.
4. **`PLAN.md` checkbox hygiene**: open/closed counts, and closed boxes
   carrying no date-ish token (warning level).

## Provenance and citation

Authorship, the division of labor between human and model, the adversarial
review process with its actual errors as examples, and the honest validation
model are all set out in the article's methodology section — read that rather
than inferring it. The repository is the **audit trail**, not the final home
of critical lemmas: before any formal submission, every load-bearing step that
currently exists only in these notes is slated for inclusion in the article or
its appendices.

## Licence

Copyright 2026 Fredrik Prüzelius.

* **Code** (the Lean developments under `lean/`, the Python and shell
  scripts, build files): Apache License, Version 2.0, the licence of Mathlib
  and of every vendored Lean file. Full text in `LICENSE` (identical to
  `LICENSES/Apache-2.0.txt`).
* **Text and data** (the papers and their TeX sources, the notes, records,
  reviews and logs, the data files): Creative Commons Attribution 4.0
  International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
  the licence of the Zenodo records of this project.
* **Third-party material** keeps its own licence: the vendored Lean files and
  the grh-lean statements are Apache-2.0 under their upstream copyright (see
  `NOTICE`); third-party PDFs are kept for the audit trail only and are
  excluded from public snapshots (`.gitattributes`). Letters and other
  correspondence under `letters/` are not covered by either licence.

Licensed from 18 December 2026; earlier public snapshots on Zenodo carry the
CC BY 4.0 licence of their records.

## Author

Fredrik Prüzelius, independent researcher (Sweden) — ORCID [0009-0006-9202-9610](https://orcid.org/0009-0006-9202-9610), arXiv account `pruzze`.

## Deposit

Timestamped deposit at Zenodo, CC BY 4.0: concept DOI [doi:10.5281/zenodo.21980224](https://doi.org/10.5281/zenodo.21980224), which always resolves to the latest version. First deposited 17 August 2026 (manuscript v2.1 + review package + repository snapshot at commit 8d38bb2, version DOI [10.5281/zenodo.21980225](https://doi.org/10.5281/zenodo.21980225)); latest version 2.5-draft, published 16 November 2026 (manuscript v2.5 + review package + repository snapshot at commit 76b9a9d, version DOI [10.5281/zenodo.24264790](https://doi.org/10.5281/zenodo.24264790)). Earlier versions: 2.4-draft of 19 August 2026 ([10.5281/zenodo.22017832](https://doi.org/10.5281/zenodo.22017832)) and 2.4.1-draft of 23 August 2026 ([10.5281/zenodo.22071915](https://doi.org/10.5281/zenodo.22071915)).
