# Final audit of v2.4.2 — Phase 0: mechanical, cross-artifact, dated claims

**Date:** 4 September 2026. **Object:** `latex/family-theorem.tex` at commit
`efad9a5` (2.4.2-draft, build id 0b04679), 3728 lines, 26,051 words, 45 pp;
`latex/review-package.tex` (20 pp). **Purpose:** the last pass before a
reworked version goes to a human expert; Phase 0 covers dimensions 10
(reference integrity, textual leftovers, builds, Lean), 6 (cross-artifact
consistency) and 7 (dated claims) of the audit plan recorded in WORKLOG.
Phases 1–3 follow in their own files in this directory.

Verdict classes: **FIX** (must change before the document leaves the
repository), **CANDIDATE** (recommended, decision recorded in Phase 1),
**PASS**, **VERIFIED** (checked against the primary source today),
**PENDING** (delegated, result in `PHASE0-citations.md`).

## A. Builds and mechanical checks — PASS

| check | result |
|---|---|
| tectonic, family-theorem.tex (scratch build, logs kept) | exit 0; **zero** undefined references, undefined citations, multiply-defined labels; **zero** overfull boxes |
| tectonic, review-package.tex | exit 0; zero warnings of those classes |
| `scripts/check_consistency.py` | **PASS**, 0 failures, 39 warnings (all pre-existing classes: 1c-locality paraphrase notes, one 4-plan box without a date token); 235 `\ref` against 26 `\label` resolve; 4 mirrored statements token-identical; 13 numbered statements agree with the PDF |
| `scripts/prose_lint.py` | zero blocklist hits; repetition report: "at the parameter choice of Theorem 1.1" x5 (the fixed vocabulary replacement of "endgame", repetition by design), the footnote "formalized in Lean; see Appendix A.5" x3 (the compact Lean mapping table of the round-2 amendment is queued for the restructure), "as in the source's own proof" x3, "Notes on the two primary sources" x3 |
| `lake build` in `lean/ZetaGap` (PATH with `~/.elan/bin`) | **Build completed successfully (8795 jobs)**; toolchain `v4.33.0-rc2`, Mathlib `51e6992efd06` (lake-manifest) — matches the article's footnote for the upstream pin |
| Lean identifiers named in the tex (`certificate_closed_form`, `certificate_support_two`, `family_mean_square_counting`, `pow_mul_exp_neg_le`, `cauchy_envelope_bound`, `pow_self_le_exp_mul_factorial`, `lemma44_total`) | all seven exist in the project's own files |
| `\ref{thm:main}` | never used (the label is a file-local anchor, as the preamble comment says) |
| review-package.tex leftovers (Table 3, Lemma D, "70 theorems", four-wall) | none |

## B. Findings — textual leftovers of the 2.4.2 deletions

**M1 — FIX. Extended summary, lines 145–149** (positioning paragraph, the
parenthetical on Hua–Yang): *"A same-family theorem at mesoscopic height —
shrinking windows ... Hua–Yang, posted 17 August 2026 — occupies the
adjacent cell on the small-height side and is compared in detail after
Table 3; it reaches no window with T → ∞."* Three defects: (a) false since
24 August — version 2 covers every window up to (log q)^{A_0}, which the
abstract's dated note and Section 2 both say; (b) "after Table 3" points at
the comparison table deleted in 2.4.2; (c) the surrounding sentence "a cell
that ... no prior theorem occupies" is in the present tense and is now
false as well. The abstract was updated in the 2.4.2 front-matter pass;
this paragraph was not. Fix: rewrite the parenthetical as the dated
statement (v1 mesoscopic on 17 August, v2 containing the window on
24 August, Section 2), and put the cell claim in the past tense ("at the
first deposit").

**M2 — FIX. Bibliography, `\bibitem{HY26}`, lines 3692–3694.** Carries the
v1 title (*"... at mesoscopic shrinking height"*) and date (17 August 2026)
and ends *"See the note after Table 3."* Section 2 cites version 2 (title
*"Simple and distinct zeros in a prime-modulus Dirichlet family from
near-microscopic to polylogarithmic heights"*, 24 August 2026; verified from
`external-review/hua-yang-2608.16034v2.pdf`, p. 1). Fix: v2 title and date,
v1 noted in one clause, the Table-3 sentence removed.

**M3 — FIX. Section 2, lines 648–651.** *"extending their height range
downward to (log Q)^{1+η}/Q ≤ T ≤ Q^{A_0}"*. Verified against both PDFs:
v1's window is I = (Q^{−α}, 2Q^{−α}] for fixed 0 < α < 1 (v1 abstract); v2's
range is (log Q)^{1+η}/Q ≤ T ≤ Q^{A_0} (v2 abstract, and p. 2 of the
introduction: "(log log q)^{1+η}/log q ≤ T ≤ (log q)^{A_0}"). Version 2
extends v1 in both directions; the extension that contains Theorem 1.1's
window is the **upward** one. "downward" is wrong for the fact the sentence
is there to state. Fix: "extending their height range to ...".

**M4 — FIX. Line 2004** (end of Section 7, the Part II paragraph): *"and
Lemma D remains open."* Lemma D lived in the deleted Section 11; the symbol
is now undefined in the document. Fix: name the object by its role ("the
prime-side lemma of the 17–24 August versions") or drop the clause.

**M5 — FIX. Line 1959** (item (G3)(c)): *"which Lemma 4.4's Import status
does"* — refers to a proof paragraph titled *Import status* that no longer
exists after styling (the content survives inside the proof of the diagonal
lemma). Fix: "which the proof of Lemma 4.4 does".

## C. Findings — cross-artifact consistency (tex ↔ Lean ↔ bibliography ↔ deposit)

**M6 — FIX. The Lean count is stale in three places and the inventory in a
fourth.** Lines 58 (thanks: "70 theorems"), 2102 (methodology: "Lean 4,
70 theorems"), 2356 (A.5: "70 theorem declarations ... (69 closed; one
intentional specification sorry ...)" with the file list CauchyEnvelope,
Lemma44, Lemma42, FamilyTheorem, PartII), and `lean/ZetaGap/README.md`
("70 theorems, 1 intentional sorry"). The count dates from 15 August (git,
`-S"70 theorems"`); the project's own files last changed 24 August. Measured
today:

| population | theorem declarations |
|---|---|
| project's own files, `ZetaGap/*.lean` outside `Upstream/` (14 files: Basic, BbarBound 9, CauchyEnvelope 6, DecouplingLemma 5, FamilyInputs 20, FamilyTheorem 11, GevreyOptimize 5, HeightAxis 27, InnerIntegralWeight 19, Lemma42 6, Lemma44 28, ParityDecoupling 9, PartII 15, RankTraceCertificate 3) | **163** |
| vendored upstream, `ZetaGap/Upstream/**` (zeta-23-lean and PrimeNumberTheoremAnd material, M3 vendoring set) | 1063 |
| `sorry` | one, `FamilyTheorem.lean:372`, the intentional specification (verified by grep; build green) |

Recommendation for 2.4.3: print the own-file count (163) with the
population stated in one clause ("in the project's own files; a further
1063 declarations vendored from the source campaign's development and
PrimeNumberTheoremAnd are imported, not claimed"), update A.5's file list to
the fourteen files, and update the Lean README. The Zenodo 2.4.1 description
("70 supporting lemmas") is corrected at the next deposit.

**M7 — FIX. Ten bibliography entries are never cited:** `CIS2`, `Dickinson`,
`Wu2019`, `Wu2016`, `QinWu`, `Bauer`, `HR`, `SS`, `Sono`, `GP25` (the
comparison table that cited them died in 2.4.2). Five of them are named in
the extended summary without `\cite` (Conrey–Iwaniec–Soundararajan 2013,
Sono, Dickinson, Bauer, Wu 2019). Fix: `\cite` at those five name sites;
remove the five entries the text never names (Wu2016, QinWu, HR, SS, GP25 —
the 17–24 August versions remain their record).

**M8 — FIX (cosmetic).** Line 130 "Sono 2021" against the bibliography's
J. Number Theory 271 (2025); resolved by M7's `\cite`.

**M9 — CANDIDATE (numbering).** The main theorem is an unnumbered
environment printing the literal "Theorem 1.1", and the shared counter then
numbers the bridge "Corollary 1.1" (checker: bridge = Corollary 1.1). Two
statements labelled 1.1 in Section 1. Fix: make the environment a numbered
theorem (it is the first statement of Section 1, so it prints 1.1 by itself
and every literal "Theorem 1.1" stays valid); the corollary becomes 1.2;
`review-package.tex:1283` carries the literal "Corollary 1.1" and follows.
Decision in Phase 1.

**M10 — FIX (comments only).** Header comments, lines 1–5: "LaTeX skeleton
... Source of truth remains family-theorem-draft.md + gevrey-family.md +
part2-inertia-port.md". Stale since the article became self-contained
(15 August); the arXiv checklist in PLAN-HUMAN.md already lists it. No
effect on the PDF.

**M13 — INFO.** Line 3632, renumbering note "Lemma 5.4 → Prop. 5.2
(hypotheses unchanged)": consistent with the standing rule (the import is
made at proof level in B.6, and AF26's printed error term for Prop. 5.2 — the
factor-L overstatement recorded as erratum E2 in `af-review.md` — is not
consumed). A clause saying so would spare a reader who checks AF26's
Prop. 5.2 a false alarm; low priority.

## D. Findings — dated and currency claims

**M11 — PROSE.** Line 181, *"Note for readers of earlier versions. Through
Version 2.2 the material above stood inside the abstract itself ..."* —
version history in the front matter; the style contract's default for
version-history parentheticals is deletion (the deposit versions are the
record). No mathematics.

**M12 — PROSE.** Line 2095 "five documented rounds of adversarial
re-reading" — a count that has been overtaken (the 2.4.1 rounds and the
three style rounds are documented too); "repeated documented rounds" is
true at every date. Line 2084 "The published account of how the source
paper was produced" — the account is an Anthropic CDN document; "released"
is the accurate word (the same convention the article applies to AF26).

Claims checked and found current: the abstract's dated note (line 89); the
"at the first deposit ... unoccupied" sentence (line 94); Section 2's two
sentences about Hua–Yang's introduction and acknowledgements (M16 below);
"a 42-node dependency plan ... eighteen of its nodes importable" (lines
2010–2012; `formalization-plan.md` still says 42 nodes, 18 importable);
"being inlined ... the remainder precede any formal submission" (line
2064–2069); Theorem 1.1's status note (no analytic item self-declared open;
"§3–§6 are not formalized in Lean" — still true as a whole, see M6).

## E. Verified against primary sources today

**M16 — VERIFIED.** Hua–Yang v2 (`external-review/hua-yang-2608.16034v2.pdf`):
p. 2, *"After the first version of the present paper appeared, Fredrik
Prüzelius drew our attention to [17] and communicated a contemporaneous
manuscript on the polylogarithmic-height regime, archived at
https://doi.org/10.5281/zenodo.21980224. That communication prompted us to
re-examine the height dependence of our argument."*; Acknowledgements
(p. 33–34): *"His questions about the height range prompted the authors to
re-examine the uniformity of their argument."* Both sentences of Section 2
are accurate paraphrases. The range formula in Section 2 matches the v2
abstract.

**M17 — VERIFIED (spot checks).** AF26 (`external-review/alpoge-furman-2608.13637.pdf`,
pdftotext): Theorem A prints 2/3, 5/6 and the Montgomery–Taylor constants
0.67250..., 0.83625...; Lemma 2.2 is the Montgomery–Vaughan bilinear form
with constant 3π/2 and the spacing δ_r; the §7.2 ceiling 0.6819 is present
(p. 946 of the text layer: "is below 0.6819 for both"); the string "Remark
7.2" does not occur in AF26, as the article states. The Lean pin quoted in
the methodology footnote (tag v1.0, toolchain v4.33.0-rc2, Mathlib
51e6992efd06) matches `lake-manifest.json` of the project's own build.

**M18 — VERIFIED.** `formalization-plan.md`: "42 nodes ... 6 done ... 18
importable/adaptable from zeta-23-lean" — matches lines 2010–2012.

**M19 — PENDING.** The remaining external citations (CLLR Lemma 5 and
Lemma 9, Özlük 1996, RS62 Thms 6/12/15, Montgomery–Vaughan 1974 Thm 2 and the
sharp additive sieve, Gallagher 1967 Lemma 1, Iwaniec–Kowalski Thms
5.24/7.7/7.13/7.17, Montgomery–Vaughan MNT Thm 14.5, Bombieri 2000, Sono
60.44 %, CIS 56 %, Dickinson 38.2 %/T ≫ q^ε, Bauer, Wu 2019, CCLM17 Cor. 14,
the Anthropic account's page references, the zeta-23-lean tag, AF26's
submission date) are delegated to a verify-at-source agent; results in
`PHASE0-citations.md`.

**M20 — DEPOSIT NOTE.** The Zenodo 2.4.1 record (the concept DOI still
resolves to it; 2.4.2 was never deposited) describes "70 supporting
lemmas"; the next deposit's description carries the corrected inventory.

## F. Disposition

FIX before the document leaves the repository: M1, M2, M3, M4, M5, M6, M7,
M8, M10. Decided in Phase 1 with the sanctioned statement edits: M9, M11,
M12, M13. All fixes are prose, bibliography, comments or numbering; none
touches a display, a statement or a constant, so the 2.4.2 math freeze
holds through Phase 0. They are executed together with Phase 1's sanctioned
edits as the 2.4.3 baseline.

## G. Correction (4 Sep, later the same evening)

**M17** was verified against the repository's copy of AF26, which is
version 1. Version 2 (arXiv, 19 August 2026) exists and adds a Remark 7.2
("Dirichlet L-functions, on average"), so the article's sentences "the
string 'Remark 7.2' does not occur in AF26" (M17) and "(v1 only: the remark
is absent from AF26)" (Lemma 3.4's proof) are true of v1 only. Full
assessment and the queued edits: `af26-v2-assessment.md`; the v2 PDF is
archived in `external-review/`. The other M17 checks (Theorem A constants,
Lemma 2.2, the §7.2 ceiling, the Lean pin) hold in v2 as in v1.
