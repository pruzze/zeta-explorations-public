# Unit D — Section 3 "The zero side" — 2.4.6 sentence-level style pass

5 Sep 2026, 23:52 CEST. Source: §3 of `latex/family-theorem.tex`
(v2.4.6 in progress), extracted verbatim as `orig.tex`. Contract:
`.claude/skills/math-prose/SKILL.md` (three hard rules + round-2 and
round-3 amendments), `repositioning/fullpass/PROTOCOL.md`, and the
2.4.6 rule (≤ ~25 words/sentence, one function per sentence, at most
one em dash per paragraph, semicolons only between parallel clauses).
Register calibrated against `repositioning/sample-s4/after.tex`.

Contents: Lemma 3.1 (block structure), Lemma 3.2 (rank–trace, doubly
frozen — mirrored token-identically in the review package), Lemma 3.3
(Gevrey strip bound), Lemma 3.4 (tail, hypothesis 1 ≤ D₀ ≤ T/4),
Corollary 3.5, and their proofs.

## Verification (closing audit)

1. `python3 scripts/math_freeze_check.py orig.tex unit.tex` —
   **PASS** (20 frozen blocks in OLD, 20 in NEW; corrected 5 Sep
   script, so statement environments and tabular blocks really were
   compared, not only displays).
2. `python3 scripts/prose_lint.py unit.tex` — **zero blocklist hits**
   (exit 0), zero repeated n-grams. One NEARDUP (0.89) reviewed and
   kept: "The adaptation sits entirely in Step~2, at two points."
   (Lemma 3.2's proof) vs. "The adaptation sits in Step~4 at two
   points." (Lemma 3.4's proof). Two different proofs, two different
   steps; they are distinct assertions, not a repetition.
3. Manual pass over every deleted mathematical assertion against the
   ledger below: **no mathematical assertion was deleted.** Word-level
   diff of the whole unit inspected sentence by sentence.
4. Scope-word invariance sweep (all, only, exactly, nonempty, empty,
   uniform/uniformly, at most, at least, for every, some, unique,
   single, every, never, neither, alone, precisely, genuine,
   automatic, absolute): **every count identical** before and after.
   One drop was caught during the pass and reverted — "exactly what
   lets the same θ₀ be used for every character" (Lemma 3.4's
   adaptation (a)) had lost its "exactly"; restored.

## Numbers

Prose only (frozen statement environments and displays stripped,
inline math → one token; `metrics2.py`):

| | words | sentences | words/sentence | em dashes | per 1000 w | longest | sentences > 35 w |
|---|---|---|---|---|---|---|---|
| before | 2089 | 77 | 27.1 | 13 | 6.2 | 109 | 23 |
| after | 2130 | 138 | **15.4** | **0** | **0.0** | **35** | **0** |

Whole unit including the frozen statements (`metrics.py`): 2324 →
2365 words, 28.0 → 16.4 words/sentence, 13 → 0 em dashes, longest
109 → 61. The three remaining sentences over 35 words are *all*
frozen statement environments (Lemma 3.1's statement, 61 w;
Corollary 3.5's statement, 47 w; Lemma 3.3's statement + proof
header, 44 w). Every editable prose sentence is ≤ 35 words.

Prose semicolons 26 → 8. Of the 8 survivors, 3 are inside frozen
statements (Lemma 3.1's title and body, Lemma 3.2's body), 1 is a
citation-list separator (Montgomery–Vaughan Thm. 14.5; Iwaniec–
Kowalski Thm. 5.24), 1 is the frozen proof header of Lemma 3.3, and
3 join genuinely parallel clauses (v1 form vs. released form; the
skill's sanctioned "formalized in Lean; see Appendix" phrasing; the
v1 Remark 7.2 vs. the v2 Remark 7.2).

Word count rose by 41 (+2.0 %). Splitting a 109-word sentence into
six requires restating subjects; this pass targeted sentence length
and dash density, not length. Nothing was padded: every added word
is a subject, a connective, or a restored referent.

## Change classes

| class | count | notes |
|---|---|---|
| S — long sentence split at a clause boundary | 61 new sentence boundaries | 77 → 138 prose sentences; no clause reordered except where listed under P |
| D — em-dash construction dissolved | 13 dashes at 9 sites | every site listed below |
| P — mathematics-bearing parenthetical promoted to clause or sentence (all content kept) | 15 | see list below |
| R — register / audit-log vocabulary | 4 | see list below |
| L — Lean identifier collapsed to the section's single footnote | 1 | see ledger (d1) |
| Q — quantifier hoisted ahead of its use (round-3 hygiene) | 1 | Step 2 of Lemma 3.2's proof |

### D — the 13 em dashes and what replaced them

1. Lemma 3.2 proof, opening — "equivalently — by Sylvester's law of
   inertia, which with von Neumann's trace inequality is the only
   import … — the number of positive eigenvalues" (2) → three
   sentences; "only" preserved.
2. Step 2 — "under c ↦ (ℓ_{γ_ρ}(c))_ρ — where ℓ_z(c) := … and
   ρ = ½ + iγ_ρ runs over the distinct zeros of height in I′ — of an
   orthogonal direct sum" (2) → the two definitions hoisted into a
   preceding "Write … and let ρ = ½ + iγ_ρ run over the distinct
   zeros of height in I′." (class Q).
3. Step 4 — "available — a single character … not its hypothesis —
   so the factor is controlled" (2) → three sentences.
4. Step 4 — "whose computation is analytic — none of (R1)–(R6)'s
   inputs" (1) → "The computation of that reduction is analytic, and
   none of …".
5. Step 4 — "for the return from I′ to I — errors o(⟨N⟩)" (1) →
   "The return from I′ to I adds N_χ(I′∖I) ≪ D₀l = o(Tl). Both are
   errors o(⟨N⟩)."
6. Per-character adaptation — "what the block classification uses —
   off-line zeros pair … G_χ is real symmetric — and is the content
   of Lemma 3.1" (2) → colon list + "This is the content of
   Lemma 3.1."
7. Lemma 3.4 adaptations (a) — "for all χ mod q — exactly what lets
   the same θ₀ be used" (1) → ", which is exactly what lets …".
8. Corollary 3.5 proof — "for every fixed K — this is the whole role
   of the (1+ε₀/4)² slack" (1) → new sentence, "That is the whole
   role …".
9. Corollary 3.5 proof — "q ≥ e^{e⁹} ≈ 10^3519 — a larger threshold
   than any other in this paper" (1) → new sentence.

### P — parentheticals promoted (mathematics retained in every case)

(v1 only in this form: the released version states the c = 2
specialisation) · (the counting inequality being a proposition there
and an inline step of the Theorem A proof) · (a sum of that many
rank-one matrices) · (real, as γ_ρ ∈ ℝ and φ is real and even) ·
(⟨Lemma 3.1 of AF26⟩: a subspace on which the pulled-back form is
positive definite is mapped injectively) · (which collects to
(1/λ + λ/3)⟨N⟩(1+o(1)); Lemmas diag and offdiag are two of its
inputs) · (matrix algebra; then arithmetic on integer counts) ·
(the crude 18^k-form would only give exponent 2/√18 = 0.4714… times
√β) · (the conductor-uniform density and the two-sided zero
distribution) · (the corresponding step in the released version …
is stated for the trace norm directly) · (its single nonzero singular
value) · (which is what the factor 2 requires: a ≥ 1 − 2w/L ≥ 1/2 at
w = 1, i.e. 1/a ≤ 2; condition A3) · (using h⁻¹ = L/2π ≥ 1/π) ·
(linear algebra, then the archimedean window, whose φ, w, L, {τ_k}
and a are χ-free) · (the source preprint's remark; version 2 of AF26
carries a different Remark 7.2, see the closing notes).

### R — register / audit-log vocabulary

| before | after | check |
|---|---|---|
| "the lemma **records** the block structure this gives per character" | "Lemma~\ref{lem:blocks} **states** the block structure this gives per character" | audit-log verb; equivalent assertion |
| "…is the only **import** \cite[§3, App. A]{AF26}" | "…are the only **results imported here** \cite[§3, App. A]{AF26}" | audit-log noun; "only" preserved |
| "with the constants that the optimization below **actually** needs" | "with the constants the optimization below needs" | filler adverb, no mathematics |
| "The mechanism **this lemma ports**" | "The mechanism **ported here**" | attribution unchanged (still "not the source paper's") |

None of the other listed audit-log words ("record claim", "cell",
"source node", "campaign", "closure/closed", "import obligation",
"blind adjudication", "outcomes only", "not a competitor", "the
record of", "endgame", "certificate") occurs in this unit; grep run
against `orig.tex` before the pass confirmed it. "the parameter
choice of Theorem 1.1" (the fixed replacement for "endgame") was
already in place from the 2.4.2 pass and is left alone.

## Deleted-fact ledger

Every deletion of mathematical content in this unit, with its
classification. There are two entries, and neither removes an
assertion.

- **(d1) — retained/relocated.** `(A.3; Lean: \texttt{gevrey\_optimize})`
  in Lemma 3.3's proof → `(A.3)`. The Lean identifier leaves running
  prose per the audit-log rule; the mathematical fact it carried
  (the optimisation of the order k is formalized in Lean) is
  **relocated first** into the section's single Lean footnote, which
  now reads: "The scalar chain behind this bound *and the
  optimisation of the order k below* are formalized in Lean; see
  Appendix~\ref{app:gevrey}, A.1 and A.5. The Cauchy estimate itself
  is not." The A.1 pointer and the "the Cauchy estimate itself is
  not" status claim are both preserved from the original footnote.
  This is now the only Lean/identifier reference in §3; the section's
  other footnote (the D₀ ≍ l² polynomial-factor decomposition, end of
  Lemma 3.4's proof) is mathematics, not an audit-log pointer, and
  stays untouched.
- **(c) — process/register, no mathematics.** The adverb "actually"
  in "the constants that the optimization below actually needs".

Nothing else was removed. Specifically **retained** (round-2 rule:
an explicit inequality, numerical constant, scope restriction or
auxiliary counting fact supporting a nonstandard argument is never
deleted, even from a parenthetical):

- the 18^k comparison constant 2/√18 = 0.4714… × √β (Lemma 3.3);
- C_ϱ² = (2e^{9/2}/I_b)² = 6.56·10⁸ and the thresholds e^{e⁹} ≈
  10^3519 and e^{e²} > 1617 (Corollary 3.5);
- the written-out admissibility condition
  C_ϱ² L D₀ log(qT) e^{−λε₀l/8} ≤ 1 and its "binding at ε₀ ≥ 1"
  qualification;
- the A3 chain a ≥ 1 − 2w/L ≥ 1/2 at w = 1, i.e. 1/a ≤ 2, and the
  "we in fact prove … with L^{−1} in place of L / we keep the
  source's lossier shape" pair;
- the A6 hypothesis D₀ ≤ T/4, its use "here, for the constant 2, and
  once more in the j > T block", and the reason the statement carries
  it rather than deriving it;
- the non-circularity clause (none of (R1)–(R6)'s inputs uses this
  lemma's conclusion or the tail transfer being made here);
- the v1/v2 provenance of every cited statement, including "the
  counting inequality is a proposition in v1, and an inline step of
  the Theorem A proof in the released version" and the two
  Remark 7.2 versions.

## Sanctioned-edit candidates (NOT made — frozen)

1. **Lemma 3.1's statement** is a single 61-word sentence whose
   semicolon carries the inference ("…G_χ is real symmetric; hence
   the source paper's Proposition 4.1 holds per character…").
   Candidate: full stop before "Hence". Purely presentational, no
   assertion changes.
2. **Corollary 3.5's statement** restates its own first sentence:
   it opens with "the tail is O((log q)^{−K}) for every K" and closes
   with "and the corollary's content is θ₀ = O((log q)^{−K}) for
   every fixed K" (Rule 2 violation inside a frozen statement). It
   also carries a proof-level justification in a parenthetical ("the
   conductor-uniformity of A₀ is what makes one θ₀ serve all
   characters"). Candidate: delete the closing restatement, move the
   parenthetical into the proof.
3. **Lemma 3.2's statement** (doubly frozen) ends with forward-
   pointing proof/roadmap material: "…holds only up to the tail error
   … of Step 4 below; that passage is made explicitly, and charged,
   in Section~\ref{sec:assembly}". Candidate for the restructure
   only — and any edit must be applied in **both**
   `family-theorem.tex` and `review-package.tex`, token-identically
   (consistency-checker rule 1e).
4. **Lemma 3.3's proof header** `[Proof (outline; constants in
   Appendix~\ref{app:gevrey}, A.1--A.3)]` — the semicolon and the
   three-part pointer. Cosmetic; frozen because the checker treats it
   as part of the statement block boundary region. Left alone.

## Deferred

- **Inventory item U2** (`repositioning/PROSE-INVENTORY.md`:
  "Step 1 of lem:ranktrace re-proves the source's matrix inequality
  in full, general c → COMPRESS-TO-CITATION") was **not executed.**
  The 2.4.6 rule is explicit: in a proof, restructure sentences but
  never drop a step, a case, a hypothesis or an inequality. Executing
  U2 would delete the split Q = Q₊ − Q₋, the von Neumann application,
  the two scalar inputs x² ≥ cx − c²/4 and x² ≥ 2cx − c², and the
  equality case. Carried forward to the restructure, where it is a
  classification-(b) decision (standard derivation suppressed) that
  needs Fredrik's sign-off, not a style-pass decision.
- **Inventory item U3** (Bombieri attribution paragraph, "the two
  verbatim quotes go") was already satisfied by the input: the
  quotes are gone. The paragraph is now five sentences averaging 17
  words.
- **Inventory item U4** (Gevrey outline: "cut the pedagogy") applied
  only to the Lean-identifier pointer. The 18^k comparison constant
  is a supporting numerical constant for a nonstandard argument and
  is protected by the round-2 amendment.
- **Deduplication** (the skill's separate post-tightening pass:
  "list every mathematical point of the section and its locations;
  each point keeps one home") is cross-section work and was not run
  here. Within §3 the obvious candidate is the pair "the
  conductor-uniformity of A₀ makes one θ₀ serve all characters",
  told once in Lemma 3.4's adaptation (a) and once inside
  Corollary 3.5's frozen statement — the latter is frozen, so the
  deduplication cannot be executed in a style pass anyway. Recorded
  as sanctioned-edit candidate 2 above.
- Metric scripts used for the audit live beside this file
  (`metrics.py` whole-unit, `metrics2.py` prose-only,
  `scope.py` scope-word invariance). They are scratch, not
  repository artefacts.
