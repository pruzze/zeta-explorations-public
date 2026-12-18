# Style pass — §5 (Assembly and the parameter choice)

2.4.2 treatment of §5, extracted verbatim into `orig.tex`. Contract:
`.claude/skills/math-prose/SKILL.md` (all rounds); dispositions:
`repositioning/PROSE-INVENTORY.md` (§5 entries: C35, R3 site);
protocol: `repositioning/fullpass/PROTOCOL.md`. Register calibrated
against `repositioning/sample-s4/after.tex`.

## Verification

- `python3 scripts/math_freeze_check.py orig.tex section.tex` —
  **PASS** (the one display block byte-identical; no theorem
  environments in this section; no new frozen-class blocks).
- `python3 scripts/prose_lint.py section.tex` — **clean** (zero
  blocklist hits, zero repeated n-grams, zero near-duplicates).
- Vocabulary sweep (endgame / machinery / certificate / standalone /
  cycling / fatal / declared over- / repaired / adjudicat- /
  machine-checked / earlier version / `\texttt`) — zero hits.
- Manual pass over every deleted mathematical assertion against the
  ledger below — done; every deletion classified.

## Word count

| | total (`wc -w`) | prose tokens (strip, with M) | prose words (no M) |
|---|---|---|---|
| orig.tex | 854 | 675 | 582 |
| section.tex | 807 | 628 | 538 |
| reduction | −5.5% | −7.0% | −7.6% |

§5 was the second-cleanest section of the inventory (2 defect
sites); the pass is correspondingly light.

## Change classes

| class | count | sites |
|---|---|---|
| Vocabulary-map replacements ("endgame") | 7 | section title; "For the endgame" (H-continuity sentence); C35 paragraph (2: "the endgame choice", "the endgame term"); "The endgame λ(q)" (Import convention); "At the endgame choice" (pre-table); Table 4 rows 2 and 3 ("the endgame choice has X < q/2", "X < q/2 endgame regime") |
| Vocabulary-map replacements (other) | 3 | "the certificate N_d ≥ …" → "satisfies N_d ≥ …" (inequality unchanged); "standalone (log qX)³-term" → "third term (log qX)³"; Table row 3 "the repaired route … m̄-cycling" → "the mn ≥ q−1 weight decay and the residue-class fiber count of case (iv) with Cauchy–Schwarz" (terminology rule: coined term eliminated, content explicit) |
| Version-history narration deleted (C35) | 1 | "An earlier version of this paragraph justified the o(1) by asserting … That is false as a justification, and Lemma lem:offdiag says so" — paragraph rewritten as direct statement, retitled "The rate of the o(1)."; all mathematics retained (see ledger) |
| Audit-log rule (Lean identifiers, repo filenames, item labels) | 4 | footnote `Hfun_le`/`Hfun_endgame` → one terse footnote citing Appendix A.5; Table row 3 Lean names dropped; Table row 6 "(Lean Hfun_endgame)" dropped; `companion-volume-notes.md` §5.3 repo pointer dropped (primary citation kept); "(adjudicated accounting)" and "(G1) closure" labels dropped from Table row 5 (Section-7 citation kept) |
| Dedup | 1 | "here θ₀ ≤ (log q)^{−K} for every K (Lemma lem:tail, Cor cor:tail)" deleted — verbatim duplicate of the same fact + citations 13 lines above (line 6) |
| Register | 2 | "consumed above" → "used above"; "calls clean only under" → "justifies only under" (equivalence-checked: both restrict the record's validation to the fixed-λ<1 convention); pre-table "must be re-audited for uniformity … replaces any 'all errors are uniform' claim" → requirement stated directly |

## Deleted-fact ledger

**(a) duplicated elsewhere (cite):**
1. θ₀ ≤ (log q)^{−K} for every K, with Lemma lem:tail / Cor cor:tail
   → line 6 of the same paragraph ("θ₀ ≤ (log q)^{−K}, every K"
   with the same two citations).

**(b) standard derivation intentionally suppressed:** none.

**(c) process history:**
2. C35's counterfactual: "An earlier version … justified the o(1) by
   asserting that [the superpolylog decay] … That is false as a
   justification." The correct mathematics is stated affirmatively
   in the retained paragraph: the factors q^{(λ−1)/2} do beat every
   log-power, are carried only by the X/q-type terms whose classes
   m ≡ ±n (mod q) are empty at this choice (A5), and "they do not
   produce the o(1)" — the load-bearing negative is kept.
3. Repository reading-notes pointer (`companion-volume-notes.md`
   §5.3); the primary citation (companion volume, Anthropic 2026,
   pp. 45, 48) is retained.
4. Lean identifiers `Hfun_le`, `Hfun_endgame`,
   `choice_inv_sum_le`, `fib_of_class_choice` — certification
   survives as the section's one terse footnote (Appendix A.5); the
   claim↔declaration mapping remains in Appendix A.5 and the
   repository.
5. "(adjudicated accounting)", "(G1) closure", "the repaired route"
   labels — locations (Section 7, Appendix B.6) retained.

**(d) must retain — retained in place:**
6. All of C35's mathematics: q^{(λ−1)/2} = exp(−log q/(2 log log q))
   beats every log-power; carried only by X/q-type terms; classes
   m ≡ ±n empty at this choice (A5); the surviving error is the
   (log qX)³-term of mn ≡ ±1 at rate O((log q)^{−ε₀}), the
   slowest-decaying error in the assembly, equal to the
   16π(log q)^{−ε₀} of §1's explicit-error display and condition A8,
   dominating (2/3)/log log q below the listed crossovers. (R3: this
   section keeps one identifying clause; the 16π derivation's home
   is lem:offdiag's scope note / Appendix C.)
7. Table row 3's route content: mn ≥ q−1 weight decay + the
   case-(iv) residue-class fiber count with Cauchy–Schwarz;
   constants λ-free.

## Sanctioned-edit candidates

- **Section title renamed** "Assembly and the endgame" → "Assembly
  and the parameter choice" (vocabulary map; the ban includes the
  title). Prose-level, not statement-level, so executed here — but
  flagged: other sections that refer to "the endgame (section)" in
  prose must be swept by their own units, and the ToC changes.
- None touching statements; nothing hit the freeze.

## Deferred / justified residuals

- "Theorem~1.1" is used literally in Table row 3 (the document's
  existing convention, e.g. §1 and sample-s4; thm:main is a starred
  environment and unnumbered by design).
- "With that passage made," (line 22) kept: sequencing information
  (the A→G passage precedes the linearity claim), not narration.
- Table 4 itself kept in full: it is the uniformity audit's record,
  every cell mathematical; only labels and Lean names were removed.
