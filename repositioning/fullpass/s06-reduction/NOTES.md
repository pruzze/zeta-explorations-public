# Style pass — §6 (The reduction through the source paper's §5)

2.4.2 treatment of §6, extracted verbatim into `orig.tex`. Contract:
`.claude/skills/math-prose/SKILL.md` (all rounds); dispositions:
`repositioning/PROSE-INVENTORY.md` (§6 entries: blocklist #2, R6
keeper, R12 cognate, R13, R19 keeper, C36–C38, U14); protocol:
`repositioning/fullpass/PROTOCOL.md`. Task rider applied: import
bookkeeping — every imported statement's hypotheses and constants
kept; citation archaeology killed (this section carried no
v1-vs-released genealogy to begin with, so no clause was needed; the
section's "the paper" convention is fixed in §2 and untouched).

## Verification

- `python3 scripts/math_freeze_check.py orig.tex section.tex` —
  **PASS** (no display or theorem environments in this section; no
  new frozen-class blocks).
- `python3 scripts/prose_lint.py section.tex` — **clean** (zero
  blocklist hits — the `machinery` hit at the section opening is
  gone — zero repeated n-grams, zero near-duplicates).
- Vocabulary sweep (endgame / machinery / certif- / standalone /
  cycling / fatal / declared over- / adjudicat- / machine-checked /
  earlier version|draft / `\texttt`) — zero hits.
- Manual pass over every deleted mathematical assertion against the
  ledger below — done; every deletion classified.

## Word count

| | total (`wc -w`) | prose tokens (strip, with M) | prose words (no M) |
|---|---|---|---|
| orig.tex | 1142 | 982 | 886 |
| section.tex | 903 | 767 | 677 |
| reduction | −20.9% | −21.9% | −23.6% |

## Change classes

| class | count | sites |
|---|---|---|
| Blocklist / vocabulary map | 4 | "source paper's §5 machinery" → "source paper's §5" (blocklist #2); "certifies both assumptions" → "proves"; "(R5) … the weights certified" → "the weights derived"; "a fatal power of q" → "a positive power of q, against a main term polylogarithmic in q" (R19 keeper keeps the fact in precise form, per sample strike 5) |
| Version/process history deleted | 5 | C36: B.7 supersession genealogy (repo draft, `family-theorem-draft.md`, "declared writing task through Version 2.2") and "deliberately not listed among (G1)–(G3)" (R13: B.7 is the keeper; (R1) keeps only the B.7 \ref); C37/U14: q = 43 witness + rms measurement sentence; C38: "Earlier versions … asserted acyclicity … two-node cycle of open well-foundedness"; "(two independent blind derivations, blindly adjudicated)" (R1 keeper: §7/§8); "are now derived … rather than read off: see the closure record for item (G2)" → "are derived in this article's normalisation in Section 7" |
| R6 merge (the section's keeper) | 1 | (R5)'s closing chain sentence + the halved "What the decoupling establishes" paragraph merged into one \emph{Decoupling.} paragraph: one-directional chain, Lemma F's full ingredient list, the named excluded cycle, acyclicity-vs-weight-correctness distinction, leaf claim — each stated once |
| Dedup | 3 | Lemma F ingredient list (orthogonality, Chebyshev–Mertens diagonal bound, X < q/2 alone) now lives once, in the Decoupling paragraph; (R2) keeps the independence + uniformity clause with the Appendix B \ref; duplicate Section-7 pointer dropped from the import-spec sentence (the "matching is proved in §7 and B.6" sentence two lines above is the pointer); (R6)'s "cross terms … cross terms" collapsed |
| Audit-log rule | 3 | Lean names `sum_even_characters`/`sum_odd_characters` and "machine-checked in Lean 4 (secondary: repository, `freestanding-l2-lemma.md`)" collapsed to ONE terse footnote at the first certified claim (Lemma F majorant), citing Appendix A.5; "item (G1)" ×2 and "item (G2)" labels → plain Section-7 citations; "the '(5.10) weight-import audit'" nickname dropped |
| Register | 6 | "consumed by" → "used by"; "disposes of" → "bounds"; "\textbf{(R2) is out of the cycle}" bold framing → plain "the cycle … does not occur"; "The two statements should still be read as the distinct things they are and neither weakened into the other" → the distinction stated once without the framing; "retained as a declared over-estimate" → inequality + admissibility ("an upper bound … smaller by a factor 2π², and 2πbL enters every estimate from above" — sample round-2/3 form); "closing the loop used in" → "the form used in" |

## Deleted-fact ledger

**(a) duplicated elsewhere (cite):**
1. "the bounds being standard Montgomery–Vaughan applications at
   sizes comfortably below the main term" → the same sentence's
   earlier half: "by Montgomery–Vaughan mean-value bounds these obey
   O₁ ≪ L²X/(q−2) and O₂ ≪ XL/(q−2), both o(main)".
2. (R2)'s ingredient list for Lemma F (character orthogonality,
   elementary Chebyshev–Mertens diagonal bound, size relation
   X < q/2 alone) → the Decoupling paragraph (the R6 keeper), where
   it is load-bearing for acyclicity; (R2) retains "with no input
   from Lemma lem:offdiag" and "fully uniform in τ".
3. Duplicate "(Section sec:gaps)" pointer after the B²-substitution
   clause → the sentence "the matching is proved in
   Section sec:gaps and Appendix B.6" immediately above.
4. "the ±1-class structure" clause in (R6) → Lemma lem:chars, cited
   in the same sentence (the structure is that lemma's content; its
   Lean certification is covered by the section footnote).

**(b) standard / elementary, intentionally suppressed:**
5. The q = 43 witness 2⁷ = 128 ≡ −1 (mod 43) — elementary
   verification; no bound in the article uses nonemptiness of the
   mn ≡ ±1 classes (the counting estimates hold for empty classes),
   and the class structure is proved in Lemma lem:chars. Inventory
   U14 verdict DELETE followed. **Flagged** (round-2 deletion rule):
   if a reviewer wants a nonemptiness witness back, this is the
   fact and this is where it stood.

**(c) process history:**
6. B.7 supersession genealogy (repository draft Lemma 4.5,
   `family-theorem-draft.md`, "declared writing task through
   Version 2.2") — R13 keeper is B.7's own header.
7. "deliberately not listed among (G1)–(G3)" — audit bookkeeping.
8. rms 0.0908/0.0906 vs predicted 0.0893 parity-resolved density
   measurement — instrument log (U14); preserved in the repository
   measurement records.
9. "two independent blind derivations, blindly adjudicated",
   "closed, adjudicated accounting", "item (G1)/(G2)" labels, "the
   '(5.10) weight-import audit'" — protocol narration and audit
   labels; homes are §7 (closure records) and §8 (protocol).
10. "machine-checked in Lean 4 (secondary: repository,
    `freestanding-l2-lemma.md`)" and the (R6) Lean identifiers →
    the section's one terse footnote (Appendix A.5); the
    claim↔declaration mapping remains in Appendix A.5 and the
    repository.
11. "that an earlier draft carried" (the cycle), "Earlier versions
    of this step asserted acyclicity without recording …
    two-node cycle of open well-foundedness; the chain above does
    not support that description" — C38; the affirmative content
    (chain one-directional, cycle excluded, pair is a leaf) is
    stated in the Decoupling paragraph.

**(d) must retain — retained in place:**
12. Every imported statement's hypotheses and constants (task
    rider): (5.6) exact identity over ℝ² with χ-blind proof and the
    Lemma-5.4 remainder; Lemma 5.4's pointwise bound
    |ν_χ| ≤ B ≈ l + 4√X and its per-character insufficiency;
    Prop. 5.5's hypotheses (μ_κ smooth, ≪ l on I, monotone in |τ|,
    conductor additive) and the O(1/T)-relative parity effect;
    (5.10)'s weight extraction with both weights and the outer
    2πbL-structure; the derived per-pair constant (bL/π)(1+O(1/q))
    and the 2π² factor; O₁/O₂ bounds with moduli; B̄_I² ≤ 0.229 l²,
    Ψ₀ ≍ log L, log T = (2+ε₀) log log q, the main term
    (b/2π)L³Tl², the relative-error rate; Lemma F's three
    ingredients; the coefficient facts of (R4). All byte-preserved
    or verbatim inside retained sentences.
13. "a flat ≪ l² pointwise claim would be false on the unbounded
    region" — real scope caveat, kept.

## Sanctioned-edit candidates

- None found; nothing in this section tempted a statement-level
  change (the section has no theorem environments).

## Deferred / justified residuals

- "with no input from Lemma lem:offdiag" appears twice ((R2) and
  Decoupling): deliberate — (R2) needs the independence claim at
  the point of use; the Decoupling paragraph is the formal home
  with the ingredient list. Lint reports no near-duplicate.
- Four \ref-pointers to Section sec:gaps remain ((R2) ×2 → matching
  and normalisation, (R5) → weight derivation, Decoupling → import
  validity): cross-references, not restatements (Rule 2 compliant).
- "These are precisely the weights used by Lemma lem:offdiag":
  "precisely" kept — load-bearing (the derived weights match the
  assumed ones exactly; that is the section's claim).
- The v1-vs-released rider produced no edit: §6 carries no
  provenance formula (R2's keeper is the Notes on sources) and no
  genealogy; "the paper" resolves per §2's citation-policy sentence.
