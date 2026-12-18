# Response to the OpenAI referee review of the sec-4 style sample (27 Aug)

Review: external-review/referee_style_revision_review.pdf
(md5 b2bc135b). Verdict there: APPLY WITH AMENDMENTS — not as it
stands. Every factual claim source-verified before acceptance.

## Claim-by-claim

1. **Case-(iii) semantic change — ACCEPT, FATAL, verified.**
   before:475 "covered by the residue-choice engine of case (iv)" →
   after:432 "covered by case (iv)". Three deleted words turned
   "handled by the same argument" into the false "belongs to case
   (iv)" (case (iii) is m ≡ −n; case (iv) is mn ≡ ±1). Our
   math_freeze_check could not see it: it diffs display environments
   only, and this mathematics lived in prose. Repair per the
   reviewer's wording.
2. **λ(q) value deleted — PARTIAL.** Verified gone from §4; but the
   full manuscript defines λ(q) := 1 − 1/loglog q at line 196, which
   the reviewer (seeing only the extract) could not know. The
   deletion is legitimate say-it-once in document context. Residual
   point accepted: the adjacent display calculation uses the value,
   so a parenthetical "(= 1 − 1/\log\log q)" is added at the endgame
   use.
3. **Exact source constants 1/(2π²), |α_n^±| ≤ πbL deleted — ACCEPT,
   verified.** After retains only "2π² times the composite weight of
   order bL/π" — an exact multiplier of an order-of-magnitude
   statement. The two exact factors are restored in one clause.
4. **Minor items 3–8 — ACCEPT as classified** (two relocations
   acceptable, orthogonality/parity compressions correct, witness
   q=73 immaterial).
5. **Style verdict "not yet" — ACCEPT.** The residual audit-log
   register (Lean identifiers, repository filenames, stress-test
   narration, item-(G2)/(G3) ontology in main text) is real; all nine
   strike-sentences verified present and struck or rewritten; the
   φ(q)−1/(q−2)=1 quintuplication verified and deduplicated.
6. **The four amendments — ALL ACCEPTED**, inscribed in the skill:
   (i) prose-borne mathematical relations are frozen content;
   (ii) a deleted-fact ledger is mandatory per section;
   (iii) audit-log material (Lean names, repo files, numerical
   stress tests) moves to the verification appendix, main text
   states the input and cites;
   (iv) a separate deduplication pass runs after tightening.

## Lesson

Two guards existed (freeze check on displays, lint on prose) and the
fatal lived exactly in the gap between them: mathematics carried by
prose. The reviewer's amendment (i) closes the gap procedurally; no
mechanical check can — the ledger makes every deletion of
math-bearing prose an explicit, reviewable decision.
