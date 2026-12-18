# Style pass — §7 (Declared gaps and their closure)

Calibrated 2.4.2 treatment per `PROTOCOL.md`; contract
`.claude/skills/math-prose/SKILL.md` (all three rounds); dispositions
`repositioning/PROSE-INVENTORY.md` (§7 entries: R1 keeper, R6, R7,
R8, R9, R11, R12, R15; C39–C43). §7 is the KEEPER of the G1–G3
closure story (R1): it keeps exactly one full telling, including the
17 August 2026 date (referenced from the front matter and Appendix C
as "dated closure notes" / "adjudicated 17 August 2026") and the
internal-work-not-external-validation caveat. The (G1)/(G2)/(G3)
labels and the item names ("Lemma-5.4 majorant matching",
"(5.10) weight-import audit", "q-uniformity of the source's §7.3
transfer") are kept verbatim — external references cite them by name.
Audit framing softened elsewhere: "closed 17 August 2026" removed
from the three item headings (date stated once in the intro),
"discharged"/"belong to the record"/"survive the closure" phrasing
neutralized.

## Verification

- `python3 scripts/math_freeze_check.py orig.tex section.tex` — **PASS**
  (all 4 display blocks byte-identical; no theorem environments in
  this section).
- `python3 scripts/prose_lint.py section.tex` — **clean** (zero
  blocklist hits, empty repetition report).
- Scope-word diff (all/only/exactly/uniform/at most/for every/
  single/…): every delta accounted for; the two deleted "exactly"
  live in deleted version-history clauses, "single genuinely open
  item" → "the one item … open within (R2)" (equivalent scope).
- Manual pass over every deleted mathematical assertion completed
  against the ledger below.

## Word count

| | `wc -w` |
|---|---|
| orig.tex | 2589 |
| section.tex | 1666 |
| reduction | −35.6% |

## Change classes

| class | count | sites |
|---|---|---|
| Repetitions cut to keeper (R) | 7 | R1 (intro = the one telling; heading dates removed); R6 ((G2) keeps one chain sentence, full telling relocated to §8 *Dependency structure*); R7 (b no longer re-defined in (G2); §4 sec:prime is the definition home — verified present at the Notation paragraph); R8 ((G3)(c) compressed to two sentences + \ref, numbers verified present at lem:diag); R9 (C43 block deleted; §1 + lem:diag Import status verified as keepers); R11 ((G3)(a) keeps conclusion + \ref to B.3 Step 0); R12 ((G2) keeps the full closer, (G3) closes "as for (G2)"); R15 ((G1) supersession block deleted) |
| Version-history / process passages deleted (V/N) | 8 | intro italic status block; C39 (B.6 mis-attribution parenthetical); C40 (blind-protocol narration — home §8); the supersession-of-two-ratios block incl. C41 (CRITICAL-finding narration); "versions 1.7–1.8 flat envelope" and "(finite)−(+∞) display corrected" clauses; "earlier inference … thereby confirmed"; C42 (composite-q withdrawal note); C43 ("Two things were not at issue", except the b scope sentence) |
| Audit-log collapses | 1 | all repository filenames (`g2-weight-import.md`, `g3-diagonal-import.md`, `g2g3-verification.md`, `experiment-5.4/*`, `formalization-plan.md`) and the Lean keyword `sorry` removed from running text; ONE footnote at the (G2) closer carries the record inventory; `anthropics/zeta-23-lean` named only in §8's footnote ("the source campaign's Lean development" here) |
| Register fixes (Rule 1) | 6 | "It has now been verified, by design redundantly"; "belong to the record"; "Two side notes survive the closure" → "two restrictions"; "with room to spare" → the quantity already present; "a factor 33 to spare" → dropped (implied by the stated 0.02980); fragment "Three qualifications, each imposed…" → full sentence |

## Deleted-fact ledger

**(a) duplicated elsewhere (destination verified where marked ✓):**
1. Status caveats (not externally refereed; §3–§6 not in Lean;
   closures internal) → intro of this section + Theorem 1.1 status
   note (R1 disposition).
2. "B.6 is the import specification" → §8 ("the Lemma-5.4 import
   specification … as B.6") ✓.
3. Blind-protocol description + `experiment-5.4/` contents → §8
   *The blind protocol* (keeper) + this section's footnote ✓.
4. "identified by both solvers" → §8 ("agreeing on … the decisive
   transcription point") ✓.
5. "the certified loss is (2+ε₀)(log log q)²" → the frozen ratio
   display + the retained log T identification.
6. b's definition, interval, independence, 1+O(1/L) → §4 sec:prime
   Notation paragraph ✓ (main file ~l.1495).
7. "2πbL is the source's ∫Φ²" → retained here as ∫Φ² = 2πbL and in
   §4 ("by Plancherel") ✓.
8. 2π²-admissibility statement → §4 ("the larger constant is
   admissible because the weight enters every estimate below as an
   upper bound") ✓; (G2) keeps the derivation-side facts
   (retention + unsoundness of bL/π at finite q).
9. Acyclicity telling (Lemma F removes (R2); one-directional chain;
   "graph acyclic as written") → §8 *Dependency structure*
   (RELOCATED, keeper per PROTOCOL) ✓; (G2) keeps one sentence.
10. (G3)(a) full coprimality derivation (n = q^j ≥ q > 2X;
    Λ(1) = 0 case) → Appendix B.3, Step 0 (R11 keeper), cited.
11. (G3)(c) constituents: 3.7·10⁻³ / 0.217 / "nearly two orders of
    magnitude"; anti-conservative sign (m(λ) overstates H = 2−m);
    H′(1) = 2/3 and H(λ₁(q)) = 2/3 − O(1/log log q) → lem:diag
    Import status ✓ (main file ll.1478–1482); factor ≈60 at
    log q = 100 RETAINED here.
12. w = 1 / source §7.1 minimal-hypothesis compliance; "reader loses
    nothing" (2.11); Remark 5.9 taper factor; five-digit m(λ)
    confirmation → §1 + lem:diag Import status ✓ (ll.1490–1493)
    (R9 disposition: delete except the b scope sentence — kept,
    repointed to (G2) and sec:prime).
13. "log(T/2π) ⇝ l is derived in the source's §7.3, belongs to μ /
    step (R3)" → the μ-shift content of (G3)'s opening (the
    rebutted claim no longer appears anywhere in the article).

**(b) standard/implied, intentionally suppressed:**
14. LTl² ≍ L²Tl at L = λl, λ → 1 (supported only the withdrawn
    trace-scale ratio).
15. Factor 33 margin in (G3)(b) — quotient of the retained 0.02980
    and 1.

**(c) process history (no surviving referent):**
16. The supersession of the two previously printed ratios (Ll/T
    scale mixing "conservative by exactly L²"; ℓ log ℓ/T overstating
    by ℓ/log T) — corrections of prints that no longer exist; the
    ratio of record is the frozen display; the resolution event is
    §8's "scale analysis that resolved the two conflicting
    accountings".
17. CRITICAL-finding / "each accounting right about the half the
    other got wrong" / "B.6 is rewritten" narration.
18. "(finite) − (+∞), hence void, and is corrected"; "flat envelope
    of versions 1.7–1.8" (the mathematical condition — minimum
    envelope, Ψ₀ ≍ L failure — RETAINED).
19. Composite-q O((log q)²/L³) withdrawal note (C42); the correct
    scope statement retained in full.
20. "Two things were not at issue" rebuttals; "narrower than earlier
    versions"; §5.2 mis-citation history.
21. Q&A and discharge framing ("What this item asked was concrete",
    "all three are discharged", "It carried three obligations").

**(d) retained/relocated:**
22. Flat-envelope failure condition → kept in place as "(i) … a flat
    envelope has Ψ₀ ≍ L and does not give the bound".
23. "with two full powers of log q to spare" → kept (quantified
    margin, completes the frozen display's sentence).
24. The three closure conditions (i)–(iii), the three (G2)
    qualifications, both (G3) restrictions (∫μ² window condition
    with its (log q)^{−3−2ε₀} rate; composite-q Mertens
    requirement) → all kept in full.
25. Formalization-status paragraph (42-node plan; 18 importable
    nodes; conductor-uniform density theorem; Möbius layer proved;
    one unproved specification) → kept, softened, filenames to the
    footnote.

## Sanctioned-edit candidates (NOT executed)

- Retitle the section (e.g. "Verification of the imported
  estimates") — the current title is audit vocabulary, but front
  matter, §4, §10, App B/C reference the section as the
  closure-record; retitling belongs to the restructure.
- The closing formalization-status paragraph's natural home is §8
  (methodology) or the verification appendix; left in §7 to avoid a
  cross-section move the restructure should own.
- "(R1)/\S5.4 content" in condition (iii): the §5.4 is the SOURCE's
  §5.4; ambiguous against this article's §5 — a disambiguating word
  would touch a sentence adjacent to frozen material; queue for the
  restructure.

## Deferred

- Nothing hit the freeze; no display, statement or constant touched.
- The intro keeps "declared"/"closed" once each (the R1 telling);
  fully de-auditing those two sentences would orphan the front
  matter's "dated closure notes in Section 7" until the front-matter
  unit is restyled.
