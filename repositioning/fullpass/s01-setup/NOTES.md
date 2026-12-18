# Full-pass unit s01-setup — §1 (Setup and statement)

Calibrated 2.4.2 treatment per `repositioning/fullpass/PROTOCOL.md`.
Contract: `.claude/skills/math-prose/SKILL.md` (all three rounds of
amendments applied). Dispositions: `repositioning/PROSE-INVENTORY.md`
§1 entries (the manuscript's worst section, 25 defect sites).
Register model: sample-s4/after.tex re-read before writing. Extra
constraints honoured: Theorem 1.1's environment byte-identical; all
displayed definitions and both tables byte-identical; §1 no longer
tells the priority story (keepers: the Positioning paragraph of the
extended summary and Section `sec:prior`); the Positioning paragraph
itself is outside this unit and untouched.

## Verification (closing audit)

- `python3 scripts/math_freeze_check.py orig.tex section.tex` —
  **PASS** (all display blocks and all extracted environments,
  including the corollary and the proof/theorem displays,
  byte-identical; no new frozen-class blocks).
- `python3 scripts/prose_lint.py section.tex` — **clean** (exit 0;
  zero blocklist hits, empty repetition report).
- Hunk-level diff sweep: no `\begin{...}` line, no tabular row
  (`&`-lines), and no theoremstar/corollary environment line appears
  in the diff.
- Manual pass over every deleted mathematical assertion completed
  against the ledger below.

## Word count

| | total (`wc -w`) | prose tokens (strip, with M) | prose words (strip, no M) |
|---|---|---|---|
| orig.tex | 4406 | 3717 | 3310 |
| section.tex | 3399 | 2808 | 2444 |
| reduction | −22.9% | −24.5% | −26.2% |

## Change classes

| class | count | sites |
|---|---|---|
| Version-history / process passages deleted (V/N) | 12 | C4 (the 23-line status-note-history paragraph, deleted whole), C5 (the q_audit footnote), C6 (D0/T<0.14 misprint story, finding m-4), C7 (10^169/10^77 rounding story + the "a threshold rounded down…" aphorism), C8 (the second-correction story, old A8 form, the +0.05/+0.03/+0.02 root deltas, the "not an audit" aphorism), C9 ("earlier versions quoted it for both"), C10 ×2 ("omitted that term"; "dropped the factor 2/3 … 8π (criterion 12π)"), C12 ×2 (10^81900 and 10^{10^29} rounding twins), C13 (Table-3 removal parenthetical), C14 ("Earlier versions declined to claim window-alignment … upgraded") |
| Repetitions cut to keeper (R) | 7 | R1: C4 paragraph deleted, the doubled audit-status paragraphs merged to one telling (keeper §7; the frozen theorem note keeps the pointer); R3: 16π derivation deferred to lem:offdiag's scope note (\ref kept), one erratum sentence retained under the inventory's printed-number exception; R4: proof's "Which representation" essay cut to one representation-fixing sentence, the remark is the keeper; R5: the remark's full common-window re-derivation compressed to claim + the T-range audit above (keeper: the robustness paragraph); R9: §1 keeps the ramp-convention telling (it is the keeper); R16: "first in the cell"/no-record-claim tail replaced by a pointer to the Positioning paragraph and §2; R21: "constants AF26 prints in the second sentence of its Theorem A" → "the \cite{AF26} Theorem A constants" |
| Uneven-level compression (U) | 1 | U6: the unweighted-split bookkeeping compressed (counting facts kept: ≍ q(log q)^{3+ε0} zeros per modulus, ≪ Q^{1+o(1)} vs ≫ Q^{2−o(1)}, relative cost O(Q^{−1+o(1)}), loglog√Q = loglogQ − log2) |
| Register fixes (Rule 1 / vocab map) | 15 | "load-bearing" ×2 (paragraph title; closing clause); "endgame" ×2 → plain specialisation / deleted; "certificate" ×3 in prose → "inequality of Lemma lem:ranktrace" / "bound" / erratum rewrite; "buys" ×3 → provides / deleted / restructured; "Two further disclosures" → "Two further points"; "comfortably"; "That is … at all"; "in fact"; "the split does double duty"; "the honest point of contact"; "not a value attained at any modulus a reader is likely to have in mind" |
| Audit-log rule | 5 | 4 repository-filename sites (`certificate-empirical-check.md`, `boundary-conditions-audit.md`, `proof-audit.md` ×2, `literature-fixed-modulus.md` deleted with R16) collapsed to ONE terse footnote at the ramp paragraph; item labels (G1)/(G3) ×3 in prose replaced by their mathematical referents (Appendix B.6's log T factor; the diagonal import's T² ≫ ℓ_{1,χ} side condition; Section sec:gaps) |

## Deleted-fact ledger

**(a) duplicated elsewhere (cite):**
1. The (G1)/(G2)/(G3) identifications, closure dates, and
   blind-re-derivation protocol (C4 paragraph) → Section `sec:gaps`
   canonical record; the frozen theorem status note retains the
   pointer to §7/B.5/B.6.
2. "Boundary audit, not effective threshold" second and third
   tellings ("Status of this audit" paragraph; error-budget heading)
   → merged single telling at the head of the audit subsection.
3. The 16π derivation ((log qX)³ ≈ 8(log q)³; the term normalized by
   avg N ≍ Tl/2π; 2π·8 = 16π) → lem:offdiag scope note (current
   manuscript ll. 1574–1578), cited in the retained erratum sentence.
4. The per-modulus-average reading w_q = W(q/Q)(q−2) = CIS
   convention (proof) → the closing remark (R4 keeper), referenced.
5. "The square Q > q0² is needed only for the unweighted version,
   which splits at √Q" (proof) → the frozen statement of cor:bridge
   states exactly this.
6. Moduli q ≤ √Q discarded by non-negativity with zero count
   O(Q^{1+o(1)}) (remark's variant passage) → the proof above.
7. "Results not directly comparable / no record claim / first
   proportion in the cell / Dickinson–Wu–Bauer at T ≫ q^ε" →
   Positioning paragraph (extended summary) and §2; pointer added.
   The remark's own opening sentence ("neither follows from nor
   competes with") already carries the non-comparability.
8. Explicit discard display ∑_{q≤Q} A_q ≥ ∑_{√Q<q≤Q} A_q and
   (2/3)∑_{q≤√Q} B_q = O(Q^{1+o(1)}) → subsumed by the retained
   relative-cost statement plus non-negativity.

**(b) standard derivation intentionally suppressed:**
9. "The square suffices for the weighted form too" — immediate from
   q0² ≥ q0.
10. log Q ≤ log q ≤ log Q + log 2 on supp W — standard; the retained
    clause states the conclusion (common T in
    [(log q)^{2+ε′}, (log q)^A] for ε′ < ε, Q large).
11. (2 log q)^A ≤ (log q)^{A+1} once log q ≥ 2^A — standard; the
    A + 1 conclusion is retained.

**(c) process history (deleted outright):**
12. The q_audit renaming footnote; finding m-4 / v19; the
    "D0/T < 0.14" misprint story; the old roundings 10^169, 10^77,
    10^81900, 10^{10^29}; the old A8 form l/T + q^{−1/2} and the
    root deltas +0.05/+0.03/+0.02; the criterion-12π / dropped-2/3
    story; the Table-3 removal note; the G3-narrowing history; the
    window-alignment-disclaimer upgrade narration; "the convention
    one arrives at by reading w off a numerical implementation";
    the two audit aphorisms; the 17-August audit datings.

**(d) must retain — retained (or relocated):**
13. Erratum for the two externally quotable printed numbers
    (8π → 16π; 10^914 → 10^3357): retained as ONE sentence, per the
    inventory's explicit exception, with the A8 roots at ε0 = 1, 2
    (10^47.42, 10^6.77) below the binding A7.
14. The A8 factor-4 provenance: 4 tr Â_χ/avg N = 4(1 + O(T_q)) with
    T_q ≪ l/T + q^{−1/2+o(1)}, parallel to 2N_χ(I′)/avg N =
    2(1 + 2D0/T) — retained verbatim.
15. The B.6 end-effect size O((2+ε0)(loglog q)²(log q)^{−(2+ε0)})
    and its absorption — retained.
16. The ε0 = 0 degradation chain ((3/8)² = 9/64; 2 − 9/16 − 4/3 =
    0.104; vacuous once D0/T ≥ 1/6), crossover roots, Sono
    comparison values, and the exact requirements 81904.13 and
    1.7276·10^29 = 10^{29.238} — retained (version narration only
    stripped).
17. The repository records for the section's numerics — relocated
    into the single terse footnote (ramp paragraph).
18. The ramp-convention mathematics (R9 keeper): 1.5038 vs
    m(0.9) = 1.4111 at η = 0.2; both conventions satisfy
    lem:ranktrace's inequality at finite q, proportional returning
    the larger right-hand side; the O(w/L) gap; the
    Montgomery–Taylor reading a → √2 sin(λ/√2)/λ,
    m*(λ) = (cot θ + θ)/√2 — all retained.
19. The A + 1 window fact for the unweighted common-window variant —
    retained.

Scope-word check on every rewrite: "Only because w is held fixed"
kept intact (necessity claim); "only through three gates", "only for
λ ≤ …", "exactly as it charges", every "at most/at least" untouched;
no watchlist word added or removed anywhere.

## Sanctioned-edit candidates (NOT executed; statement/table-frozen)

1. **thm:main status note** (inside theoremstar): shrink to two
   sentences — status + \ref{sec:gaps} — removing the enumeration of
   formerly open items and the Lean/external-review disclosure that
   §8 also carries (the inventory's R1 disposition; frozen this pass
   by explicit instruction).
2. **Table 1, A8 row**: "the certificate's budget" → "the error
   budget of Section 5" (vocab-map word inside the frozen table).
3. **Table 1, A5 row**: "its largest single consumer" → "its largest
   single use" (same).
4. **cor:bridge statement**: the parenthetical "(raw-count sums over
   all primes q ≤ Q; this reading provides the closest raw-count
   analogue within the prime-conductor subfamily)" is positioning
   commentary inside a frozen statement — candidate for demotion to
   the closing remark.

## Deferred / residuals

- The single filenames footnote (ramp paragraph) is the section's
  one permitted terse footnote; "in the repository" elsewhere is
  plain, filename-free.
- "versions through 1.9" survives once, in the sanctioned erratum
  sentence (grep residual, justified).
- The remark's pointer to the Positioning paragraph is by name (the
  paragraph has no label); if the restructured paper labels it, the
  pointer should become a \ref.
