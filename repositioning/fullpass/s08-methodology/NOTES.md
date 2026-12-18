# Style pass — §8 (AI-assisted methodology and provenance)

Calibrated 2.4.2 treatment per `PROTOCOL.md`. Per the task and the
coordinator's confirmation: §8 is the KEEPER of the acyclicity story
(R6 as amended by PROTOCOL — the inventory's §6-keeper disposition is
overridden), and the methodology prose is styled but NOT compressed
(C44/C45's 5-sentence compressions are the restructure's job); this
pass kills repetition and register defects only. The AF26
division-of-labor QUOTE keeper is the notes-sources unit
(coordinator): §8 now cross-references "Notes on the two primary
sources" instead of carrying the quote (R2).

## Verification

- `python3 scripts/math_freeze_check.py orig.tex section.tex` —
  **PASS** (the one display block byte-identical).
- `python3 scripts/prose_lint.py section.tex` — **clean** (zero
  blocklist hits, empty repetition report).
- Scope-word diff: no watchlist word changed inside a retained
  claim.

## Word count

| | `wc -w` |
|---|---|
| orig.tex | 1148 |
| section.tex | 1143 |
| net | −0.4% (deletions offset by the relocated acyclicity paragraph and the footnote inventory) |

## Change classes

| class | count | sites |
|---|---|---|
| Repetition cut to keeper (R) | 3 | R2: AF26 p.1 division-of-labor quote → one clause + cross-reference to "Notes on the two primary sources" (keeper, per coordinator); the (G1) transcription-point restatement ("the source's printed factor l is log T in origin and is therefore (2+ε₀)log log q, not log q") → "the decisive transcription point recorded under (G1) in Section 7" (§7 is the mathematics keeper); the closing "The brief, both sealed solutions… are in the repository (experiment-5.4/)" sentence → footnote (already inventoried there) |
| Relocation IN (keeper duty) | 1 | new paragraph *Dependency structure.*: the acyclicity story (Lemma F removes (R2) from the earlier draft's cycle per Appendix B.5; the one-directional chain source (5.10) → (R5) → lem:offdiag; graph acyclic as written; (G2) makes the source node audited) — wording carried over from §7's (G2) block, which now keeps one sentence + \ref here |
| Audit-log collapse | 1 | ONE footnote now carries: the zeta-23-lean pin (tag, toolchain, Mathlib hash, axiom list, no-sorry) and the repository inventory (`referee-notes.md`, `proof-audit.md` + Part D pointer, `scoop-assessment.md`, `external-review/`, `zeta_synth.py`, `stress_case_iv.py`, `experiment-5.4/` with commit `14e8091`, 854 lines). Running text keeps no filename or Lean identifier |
| Register fixes (Rule 1) | 8 | "Full transparency about how this document was produced" (fragment, manifesto tone) → declarative sentences; "inertia machinery" → "inertia method" (blocklist); "are worth naming" → "limit that verification"; "the machine layer of this article's imports points at" → "this article's Lean imports draw on"; "the repository is an audit trail, not the final home of critical lemmas" (slogan) → dropped, content kept in the inlining sentence; "The strengths proved complementary rather than redundant" connoisseur framing → "the two solutions were complementary…" with all facts kept; "the more complete certificate"/"the sharper diagnostician" → "the more complete derivation"/"supplied the two findings"; "weaker evidence than it looks" → "correlated evidence" |
| Process narration trimmed (N) | 2 | first/second "batch … in this version" inlining history → one factual sentence (what is inlined, where, and that the remainder precede formal submission); "a promising draft" → "a draft" |

## Deleted-fact ledger

**(a) duplicated elsewhere:**
1. AF26 p.1 division-of-labor quotation → "Notes on the two primary
   sources" (keeper, confirmed kept in full there by the
   coordinator); §8 keeps the pointer clause.
2. Transcription-point content (l is log T in origin; (2+ε₀)log log
   q, not log q) → §7 (G1), the mathematics keeper; §8 keeps the
   protocol-level reference.
3. `experiment-5.4/` closing inventory sentence → the section
   footnote.
4. "(repository, scoop-assessment.md)", "(referee-notes.md)",
   "(proof-audit.md)", "(external-review/)", "(zeta_synth.py /
   stress_case_iv.py)", "commit 14e8091, 854 lines" → the section
   footnote (nothing dropped; every name and the commit/line figures
   survive there).
5. "five documented rounds" told once (comparison paragraph); the
   quality-control paragraph says "repeatedly" (count kept single).

**(b) standard/implied:** none.

**(c) process history:**
6. "Before any formal submission, every load-bearing step … is
   slated for inclusion" + batch chronology → compressed to the
   factual inlining sentence (all four inlined items and the
   submission condition retained).
7. "the repository is an audit trail, not the final home of critical
   lemmas" — framing slogan.

**(d) must retain — all retained:**
8. Both Lean-verification boundaries (fixed primitive χ, no family
   statement; interval-arithmetic ceiling not kernel-checked).
9. The three named repaired errors; the credence ≈ 0.4 import and
   its transfer argument; the full source-campaign process list with
   its citation (How the two-thirds argument was found, pp. 4,
   10–12) and the volume's self-description; Lean 4, 70 theorems +
   committed log; the entire blind-protocol record (brief
   requirements, both solver dates/models/line counts, sealed/blind
   grading, \textsc{closes}, the frozen display, the agreement list,
   c_ϱ ≤ 31.3, lattice-window mismatch, scale analysis, false
   lattice-tail claim, both caveats incl. the shared factor-L error).

## Sanctioned-edit candidates (NOT executed)

- None at statement level (the section has no theorem environments).
- Restructure note: the 10:1 methodology compression (C44/C45) is
  explicitly deferred to the restructure, per the task instruction.

## Deferred

- "inertia method": the blocklisted "machinery" removed; whether
  "inertia" is the term of record for the source's method should be
  checked against AF26's own vocabulary during the restructure.
- §7's closing formalization-status paragraph arguably belongs in
  §8; flagged in s07-gaps/NOTES.md, not moved.
