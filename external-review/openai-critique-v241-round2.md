# Critique of the OpenAI adversarial review, round 2 (23 Aug 2026)

Review: `pruzelius_v2_4_1_round2_adversarial_review.pdf` (6 pp, md5
8a09bc5b…). Files supplied per the round-2 prompt (one upload glitch:
VERDICT-V1 arrived twice under two names, VERDICT-W1 missing — the
reviewer detected this and re-derived W1 from WALL1 rather than
deferring; correct behavior). Verdicts below are OURS after
source-verification.

## PASSES (no action)
- **Both round-1 repairs: PASS** — polarization direction, family CS,
  acyclicity via the (R1)–(R6) chain, θ₀ uniformity, B.6 dominating
  integral all re-derived. The repair cycle is closed by an external
  auditor.
- **Proposition W1: PASS by full independent re-derivation** — exact
  constant 8+6√2 = 16.4852813742 recovered; both harmonic logarithms
  located; degenerate frequency b = 0 evaluated directly (K(a,0;q) =
  −1, no hidden (q−1)-term); Nicolas–Robin and Weil imports checked
  against the literature. THIRD independent verification of W1.
- **Ingham certificate: PASS** — c₀/e < (log 2)² identified as the
  exact sufficient condition; c₀, C₄, C₅, C_dbl and the κ ≈ 2.333/2.4
  factor all reproduced (the 2.4 factor certified on the declared
  operative range, as our text states).
- **K-box arithmetic: PASS IN SCOPE**; barrier UPPER side (D₀ = O(L))
  certified via the K-box witness.

## FINDINGS — all four verified by us and applied
1. **TAIL-REWRITE generic far block, finite-range defect (ACCEPTED):**
   2T+D₀+j+3 ≤ 5j fails for 5/3 < T < 2 (LHS → 11 vs 10; we
   reproduced it numerically). Repaired exactly as suggested: 6j, with
   C₄ → C₄ + log(6/5)C₅; asymptotics unaffected.
2. **W1 errata numeral (ACCEPTED):** 39.4 must round UP — now 39.41.
3. **Barrier LOWER side not source-auditable (ACCEPTED):**
   VERDICT-V2.md stated D₀ ≥ L/(8π(2w+1)+24) without its derivation.
   The derivation (TV(φ) = 2 ⟹ |φ̂| ≤ 2/|t|; φ̂(i) ≥ e^{L/2−2w}/2;
   Levinson–Cartwright log-integral at z = i; suppression cost on
   [D₀, 2D₀]) is now written out in VERDICT-V2's addendum, flagged
   for independent audit next round. The "minimal set" wording is
   WEAKENED to the argument-relative form in VERDICT-V2 and MAP, per
   the reviewer's exact criticism (a minimality claim needs a proof
   we do not have).
4. **Review package OUT OF SYNC (ACCEPTED — the round's most
   important catch):** v7sync's architecture item (3) stated the
   certificate directly for Ĝ_χ per character — the round-1 broken
   inference, in the very document built for specialists. Repaired:
   item (3) rewritten to the averaged transfer with an inline
   provenance note; the (R2) interchange paragraph now carries the
   corrected global growth bound; Question 5 carries a
   re-prioritization note pointing at the repaired transfer and the
   height-axis machinery; scope note for 2.4.1 added; package rebuilt
   as v8-sync (20 pp).

## Rejected: none. Deferred: none.

Net state: every component either PASS by external re-derivation or
repaired-and-verified. The lower-bound derivation of the barrier is
the one item awaiting its first independent audit (next round's
task 1).
