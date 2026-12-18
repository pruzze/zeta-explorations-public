# experiment-height-axis/ — reader's guide

The height-axis campaign (22–23 Aug 2026): can the theorem's window
floor T ≥ (log q)^{2+ε} be lowered toward the Hua–Yang regime? Answer:
yes, to T ≥ (log q)^{1+ε}, pending integration into the manuscript.
Every mathematical claim here carries an adversarial-review verdict;
every numeral has an in-repo computation.

**Reading order:**
1. `MAP.md` — the result and the revised map (start here)
2. `INVENTORY.md` — Phase 0: every T-dependence in the proof
3. `VERDICT-V1.md` — Lemma 4.4's endgame size is (log q)^{5/2} (restatement)
4. `VERDICT-V2.md` — window analysis; the linear-D₀ wall (two-sided)
5. `TAIL-REWRITE.md` — the envelope-generic tail lemma, two hostile
   rounds + delta (its verdict: `VERDICT-TAIL.md`)
6. `PHIPP-AUDIT.md` — smoothness-consumer audit (itself hostilely
   verified, sound-with-gaps)
7. `WALL1-EXPLORATION.md` + `VERDICT-W1.md` — Proposition W1: the CS
   wall falls (S ≤ (8+6√2) log q via Weil + Nicolas–Robin); errata
   appended post-verification
8. Briefs (`BRIEF-*.md`): the hermetic inputs given to each hostile
   referee. Scripts: `envelope_constants.py`, `v2_pending_check.py`,
   `case_iv_numeric.py`, `w1_referee_check.py` (the last written by a
   referee, not the author).

**Epistemic status:** verified-as-candidate. "Verified" means: survived
adversarial review by an independent AI instance instructed to refute,
with computations reproduced. It does NOT mean: refereed by a human
expert, or integrated into the manuscript (the manuscript is
deliberately frozen during an external expert round). Two of the
author-instance's own claims were REFUTED during the campaign (a
proposed barrier at l·log l; a far-block bound) — the protocol caught
both; the refutations and fixes are recorded in the verdicts.
