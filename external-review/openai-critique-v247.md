# Assessment of the second ChatGPT review of 2.4.7 (family-theorem-v247-referee-review.pdf, 6 Sep 2026)

Produced without the reviewer memo (Fredrik ran the review on the bare
PDF), so it repeats known and deliberately deferred points. Archived
as external-review/family-theorem-v247-referee-review.pdf (md5
9d1fa347c84a495df73ab377d86b0996). Recommendation: "MAJOR REVISION,
not rejection"; arXiv-ready after a focused revision; no mathematical
finding.

## What is new or useful

1. **Risk localisation.** The review names Sections 6–7 (Propositions
   7.1–7.3, Appendix B.6/B.7, "every scale normalization in
   (R1)–(R6)") as the one remaining substantial risk. The chain audits
   run the same night (audit-247/) found the scale defect of the
   congruence term exactly there. The review did not find it; it found
   where it would be.
2. **The theorem hierarchy.** The Montgomery–Taylor theorem of Appendix
   D has the same claimed status as Theorem 1.1 with stronger
   constants; the review argues it should be the main theorem and 2/3
   the transparent model case. A real decision for the restructured
   paper (PLAN-HUMAN, 7/9); not a 2.4.x change.
3. **Nominal labels.** Printed roots and crossover moduli should be
   labelled nominal while upstream constants are implicit. Done in
   2.4.8 for A8 (and the crossover moduli are gone with the scale
   correction).
4. Positive checks: it read the source proof behind Proposition 7.1's
   log T transcription and found it "materially supported"; it calls
   Lemma 4.4 "particularly elegant"; the positioning against Hua–Yang
   is "appropriately weighted".

## Known, deferred, or rejected

- The Part I/II split, Appendix C's removal, the bibliography, the
  methodology section's length, the version label, the lowercase l:
  all in PLAN/OUTLINE for the restructured paper.
- "Clarify in the abstract that Lean does not verify the full analytic
  proof": the abstract says "finite and combinatorial components of
  the proof are formalized"; the closing note and A.5 state the
  boundary. Kept.
- "Human expert audit of Sections 6–7" as P0: agreed; no human is
  available; the chain audits are the substitute, and their finding
  confirms the review's risk map.
