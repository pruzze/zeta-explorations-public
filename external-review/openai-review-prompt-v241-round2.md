# Review prompt, round 2 (23 Aug 2026) — the height-axis files + the repairs

House protocol unchanged: the returned review is applied SELECTIVELY —
every claim source-verified, rejections reasoned, critique archived.

**Files to upload with this prompt** (all in the repo / staging):
1. family-theorem-v2.4.1.pdf        (build bd5d40e — contains the repairs)
2. review-package-v7sync.pdf
3. experiment-height-axis/WALL1-EXPLORATION.md   (errata appended at the end)
4. experiment-height-axis/VERDICT-W1.md
5. experiment-height-axis/TAIL-REWRITE.md
6. experiment-height-axis/VERDICT-V2.md
7. experiment-height-axis/README.md  (reading order + epistemic status)

---

This is round 2 of an adversarial review. In round 1 you inspected the
manuscript only (the other files were unavailable to that session) and
found two genuine proof-level defects — a per-character quantifier
error in the tail-transfer step, and a false global pointwise bound in
Appendix B.6's interchange justification. Both were verified against
the source by us, repaired, and the repairs were themselves
adversarially verified. The uploaded manuscript (2.4.1-draft, build
bd5d40e) contains those repairs, with inline errata notes at the two
sites.

Your tasks this round, in priority order:

**1. Audit the repairs you prompted.** Find the rewritten "Step 4:
from Â to Ĝ, after averaging" in the rank–trace lemma's proof, the
averaged transfer charge in Section 5, and the corrected B.6
interchange sentence. Verify: the polarization inequality and its
directions as used; the Cauchy–Schwarz against the (R1)–(R6) averaged
second moment and the claimed acyclicity; the new formal definition of
θ₀ in the tail corollary and whether the per-character uniformity now
genuinely follows; the corrected B.6 bound and its integrability
argument. If the repair is still gapped, say exactly where.

**2. Attack Proposition W1** (WALL1-EXPLORATION.md, with its appended
post-verification errata; VERDICT-W1.md records a hostile round it
already survived — do not defer to it). The claim: with r(m) the
least positive residue of ±m̄ (mod q), S = Σ_{m≤X} Λ(m)m^{-1/2}r(m)^{-1/2}
≤ (8+6√2)(1+o(1)) log q uniformly in 2 ≤ X < q/2. Re-derive: the
empty bottom (m·r ≥ q−1); the divisor-lens injection into divisors of
kq±1 and the Nicolas–Robin application; the double completion in the
bulk — set it up yourself, identify every complete sum that arises,
check the degenerate frequencies, track both harmonic logs; the
dyadic assembly and the constant.

**3. Attack the envelope-generic tail lemma** (TAIL-REWRITE.md, §§2–3
and the two instantiations): the hypotheses (E1)–(E4), the far-block
chain through (A6″), the Ingham counting certificate, the K-box
arithmetic. Its §3 was refuted once and repaired — check the repair.

**4. Attack the two-sided barrier** (VERDICT-V2.md §WALL): the
log-integral budget argument for D₀ ≫ L, and the K-box construction
achieving D₀ ≍ L. Is the two-sidedness airtight, and is the stated
dependency ("pointwise suppression + blind strip charge + Paley–Wiener
class") the correct minimal set?

**5. Review package** (review-package-v7sync.pdf): does it faithfully
represent the manuscript's statements post-repair, and do its five
questions still point at the right weak spots given rounds 1–2?

Format as before: exact failing steps with computations beat
everything else; per-component verdicts; declare honestly anything
you could not check. Do not summarize the documents back to us.
