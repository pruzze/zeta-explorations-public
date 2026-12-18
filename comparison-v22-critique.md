# Critical assessment of "Alpöge-Furman vs. Prüzelius v2.2" (comparison, 17 Aug)

**Document:** `external-review/comparison_alpoge_furman_vs_pruzelius_v2_2.pdf`,
received 2026-08-17 19:42. This is the corrected successor to the stale
v1.7 comparison (see jamforelse-critique.md): it reads the right
manuscript — Version 2.2-draft, git f239f23 — and gets the build id
right. Per standing policy, every checkable claim was verified against
the sources before anything was applied.

## Verification results

Accurate throughout — a rarity. Checked and confirmed:

- **MT constants** 0.6725007 / 0.8362503: the document's digits match
  both the tex (Appendix D, 0.8362503518…) and the recomputation
  (3−c_MT)/2 = 0.83625035 with c_MT = 1.3274993. (The digit-check
  exposed an error in *our own session notes*, which had been carrying
  0.836250**4** — the manuscript itself was always right.)
- **G1–G3 status rows**: |E₁| ≤ L³B̄_I²Ψ₀, |E₂| ≤ L³B̄_I²Ψ₀ log T,
  relative error (2+ε)(loglog q)²/(log q)^(2+ε); the 2πbL = ∫Φ²
  over-estimate note; the exact prime-q coefficient — all match the
  closure records verbatim.
- **Endgame description** (X < q/2 empties the ratio classes,
  mn ≡ ±1 load-bearing, 2/log(mn) weight + inverse-residue cycling),
  the certificate shape, λ → 1⁻, and the AF title-page date
  (Aug 17; arXiv v1 stamp Aug 13) — all correct.
- **A false alarm along the way, resolved in our favor:** the abstract's
  title quote "…lie on the critical line" looked like a misquote of
  AF's title, but the v1 source manuscript (Claude, Aug 10) genuinely
  bears that title — "are simple and" was added at publication. The
  tex's two bibliography entries keep the two titles correctly apart.
  No change made; recorded here so the alarm is not re-raised.

## Its recommendations, and what was applied

1. **§7 repositioning** ("frame Part I as a family-aspect extension of
   AF Theorem B; AF is now the canonical reference, the Anthropic
   remark is provenance"). *Applied in half.* The valid half: the
   abstract — the most-read block, and the only part many will see —
   nowhere named the published AF paper; it anchored solely on the
   v1-only Remark 7.2(iii). One sentence added to the abstract
   (commit 797416d) naming Alpöge–Furman arXiv:2608.13637 as the
   primary reference and stating the disjointness. The rejected half:
   the literal word "extension of Theorem B", which suggests logical
   dependence; the document itself stresses the result does not follow
   from Theorem B, so the added sentence says "disjoint asymptotic
   regimes; neither implies the other" instead.
2. **§8 next-review target** ("audit the closed derivations, not the
   gaps; especially G1's log bookkeeping and mn ≡ ±1"). *No action
   needed:* review-package.tex already instructs reviewers to check
   the closures against the source directly, and the closures each
   carried hostile verification (G2/G3) or the blind two-solver
   protocol (G1) when made.
3. **§8 inlining bullet** ("a referee should not reconstruct a critical
   edge from the repository"). Already an open PLAN box (R1 accounting
   inlining before submission); the document independently confirms
   its priority.

## One caveat the document shares with its predecessor

It labels AF's validation status "human authors explicitly verified
the proof". True as far as the kernel-checked theorems go — but our
adversarially confirmed review (af-review.md) shows the *prose* carries
four errata, two of which their own Lean corrects. AF citations should
remain at proof/Lean level, never statement level, for Prop 5.2 and
the Prop 5.5 cross term. The document's status table is not wrong, but
it is the ceiling of what "verified" may be taken to mean.
