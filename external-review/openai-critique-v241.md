# Critique of the OpenAI adversarial review of 2.4.1 (23 Aug 2026)

Review: `pruzelius_v2_4_1_adversarial_review.pdf` (7 pp, md5 8e95b3ca…),
produced from `openai-review-prompt-v241.md` with the two PDFs supplied
(the height-axis md-files were NOT available to the reviewer — correctly
declared NOT REVIEWED rather than inferred from the prompt; good sign).
House protocol: every claim verified against the source before
acceptance; verdicts below are OURS after independent checking.

## Finding A — per-character tail transfer (their §3): **ACCEPTED, CONFIRMED**

Their claim: tex Step 4 (lem:ranktrace proof, tex:1095–1104) and the
assembly charge (tex:1966–1972) assert
O(‖Ê_χ‖₁(1 + ‖Ĝ_χ‖_F)) = O((log q)^{-K}) PER CHARACTER, but
cor:tail bounds only ‖Ê_χ‖₁; no per-character polylog bound on
‖Ĝ_χ‖_F exists in the manuscript.

Our verification: CONFIRMED against the tex, and the gap is real, not
cosmetic — a single character with an off-line zero high in the strip
inside I′ makes ‖Ĝ_χ‖_F power-of-q (strip factor e^{L|y|}); ruling
that out is what the theorem PROVES, so it cannot be assumed. This is
a quantifier error exactly as they state ("for every K" does not
absorb q^c).

Their repair: apply the certificate to Â_χ per character (as
lem:ranktrace is in fact stated), average, THEN transfer averaged
quantities: avg|tr Ê| ≤ θ₀ and, via the polarization inequality
|‖Â‖²_F − ‖Ĝ‖²_F| ≤ 2‖Ê‖_F‖Ĝ‖_F + ‖Ê‖²_F (checked: CS on the
Frobenius inner product; ‖Ê‖_F ≤ ‖Ê‖₁), Cauchy–Schwarz over the
family against avg‖Ĝ_χ‖²_F = (m(λ)+o(1))avg N = O(Tl) (already
proved, and its computation does not use the rank–trace conclusion —
acyclicity checked). Perturbation O(θ₀√(Tl) + θ₀²) = o(avg N). We
verified every inequality independently. Theorem and constants
unchanged; the FIX must be written into Step 4 + the assembly.

## Finding B — B.6 absolute-convergence sentence (their §4): **ACCEPTED, CONFIRMED**

tex:3443–3445 justifies interchange with "|ν_{X,χ}| ≤ l + 4√X
pointwise" ON ALL OF ℝ — false (μ_κ grows logarithmically; the
manuscript itself says so two sentences later). Repair: replace by
|ν_{X,χ}(τ)| ≪ l + √X + log(2 + |τ|/T) plus one line of integrability
against the ψ-envelope. Local; no powers change.

## Their PASS verdicts — noted, with one corroboration

- Lemma 4.4 endgame: PASS in their check — their independent
  recomputation of the CS size gives (log X)L√(log q) ≍ (log q)^{5/2}
  (their (5.2)), independently corroborating VERDICT-V1's central
  computation. Also their remark that this is "sharper than the
  manuscript's (log qX)³ envelope" re-derives R-B1.
- §5 assembly arithmetic, B.7 constants (O₂ coefficient 1.9868 < 2,
  O₁ 6.233 < 6.3, Hilbert constant 3π/2): PASS — consistent with our
  records; not re-verified line by line here.
- W1 / TAIL-REWRITE / barrier: NOT REVIEWED (files unavailable) —
  their point 4 stands: the NEXT external round must receive the
  actual md-files.

## Rejected/adjusted: none

Both substantive findings were confirmed; nothing in the review
required rejection. The review's quality is noted for the record: it
declared its scope honestly and did not manufacture verdicts on
unavailable material.

## Consequences

1. Findings A and B are ARTICLE bugs present in v2.4 (and in the
   staged-but-unpublished 2.4.1). Decision needed: repair in 2.4.1
   before Publish (recommended — concept DOI then serves Södergren
   the repaired text) vs record-and-fix-next.
2. The height-axis package is unaffected (neither finding touches
   lem:tail's ‖Ê‖₁ bound, Lemma 4.4, or W1).
3. Erratum consideration for the arXiv submission text if/when
   endorsed: the Step-4 repair belongs in whatever version is
   submitted.
