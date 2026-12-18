# Verdict — hostile review of TAIL-REWRITE v1, and the v2 revision (23 Aug)

Reviewer: fresh Fable agent; permitted files: TAIL-REWRITE.md (v1),
tex:1125–1400, envelope_constants.py. Stance REFUTE. Full report in the
session transcript. Operative content:

| section | verdict (v1) |
|---|---|
| §2 lemma | PLAUSIBLE-BUT-GAP — displayed inequality TRUE, proof sound; statement malformed (dangling A6′/Φ), Step-3 constant wrong ((2+πC_dbl) does not follow; correct one-sided constant (1+πC_dbl)), silent L-for-2/L weakening, A3 unstated |
| §3 corollary | **REFUTED** — far block carried ONE factor e^{−Φ} where suppression needs TWO: under the stated hypotheses X^{1/2}G(T)^{1/2} ≤ C_col^{1/2}e^{(λl/16)(4−ε₀)} — GROWS for every ε₀ < 4. Fix = (A6″) Φ(T) ≥ 2Φ(D₀), the abstraction of the tex's own √(wT) ≥ 2√(wD₀); also C_col dropped from the constant; Gevrey (E4) FAILS (C_col = ∞) so v1's "subsumes cor:tail / D₀-prefactor was an artifact" claims were wrong |
| §4 Ingham | PLAUSIBLE-BUT-GAP — counting certificate CONFIRMED by independent derivation; C_E = 2e double-count; C_col grid-sampled not proven; ‖φ''‖₁ = 3.8/w unproven (provable: 4.56/w); log-concavity closure needs its citation (Prékopa + Borell) |
| §5 K-box | PLAUSIBLE-BUT-GAP — K-arithmetic, (S), (E4)-exactness (C_col ≤ 1) CONFIRMED; "(E3) constants ≤ 10" FALSE (they are ≈ 4√K, grow like √l); (E2) range must be D ≥ D₀; T-floor line must derive from corrected §3 (survives: T ≥ e·D₀) |

**v2 (same file, this directory) applies the full 7-item edit list**,
including: (A6″) added and verified per instantiation; constants
C_col + C_col^{1/2}(C₄+C₅) restored; honest scope note (Gevrey keeps the
article's cor:tail; §3 serves the new windows); one-sided Step 3;
C_E = 1 single accounting; proven (E4) for Ingham (dyadic, C_col ≤ 10 at
D_col = 500); provable ‖φ''‖₁ ≤ 4.56/w; honest K-box (E3) scaling
C₄ ≈ 4√K log 5K; every V2-sourced numeral marked [V2-pending]. Delta
re-verification of v2: pending (same referee, continued).

Net effect on the night's map: UNCHANGED — the K-box still delivers
linear D₀ with tail-side demand T ≥ e·D₀ ≍ l, and the theorem floor
stays (log q)^{3/2+ε} set by case (iv). What changed is the proof's
hypothesis set ((A6″) now explicit) and every constant's provenance.

## Delta round (same referee, 23 Aug)

Items 1–3, 6, 7: IMPLEMENTED and verified (the dyadic C_col ≤ 10 proof
and the geometric-block inequality independently re-derived and
confirmed). Remaining defects, ALL applied in v2.1: (a) (A6″) factor
2.2 → 2.4 (referee solved κ* ≈ 2.33 on the operative range); (b) the
ψ-ratio crosses 3/2 at D ≈ 80, not 65 (turn-on ≈ 115 makes the range
below trivial); (c) A3 "contradiction" resolved: the tex defines
a := L^{-1}∫φ² (tex:220) with requirement a ≥ 1/2 (tex:377) — the
1−2w/L bound is the tex window's arithmetic, 1−4w/L is ours, L ≥ 8w is
our sufficient A3; (d) §5 garbled lines cleaned, e·D₀ ≈ 2.7·D₀;
(e) §5's ungating now carries [AUDIT-pending] until PHIPP-AUDIT itself
passes hostile verification. Final state: §2 CONFIRMED; §3 CONFIRMED
conditional on per-instantiation (A6″), which both instantiations now
satisfy as printed; §4/§5 mathematics verified, gated only on
[V2-pending]/[AUDIT-pending] numerals that no proof uses.
