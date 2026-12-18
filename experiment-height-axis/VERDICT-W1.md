# Verdict W1 — hostile review of the Wall-1 memo (23 Aug)

Reviewer: fresh Fable agent; files: WALL1-EXPLORATION.md, tex case-(iv)
proof, VERDICT-V1/INVENTORY, the memo's numerics; no web — imports
checked against the reviewer's own knowledge. Stance REFUTE. Full report
in the session transcript; independent referee script committed as
`w1_referee_check.py` (all figures reproducible; numerics extended to
q = 10⁷ and adversarial X ∈ {√q, q^{3/4}, 0.45q, q/2−1}).

| claim | verdict |
|---|---|
| **Proposition W1**: S = Σ Λ(m)m^{-1/2}r(m)^{-1/2} ≤ 17(1+o(1)) log q, uniform in 2 ≤ X < q/2 | **CONFIRMED** — every step re-derived from scratch; sharper true constant **8+6√2 ≈ 16.49**; strengthenable to the absolute form S ≤ 17 log 2X for q ≥ q₀ |
| (a) empty bottom m·r ≥ q−1 | CONFIRMED, sharp (minus class attains q−1 at m = 2) |
| (b) divisor lens (injection into divisors of kq±1, Nicolas–Robin) | CONFIRMED; exponent arithmetic spelled out at L = 250: 112 vs margin 125 |
| (c) bulk double completion | CONFIRMED — same sums arise independently; degenerate h′ = 0 (Ramanujan-type) and h = 0 (main term) handled; both harmonic logs genuine; Weil applies (q prime, q ∤ a); error constant improvable 80 → 39.4 |
| (d) constant 17 | CONFIRMED with slack (16.49 provable) |
| (e) consequence EXPONENTS (F1′ → T ≫ log q; floor (log q)^{1+ε}) | **CONFIRMED contingent on integration** — and the contingency is WEAKER than the memo said: the V2-verified Ingham window alone gives buffer 4D₀/T = O((loglog q)²(log q)^{-ε}) at T = (log q)^{1+ε}; the K-box only sharpens loglog refinements |
| (e′) consequence CONSTANTS | **REFUTED** — the memo dropped the same-sign per-pair weight 4πb ≈ 12.6 (tex:1871) and ⟨N⟩ = Tl/2π: off-diagonal ≈ 4πb·16.5 ≈ **210(log q)²**, criterion rate ≈ 8π²b·16.5 ≈ **1.3·10³(log q)^{-ε}** (possibly ×2 pending the pair-count convention of VERDICT-V1) |
| (f) uniformity in X < q/2 | CONFIRMED (X only via √(X/q) and log 2X) |
| (g) numerics | CONFIRMED — all twelve table cells reproduced; S flat ≈ 5.34 at q = 10⁷ |

Other referee findings: cite Weil/IK (or Stepanov–Bombieri), NOT
Estermann, for the prime-modulus Kloosterman bound (Estermann 1961 is
prime-power, citing Weil for primes); the honest q₀ has three
components and the CORRECTED criterion rate now dominates (≈ 77^{1/ε}
inflation over the memo's figures — must be computed exactly before any
admissibility-table entry); A5/emptiness at T = (log q)^{1+ε} is EASIER
than at the printed threshold ((1+ε)(loglog q)² < log q); F3 (4l/T)
becomes co-binding at the same exponent, harmless; "factor 8 of room"
in the numerics is q ≤ 10⁶-specific (0.30 at 10⁷ — main-term dominance,
not a Weil health metric); Lean arm should keep the CS floor as the
certified statement (Weil not in Mathlib).

The memo's own 8-item integration edit list is recorded in the report;
the errata block appended to WALL1-EXPLORATION.md implements the
statement-level items, dated.

**NET STATE OF THE HEIGHT AXIS (both walls now adjudicated):**
- Wall 1 (CS at (log q)^{3/2}): **FALLEN** — Prop W1, price two classical
  citations (Weil, Nicolas–Robin).
- New verified floor, pending integration: **T ≥ (log q)^{1+ε}**, binding
  terms now the buffer/trace pair at exponent 1.
- Wall 2 (linear D₀, Beurling budget): STANDS, two-sided (VERDICT-V2).
  Below T ≍ log q: zero-density deletion territory — the Hua–Yang joint
  frontier, unchanged.
