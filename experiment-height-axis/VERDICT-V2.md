# Verdict V2 — hostile Fable review of the window swap + wall (night 22–23 Aug)

Reviewer: fresh Fable agent, hermetic brief (BRIEF-V2.md), stance REFUTE;
reviewer's convention-model validated by reproducing the article's exact A7
roots (10^169.45, 10^77.14) to two decimals. Full report in the session
transcript; operative content:

| claim | verdict |
|---|---|
| P1 (tail proof ports) | **PLAUSIBLE-BUT-GAP** — substance survives; the "explicit integrals" have no closed form (replace by monotonicity: φ_env increasing since sup 2wt/((2+wt)log(2+wt)) ≈ 0.747 < 1), and the j>T split FAILS as written at small ε₀ (√j ≥ (2/c_I)log²(2+j) first holds at j ≈ 10⁶ > T at the ε₀ = 0.5 root); referee supplied the repair (split the envelope in half multiplicatively; converges, dominated by j ≤ 2000). Proof must be rewritten, no new mathematics. |
| P2 (D₀ = C·l(log l)²) | **CONFIRMED with corrected constant** — C from an implicit equation, not the naive asymptote (4loglog l/log l ≈ 1.26 at l ≈ 200 is not small); pointwise the Ingham D₀ beats Gevrey l² only for l ≳ 400–950. |
| P3 (A6/A7 improve) | **CONFIRMED** — c_I = 2c₀/e = 0.3897 (c₀ = 0.5297), C_I = 2e; A7 root at ε₀ = 2: 10^77.14 → **10^40.37** (like-for-like), → 10^25.99 with corrected shell bookkeeping. The 10^78 was C_ϱ² = 6.56·10⁸ all along. |
| P4 (no other consumer) | **CONFIRMED with caveat** — no consumer of the e^{-c√(wr)} *form* in the quoted text; but A8's off-diagonal pins T ≳ (log q)² regardless of window (= the V1 referee's mirror finding; the two repairs are complementary, as the night plan architected). |
| WALL (T ≫ l·loglog) | **REFUTED — in our favor.** Premises true (Cartwright/Levinson–Poisson; e^{-r/log r} inadmissible), inference false: the log-integral theorem constrains a FIXED decay shape, but the window is already q-dependent. A K-box convolutor (K = ⌈wD₀/e⌉ equal boxes) spends the Poisson budget concentrated: suppression E(D₀) = wD₀/e, LINEAR. Matching lower bound from the same theorem for the article's window class: D₀ ≥ L/(8π(2w+1)+24) ≈ L/100. **True wall: D₀ ≍ L, two-sided.** With K-box: D₀ ≈ 1.0·l at ε₀ = 2 (numerically ≈ 59 at its A7 root vs Gevrey's 7950), A7 root ~10^27. |

Referee's structural statement (keep verbatim in spirit): the wall D₀ ≍ cL
depends on exactly three features of the tail proof — (1) pointwise
suppression at every distance (Step 4 admits adversarial zero positions),
(2) the full strip charge e^{L/2} (Step 2 admits |y| ≤ 1/2 blind),
(3) the Paley–Wiener class (compact support, plateau, 0 ≤ φ ≤ 1). Going
below D₀ ≍ L requires abandoning one: averaging over zero configurations,
zero-free-region input capping the strip factor, or leaving the PW class —
i.e. zero-density deletion, the Hua–Yang §3 mechanism.

Main-session addendum (whole-article scan, WHOLE-ARTICLE-SCAN.md): the
source's §7.1 hypothesis list includes ‖φ''‖₁ ≪ 1. The K-box has
‖φ''‖₁ ≈ 2.8√K/w ≈ √L — NOT O(1); every consumer of ‖φ''‖₁/‖(φ²)''‖₁ in
the imported §§4–5 machinery must be checked before the K-box is adopted.
The Ingham infinite-product window HAS ‖φ''‖₁ = O(1/w) = O(1) and passes
the whole list (log-concave ⟹ unimodal; C^∞). Safe/aggressive menu:
- SAFE (Ingham): D₀ ≍ l(log l)², floor contribution T ≫ l(log l)², A7 ~10^40.
- AGGRESSIVE (K-box): D₀ ≍ l, floor contribution T ≫ log q, A7 ~10^27,
  pending the ‖φ''‖₁ consumer audit.
Either way B1' (T ≫ (log q)^{3/2}) dominates the combined floor.


## Addendum (23 Aug, after round-2 external review): the lower-bound derivation, written out

Round 2 correctly noted this file stated the lower constant
D₀ ≥ L/(8π(2w+1)+24) without its derivation (which lived in the V2
session report only). Reproduced here, verbatim in content from the V2
referee's construction; flagged for independent audit in the next
external round:

For any window in the article's class (0 ≤ φ ≤ 1, even, **φ ≡ 1 on the
plateau**, supp ⊆ [−L/2, L/2], monotone ramps of width ≤ 2w per edge;
L ≥ 8w AND L ≥ 4, the latter A3's own row — both cited because L ≥ 8w
alone does not force L − 4w ≥ log 2):
- TV(φ) = 2 (up once to height exactly 1, down once), so, by Stieltjes
  integration by parts, |φ̂(t)| ≤ TV(φ)/|t| = 2/|t| on ℝ \ {0}.
- φ̂(i) = ∫φ(u)e^{u}du ≥ ∫_{−(L/2−2w)}^{L/2−2w} e^{u}du
  = e^{L/2−2w}(1 − e^{−(L−4w)}) ≥ e^{L/2−2w}/2, the last step by
  L − 4w ≥ log 2 (from L ≥ 4, w ≤ L/8).
- φ̂ is entire of exponential type ≤ L/2 (Paley–Wiener), bounded on ℝ,
  hence of Cartwright class; by Krein's theorem it has bounded type in
  the upper half-plane, and the Poisson–Nevanlinna representation there
  (Boas, *Entire Functions* §6.5; Koosis, *The Logarithmic Integral* I)
  at z = i gives log|φ̂(i)| = σ + (1/π)∫log|φ̂(t)|/(1+t²)dt + log|B(i)|
  with mean type σ ≤ L/2 and Blaschke factor log|B(i)| ≤ 0 — zeros of
  φ̂ in the upper half-plane only HELP the direction. Hence
  ∫ log|φ̂(t)|/(1+t²) dt ≥ π(log φ̂(i) − L/2) ≥ −π(2w + log 2), and the
  NEGATIVE part obeys
  ∫ (−log|φ̂(t)|)⁺/(1+t²) dt ≤ π(2w + log 2) + ∫log⁺(2/|t|)/(1+t²)dt
  ≤ π(2w + log 2) + 3.16 ≤ π(2w+1) + 3
  — the log⁺-integral is 3.152… (computed; the earlier "≤ 3" was
  false), and the absorption into π(2w+1)+3 holds with slack
  π(1 − log 2) − 0.16 ≈ 0.80.
- Suppression |φ̂| ≤ e^{−L/4} on [D₀, 2D₀] holds on ±[D₀, 2D₀] by
  evenness (φ real even ⟹ φ̂ real even), and the TWO-SIDED cost is
  2·(L/4)∫_{D₀}^{2D₀} dt/(1+t²) ≥ 2·(L/4)·(1/2)(1/D₀ − 1/(2D₀))
  = L/(8D₀), using 1/(1+t²) ≥ 1/(2t²) for |t| ≥ 1 (needs D₀ ≥ 1).
  (The earlier ONE-sided display was false — arctan 2D − arctan D
  < 1/(2D) for every D ≥ 1; the evenness repair restores the constant
  exactly. Both corrections: final pre-deposit audit, 23 Aug.)
- Hence L/(8D₀) ≤ π(2w+1) + 3, i.e. **D₀ ≥ L/(8π(2w+1)+24)** — at
  w = 1 the denominator is 24π + 24 ≈ 99.4, the main table's "≈ L/100".

The audit also confirmed the suppression LEVEL e^{−L/4} is the right
necessary demand (matches (S) against the strip charge e^{L/2}, up to
a harmless relabeling D₀ → 2D₀).

WORDING WEAKENED per round 2: the three structural premises (pointwise
suppression at every distance; the blind strip charge e^{L/2}; the
Paley–Wiener window class) are the three levers THIS lower-bound
argument uses; any sublinear-D₀ construction must evade at least one
premise OF THIS ARGUMENT. Whether they form a minimal set for every
possible argument is a stronger claim than the evidence supports, and
is no longer asserted.
