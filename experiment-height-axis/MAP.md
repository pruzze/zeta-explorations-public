# THE HEIGHT AXIS — final map of the night of 22–23 Aug 2026

**Question (Fredrik, 22 Aug):** Hua–Yang point east (height → 0), we point
north (height → ∞). Is there a way up — i.e., can our floor T ≥ (log q)^{2+ε}
come down toward theirs?

**Answer: yes, half a power, with two verified repairs; and the remaining
walls are now named, each with its price.**

## The verified result of the night

Both repairs passed hostile Fable review (VERDICT-V1.md, VERDICT-V2.md):

1. **Lemma 4.4 restatement (no new mathematics).** In the endgame the
   congruence off-diagonal is ≪ C_b(log q)^{5/2} (CS output), not the
   displayed (log qX)³ ≈ 8(log q)³. Confirmed exponent-exact; empirically the
   object is O(1) (case_iv_numeric.log: W(q) ≈ 2.4 flat over q = 10³..3·10⁶).
2. **Window swap.** The Gevrey-2 ramp is far from optimal:
   - Ingham flat-top (infinite box convolution): D₀ ≍ l(log l)², all source
     hypotheses verified, A7 threshold 10^78 → ~10^40.
   - K-box flat-top (⌈wD₀/e⌉ equal boxes): **D₀ ≍ l — the true optimum,
     two-sided** (matching lower bound D₀ ≥ L/100 from the log-integral
     theorem); A7 → ~10^27; one open audit item (‖φ''‖₁ ≈ √L vs the source's
     O(1) hypothesis — consumer check pending).

**Combined new floor: T ≥ (log q)^{3/2+ε}**, rate O((log q)^{-ε}) + the
unchanged O(1/loglog q). Binding term: the Cauchy–Schwarz step of case (iv).
Work needed to land it in the article: restate the Lemma 4.4 display,
rewrite lem:tail/cor:tail for the new envelope (V2 referee supplied the
j>T repair), recompute A6/A7/A8 and the admissibility table, wire the sharp
case-(iv) Lean lemma into `lemma44_total`, re-run G1/B.6 constants.

## The map

```
T:   1        log q       (log q)^{3/2}      (log q)^{2+ε}        q^{o(1)}
     |          |               |                  |                  |
     |   ZONE D |    ZONE C     |     ZONE B       |     ZONE A       |
     |          |               |                  |   (v2.4 theorem) |
HY (T→0)      WALL 2         WALL 1           tonight's floor      ceiling
```

- **ZONE A → B (done tonight, pending article integration):** the two
  repairs above.
- **WALL 1 at (log q)^{3/2} — the CS wall.** Beating (log X)²(2+log q)^{1/2}
  needs cancellation in Σ_m Λ(m)m^{-1/2} r(m)^{-1/2} — equidistribution of
  m̄ (mod q) with Λ-weights. X ≈ q^{1-o(1)} > q^{3/4} is inside the range of
  bilinear/Fouvry–Michel-type prime Kloosterman technology. Price: heavy
  imports; genuinely new analysis. Prize: Zone C, floor → (log q)^{1+δ}-ish.
- **WALL 2 at T ≍ log q — the linear-D₀ wall (two-sided, referee-proven).**
  For ANY window in this architecture D₀ ≍ L is optimal, and the buffer
  D₀·l against budget Tl forces T ≫ log q. The lower-bound argument
  uses exactly: (1) pointwise suppression at adversarial zero positions,
  (2) the blind strip charge e^{L/2}, (3) the Paley–Wiener window class;
  any sublinear-D₀ construction must evade at least one of ITS premises
  (wording weakened per round-2 external review). Entering Zone D in
  practice means abandoning one — in practice: zero-density deletion of bad
  characters/zeros instead of envelope decay. **That is precisely Hua–Yang's
  §3 mechanism (their shells live at |t| ≤ 1).** A joint object exists here:
  shells at intermediate heights. This is the concrete "meeting point" for
  any future collaboration.
- **Ceiling:** conventional; A5 tolerates log T = o(log q/(loglog q)²).

## Context

- Sono 2021 (conductor-averaged class, Table 3) has floor (log Q)². The
  repaired theorem at fixed prime modulus would sit BELOW the averaged
  class's floor — a clean talking point, phrased carefully (different
  family notion).
- Nothing tonight touches latex/ or the theorem statement; all of it is
  candidate-for-integration with verification protocols recorded. The
  V1/V2 referee reports are preserved in the session transcript; operative
  content in VERDICT-V1.md / VERDICT-V2.md.


---

## MAP REVISION (23 Aug, after Proposition W1 — see VERDICT-W1.md)

Wall 1 has FALLEN. Proposition W1 (hostilely verified): the case-(iv)
Cauchy–Schwarz step improves to S ≤ (8+6√2)(1+o(1)) log q using only
Weil's Kloosterman bound and the Nicolas–Robin divisor bound — two
classical citations, no Fouvry–Michel. Mechanism: product-dyadic
decomposition (empty bottom m·r ≥ q−1; divisor lens to q(log q)^9;
double completion + Weil in the bulk).

REVISED MAP:

```
T:   1        log q                (log q)^{1+ε}              q^{o(1)}
     |          |                       |                        |
     |  ZONE D  |   WALL 2 (linear D₀,  |   VERIFIED THEOREM      | soft
     |  (HY §3  |   Beurling, two-sided |   TERRITORY (pending    | ceiling
     |  shells) |   — VERDICT-V2)       |   integration)          | (A5)
```

- The entire former Zone B + Zone C is now verified theorem territory:
  floor **T ≥ (log q)^{1+ε}**, binding terms the buffer/trace pair at
  exponent 1 (Ingham window suffices; K-box optional sharpening).
- Wall 2 is the LAST wall, two-sided, and the only mechanism beyond it
  is zero-density deletion — the Hua–Yang §3 joint frontier, unchanged
  and now adjacent to our verified territory.
- Constants honesty: the corrected criterion rate ≈ 1.3·10³(log q)^{-ε}
  makes q₀ near the floor large (≈ 77^{1/ε} inflation); the ε-level
  statement is asymptotic, thresholds to be computed at integration.

---

## MAP REVISION 2 (24 Aug, after the J1 resolution — twice verified)

The J1 resolution (VERDICT-ZONE-D, confirmed by an independent hostile
pass) changes not the destination but the road. Case (iv) was being
charged in unnormalized ∬-currency against a count budget — an
a²L² ≈ λ²(log q)² over-charge. In certificate units the class costs
O(1) per character, and its honest constraint is only **T·log q → ∞**.

**What this rewrites:**
- F1 (the case-(iv) budget term) was NEVER a binding floor constraint.
  The inventory's "two independent terms at (log q)²" is wrong: there
  was one, F2, the buffer at D₀ ≍ l².
- Consequently **Proposition W1 is not on the critical path** to the
  floor. It remains a sharp, independently verified result (and its
  elementary half is now kernel-stamped), but the floor is lowered by
  the WINDOW SWAP alone: K-box gives D₀ ≍ l, buffer 4D₀/T ≈ 4l/T, so
  o(1) needs exactly T/log q → ∞.
- **The destination is unchanged: T ≥ (log q)^{1+ε}.** It is now
  reached by one mechanism instead of three, and — since Weil's
  Kloosterman bound is no longer required for it — the whole chain is
  within reach of the Lean arm.
- The article's floor T ≥ (log q)^{2+ε} was likewise always the
  buffer's doing, never case (iv)'s.

**Integration consequences (added to the §A+ queue):** re-audit A8 and
Table 2 in the correct currency (the ε₀ = 0.5 row must be recomputed;
A7 likely binds at every ε₀); rewrite the "slowest-decaying error"
narrative; fix the self-contradiction between tex:1730-1732 (which
states the right comparison) and tex:1972 (which performs the wrong
one); carry the corrected constant 3.6/(TQ), not 13/(TQ).

**Provenance worth recording:** this was found by comparing our
bookkeeping against Hua–Yang's for the same congruence class. Their
decision to publish first is what sent us to look — and it taught us
something about our own manuscript that five internal review rounds
had missed.

---

## MAP NOTE (24 Aug): the wall, cross-examined in a world where RH is true

The function-field experiment (`experiment-function-field/FF-WALL.md`)
put the two-sided linear-D₀ wall in F_q[t], where RH for Dirichlet
L-functions is Weil's theorem and every object is a finite exact
computation. Result: **the wall analogue stands** — and hardens. There
the suppression budget is independent of the bandwidth N, so the only
affordable certificate is the global one; localized certificates are
impossible outright.

Consequences for this map:

- **The wall is a property of the certificate architecture, not
  evidence about zeros.** It stands next door to a proved RH and does
  not touch it.
- **None of the three premises is archimedean.** What is archimedean
  is the number-field wall's *leniency* — the decaying harmonic weight
  1/(1+t²) of the non-compact dual axis is what makes linear D₀
  affordable at all. Our K-box optimum is best read as the
  non-compactness dividend: the most the architecture can ever extract
  from window shape.
- **Hard negative, adopted: stop shopping for windows.** Premise-(3)
  tinkering has an absolute ceiling (the budget theorem is robust to
  the whole window class and to leaving it). No further night shifts
  on window constructions.
- **The two doors are confirmed as the only doors:** cap the strip
  factor (zero-density deletion — the weak, importable form of what
  Weil does maximally) and/or average over configurations (the
  Hua–Yang §3 mechanism). This is exactly what VERDICT-V2's structural
  statement predicted and what the Zone D campaign already targets.

No new import candidate — which is itself the informative outcome.


---

## MAP REVISION 3 (25 Aug) — the telescoped wall, corrected and confirmed by a competitor's floor

Hua–Yang v2 (arXiv:2608.16034v2, 24 Aug) extends their range to
(loglog q)^{1+η}/log q ≤ T ≤ (log q)^A — through the wall, by
abandoning premise (2) via zero-density deletion, exactly as
VERDICT-V2's structural statement predicted. Two corrections and one
confirmation follow.

**CORRECTION — the recon's "sliver" was a window-class artifact.**
ZONE-D-RECON stated that 1 ≪ T ≲ loglog q is closed to this method
class. That figure was computed for windows with O(1)-width ramps,
where the Poisson–Nevanlinna budget is π(2w+1)+3 = O(1) and the
physical buffer must be D₀ ≳ loglog q. Their windows are scaled
Gevrey bumps with ramp width ≍ L; the budget becomes ≍ L, and our own
lower-bound formula D₀ ≥ c′·loglog q/(8π(2w+1)+24) evaluated at
w ≍ L gives **D₀ ≳ loglog q / log q physical** — their floor, to the
exponent. The sliver was an artifact of the fixed-ramp window class,
not of the method class.

**CONFIRMATION — the invariant statement survives, and predicts.** In
normalized units the suppression-times-charge inequality still forces
scaled buffer H ≳ loglog q. That is the true telescoped wall, and
their H ≥ (loglog q)^{1+η} sits just above it. Our obstruction theorem
therefore does not merely describe our own architecture: instantiated
at another team's window class it predicts where THEIR method stops.

**THE RESIDUE IS PREMISE (3), and it is not optimal for them.** Compact
support forces Gevrey order s > 1 (Denjoy–Carleman: no analytic bump
functions), hence decay no better than exp(−c t^{1/s}) and a floor
H ≥ (loglog q)^{s+}; their η and their s = 1+η/2 are locked together by
exactly this. Consequence: **their floor is not optimal within their
own method.** A Beurling/Ingham window with log-integral-finite decay
exp(−ct/(log t)²) — the construction in TAIL-REWRITE §4, whose
elementary half is kernel-stamped in HeightAxis.lean — would push it
toward H ≍ loglog q·(logloglog q)², the telescoped wall's edge.

**The endpoint H ≍ 1 remains genuinely open**, and their §12 says so
in almost our wall's vocabulary.
