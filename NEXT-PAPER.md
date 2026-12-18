# Next paper — the symplectic port (parked idea, 24 Aug 2026)

Parked deliberately, not shelved. This file is the memory: what the
paper would be, why the cell is open, what it costs, and the condition
under which it starts.

## The idea in one paragraph

Run this project's machinery over the SYMPLECTIC family: quadratic
Dirichlet characters χ_d, averaged over fundamental discriminants
|d| ≤ D, instead of over the characters mod a fixed prime q. Prove a
positive proportion of the family's zeros simple and on the critical
line, in a growing window. Different Katz–Sarnak symmetry type
(symplectic, not unitary), so it is a genuinely new theorem rather
than a corollary of the present one.

## Why the cell is open — and why it is open FOR US specifically

The landing survey (`the-landing.md`, 24 Aug, HIGH confidence,
documented zero-hit queries) found: **no on-line window proportion
exists for the quadratic family at ANY height** — not microscopic
(all low-lying "on-line" statements assume GRH), not mesoscopic, not
polylog, not t-aspect. A first result in any growing window would be
first-in-family.

The cell is empty for a structural reason: there is no unconditional
asymptotic large sieve for quadratic characters (Conrey–Rodgers need
Lindelöf and reach length < 2), and every other route to such a
theorem goes through the ALS.

**[CORRECTED 25 Aug — the hopeful reading was wrong.]** This file
originally recorded that our machine sidesteps the ALS because its
prime side is orthogonality plus congruence counting. The prime-side
feasibility study (`symplectic/PRIME-SIDE.md`) refutes that:
**the machine does NOT avoid the wall.** Paper 1's escape was the
group structure of the fixed-modulus family — a unitary-specific
accident, not a property of the certificate architecture. Because real
characters carry χ_d(mn), the effective modulus is X², so Paper 1's
decisive X < q/2 corresponds here to λ < 1/2; and the certificate only
turns positive at λ > 3 − √6 ≈ 0.5505. In the gap, ALS-grade input for
real characters is required, and Heath-Brown's ε-loss is rigorously
fatal at polylog budget.

What survives is smaller but real (see PRIME-SIDE §5-6): an
**assemblable unconditional fallback** — ≥ 5/12 − ε distinct zeros at
λ = 1/2 − ε, which would be the first window statement of ANY kind in
the number-field symplectic family — plus a λ ↦ H(λ) conversion table
that turns partial bilinear progress into partial theorems, and a
coherent GRH-conditional route to the full 2/3.

## What transfers, and what must be built

Transfers nearly verbatim: the Weil explicit formula, the Gabor
compression, the rank–trace + inertia certificate, the window theory
(including the K-box/Ingham work and the two-sided D₀ wall), the tail
machinery, the Lean arm.

Must be built — the one new module:
- Poisson/Jutila character sums over d, replacing orthogonality mod q
  as the prime-side engine.
- Lemma 4.4's four-case anatomy redone under quadratic reciprocity
  (the congruence classes are different objects there).
- A referee WILL ask "what replaces the ALS". That answer belongs in
  the introduction, not in an appendix.

## Framing discipline (learned from this paper's own review rounds)

Cite the unitary precedent (CIS, Sono, and this project) as the
occupied neighbour, and frame novelty as "the symplectic analogue" —
never as "first at polylog height", which would be true but reads as
record-claiming and invites the wrong fight.

## Cost estimate

Unknown until scoped; the honest range is weeks, not days, dominated
entirely by the new module. A single scoping night would settle it:
does Poisson/Jutila bear where orthogonality sat, and what happens to
the four congruence cases under quadratic reciprocity? That night
binds nothing and converts the estimate from a guess into a number.

## THE START CONDITION (the important part)

**Do not start before Paper 1 has landed** — meaning on arXiv and with
at least one human expert reading behind it.

The reason is not caution for its own sake: paper 2 would stand on
paper 1's foundation. If a structural problem exists in the
certificate layer, paper 2 inherits it exactly. Building the second
house before the first is inspected is the specific mistake that makes
AI-assisted research easy to dismiss — and we would deserve the
dismissal.

Current blockers on paper 1: arXiv endorsement outstanding;
Södergren's reading pending; the height-axis integration frozen; the
J1 currency finding means A8 and Table 2 must be recomputed.

## Cheaper items that do NOT wait for paper 1

From `the-landing.md` §3 and `experiment-height-axis/RH-LANDSCAPE.md`:
- The function-field note: Katz–Sarnak ⟹ 100% simple as q → ∞ —
  one paragraph, unwritten, citable, zero risk.
- K-box export to explicit zero-free regions — tests whether the
  window discovery has value outside our own paper.
- Riemann–von Mangoldt in Lean — the keystone every future
  formalization must import, ours included.

## Pointers

`the-landing.md` (§1f the symplectic evidence, §3 the ranked verdict,
§4 the ceiling), `experiment-height-axis/RH-LANDSCAPE.md` entry 1
(corrected 24 Aug), `experiment-height-axis/MAP.md` (the wall and what
the function-field experiment settled about it).
