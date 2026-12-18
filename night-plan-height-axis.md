# NIGHT PLAN 22–23 Aug 2026 — The height axis: is there a way up?

**Origin.** Fredrik, 22 Aug: "Om deras pekar öster och vårt norr, så kanske vi
kan se om vi har en väg uppåt?" Not fluffy — the two papers are the same
machine evaluated at two ends of one axis, and nobody has mapped the axis.

**Decision this unblocks.** How to answer Xiufan Yang. A letter that says
"your (7.9) removes a term that costs us a power of log q" is a different
letter from "let's stay in touch". Tomorrow's mail decision waits on tonight's
result. Do not draft the letter tonight.

---

## The geometry, stated exactly

| | window | height | status |
|---|---|---|---|
| Hua–Yang | `T = (log q)^{-α}`, `0 < α < 1` fixed | `→ 0`, always `< 1` | proved |
| **gap** | `T ≍ 1` … `(log q)^{2+ε}` | `O(1)` → `(log q)²` | **unoccupied** |
| this article | `(log q)^{2+ε} ≤ T ≤ (log q)^A` | `→ ∞` | proved |
| **above** | `T > (log q)^A` | | why is there a ceiling? |

Their α = 1 endpoint discussion (§12) looks only *downward*. Our floor has
never been interrogated from below. The gap spans everything from constant
height to `(log q)²`.

## What is already known about our floor (found 22 Aug, ~20 min, unverified)

The article is explicit that the floor is **not structural in the counting
bound**:

> "The counting bound itself — the three-term ≪-display — is proved uniformly
> in T ≥ 1 at fixed λ < 1: no case uses a lower bound on T … What needs the
> window is the passage from that bound to o(Tl), and it needs exactly the
> displayed T ≥ (log q)^{2+ε}."  — `latex/family-theorem.tex`:1756–1763

With `l := log(qT/2π) ≍ log q`, the budget is `Tl ≍ T log q`. Two independent
sites both force `T ≫ (log q)²`:

- **B1 — the standalone `(log qX)³` term.** `log qX → 2 log q`, so the term is
  `≈ 8(log q)³`; `o(Tl)` demands `T ≫ (log q)²`. Carried by Lemma 4.4 case
  (iv) in the endgame `X < q/2`, where cases (i)–(iii) are empty. (tex:1742–1752)
- **B2 — the Gevrey window margin `D₀ ≍ l² ≍ (log q)²`,** which needs
  `D₀/T → 0`. (tex:1276) Independent of B1: repairing B1 alone leaves the
  floor where it is.

**Two candidate imports from Hua–Yang, both flagged in our own assessment as
things they do better** (`hua-yang-assessment.md` §5, items 4 and the §2 note):

- **against B1** — their (7.9)/(7.10): for `mn ≡ ±1 (mod q)` with `X < q`,
  `mn ≥ q+1` gives a phase bound `≪ Q^{-1}`, then inversion-is-a-partial-
  permutation + Cauchy–Schwarz gives `≪ L²`. Our assessment records: *"(7.9)
  is height-independent — the ease comes from X<q and normalization, not from
  the window being short."* If it ports, `(log q)³ → (log q)²` and B1's demand
  falls to `T ≫ log q`.
- **against B2** — their §9 Lemma 9.1: exterior zeros removed **in trace norm**
  via Fourier decay of `φ̂` at complex arguments, with the "false finite-grid
  equality" and naive-polarization traps named and dodged. A tail treatment
  that may not need an `l²` margin at all.

If both port, the floor moves toward `(log q)^{1+ε}`. That is one full power of
log q, and it is a joint result by construction.

**Treat all of the above as a candidate.** It was derived fast, by me, tonight.
Standing rule: agent mathematics is a candidate until it survives hostile Fable
verification, and nothing enters the article before that.

---

## Tonight's work

### Phase 0 — Complete T-dependency inventory  (blocking; everything else is worthless without it)

Every site in the argument that uses a lower bound on `T`, or whose error term
is measured against a `T`-dependent budget. For each: the site, the term, the
power of `log q` it forces, and whether the dependence is structural or
bookkeeping. Also: **what sets the upper limit `(log q)^A`?**

Two blockers found in twenty minutes of grepping. The inventory decides whether
there are two or twelve — and if there is a third that is genuinely structural,
the night ends early with a clean negative and that is a good outcome.

Deliverable: a table in `height-axis-inventory.md`. Sources: the article, the
boundary audit, `gevrey-family.md`, Appendix B.

### Phase 1 — Port assessment, per blocker

For each blocker the inventory confirms, and only those: does a Hua–Yang
component relieve it at **growing** height? The two candidates above are
starting points, not the answer. The normalization is the trap: their bounds
are family-level with an explicit `q` factor and `L = λQ` fixed, ours are
measured against `Tl`; a bound that is "height-independent" in their
normalization need not be in ours. Any port must be re-derived in our
normalization from their stated hypotheses, not transcribed.

### Phase 2 — Hostile verification of survivors

House protocol: a self-contained BRIEF in the style of `experiment-5.4/BRIEF.md`
— every hypothesis quoted verbatim, hermetic, "if a symbol is not defined here,
say so rather than guessing". Fable, adversarial framing, instructed to refute.
A port that survives is a candidate; a port that fails is recorded with the
reason.

### Phase 3 — The map, either way

The deliverable is the **admissible height axis with every boundary explained
by a named term** — which boundaries are structural and which are artifacts of
our bookkeeping. This is worth writing down whether or not the floor moves:

- floor moves → a stronger theorem, and a concrete joint object with Hua–Yang
- floor is structural → a boundary result, and an honest, specific letter
  ("here is exactly why the axis has a wall at `(log q)²`")

Explicitly **out of scope tonight**: closing the gap down to `T ≍ 1`. Their
denominator layer (Hiary–Zhao argument bounds, zero-density shells) is a
`|t| ≤ 1` construction with no meaning at growing height; that is a separate
campaign. Characterize the obstruction, do not attempt it.

## Standing constraints

- Nothing enters `latex/` tonight. Findings land in markdown; article changes
  are a separate, awake decision.
- Fable for the mathematics and the verification (frontier math + hostile
  review); Opus for inventory and file work.
- WORKLOG entry at the end, `date` run before the heading.
- If the answer is "no way up", say so plainly and stop. A clean negative
  before 03:00 beats a hedged maybe at 06:00.
