# Critical assessment of "Jämförelse: Alpöge-Furman vs Prüzelius" (v1.7 comparison)

**Document:** `external-review/jamforelse_alpoge_furman_pruzelius_v1_7.pdf`
(md5 35aaf1a0…), received 2026-08-17 19:32.
**Assessed:** 2026-08-17, against the published AF PDF (md5 4713f663…),
the current manuscript (v2.2-draft, Aug 17), and our own confirmed
findings in af-review.md / af-review-verification.md. Per standing
policy, every checkable claim was verified against the sources, not
taken on the reviewer's word.

## Verdict in one line

Strategically correct, factually mostly accurate — and **operationally
obsolete on arrival**: it reviews Version 1.7-draft (Aug 16), and every
one of its six action items was already executed in v2.0–v2.2 before
the document reached us.

## 1. The staleness problem

The document's own "Filnotering" admits it never received a newer
manuscript than v1.7 (`c3b2c5b9-….pdf`, Aug 16) and asks for a re-upload
if one exists. One does: v2.2-draft (Aug 17, 48 pp). Consequences —
each item checked against the current tex today:

| Its recommendation | Status in v2.2 |
| --- | --- |
| "Rebasa G1–G3 på 17-augusti-versionen av AF" | Done — AF26 is the primary citation at 28 sites, with the v1↔published renumbering mapped. |
| "Stäng G2 först: definiera b, härled ratio-/product-vikterna lokalt" | G2 closed Aug 17 (g2-weight-import.md); derivation recorded in §7. |
| "Stäng G3: diagonalen i egen notation, m(λ)=1/λ+λ/3" | G3 closed Aug 17 (g3-diagonal-import.md). |
| "G1: ersätt 'log-factors' med exakta förluster från Prop 5.2" | G1 closed Aug 17 via the blind two-solver protocol; exact proof-level bounds recorded (VERIFICATION-OF-RECORD.md). |
| "Rätta diagonal-koefficient-buggen (φ(q)/(q−2))" | Fixed everywhere; tex now states [φ(q)−1]/(q−2) = 1 exactly for prime q (verified at lines 1268, 1331, 1373, 1386, 1908). |
| "Ta bort språket om en Lemma 4.4↔R5-tvånodscykel" | Done — the tex explicitly retires the two-node-cycle description and records the graph as acyclic with the one-directional chain source-(5.10) → (R5) → Lemma 4.4. |

It also quotes the old title ("…a draft with declared gaps") — the
subtitle was dropped at v2.0 when the last gap closed.

## 2. What it gets right (independently verified)

- **b := (1/L)∫φ⁴, w := 1, ∫Φ² = 2πbL** — all three checked verbatim
  against the published AF PDF today (§5.1). Its description of the
  ratio-frequency weight min(T, 2/|log(m/n)|) and product-frequency
  weight 2/log(mn) matches the paper.
- **The strategic picture** — disjoint asymptotic cells (fixed-χ/high-T
  vs family/conductor-aspect/polylog-T), Theorem B giving no uniformity
  as q → ∞ at T ≍ (log q)^{2+ε}, the family prime side (orthogonality,
  four congruence classes, the X < q/2 endgame, Lemma-F decoupling)
  being genuinely new — coincides point for point with our own
  scoop-assessment.md, reached independently. That convergence is the
  document's real value: an external reviewer given only v1.7 and the
  published AF derived the same non-redundancy verdict and the same
  to-do list we had already executed.

## 3. Where it should NOT be followed

- **It treats the published AF as a "mänskligt verifierad bas" /
  "canonical source" without qualification.** Our adversarially
  confirmed review (af-review.md, all four findings CONFIRMED in
  af-review-verification.md) shows the *printed* Prop 5.2 states an
  error term O_χ(N log L/L²) that its own proof and its own Lean
  (`lem_ends`) do not deliver — the true form is O_χ(N log L/L).
  Anyone following the document's advice by porting Prop 5.2 at
  statement level would import an unproved bound. (The document
  happens to quote the proof-level losses L³B̄² log L and
  L³B̄²ℓ log L, which are the correct ones — but nothing in it warns
  that statement and proof disagree.) Our G1 closure already uses the
  proof-level quantities, so no change is needed on our side; the
  lesson is to keep citing AF at proof/Lean level, never at
  statement level, for Prop 5.2 and the Prop 5.5 cross term.
- **"Författarna säger verifierat och Lean-formaliserat" as a status
  label** elides the actual boundary: the kernel checks cover Theorems
  A and B and the itemized supporting declarations, not the prose;
  four prose-level errata exist (three of which their Lean itself
  corrects).

## 4. Action taken

None on the manuscript — the document contains no recommendation that
is both correct and not already implemented. Archived in
external-review/; this note records the assessment. The one durable
takeaway (cite AF's Prop 5.2 / Prop 5.5 at proof level, not statement
level) was already our practice and is now stated explicitly here.
