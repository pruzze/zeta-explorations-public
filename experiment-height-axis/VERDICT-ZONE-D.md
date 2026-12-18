# Verdict — hostile review of ZONE-D-RECON, and the J1 resolution (24 Aug)

Reviewer: fresh Fable agent, REFUTE stance, external sources fetched
directly (Hiary–Zhao arXiv:2512.14907 full PDF; BMOR Math. Comp. 90
(2021)). Full report in the session transcript.

| claim | verdict |
|---|---|
| Counting survives Zone D (rel. err 1.43/T, constant threshold) | **CONFIRMED** — BMOR verified at source; nit: 0.455Q is the conjugate-PAIR error, per character 0.227Q |
| O1: the printed trace error l/T is lossy; chain gives absolute O(l), relative O(1/T) | **CONFIRMED** — re-derived independently; one-display rewrite |
| HZ deletion covers Zone D; flat δ₀ = 48 log Q/Q; \|B_q\| ≪ qQ^{-5} | **CONFIRMED** — HZ Theorem 2 quoted verbatim from the paper, every arithmetic step re-checked; relative cost is Q^{-5}, BETTER than the memo claimed. Caveats: HZ's q₀(κ) is explicitly not computed; the memo's θ=1/2 threshold is exp(10^13), not exp(10^9) |
| Width floor δ ≍ loglog q/log q structural short of quasi-GRH | **PLAUSIBLE-BUT-GAP** — correct for every estimate of the known shape; a survey induction, not a theorem. Keep the hedge |
| Wall telescopes to D₀ ≳ loglog q | **CONFIRMED** at order level; referee's re-run gives a STRONGER constant (/25 vs /100). O3 audit still required |
| **J1: the (log q)² discrepancy** | **RESOLVED — ARTIFACT, direction (R-a)** |

## The J1 resolution (referee-derived; CANDIDATE until independently verified)

**Mechanism:** the article's case-(iv) figure lives in the ∬-currency of
the unnormalized second-moment object M, while its budget o(Tl) lives in
the count currency of avg N. The conversion between them is division by
a²L² ≈ λ²Q² — and that division was never applied at the budget
comparison.

Referee's chain: (1) the Poisson–Gabor kernel identity is exact
(compact support kills every k ≠ 0 term), so avg‖Ĝ‖_F² = avg M/(a²L²);
(2) **the diagonal witness** — lem:diag's display IS the diagonal of M,
and only after dividing by a²L² does it become (λ/3)·avg N, so the
certificate's currency is definitionally M/(a²L²) (were the weights
count-currency, the diagonal would exceed its own main term by Q²);
(3) case (iv) in M-currency is ≤ 2bλ/π·L² (CS route) or ≈ 10.5Q² (W1
route); (4) dividing by a²L² gives **≈ 0.6 per character, absolute**,
i.e. rate ≈ 13/(TQ) — nonbinding whenever TQ → ∞. This is identical in
form and order to Hua–Yang's verified O(1)-per-character verdict: the
two hostile-verified bookkeepings AGREE once the Gram normalization is
applied. (R-b) refuted by the same witness. Empirical corroboration:
case_iv_numeric.py measures exactly the M-currency object and finds it
flat ≈ 2.35.

**Collateral consequences, all in the SAFE direction (every printed
bound stays true — charging an M-figure against a count budget only
over-charges), but they rewrite the map:**
- A8's rate 16π(log q)^{-ε₀}, the "slowest-decaying error" narrative,
  and VERDICT-W1's criterion rate 1.3·10³·Q/T are a²L² over-charges;
  the true case-(iv) rate at the printed regime is ≈ (log q)^{-2-ε₀}.
- The prime-side floor T ≫ log q claimed in the recon does not exist:
  the case-(iv) constraint is only TQ → ∞.
- **The article's floor T ≥ (log q)^{2+ε} was never forced by case (iv)**
  — the binding terms are the buffer/trace pair, which is exactly what
  VERDICT-W1 independently observed when it found B1 stranded by 4D₀/T.

## Rewritten feasibility statement (replaces the memo's)

"With J1 resolved as a normalization artifact — the reciprocal class
costs O(1) per character in certificate units, exactly as in Hua–Yang,
so the prime side imposes no floor in Zone D — a shells-at-intermediate-
heights theorem at the full constant 2/3 for every fixed θ ∈ (0,1),
indeed for all T with T/(loglog q)² → ∞, is assemblable from verified
technology plus two unwritten proofs (the two-zone tail lemma O2 and the
deletion-compatible assembly J2) and one pending audit (O3); its
thresholds are finite but inherit a non-computed q₀(κ) from Hiary–Zhao
and, at small θ, sizes of order exp(10^13); the J1 resolution itself is
candidate mathematics until independently hostile-verified."

## Standing status

The J1 resolution is REFEREE-PRODUCED CANDIDATE MATHEMATICS. Per house
rule it does not enter the article, the map, or the collaboration
channel until it survives an independent hostile pass. What it rests on:
one exact identity (compact support, checkable in ten lines), the
repository's own G2 derivation, one decisive internal-consistency
witness, and one numerical confirmation.

---

## Independent hostile pass on the J1 resolution (24 Aug): **CONFIRMED**

Second referee, fresh, sole assignment: break the resolution. Could
not. Per step: (1) CONFIRMED-WITH-CORRECTION, (2) CONFIRMED
[decisive], (3) CONFIRMED, (4) CONFIRMED at order, constant wrong.

**The diagonal witness held under maximal pressure — three independent
anchors, all from primary sources:**

1. *One expansion produces both objects.* `g2-weight-import.md` §2's
   exact expansion of M has m = n terms equal to
   (T/π)Σ Λ(n)²/n·g(log n) — verbatim the display of lem:diag
   (tex:1629-1631). Diagonal and pair weights live in the same
   unnormalized ∬-currency; no escape.
2. *The size arithmetic.* (T/π)∫₀^L u·g(u)du = TL³/6π against the
   certificate's (λ/3)·avg N = λTl/6π: the ratio is exactly
   L² = λ²l². The article's own bridge is the phrase at tex:1632 —
   the display "which **after normalization** is the moment functional
   m(λ)". The division IS applied to the diagonal, silently.
3. *The article contradicts itself, and the "wrong" sentence is the
   right one.* Tex:1730-1732 says b "cancels in the ratio
   Lemma lem:offdiag forms against the main term ≍ Tl". A
   count-currency Tl carries no b — b can only cancel against the
   ∬-currency main term. That sentence records the CORRECT comparison
   while the proof performs the wrong one at tex:1972 ("dividing by
   the main term ≍ Tl").

**The 8π→16π history corroborates rather than contradicts:** its 2π is
the q-independent factor between Tl and avg N; the missing a²L² is
q-dependent. The history documents the raw ∬-figure being measured
against avg N deliberately and consistently — an over-charge applied
with precision.

**Two defects in the resolution itself, to fix before adoption:**
- Step (1)'s "exact" is an overstatement: exact for the FULL grid
  (compact support kills every j ≠ 0 term), but avg‖Ĝ‖² uses the
  truncated lattice 0 ≤ k < d, and that passage costs the (R2) end
  effects — which are NOT sign-definite for the second moment. The
  article's "truncating only discards nonnegative terms" (tex:1059) is
  a FIRST-moment fact and must not be leaned on here. What rescues the
  step is the audited (R2)/G1 closure at relative
  (loglog q)²(log q)^{-(2+ε₀)} = o(1). Amend to "exact for the full
  grid; truncated passage closed at audited o(1) relative".
- Step (4)'s constant 13/(TQ) reproduces from no route: from its own
  0.6-per-character figure the rate is ≈ **3.6/(TQ)**. Order and the
  TQ → ∞ criterion unaffected.

**Over-charged quantities, all by a²L² = λ²(log q)²(1+o(1)), all in the
SAFE direction (no printed bound is false; the theorem gets worse
thresholds, never a wrong statement):** A8's first term 16π(log q)^{-ε₀}
(honest: ≤ 16πλ^{-2}(log q)^{-2-ε₀}); the "slowest-decaying error"
narrative (tex:1827, 2050); Table 2's ε₀ = 0.5 row (q₀ = 10^3357,
A8-binding — recompute, A7 likely binds at every ε₀); VERDICT-W1's
criterion rate and VERDICT-V1's C3 floor, both inherited.

**Crucially, the floor does NOT move because of this.** T ≥ (log q)^{2+ε}
is still forced — by the buffer at D₀ ≍ l² — it simply was never case
(iv)'s doing. Empirics understated: case_iv_numeric measures the
M-currency object at ≈ 2.35 flat, so case (iv) is O(1) ABSOLUTE, i.e.
≈ 29/(λ²Q²) per character in certificate units — stronger than
Hua–Yang's O(1)-per-character parity.
