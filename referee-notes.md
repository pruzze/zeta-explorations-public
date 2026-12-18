# Referee notes (13/8 evening — the parallel review)

## Referee D (consistency/tally) — DELIVERED, ADDRESSED
15 findings, all the mathematics clean ("The mathematics is internally
consistent; the bookkeeping is not"). Addressed: the tex tallies
(54/56 → 59), the false sorry claim about composite Möbius (the worst
finding — in the WRONG direction: we were understating), the GAP
asterisk wording (both docs), draft version → v0.5, the lemma44 deferral deleted,
README T cap + PDF note + current-status line, NOTE 59/1 + the 58.65 step,
the §4c block warning, the CauchyEnvelope docstring. Clean bill of health: the record
numbers, the Sono citation, 19 Lean names, cross-references, the H₂ arithmetic
(recomputed by the referee: ✓).

## Referee A (§1–§2) — DELIVERED, ADDRESSED
1 MAJOR + 11 MINOR/NIT. MAJOR: the tex's compressed Gevrey proof
broke its own constant chain (the 18^k form gives only 0.44√β) — replaced
with the draft's exact Leibniz evaluation (verified by the referee:
the (k+1)(k!)²9^k chain carries all the way to C_ϱ = 2e^{9/2}/I_b ✓).
The rest: the truncation Â defined + the blocks lemma pointed at it;
the symmetry statement corrected (+ φ-evenness noted); the Gevrey hypothesis
r ≠ 0 + the definition of w; the (1+wr)² and √D₀ factors made visible with
ε₀-slack absorption; the draft's §1 D₀ got the slack (without it the tail does
NOT decay — well caught); abstract caveats + the Gevrey phrase.
Clean bill of health: the strip-factor chain, the D₀ numerics, the substance of the blocks.
Verdict: "sound skeleton" — now fixed up for circulation.
## Referee B (§3–§5+R) — DELIVERED, ADDRESSED (partly: Lean sharpening queued)
1 CRITICAL + 6 MAJOR + 3 MINOR/NIT + a clean bill of health (the H(λ) chain,
the endgame arithmetic, case (ii), the character sums, the tail corollary).
CRITICAL: case (iv)'s "case (i) verbatim" FALSE + the regime finding
(X < q at the endgame ⟹ (i)–(iii) empty ⟹ the entire burden on the broken
(iv)) — A GENUINE HOLE IN THE PROOF AS WRITTEN. Repaired in prose/LaTeX:
the mn ≥ q−1 weight + a class lower bound + m̄-cycling/CS (alt.
divisor counting). The Lean sharpening of (iv) QUEUED (top priority;
the engines cycle_inv_sum_le + ap_rsqrt_sum_le_of_lb exist). The rest
addressed: the statement of case (i) (m ≥ n+q = far_class_lower),
case (iii) rewritten to the evening's Lean version (the old
half-offset chain had the inequality backwards — retired), the 5/6
certificate corrected (N_d ≥ (3tr−F²)/2), the R2 uniformity (μ growth
is absorbed), the trace (ii) appeal replaced by a trivial bound,
the T threshold (log q)^{2+ε}, the regime remark, diagonal = 1 exactly.
Verdict: "major revision" — carried out tonight except for the Lean sharpening.
## Referee C (Part II) — DELIVERED, ADDRESSED
1 CRITICAL + 7 MAJOR + 4 MINOR/NIT. CRITICAL: the (♦♦) threshold
(η₀ = 1−1/λ was k=1-calibrated; the aggregate requires 2−2/λ) and
the quasi-RH calibration (the correct relation is β > 1 − η/2) were mutually
inconsistent — two errors that cancelled each other in Theorem S (which
survives, independently verified by the referee: the H₂ algebra ✓,
the exponent count ✓, ε_C < ε ✓). ADDRESSED: threshold + calibration +
the Landau step; the equivalence claim → sufficiency only; the no-go
renamed a heuristic (+ a VK class correction); B > 2+ε₀ strict with
a separation sentence; the Gevrey w as a STANDING HYPOTHESIS; the pole identity
REOPENED as open-but-routine (load-bearing, only measured!);
a three-valued module ledger in Theorem S v0.4; SUPERSEDED stamps on
the §7/§8 layers; port + outlook synced. Verdict: "publishable
architecture, not yet a refereeable proof" — an honest status.


## Referee round 2 (repair verification) — DELIVERED, ADDRESSED
Verdict: all four first-round repairs substantially correct;
"the record claim's load-bearing case (iv)(a) now stands". Four new
patchable defects, all addressed: (1) the off-diagonal display got its
(log qX)³ term + T ≥ (log q)^{2+ε} uniformity (the T ≥ 1 claim was
false — the polylog term dominates in the endgame regime); (2) repair
(b) restricted to fixed λ < 1 (X^ε beats the margin at the endgame; (a)
is the load-bearing one); (3) Appendix A.2 upgraded to the exact
Leibniz evaluation (it had been left on the crude 2^k form, which contradicts
the 2/3 exponent); (4) hfib WRITTEN OUT in Lean (fib_of_class_choice —
fibre ⊆ a single residue class + ap_count_le; 62 theorems) + two out-of-date
footnotes corrected (choice_inv_sum_le is the engine, not
cycle_inv_sum_le; "queued" removed). Round 2 also verified:
the regime arithmetic, the 5/6 certificate, both directions of the (♦♦) threshold
with the Landau caveat, RH endpoint sanity (the threshold does not exceed
RH), Lean-statement/prose agreement.

## Referee round 3 (Lemma P + §5) — DELIVERED; fixes + an honest downgrade
Verified: the exponent arithmetic of §5 (the whole chain ✓), the p. 14 citation ✓.
CRITICAL: the L₀ half of the cancellation pair is not present in the §5 assembly
(U side only; L₀ lives in the mod-ae decomposition with a non-separable
weight) — (P1) conflated two conductor aggregations. MAJOR: the GRH scope was wrong
(Lemma 7 sits in §3.3; only the U₀/L₀ computations are GRH-free) —
corrected; (P3) hand-waved — remains as item 2; the high tail was missing in
(5d) — ADDED, with the B>2 separation argument carried out; the HLSI constant
named C_HLS; editing debris removed; sign/induced/
case caveats/error-term check introduced. Ledger lines: WRITTEN →
DRAFTED. Genuine work remaining: the entry of the L side (incl. a Lemma
8 substitute — noted that the ae moduli reach the same conditional
range, so ZFS should cover it) + the shift computation (~1 page).

## Round 4 (14/8 evening) — CLOSURE DENIED, all findings addressed the same night

A fresh reviewer, line-by-line review of shift-computation.md against CLLR
pp. 9–15 + §5e + the ledger + the port. VERIFIED: the whole shift algebra
(twist mechanics, the even kernel T₁(−z)=T₂(z), the half-residue without PV, the exact
cancellation, the §5.2 autocorrelation), the form of §5e (the exact
p. 15 factorization — no Cauchy–Schwarz is missing; ε_C < ε/2 correct).
FINDINGS: F1 MAJOR — CLLR's Lemma 5/(3.6) is RH-strength as it stands
(the error O(X^ε) forces β ≤ ½+ε); our "unconditional pole story"
was wrong; repair (P2′): Lemma 5′ under ZFS(k=1) with error
X^{1/λ−1/2}·polylog + a B>2 tail + a subordinate ε′ ≪ (ε−ε_C)/(4λ).
F2 — ae ≤ a²cX/Q ≤ C²X/Q: δ > 2ε_C is required. F6 — the port's Remark (i)
must carry the autocorrelation form + the X phase. F4/F5 — editorial.
Quote: "The cancellation itself — the mathematical heart of
tonight's additions — is correct and survives the twist exactly as
claimed." Left: C_HLS + round-5 confirmation of the F1 repair.

## Round 5 (14/8 evening) — a narrow confirmation: the repairs VERIFIED

The substance of (P2′) fully verified (window count × envelope, the B>2
tail verbatim at conductor 1, X^{1/λ} = Q exactly, the ε′ arithmetic).
The F2 chain a ≤ ac ≤ C ⟹ a²c ≤ C² verified; no leftovers. F6
consistent with §5.2. DENIED solely on two propagation misses (stale
"unconditional" summaries in §2 and in the port's Remark (ii) respectively) +
hygiene items M1 (generic contour placement, pigeonhole distance) and M2
(τ domain |τ| ≤ 2T). All four addressed immediately; the reviewer's
conditional grant: "on their resolution the round-4 repairs
stand verified modulo the cosmetic C_HLS choice."

## The C_HLS verification (14/8 evening) — VERIFIED

A separate adversarial pass on chls-resolution.md: all constants
independently recomputed (15.9191/15.6589; method optimum 15.7103 at
θ = ½ln(3/2)); the Gauss-sum reduction, the Farey distance δ = K⁻² and
the edge cases (T₀=1, K=1, small X) checked. Load-bearing note: a clean 16
REQUIRES the sharp Selberg form δ⁻¹+N−1 (the +N form fails for
K ≤ 14) — available as IK Thm 7.7/Montgomery BAMS 1978. Three trivia
(one of them a broken sentence, fixed). Verdict: "C_HLS DERIVATION VERIFIED".

## The red zone 1 pass (14/8 late evening) — CLEAR

The external reading's review question verbatim (bilinearity/averaging-
before-estimating), against the draft + the tex + §5 of the source paper. Verdict: the chain is
SOUND — five passages enumerated, all legitimate; sign structure and
coprimality verified; the historical case (iv) repair
re-verified, including the endgame X < q/2. Four expositional defects (the tex's R2
"≪ l² pointwise" false on an unbounded region → an honest B̄ form with
envelope; the −1/(q−2) remainders O₁ ≪ L²X/(q−2), O₂ ≪ XL/(q−2) added in
R1; the ℰ₁ kernel citation + the (5.6) citation corrected). All fixed the same evening.
