# Final audit of v2.4.2 — Phase 1: statement hygiene, dependency graph, the 2.4.3 baseline

**Date:** 2026-09-04 23:32. **Object:** the 2.4.2 text (commit efad9a5) read in
full by the auditing session; the result is the 2.4.3 baseline (this
commit and the build-id bump that follows). Dimensions 2 (hypotheses used
against hypotheses stated) and 3 (dependency graph) of the audit plan;
then the sanctioned statement edits of `repositioning/SANCTIONED-EDITS.md`
executed, together with the Phase 0 fixes.

## A. Statement hygiene — hypotheses the proof uses against hypotheses the statement carries

| statement | stated (2.4.2) | used by the proof | verdict / action |
|---|---|---|---|
| Theorem 1.1 | the choices of §1 (q prime ≥ 5, T = (log q)^{2+ε₀}, λ(q), w = 1, D₀ of Cor. 3.5), ε₀ > 0 | conditions A1–A8 for q ≥ q₀ (asymptotic, automatic), everything downstream | complete as an asymptotic statement. Defect of register, not of content: a 14-line status paragraph inside the theorem environment. **N2, executed:** moved to a *Status* paragraph after the statement, text unchanged |
| Corollary 1.1 (now 1.2) | W ≥ 0 on [1,2], per-modulus windows, the two thresholds | Theorem 1.1 with ε_q ≤ C/log log q uniform, A_q, B_q ≥ 0, zero counts | complete |
| Lemma 3.1 | the §1 objects | the composite symmetry ρ ↦ 1 − ρ̄, φ real and even | complete |
| Lemma 3.2 | per character, Â_χ of §1 | Lemma 3.1; the full-grid Poisson identity (AF26 Lemma 2.1) for the lattice of §1; Sylvester; von Neumann | complete; the §1 pointer carries the lattice. Verified line by line in this phase (the c-general inequality, the regrouping, the two charges 3 and 4) |
| Lemma 3.3 | r ≠ 0, \|y\| ≤ 1/2, w = 1 | A.1–A.3 for the flat-top of §1 | complete; the proof is an outline whose optimisation step is `GevreyOptimize.lean` (identifier verified in Phase 0). Phase 2 item: the rounding of k and the (1 + w\|r\|)\|r\|⁻¹ shape are asserted, not derived, in the text |
| **Lemma 3.4** | only A₀ | **D₀ ≤ T** (Step 4, "here and only here"), and in the j > T block **D₀ = o(T)** ("because D₀ ≍ l² = o(T)"); D ≥ 1 (Step 3); L ≥ 4 (Step 1, A3) | **DEFECT, new in this audit.** The lemma as stated is not what the proof proves: for D₀ > T the factor log(qT) is not an absolute bound, and the j > T comparison as written needs √T − 2√D₀ ≥ 0, i.e. D₀ ≤ T/4. **N3, executed:** hypothesis 1 ≤ D₀ ≤ T/4 in the statement; condition A6 := D₀ ≤ T/4 (numerically consistent: the audit of §1 has D₀/T → 9/64 < 1/4 even at ε₀ = 0); the j > T block re-proved so that it uses exactly D₀ ≤ T/4 and nothing else — Σ_{u > D₀+T} u e^{−2c√(wu)} ≪ (D₀+T)^{3/2} e^{−2c√(w(D₀+T))} ≪ e^{−2c√(wD₀)}, via √(D₀+T) − √D₀ ≥ ½√(D₀+T) (true for T ≥ 3D₀) and x^{3/2}e^{−c√(wx)} ≪ 1. The old text also absorbed log(qT) into D₀ + j, which needs T ≥ log(qT) and is not a hypothesis of the lemma; the new text keeps log(qT) as a factor and no longer needs it. Corollary 3.5's proof now records that the hypothesis holds for q ≥ q₀ |
| Corollary 3.5 | the D₀ formula | w = 1, c = 2/3, λ ≥ 1/2 for the rounded exponent (discussed in the text), ε₀ > 0; now Lemma 3.4's hypothesis | complete |
| Lemma 4.1 | none beyond §1 | q prime (Step 3(i)), λ ≤ 1 (Step 4), archimedean inputs cited to the repository draft's Appendix B.2–B.4 | complete modulo the repository citations (Section C). Register defect: a notation parenthetical inside the statement — **queued item 5, executed:** moved after the statement |
| Lemma 4.2 | q prime, (mn, q) = 1 | orthogonality | complete |
| Lemma 4.3 | q prime | Lemma 4.2; the source's Prop. 5.4 and §7.3 transfer; (G3) | the symbol g is used in the statement and defined only in the proof — **N4, executed:** g := φ² ⋆ φ² defined in the statement. The statement remains a porting statement ("reproduces the source's 𝒟"); a self-contained form is a restructure item |
| **Lemma 4.4** | the two weights | **q prime** (case (iv), the fibers), **X < q/2** (case (iv)(a), and L/log(q−1) ≤ 1 + o(1)), T ≥ 1, fixed λ < 1 | **DEFECT (queued item 1):** the load-bearing hypotheses stood in prose after the lemma. **Executed:** "Let q be prime and 2 ≤ X < q/2" in the statement; the same-sign diagonal named in the statement's scope ("… the same-sign diagonal m = n with m² ≡ ±1 (mod q) included"); the examples and the χχ/χχ̄ explanation moved to Remark 4.5(i) (items 2, 3); the last sentence ("the standalone … endgame regime … and by cases (iii)–(iv) jointly outside it") removed (item 6; see the ledger); the divisor-count alternative moved from the proof to Remark 4.5(ii) (item 4) |
| Lemma F | q ≥ 5 prime, 2 ≤ X < q/2, every τ; (iv) q ≥ 3 | Lemma 4.2, RS62 Thm 6, Stirling, Minkowski | complete; the constants 0.478 l and 0.229 l² re-derived in this phase (3/(2π) = 0.4775) |
| Theorem HLS | X, K, T₀ ≥ 1, dyadic support | Gallagher window with hT₀ = 1/5, Gauss sums, the sharp additive sieve | complete; both constants recomputed in this phase: sin(0.2) = 0.198669, sinc²(0.2) = 0.986738, (π/5)/sin²(0.2) = 15.919, 10π(e^{0.4} − 1)/sinc²(0.2) = 15.659 |
| Theorem S, Definition 10.1 | ZFS(λ, δ, B), the Gevrey ramp | T, avg, "the CLLR family", the free parameters ε_C, ε, δ appear only in the proof architecture | a ledger-level conditional statement (Part II; dies in the restructure); not touched |
| Theorem 1.1-MT | as §1 with φ_MT | D.1 needs L ≥ 6 (A3 restated) | complete |

Also executed here, from Phase 0: **M9** — the main theorem was an unnumbered
environment printing "Theorem 1.1" while the shared counter numbered the
bridge "Corollary 1.1"; the theorem is now the numbered first statement of
§1 (it prints 1.1 by itself), the bridge is Corollary 1.2, the remark after
it Remark 1.3, and the new remark after Lemma 4.4 is Remark 4.5. The
checker's PDF anchors and mirror table follow (`scripts/check_consistency.py`).

## B. Dependency graph, as written

Theorem 1.1 ← §5 assembly ← {3.1, 3.2, 3.4, 3.5, 4.1, 4.3, 4.4, (R1)–(R6),
Lemma F, B.6, B.7, (G1)–(G3), Appendix A, Table 1}. Edges: 3.2 ← 3.1, AF26
Lemma 2.1, AF26 Lemma 3.2/(3.1) (re-proved inline), Sylvester, von Neumann;
3.2 Step 4 ← 3.4/3.5 and the §6 second moment (analytic, no cycle). 3.3 ←
A.1–A.3. 3.4 ← 3.3, the conductor-uniform density, A6. 3.5 ← 3.4. 4.1 ←
AF26 (2.2), 3.3 (far range), repository draft B.2–B.4, 4.2, q prime. 4.3 ←
4.2, AF26 Prop. 5.4, v1 §7.3, (G3). 4.4 ← the (R5)/(G2) weights, Chebyshev,
counting, q prime, X < q/2. (R1) ← 4.2, B.7 (Montgomery–Vaughan, Chebyshev);
(R2) ← Lemma F, B.6, (G1), 3.3; (R3) ← AF26 Prop. 4.2 per parity; (R4) ←
4.3; (R5) ← (G2), 4.4; (R6) ← 4.2, 4.1. Lemma F ← 4.2, RS62 Thm 6, Stirling.
Cor. 1.2 ← Theorem 1.1. Appendix C ← Gallagher, Gauss sums, the sharp sieve;
used only by Theorem S. Appendix D ← everything, plus D.1–D.7; used nowhere.
Part II ← 3.1, 3.2, 3.4, 3.5, A, CLLR/CIS, C; hypotheses ZFS and P(λ).

**Acyclic:** the only candidate cycle, (R2) → family kernel → 4.4 → (R5) →
(R2), is cut by Lemma F (which uses 4.2, Chebyshev–Mertens and X < q/2
only), as the article records in §6 and B.5; Lemma 3.2's Step 4 consumes
the §6 second moment, none of whose inputs uses 3.2's conclusion.
**Orphans:** none in Part I. **Forward dependencies flagged in the text:**
Lemma 4.4's weights are assumed there and derived in §6/(G2).

## C. Self-containedness gaps (restructure items, not fixed in 2.4.3)

1. Lemmas 4.1 and 4.3 and Lemma F(iv) cite "repository draft, Appendix
   B.2–B.4" for the archimedean uniformity inputs (the Binet/Stirling
   remainder of Γ'/Γ, monotonicity of μ_κ, the Riemann–von Mangoldt formula
   for L(s, χ) with error O(log qT)). Classical facts; in print they need
   the standard references, not a repository pointer.
2. The (G1)–(G3) derivations are "recorded in the repository"; the article
   states the results and the protocol.
3. Theorem S's proof is a repository ledger.
4. Lemma 3.3's proof is an outline (A.1–A.3, GevreyOptimize.lean).

## D. The 2.4.3 baseline — ledger of every change to frozen content

Mechanical freeze check (`scripts/math_freeze_check.py`, 2.4.2 → 2.4.3):
exactly two display blocks changed — (i) the A6 display inside Lemma 3.4's
proof, D₀ ≤ T → D₀ ≤ T/4; (ii) Lemma 4.4's display, terminal comma →
period. Statement bodies changed (git diff): Theorem 1.1 (numbered; status
paragraph relocated verbatim), Lemma 3.4 (hypothesis added), Lemma 4.1
(parenthetical relocated), Lemma 4.3 (g defined), Lemma 4.4 (hypotheses
added; three sentences relocated to Remark 4.5; one sentence removed), new
Remark 4.5. Proof text changed: Lemma 3.4 Step 4 (the j > T block,
re-proved), Corollary 3.5 (hypothesis check added), Lemma 4.3 (one phrase),
Lemma 4.4 case (iv) (parenthetical relocated). Table 1 row A6 and its two
prose echoes (§1 numerics, the T-range audit). Every other display,
statement and constant is byte-identical to 2.4.2.

Deleted-fact ledger (classification per the style contract):
(a) duplicated — Lemma 4.4's "where it is dominant and where cases
(i)–(iii) are empty": kept in the scope paragraph; (b) out of scope — "and
by cases (iii)–(iv) jointly outside it": outside the new hypothesis, not
claimed; (c) process history — the front-matter "Note for readers of
earlier versions"; (d) relocated — the status paragraph, the 𝒯_q
parenthetical, the examples and the χχ/χχ̄ explanation, the divisor-count
alternative; (e) bibliography — five entries the text never named (Wu2016,
QinWu, HR, SS, GP25) removed; the 17–24 August versions are their record.

Phase 0 fixes executed in this baseline: M1 (positioning paragraph, dated
and with \cite), M2 (HY26 entry: v2 title and date), M3 ("downward"),
M4 (Lemma D), M5 ("Import status"), M6 (Lean count 163 own-file theorems +
1063 vendored; A.5 file list; Lean README), M7 (\cite at the five name
sites; five orphan entries removed), M8 (Sono year), M10 (header
comments), M11 (front-matter note), M12 ("released account", "repeated
documented rounds"), M13 (Prop. 5.2 clause in the renumbering note).

Checks on the baseline: tectonic builds both documents (zero undefined
references; one page-break overfull vbox of 1–3 pt in each, invisible);
`check_consistency.py` PASS (0 failures, 40 warnings, pre-existing
classes); `prose_lint.py` zero blocklist hits; the Lean project untouched
(build green, one intentional sorry). Size:     3735 lines,    26099 words, 46 pages.
