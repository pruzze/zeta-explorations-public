# Proof audit — Part I (Theorem*, 2/3 in the fixed-prime-modulus family)

Created 14/8 on a suggestion from the external critical reading
(`external-review/kritisk_lasning_dirichlet_projektet.pdf`, §11):
a consolidated audit document, one critical step per row.
Status colors: 🟢 green (machine-checked or reviewed several times),
🟡 yellow (reviewed but human-only or single-reviewed),
🔴 red (open/unwritten). Conventions: "Machine" = Lean 4 + Mathlib
(repo `lean/ZetaGap`); "Human" = adversarial review agents
(fresh contexts, referee-notes.md) — NOT an external human expert;
external expert review is the project's next goal and no row below
claims it.

## Part A: zero side (the port from the source paper)

### A1. Block structure and invariance of the zeros
- **Claim:** The zero multiset of L(s,χ) is invariant under
  s ↦ 1−s̄ (functional equation); the blocks are well defined.
- **Depends on:** classical theory (the functional equation for
  primitive χ).
- **Failure mode:** imprimitive characters (χ mod q, q prime ⇒ every
  non-principal character is primitive — risk-free precisely for prime q).
- **Machine:** partial (block combinatorics in Lemma44.lean).
- **Human:** rounds 1–2.
- **Status:** 🟢

### A2. The rank–trace certificate (inertia)
- **Claim:** s₁(χ) ≥ 4 tr(Gχ) − 2Nχ − ‖Gχ‖²_F per character;
  the inequality is LINEAR in tr and ‖·‖²_F (so it can be averaged).
- **Depends on:** Sylvester's law of inertia; Weil's quadratic form;
  §3 of the source paper.
- **Failure mode:** sign convention in the Weil form; non-linear
  leakage that forbids averaging before estimating.
- **Machine:** yes (the rank–trace inequality and the per-site 1 ≥ (3m−m²)/2).
- **Human:** rounds 1–2 + the RED ZONE 1 pass (bilinearity; see D1).
- **Status:** 🟢

### A3. The Gevrey window and tail control
- **Claim:** the Gevrey-2 ramp has transform decay
  e^{−c√(η|r|)}; the tail θ₀ ≤ (log q)^{−K} for every K.
- **Depends on:** Appendix A (exact Leibniz evaluation
  Σ_j binom·(j!)²9^j(...)  ≤ (k+1)(k!)²9^k).
- **Failure mode:** the 0.44√β trap of the 18^k form (FOUND by referee A,
  replaced by exact Leibniz); D₀ slack (1+ε₀/4)².
- **Machine:** yes (`cauchy_envelope_bound`).
- **Human:** rounds 1–2 (referee A, MAJOR addressed).
- **Status:** 🟢

## Part B: prime side (the family average)

### B1. Family trace (tr → avg N)
- **Claim:** (1/(q−2))Σ_χ tr(Ĝχ) = avg N·(1 + o(1)); error term E₁
  relatively o(1) uniformly at λ = λ(q).
- **Depends on:** character orthogonality. (Mis-attribution corrected
  15/8 when the trace proof was written out in full: the divisor
  kernel and `congruent_prime_moduli_le` belong to Part II's
  conductor-averaged trace, not to Lemma 4.1, which is a character
  average at fixed prime q.)
- **Failure mode:** a hidden power of q in the error term that wakes up
  as λ(q) → 1.
- **Machine:** yes (`sum_nonprincipal_characters`; the sharpened inner
  constant is a composition of two machine-checked steps — see the
  article's honest footnote).
- **Human:** rounds 1–2.
- **Status:** 🟢

### B2. Diagonal (second moment)
- **Claim:** the diagonal gives (1/λ + λ/3)·avg N.
- **Depends on:** the CIS Prop 2.1 analogue; partial summation.
- **Failure mode:** window dependence in the coefficient.
- **Machine:** partial (partial sums; `near_pairs_assembly`).
- **Human:** rounds 1–2; numerically supported (the MS variance law 0.977,
  clean-room).
- **Status:** 🟢

### B3. Off-diagonal m ≡ ±n (mod q)
- **Claim:** o(Tℓ); each class carries q^{(λ−1)/2}.
- **Depends on:** congruence counting, q-distance.
- **Failure mode:** hidden loss in q or log q (a referee question in the
  external reading — see the error-term table in the article).
- **Machine:** yes (`ap_count_le`, `opp_sign_near_pairs_le`,
  `same_sign_pairs_sum_le_sharp`).
- **Human:** rounds 1–2.
- **Status:** 🟢

### B4. Off-diagonal mn ≡ ±1 (mod q) — THE REPAIRED ONE
- **Claim:** o(Tℓ) EVEN in the endgame regime X < q/2, where cases (i)–(iii)
  are vacuous and the entire burden lies here.
- **Depends on:** the mn ≥ q−1 weight decay + m̄-cycling +
  Cauchy–Schwarz.
- **Failure mode:** THE ORIGINAL ONE: "case (i) verbatim" was FALSE
  (the least representative can be small; the q-distance argument does
  not suffice). Found by referee B (CRITICAL), counterexample constructed,
  a new route built.
- **Machine:** yes (`choice_inv_sum_le`, `fib_of_class_choice`,
  `ap_rsqrt_sum_le_of_lb`).
- **Human:** rounds 1–2 (discovery + repair verified).
- **Status:** 🟢 — but this is ex-counterexample terrain; the external
  reading correctly points it out as the place to look for the next
  counterexample.

## Part C: assembly and endgame

### C1. Averaging-before-estimating (RED ZONE 1)
- **Claim:** every step where a per-character pointwise bound would be
  unusable (√X = (qT)^{λ/2} too large) takes the family average BEFORE
  absolute values, and every such step is genuinely bilinear.
- **Depends on:** the rank–trace linearity (A2) + orthogonality.
- **Failure mode:** hidden dependence / absolute value in the wrong place /
  illegitimate interchange of averaging and estimating.
- **Machine:** no (analytic).
- **Human:** DEDICATED PASS CARRIED OUT 14/8 (the external reading's
  review question verbatim, against the draft, the tex and the source
  paper's §5 PDF). RESULT: **RED ZONE 1 CLEAR** — five averaging passages
  enumerated (P1–P5), all legitimate; no absolute value/max/sup
  before the χ-average anywhere; the sign of ‖·‖²_F and every discarded
  term verified; the coprimality and q-power annihilation in the
  orthogonality checked; the two surviving per-character
  pointwise bounds both legitimate (the tail kills √X determinis-
  tically; the C.1 bound only qualitative). Four expositional defects
  (2 MEDIUM: the tex's false "≪ l² pointwise" for R2 on an unbounded region;
  the tex missing the −1/(q−2) remainder terms O₁/O₂; 2 LOW: the draft's
  ℰ₁ kernel miscitation, the tex's (5.6) miscitation) — ALL FIXED the same
  evening; the correct versions were already in the draft/source PDF.
- **Status:** 🟢 (the chain is sound; the exposition repaired)

### C2. Endgame λ(q) = 1 − 1/loglog q
- **Claim:** H(λ(q)) = 2/3 − O(1/loglog q); all error terms uniform
  per the error-term table in the article (§ Assembly).
- **Depends on:** the λ-freeness of the B3/B4 constants; H ∈ C¹ near 1.
- **Failure mode:** "uniformly for fixed λ" used where λ depends
  on q (the classic danger flagged in the external reading).
- **Machine:** yes (`Hfun_le`, `Hfun_endgame`).
- **Human:** rounds 1–2; error-term table added 14/8.
- **Status:** 🟢

### C3. The comparison claim (Sono/CIS + the fixed-modulus class)
- **Claim (RESCALED 15/8 after a dedicated literature search):** 2/3
  in the CELL fixed prime modulus + polylog window, which is unoccupied.
  Fixed-modulus results DO EXIST (Dickinson 2024: 38.2 %; Wu 2019:
  40.74 %; Bauer 2000) but all at T ≫ q^ε+; the polylog window is reached
  only with conductor averaging (CIS/Sono). The hypothesis classes are
  mutually exclusive — comparison table in the article (§ Relation to prior
  work). Hughes–Rudnick is the same family (density, not
  multiplicity, GRH) — now cited.
- **Failure mode:** THE ORIGINAL VERSION OF THIS ROW WAS
  WRONG: "first in the fixed-modulus category" was falsified by the
  literature search (Dickinson). Lesson: priority claims require an
  active falsification search, not the absence of a known counterpart.
- **Status:** 🟢 (rescaled; literature-fixed-modulus.md is the evidence;
  citation hazards documented there: the 5/13 attribution, Pratt's
  erratum, Ji's withdrawal).

### C4. The bridge corollary (the prime-conductor aggregate)
- **Claim:** a W-averaged (and unweighted) 2/3 inequality over
  prime conductors q ≤ Q, error O(1/loglog Q); a point of contact with
  the CIS/Sono normalization without a record claim.
- **Depends on:** C2 (per-q uniformity with an explicit q-free
  constant) + non-negative aggregation (trivial) + the √Q tail triviali-
  ty (moduli ≤ √Q negligible).
- **Failure mode:** if some constant in the endgame table does carry
  a hidden q-dependence, uniformity fails — the same risk as C2, no
  new one.
- **Machine:** no (the aggregation is trivial; a Lean candidate if C2's
  constants are formalized).
- **Human:** REVIEWED 15/8 (adversarial Opus pass): "BRIDGE VERIFIED
  (with fixes listed)" — the aggregation is airtight; 10 findings, all
  editorial/arithmetic, applied the same night (Q^{3/2} →
  Q^{1+o(1)}; the sign argument written out; the q₀ threshold mentioned —
  the √Q split does double duty; the unweighted reading disambiguated
  to raw sums; the effective weight W(q/Q)(q−2) = the CIS convention
  written out; the window heterogeneity declared in the remark;
  "explicit" → "uniform in q"; slogan → displayed inequality; the draft's
  distinct/simple confusion corrected).
- **(i) RESOLVED 17/8 — T-range robustness HOLDS, in the CIS shape**
  (Fable pass; full sweep of every T-entry in the chain, applied to
  the tex the same day as a run-in robustness paragraph before
  Corollary 1.1). Verdict: Theorem* holds uniformly for every
  T = T(q) with (log q)^{2+ε} ≤ T ≤ (log q)^A (any fixed ε > 0,
  A ≥ 2+ε), thresholds and implied constants depending on (ε, A); in
  particular T ≍ (log q)^{2+ε₀} is covered, so the prior-work table's
  ≍ (boundary-conditions row I10) was justified — and the row is now
  upgraded to the range form outright. No exact-value-dependent step
  was found; T enters through three gates, all range-tolerant:
  (a) the density scale — everything is stated in l = log(qT/2π),
  and l = log q + O_A(loglog q) across the whole range; the tail and
  A7 read T only through l (D₀'s slack parameter is decoupled from
  T's exponent — it needs only a fixed positive value), and A6 needs
  only T ≫ l²; (b) the divisions by the budget Tl — Lemma 4.4 is
  ALREADY stated at T ≥ (log q)^{2+ε} (its counting is uniform in
  T ≥ 1), the 16π-rate generalizes to 2π(log qX)³/(Tl) ≤
  16π(1+o(1))(log q)^{−ε}, and 4D₀/T, l/T, B.6's (log T)(log L)/T
  are decreasing in T and endpoint-controlled — this is where
  ≍-constants are absorbed; (c) the upper side — A5 (X < q/2) is
  exactly log T < l/loglog q + log π, which tolerates every
  log T = o(log q/(loglog q)²), far beyond polylog, and trace Step
  4's √X/q ≤ q^{−1/2}T^{1/2} needs only T = q^{o(1)}. Cross-checks:
  B.7's ratios go through X/(qT) ≤ q^{λ−1}, T-free; (G1)'s
  log T = (2+ε₀)loglog q and (G3)'s T² ≫ ℓ_{1,χ} are generic in the
  range; the MT variant (App. D) inherits the identical class, its
  D.6 ledger being T-free; N(T,2T) = (T/2π)ℓ₁ + O(log qT) is
  uniform in T. CONSEQUENCE for (ii): the common-window form IS now
  available and is claimed in the article's bridge remark — one
  T(Q) with (log Q)^{2+ε} ≤ T ≤ (log Q)^A serves the whole family
  (weighted: q ≍ Q on supp W; unweighted: above the √Q split with
  A+1 in place of A, moduli below √Q discarded by non-negativity
  exactly as before). The per-conductor vs full-conductor-family
  axis is untouched: still not comparable to CIS/Sono, no record
  claimed. q₀ caveat recorded in the tex: the admissibility table
  is quoted at the exact T := (log q)^{2+ε₀}; T → cT multiplies the
  binding A8 term by 1/c (log q₀ moves by the factor c^{−1/ε₀}
  where A8 binds), and enters A7 only through l → l + log c —
  thresholds not recomputed. Review-package sync: the bridge scope
  note and Question 5 now carry the closure (mirrored environments
  untouched).
- **(ii) RESOLVED 15/8 — CIS 2013 uses a COMMON window, not a
  per-conductor one.** Read from arXiv:1105.1177 (= Crelle 681 (2013),
  175–198), §1. One T is a free parameter of the whole family and the
  same |γ| ≤ T is used inside every character's count; the hypothesis is
  tied to the conductor SCALE Q, never to the individual q. Verbatim,
  (1.2)/(1.4) and Theorem 1:

  > "The total number of zeros ρ = β + iγ of L(s, χ) with 0 < β < 1 and
  > |γ| ≤ T, say N(T, χ), is known asymptotically very precisely …"

  > "Let Ψ(x) be a non-negative function, smooth, compactly supported on
  > R⁺. Put
  >     (1.4)   N(T, Q) = Σ_q (Ψ(q/Q)/φ(q)) Σ*_{χ (mod q)} N(T, χ)
  > where Q ≥ 3 and T ≥ 3. Here the superscript ∗ restricts the
  > summation to the primitive characters. Let N′₀(T, Q) denote the same
  > sum, but with N(T, χ) replaced by N′₀(T, χ)."

  > "**Theorem 1.** For Q and T with (log Q)⁶ ≤ T ≤ (log Q)^A we have
  >     (1.5)   N′₀(T, Q) ≥ (14/25) N(T, Q),
  > where A ≥ 6 is any constant, provided Q is sufficiently large in
  > terms of A."

  The same range condition governs Theorem 2 (1.17), the derivation
  (1.24) and the GL₂ Theorem 3: "in the range (log Q)⁶ ≤ T ≤ (log Q)^A,
  as Q → ∞". The smoothing weight Φ(t) of (1.10)–(1.12) is likewise a
  single t-function, independent of both q and χ ("this smoothing factor
  … can be easily replaced by the sharp cut |t| < T").
  The ONE place a per-q window appears is the *unproved heuristic*
  (1.13): "Due to the effect of mollification we expect that
  I_χ ∼ c Φ̂(1) as q → ∞, if (log q)⁶ ≤ T ≤ (log q)^A and X = q^θ,
  0 < θ < 1" — and they immediately disown it: "At the present state of
  technology we are unable to prove (1.13) for individual characters
  χ (mod q) even for very short mollifiers. However, by averaging over
  the characters we are able to get [Theorem 2]." So the per-q form is
  precisely what CIS *cannot* do; their theorem is the common-window
  one. (Since Ψ has compact support, q ≍ Q on the support and the two
  conditions are equivalent up to constants — but the *statement* is
  one T for the whole family.)
  CONSEQUENCE: no change to the article. The bridge remark in
  `latex/family-theorem.tex` §1 already says our aggregate is
  per-conductor ("the windows are per-conductor (T_q = (log q)^{2+ε₀}),
  not a single common t-window across the family … we do not claim
  window-alignment with the comparison class without a dedicated
  T-range audit"), which is exactly right against a common-window
  comparison class; and the prior-work table's CIS row
  "(log Q)⁶ ≤ T ≤ (log Q)^A" is verbatim correct. The remaining work is
  (i), not (ii).
- **Status:** 🟢 — both escalation points resolved ((ii) 15/8,
  (i) 17/8; the aggregation itself verified; the dependence on C2's
  rate noted in the proof)

### C5. Possible circularity R2 ↔ Lemma 3.4 ↔ R5 (flagged by the
review-package build 15/8)
- **Claim (to be tested, not an asserted defect):** R2's bound on the
  prime part of the averaged kernel consumes Lemma 3.4's congruence
  bounds, while Lemma 3.4's weight hypothesis is certified by R5 out of the
  same §5 machinery. The ordering is not addressed in the sources.
- **Failure mode:** a genuine circular dependence in the main chain (probably
  a benign quantifier ordering / proof organization, but it must be
  SORTED OUT).
- **DECOUPLING DRAFTED 15/8** (freestanding-l2-lemma.md + the review
  package's Appendix A): Lemma F/A.1 — an exact orthogonality identity
  (numerically verified to 1.8·10⁻¹⁴ at q = 101), X < q collapses
  the diagonal, (Re S)² ≤ |S|² means the class mn ≡ ±1 NEVER
  shows up; B̄² ≤ 0.148ℓ², fully τ-uniform. R2 is lifted out of the cycle.
  Side corrections: the chain X < q^λ < q/2 was wrong in its first link (X =
  (qT)^λ > q^λ); the threshold quantified as log q > (2+ε₀)(loglog q)²
  (q₀ genuinely depends on ε₀ — introduced in the article); no Gevrey weight on the
  prime sum (sharp cutoff).
- **Status:** 🟡 — the cycle is broken IN DRAFT; remaining open
  matching (Fable after Monday 11:00): does the source's Lemma 5.4 survive
  the replacement B² → the majorant B̄(τ)B̄(τ′)? (= the "fix after review" of C.1′.)
  The well-foundedness of Lemma 4.4 ↔ R5 itself is a separate, narrower question.

## Part D: meta level

- **Lean scope (honest formulation, adopted):** "Formal
  verification was used extensively for finite, algebraic and
  combinatorial components of the proof; the analytic argument as a
  whole has not been formally verified." 70 theorems, 69 proved,
  1 deliberate sorry (the spec of the main theorem).
- **External human review:** NONE YET. Next goal according to both
  our plan and the external reading: a Dirichlet-L/ALS specialist who
  actively tries to find the error (the Goldston/Suriajaya track;
  the CLLR-circle decision in PLAN-HUMAN).
- **External credence calibration on the imported prime side (logged
  15/8, companion volume p. 12):** the source campaign's own hostile
  referee, "X", assigned a numeric credence of **≈ 0.4** to the claim
  "≥ 2/3 unconditionally", with the weight of the doubt on the
  **prime-side background** — which is exactly the layer we import
  (source §5 machinery: (5.6), (5.7), (5.10), Lemma 5.4; our R1–R6).
  X put the *lemma itself* at ≥ 0.99, so the 0.4 is entirely about the
  analytic background; their second referee "Y" put the two-thirds step
  at 0.93 *given the one-half theorem's analytic input*. This is **external calibration, not a verdict on our work**
  and not a defect row: no step of ours is impugned by it, and it is
  logged here rather than in Parts A–C precisely because it attaches to
  an input, not to a claim we make. Its consequence is a ceiling, not a
  crack: whatever credence we attach to Theorem\* is bounded above by
  the credence in the background it consumes, and the source's own
  adversarial process put that below 1/2. Relevant to the outreach
  decision (→ PLAN-HUMAN) and to how the article's status note should
  be read; source: `external-review/anthropic-companion-how-found.pdf`
  p. 12, notes in `companion-volume-notes.md` §4.2, §7 G.
- **Part II/Theorem S:** SEPARATE audit — five review rounds
  documented in referee-notes.md + strip-theorem.md §6–§7; does not
  touch the Part I rows above.
